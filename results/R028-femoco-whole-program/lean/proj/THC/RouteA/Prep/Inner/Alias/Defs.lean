/-
Copyright 2026 Google LLC

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.

Modified 2026 (QC14 route A): adapted from DeepMind lean-discoveries a88de8f, AliasTableEngine.lean, for the Li instance.
-/
module

public import THC.RouteA.LiDataArrays
public import THC.RouteA.Prep.Alias.Defs

/-!
# Li inner PREP: packed alias entries, U1 weights and shard certificates

A packed entry is `alt + 64 * keep + 16384 * (innerW < 16384)`. `liInnerRowCheck` certifies one
row of 58 entries against the U1 words `innerW`: it builds the alias histogram of the row once and
compares its 58 counters with `|innerW - 16384|`.
-/

@[expose] public section

namespace QC14.RouteA.Prep.Inner

/-! ## Alias entry type and packed decoder -/

namespace OuterWeights

/-- DeepMind's name for one alias row; this project's structure has the same fields. -/
abbrev AliasEntry (L : ℕ) := QC14.RouteA.Prep.AliasEntry L

end OuterWeights

namespace AliasTableEngine

/-- Decode `alt + 2 ^ idxBits * keep` with two sign bits above the threshold. An alternate outside
`0 .. L - 1` falls back to the row index `i`. -/
def unpackPackedEntry (L idxBits b raw : ℕ) (i : Fin L) : OuterWeights.AliasEntry L :=
  let s := 2 ^ idxBits
  let c := 2 ^ b
  { alt := if h : raw % s < L then ⟨raw % s, h⟩ else i
    keep := (raw / s) % c
    sign0 := raw.testBit (idxBits + b)
    signAlt := raw.testBit (idxBits + b + 1) }

theorem unpackPackedEntry_alt_val (L idxBits b raw : ℕ) (i : Fin L) :
    (unpackPackedEntry L idxBits b raw i).alt.val =
      if raw % 2 ^ idxBits < L then raw % 2 ^ idxBits else i.val := by
  unfold unpackPackedEntry; dsimp only; split_ifs <;> rfl

theorem unpackPackedEntry_keep_lt (L idxBits b raw : ℕ) (i : Fin L) :
    (unpackPackedEntry L idxBits b raw i).keep < 2 ^ b := by
  unfold unpackPackedEntry; exact Nat.mod_lt _ (Nat.two_pow_pos b)

end AliasTableEngine

/-! ## U1 weights -/

def liInnerMantissaFlat (rc : Fin 285) (b : Fin 58) : ℤ :=
  QC14.E8.LiSpec.fromOffset 14 ((QC14.RouteA.LiDataArrays.innerWArr.getD rc.val #[]).getD b.val 16384)

/-- The offset-14 U1 word of `(rc, b)`, read directly from the packed literal. -/
def liInnerWord (rc : Fin 285) (b : Fin 58) : ℕ := (QC14.E8.LiData.innerW.getChunk₂ rc b).toNat

theorem liInnerWord_eq (rc : Fin 285) (b : Fin 58) (d : ℕ) :
    (QC14.RouteA.LiDataArrays.innerWArr.getD rc.val #[]).getD b.val d = liInnerWord rc b :=
  QC14.RouteA.LiDataArrays.innerWArr_getD rc b d

theorem liInnerMantissaFlat_word (rc : Fin 285) (b : Fin 58) :
    liInnerMantissaFlat rc b = (liInnerWord rc b : ℤ) - 16384 := by
  unfold liInnerMantissaFlat QC14.E8.LiSpec.fromOffset
  rw [liInnerWord_eq]
  norm_num

theorem liInnerNatAbs (rc : Fin 285) (b : Fin 58) :
    (liInnerMantissaFlat rc b).natAbs =
      (liInnerWord rc b - 16384) + (16384 - liInnerWord rc b) := by
  rw [liInnerMantissaFlat_word]
  omega

/-- Every row of U1 inner weights has total `14848 = 58 * 256`. -/
theorem liInnerRowSum (rc : Fin 285) :
    ∑ b : Fin 58, (liInnerMantissaFlat rc b).natAbs = 58 * 256 :=
  QC14.RouteA.LiDataArrays.inner_bin_total rc

/-! ## Row histogram -/

/-- Add `v` to counter `i`; out-of-range indices change nothing. -/
def liBump : ℕ → ℕ → List ℕ → List ℕ
  | _, _, [] => []
  | 0, v, c :: cs => (c + v) :: cs
  | i + 1, v, c :: cs => c :: liBump i v cs

/-- Mass that packed column `j` of `row` puts into bin `b`: its threshold into `j` and the rest of
the 256 slots into its alternate. -/
def liInnerContrib (row : Array ℕ) (b j : ℕ) : ℕ :=
  (if j = b then row.getD j 0 / 64 % 256 else 0) +
    (if row.getD j 0 % 64 = b then 256 - row.getD j 0 / 64 % 256 else 0)

def liHistStep (row : Array ℕ) (h : List ℕ) (j : ℕ) : List ℕ :=
  let raw := row.getD j 0
  liBump (raw % 64) (256 - raw / 64 % 256) (liBump j (raw / 64 % 256) h)

/-- The 58 bin counters of one packed row, computed in one pass. -/
def liHist (row : Array ℕ) : List ℕ :=
  (List.range 58).foldl (liHistStep row) (List.replicate 58 0)

theorem liBump_length (i v : ℕ) (l : List ℕ) : (liBump i v l).length = l.length := by
  induction l generalizing i with
  | nil => cases i <;> simp [liBump]
  | cons c cs ih => cases i <;> simp [liBump, ih]

theorem liBump_getD (i v b : ℕ) (l : List ℕ) :
    (liBump i v l).getD b 0 = l.getD b 0 + (if i = b ∧ b < l.length then v else 0) := by
  induction l generalizing i b with
  | nil => cases i <;> simp [liBump]
  | cons c cs ih =>
    cases i with
    | zero => cases b <;> simp [liBump]
    | succ i =>
      cases b with
      | zero => simp [liBump]
      | succ b =>
        simp only [liBump, List.getD_cons_succ, List.length_cons, Nat.add_right_cancel_iff,
          Nat.add_lt_add_iff_right]
        exact ih i b

theorem liHistStep_length (row : Array ℕ) (h : List ℕ) (j : ℕ) :
    (liHistStep row h j).length = h.length := by
  simp only [liHistStep, liBump_length]

theorem liHistStep_getD (row : Array ℕ) {h : List ℕ} (hh : h.length = 58) {b : ℕ} (hb : b < 58)
    (j : ℕ) : (liHistStep row h j).getD b 0 = h.getD b 0 + liInnerContrib row b j := by
  simp only [liHistStep, liBump_getD, liBump_length, hh, hb, and_true, liInnerContrib,
    Nat.add_assoc]

theorem liHistFold_length (row : Array ℕ) (l : List ℕ) (h : List ℕ) :
    (l.foldl (liHistStep row) h).length = h.length := by
  induction l generalizing h with
  | nil => rfl
  | cons j l ih => rw [List.foldl_cons, ih, liHistStep_length]

theorem liHistFold_getD (row : Array ℕ) {b : ℕ} (hb : b < 58) (l : List ℕ) (h : List ℕ)
    (hh : h.length = 58) :
    (l.foldl (liHistStep row) h).getD b 0 = h.getD b 0 + (l.map (liInnerContrib row b)).sum := by
  induction l generalizing h with
  | nil => simp
  | cons j l ih =>
    rw [List.foldl_cons, List.map_cons, List.sum_cons,
      ih _ ((liHistStep_length row h j).trans hh), liHistStep_getD row hh hb, Nat.add_assoc]

theorem liHist_length (row : Array ℕ) : (liHist row).length = 58 := by
  rw [liHist, liHistFold_length, List.length_replicate]

theorem liHist_getD (row : Array ℕ) {b : ℕ} (hb : b < 58) :
    (liHist row).getD b 0 = ∑ j : Fin 58, liInnerContrib row b j.val := by
  have h0 : (List.replicate 58 0).getD b 0 = 0 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_replicate, ite_eq_left hb]
    rfl
  rw [liHist, liHistFold_getD row hb _ _ List.length_replicate, h0, Nat.zero_add,
    Fin.sum_univ_eq_sum_range (liInnerContrib row b), ← List.toFinset_range,
    List.sum_toFinset _ List.nodup_range]

/-! ## Row certificates -/

/-- One column: alternate in range (no fallback), no bit above `14`, bit `14` equals the U1 sign,
and the histogram counter equals `|innerW - 16384|`. -/
def liColCheck (raw w h : ℕ) : Bool :=
  decide (raw % 64 < 58) && decide (raw < 32768) && (raw.testBit 14 == decide (w < 16384)) &&
    (h == (w - 16384) + (16384 - w))

def liColsCheck (rc : Fin 285) (row : Array ℕ) : ℕ → List ℕ → Bool
  | b, [] => b == 58
  | b, h :: hs =>
    (if hb : b < 58 then liColCheck (row.getD b 0) (liInnerWord rc ⟨b, hb⟩) h else false) &&
      liColsCheck rc row (b + 1) hs

/-- Certificate of the packed row of fragment `rc`. -/
def liInnerRowCheck (rc : ℕ) (row : Array ℕ) : Bool :=
  if h : rc < 285 then (row.size == 58) && liColsCheck ⟨rc, h⟩ row 0 (liHist row) else false

/-- Certificate of consecutive rows starting at fragment `k`. -/
def liInnerCheckFrom : ℕ → List (Array ℕ) → Bool
  | _, [] => true
  | k, r :: rs => liInnerRowCheck k r && liInnerCheckFrom (k + 1) rs

theorem liColCheck_spec {raw w h : ℕ} (hc : liColCheck raw w h = true) :
    raw % 64 < 58 ∧ raw < 32768 ∧ raw.testBit 14 = decide (w < 16384) ∧
      h = (w - 16384) + (16384 - w) := by
  simp only [liColCheck, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
  exact ⟨hc.1.1.1, hc.1.1.2, hc.1.2, hc.2⟩

theorem liColsCheck_spec (rc : Fin 285) (row : Array ℕ) (hs : List ℕ) (b : ℕ)
    (h : liColsCheck rc row b hs = true) (c : Fin 58) (hbc : b ≤ c.val)
    (hc : c.val < b + hs.length) :
    liColCheck (row.getD c.val 0) (liInnerWord rc c) (hs.getD (c.val - b) 0) = true := by
  induction hs generalizing b with
  | nil =>
    simp only [List.length_nil] at hc
    omega
  | cons x xs ih =>
    rw [liColsCheck, Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    by_cases e : c.val = b
    · have hb : b < 58 := e ▸ c.isLt
      rw [dite_eq_left hb] at h1
      have ec : (⟨b, hb⟩ : Fin 58) = c := Fin.ext e.symm
      rw [ec] at h1
      rw [e, Nat.sub_self, List.getD_cons_zero]
      exact h1
    · have e' : c.val - b = (c.val - (b + 1)) + 1 := by omega
      rw [e', List.getD_cons_succ]
      exact ih (b + 1) h2 (by omega) (by simp only [List.length_cons] at hc; omega)

theorem liInnerRowCheck_spec (rc : Fin 285) (row : Array ℕ)
    (h : liInnerRowCheck rc.val row = true) :
    row.size = 58 ∧ ∀ c : Fin 58,
      liColCheck (row.getD c.val 0) (liInnerWord rc c) ((liHist row).getD c.val 0) = true := by
  rw [liInnerRowCheck, dite_eq_left rc.isLt, Bool.and_eq_true, beq_iff_eq] at h
  refine ⟨h.1, fun c ↦ ?_⟩
  have := liColsCheck_spec ⟨rc.val, rc.isLt⟩ row (liHist row) 0 h.2 c (Nat.zero_le _)
    (by rw [liHist_length, Nat.zero_add]; exact c.isLt)
  simpa using this

theorem liInnerCheckFrom_append {k m : ℕ} {xs ys : List (Array ℕ)}
    (hx : liInnerCheckFrom k xs = true) (hlen : k + xs.length = m)
    (hy : liInnerCheckFrom m ys = true) : liInnerCheckFrom k (List.append xs ys) = true := by
  induction xs generalizing k with
  | nil =>
    obtain rfl : k = m := by simpa using hlen
    exact hy
  | cons r rs ih =>
    rw [liInnerCheckFrom, Bool.and_eq_true] at hx
    change (liInnerRowCheck k r && liInnerCheckFrom (k + 1) (List.append rs ys)) = true
    rw [Bool.and_eq_true]
    exact ⟨hx.1, ih hx.2 (by simp only [List.length_cons] at hlen; omega)⟩

theorem liInnerCheckFrom_spec {k : ℕ} {rs : List (Array ℕ)} (h : liInnerCheckFrom k rs = true)
    {i : ℕ} (hi : i < rs.length) : liInnerRowCheck (k + i) (rs.getD i #[]) = true := by
  induction rs generalizing k i with
  | nil => simp at hi
  | cons r rs ih =>
    rw [liInnerCheckFrom, Bool.and_eq_true] at h
    cases i with
    | zero => simpa using h.1
    | succ i =>
      rw [List.getD_cons_succ, show k + (i + 1) = k + 1 + i by omega]
      exact ih h.2 (by simpa using hi)

end QC14.RouteA.Prep.Inner
