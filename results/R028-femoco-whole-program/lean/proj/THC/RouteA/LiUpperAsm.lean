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

Modified 2026 (QC14 route A): adapted from DeepMind lean-discoveries a88de8f, SpectralUpperBound.lean, for liDfthc.
-/
module

public import THC.RouteA.LiUpperDefsM
public import THC.RouteA.LiUpperShape

/-!
# Li upper bound: assembly (QC14 route A, unit U4)

Port of DeepMind's lines 5056-5925 to `liDfthc`.  The kernel checks (row enclosures and midpoints, stored
coefficients, Gram slices, Gram total, witness residual, scalar totals) enter as Boolean hypotheses; the check
modules discharge them.  `h1Hat` uses the stored midpoint vectors `midSl` of slice `0` (one-body) and slice
`μ / 57 + 1` (leaf `μ`).
-/

@[expose] public section

namespace QC14.RouteA.LiUpper

open QuantumComputation.Specs QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution
open QC14.E8.LiSpec QC14.E8.LiData QC14.RouteA QC14.RouteA.LiDataArrays
open Real Operator Matrix
open scoped Matrix

/-! ### List and sum helpers -/

lemma sum_fin_eq_map_range_sum {M : Type*} [AddCommMonoid M] :
    ∀ (n : ℕ) (f : ℕ → M), (∑ i : Fin n, f i.val) = ((List.range n).map f).sum
  | 0, _ => by simp
  | n + 1, f => by
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [sum_fin_eq_map_range_sum n f, List.range_succ, List.map_append, List.sum_append]
      simp

lemma int_cast_list_sum :
    ∀ (xs : List ℤ), ((xs.sum : ℤ) : ℝ) = (xs.map fun x : ℤ ↦ (x : ℝ)).sum
  | [] => by simp
  | x :: xs => by
      rw [List.sum_cons, List.map_cons, List.sum_cons, Int.cast_add, int_cast_list_sum xs]

lemma zipWith_sum_eq_sum_fin :
    ∀ (cs : List ℤ) (vs : List (List ℤ)) (g : ℤ → List ℤ → ℤ),
      cs.length = vs.length →
      (List.zipWith g cs vs).sum =
        ∑ j : Fin cs.length, g (cs.getD j.val 0) (vs.getD j.val [])
  | [], [], _, _ => by simp
  | [], _ :: _, _, h => by simp at h
  | _ :: _, [], _, h => by simp at h
  | c :: cs, v :: vs, g, h => by
      simp only [List.length_cons, Nat.add_right_cancel_iff] at h
      simp only [List.length_cons, List.zipWith_cons_cons, List.sum_cons]
      rw [Fin.sum_univ_succ, zipWith_sum_eq_sum_fin cs vs g h]
      simp

lemma map_sum_eq_sum_fin {α : Type*} (inh : α) :
    ∀ (xs : List α) (f : α → ℤ),
      (xs.map f).sum = ∑ j : Fin xs.length, f (xs.getD j.val inh)
  | [], _ => by simp
  | x :: xs, f => by
      simp only [List.length_cons, List.map_cons, List.sum_cons]
      rw [Fin.sum_univ_succ, map_sum_eq_sum_fin inh xs f]
      simp

lemma sum_fin_add_eq {M : Type*} [AddCommMonoid M] (m : ℕ) :
    ∀ (n : ℕ) (F : ℕ → M),
      (∑ j : Fin (m + n), F j.val) =
        (∑ i : Fin m, F i.val) + ∑ k : Fin n, F (m + k.val)
  | 0, F => by simp
  | n + 1, F => by
      rw [Nat.add_succ, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [sum_fin_add_eq m n F, add_assoc]

lemma sum_fin_cast {M : Type*} [AddCommMonoid M] {a b : ℕ} (h : a = b) (f : ℕ → M) :
    (∑ j : Fin a, f j.val) = ∑ j : Fin b, f j.val := by
  subst h
  rfl

lemma getD_append_left {α : Type*} (xs ys : List α) (d : α) {i : ℕ}
    (hi : i < xs.length) : (xs ++ ys).getD i d = xs.getD i d := by
  induction xs generalizing i with
  | nil => exact absurd hi (Nat.not_lt_zero _)
  | cons _ xs ih =>
      cases i with
      | zero => rfl
      | succ i => exact ih (Nat.lt_of_succ_lt_succ hi)

lemma getD_append_right {α : Type*} :
    ∀ (xs ys : List α) (d : α) (k : ℕ), (xs ++ ys).getD (xs.length + k) d = ys.getD k d
  | [], _, _, k => by simp
  | _ :: xs, ys, d, k => by
      rw [List.cons_append, List.length_cons, Nat.succ_add, List.getD_cons_succ]
      exact getD_append_right xs ys d k

lemma array_getD_eq_toList_getD {α : Type*} (arr : Array α) (d : α) (i : ℕ) :
    arr.getD i d = arr.toList.getD i d := by
  by_cases hi : i < arr.size <;> simp [Array.getD, List.getD_eq_getElem?_getD, hi]

lemma intNatAbs_cast (z : ℤ) : (((z.natAbs : ℕ) : ℤ) : ℝ) = |(z : ℝ)| := by
  rcases le_or_gt 0 z with hz | hz
  · have h1 : (z.natAbs : ℤ) = z := Int.natAbs_of_nonneg hz
    rw [h1, abs_of_nonneg (by exact_mod_cast hz)]
  · have h1 : (z.natAbs : ℤ) = -z := Int.ofNat_natAbs_of_nonpos hz.le
    rw [h1, Int.cast_neg, abs_of_neg (by exact_mod_cast hz)]

lemma getD_take_drop {α : Type*} (L : List α) (a n b : ℕ) (d : α) (hb : b < n) :
    ((L.drop a).take n).getD b d = L.getD (a + b) d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_take, hb, List.getElem?_drop]

lemma range_getD {n k : ℕ} (hk : k < n) : (List.range n).getD k 0 = k := by
  simp [List.getD_eq_getElem?_getD, hk]

/-! ### Unit and decoded table entries -/

/-- Common unit `u = 4 lamOuter / (92416 · 14848²)` of the integer coefficients. -/
noncomputable def uScale : ℝ := 4 * (lamOuter : ℝ) / (92416 * 14848 ^ 2)

lemma uScale_eq : uScale = 1580918079225663 / 44803599580178348641353728 := by
  unfold uScale lamOuter
  push_cast
  norm_num

lemma uScale_nonneg : 0 ≤ uScale := by
  rw [uScale_eq]
  norm_num

lemma oneBodyIntList_getD {k : ℕ} (hk : k < 76) :
    oneBodyIntList.getD k 0 = fromOffset 17 (outerZArr.getD k (2 ^ 17)) := by
  have hlt : k < outerZArr.toList.length := by simpa [outerZArr_size] using hk
  rw [oneBodyIntList, map_getD fastFromOffset17 (2 ^ 17) 0 _ k hlt, fastFromOffset17_eq,
    ← array_getD_eq_toList_getD]

lemma fragIntMat_getD {r c : ℕ} (hr : r < 15) (hc : c < 19) :
    (fragIntMat.getD r []).getD c 0 = (((outerFArr.getD r #[]).getD c 0 : ℕ) : ℤ) := by
  have hrLt : r < outerFArr.toList.length := by simpa [outerFArr_size] using hr
  have hsz : (outerFArr.getD r #[]).size = 19 := outerFArr_row_size ⟨r, hr⟩
  have hcLt : c < (outerFArr.getD r #[]).toList.length := by
    rw [Array.length_toList, hsz]; exact hc
  rw [fragIntMat, map_getD (fun row : Array ℕ ↦ row.toList.map Int.ofNat) #[] [] _ r hrLt,
    ← array_getD_eq_toList_getD outerFArr #[] r,
    map_getD Int.ofNat 0 0 _ c hcLt,
    ← array_getD_eq_toList_getD (outerFArr.getD r #[]) 0 c]
  rfl

lemma innerIntMat_getD {k b : ℕ} (hk : k < 285) (hb : b < 58) :
    (innerIntMat.getD k []).getD b 0 = fromOffset 14 ((innerWArr.getD k #[]).getD b (2 ^ 14)) := by
  have hkLt : k < innerWArr.toList.length := by simpa [innerWArr_size] using hk
  have hsz : (innerWArr.getD k #[]).size = 58 := innerWArr_row_size ⟨k, hk⟩
  have hbLt : b < (innerWArr.getD k #[]).toList.length := by
    rw [Array.length_toList, hsz]; exact hb
  rw [innerIntMat,
    map_getD (fun row : Array ℕ ↦ row.toList.map fastFromOffset14) #[] [] _ k hkLt,
    ← array_getD_eq_toList_getD innerWArr #[] k,
    map_getD fastFromOffset14 (2 ^ 14) 0 _ b hbLt, fastFromOffset14_eq,
    ← array_getD_eq_toList_getD (innerWArr.getD k #[]) (2 ^ 14) b]

lemma zTilde_real (k : Fin 76) : (zTilde k : ℝ) = (cOneInt k.val : ℝ) * uScale := by
  rw [zTilde_eq_weightInt]
  simp only [cOneInt, cOneIntAux, Int.mul_def]
  rw [oneBodyIntList_getD k.isLt]
  unfold oneBodyWeightInt uScale
  push_cast
  ring

lemma leafCoeff_eq (μ : Fin 855) :
    (∑ c : Fin 19, (fOuter ⟨μ.val / 57, by omega⟩ c : ℝ) *
        (wTilde ⟨μ.val / 57, by omega⟩ c 57 : ℝ) *
        (wTilde ⟨μ.val / 57, by omega⟩ c ⟨μ.val % 57, by omega⟩ : ℝ)) =
      (cLeafInt μ.val : ℝ) * uScale := by
  let r : Fin 15 := ⟨μ.val / 57, by omega⟩
  let b : Fin 58 := ⟨μ.val % 57, by omega⟩
  have hterm : ∀ c : Fin 19,
      (fOuter r c : ℝ) * (wTilde r c 57 : ℝ) * (wTilde r c b : ℝ) =
        ((((fragIntMat.getD r.val []).getD c.val 0 *
          (innerIntMat.getD (19 * r.val + c.val) []).getD 57 0 *
          (innerIntMat.getD (19 * r.val + c.val) []).getD b.val 0 : ℤ)) : ℝ) * uScale := by
    intro c
    have hk : 19 * r.val + c.val < 285 := by omega
    have hs : (sOuter r c : ℝ) ≠ 0 := by exact_mod_cast (sOuter_pos r c).ne'
    rw [fragIntMat_getD r.isLt c.isLt, innerIntMat_getD hk (by norm_num),
      innerIntMat_getD hk b.isLt, fOuter_eq_weightNat, wTilde_eq_innerMantissa,
      wTilde_eq_innerMantissa, sInner_eq_sOuter]
    have h57 : ((57 : Fin 58) : ℕ) = 57 := rfl
    simp only [fragmentWeightNat, innerMantissa, h57]
    unfold uScale
    push_cast
    field_simp
  change (∑ c : Fin 19, (fOuter r c : ℝ) * (wTilde r c 57 : ℝ) * (wTilde r c b : ℝ)) = _
  simp_rw [hterm, ← Finset.sum_mul]
  congr 1
  rw [sum_fin_eq_map_range_sum 19 fun c ↦
    ((((fragIntMat.getD r.val []).getD c 0 *
      (innerIntMat.getD (19 * r.val + c) []).getD 57 0 *
      (innerIntMat.getD (19 * r.val + c) []).getD b.val 0 : ℤ)) : ℝ)]
  simp only [cLeafInt, cLeafIntAux, fastIntSum_eq, Int.mul_def, r, b]
  rw [int_cast_list_sum, List.map_map, Function.comp_def]

lemma twoBodyTerm_eq (r : Fin 15) (c : Fin 19) :
    (fOuter r c : ℝ) *
        ((∑ b : Fin 57, |(wTilde r c b.castSucc : ℝ)|) ^ 2 -
          (∑ b : Fin 57, (wTilde r c b.castSucc : ℝ)) ^ 2) =
      (twoBodyTermInt r.val c.val : ℝ) * uScale := by
  have hk : 19 * r.val + c.val < 285 := by omega
  have hs0 : (0 : ℝ) < (sOuter r c : ℝ) := by exact_mod_cast sOuter_pos r c
  have hws : (0 : ℝ) ≤ (sOuter r c : ℝ) / 14848 := by positivity
  have hw : ∀ b : Fin 57, (wTilde r c b.castSucc : ℝ) =
      ((innerIntMat.getD (19 * r.val + c.val) []).getD b.val 0 : ℝ) * ((sOuter r c : ℝ) / 14848) := by
    intro b
    rw [innerIntMat_getD hk (by omega), wTilde_eq_innerMantissa, sInner_eq_sOuter]
    simp only [innerMantissa, Fin.val_castSucc]
    push_cast
    ring
  have habs : ∀ b : Fin 57, |(wTilde r c b.castSucc : ℝ)| =
      ((((innerIntMat.getD (19 * r.val + c.val) []).getD b.val 0).natAbs : ℤ) : ℝ) *
        ((sOuter r c : ℝ) / 14848) := by
    intro b
    rw [hw b, abs_mul, abs_of_nonneg hws, intNatAbs_cast]
  have hs1 : (∑ b : Fin 57, |(wTilde r c b.castSucc : ℝ)|) =
      ((((List.range 57).map fun b ↦
          (((innerIntMat.getD (19 * r.val + c.val) []).getD b 0).natAbs : ℤ)).sum : ℤ) : ℝ) *
        ((sOuter r c : ℝ) / 14848) := by
    simp_rw [habs, ← Finset.sum_mul]
    congr 1
    rw [sum_fin_eq_map_range_sum 57 fun b ↦
        ((((innerIntMat.getD (19 * r.val + c.val) []).getD b 0).natAbs : ℤ) : ℝ),
      int_cast_list_sum, List.map_map, Function.comp_def]
  have hs2 : (∑ b : Fin 57, (wTilde r c b.castSucc : ℝ)) =
      ((((List.range 57).map fun b ↦
          (innerIntMat.getD (19 * r.val + c.val) []).getD b 0).sum : ℤ) : ℝ) *
        ((sOuter r c : ℝ) / 14848) := by
    simp_rw [hw, ← Finset.sum_mul]
    congr 1
    rw [sum_fin_eq_map_range_sum 57 fun b ↦
        ((innerIntMat.getD (19 * r.val + c.val) []).getD b 0 : ℝ),
      int_cast_list_sum, List.map_map, Function.comp_def]
  rw [hs1, hs2]
  simp only [twoBodyTermInt, twoBodyTermIntAux, forceInt_eq, fastIntSum_eq, Int.ofNat_eq_natCast]
  rw [fragIntMat_getD r.isLt c.isLt]
  generalize ((List.range 57).map fun b ↦
    (((innerIntMat.getD (19 * r.val + c.val) []).getD b 0).natAbs : ℤ)).sum = s1
  generalize ((List.range 57).map fun b ↦
    (innerIntMat.getD (19 * r.val + c.val) []).getD b 0).sum = s2
  rw [fOuter_eq_weightNat]
  simp only [fragmentWeightNat]
  have hs : (sOuter r c : ℝ) ≠ 0 := hs0.ne'
  unfold uScale
  push_cast
  field_simp

lemma twoBody_sum_eq (hTB : twoBodyTotalInt = 7586870031124) :
    ((1 / 2 : ℝ) * ∑ r : Fin 15, ∑ c : Fin 19, (fOuter r c : ℝ) *
        ((∑ b : Fin 57, |(wTilde r c b.castSucc : ℝ)|) ^ 2 -
          (∑ b : Fin 57, (wTilde r c b.castSucc : ℝ)) ^ 2)) =
      (1 / 2 : ℝ) * (7586870031124 * uScale) := by
  refine congrArg (fun x : ℝ ↦ (1 / 2 : ℝ) * x) ?_
  simp_rw [twoBodyTerm_eq, ← Finset.sum_mul]
  refine congrArg (fun x : ℝ ↦ x * uScale) ?_
  have htot : (∑ r : Fin 15, ∑ c : Fin 19, (twoBodyTermInt r.val c.val : ℝ)) =
      (twoBodyTotalInt : ℝ) := by
    have hbody : twoBodyTotalInt =
        ((List.range 15).map fun r ↦
          ((List.range 19).map fun c ↦ twoBodyTermInt r c).sum).sum := by
      simp only [twoBodyTotalInt, withMatInt_eq, fastIntSum_eq]
      rfl
    rw [hbody, int_cast_list_sum, List.map_map, Function.comp_def, ← sum_fin_eq_map_range_sum 15]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [int_cast_list_sum, List.map_map, Function.comp_def, ← sum_fin_eq_map_range_sum 19]
  rw [htot, hTB]
  norm_num

lemma scalar_facts (hsc : checkScalarTotals = true) :
    twoBodyTotalInt = 7586870031124 ∧ sumAbsC = 2500834705805 ∧ sumSqPos = 32408900658 ∧
      lPosCols.length = 2 ∧ lNegCols.length = 74 ∧
      ∀ col ∈ lPosCols ++ lNegCols, col.length = 76 := by
  simp only [checkScalarTotals, Bool.and_eq_true, intBeq_eq, List.all_eq_true] at hsc
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := hsc
  exact ⟨h1, h2, h3, Nat.eq_of_beq_eq_true h4, Nat.eq_of_beq_eq_true h5,
    fun col hc ↦ Nat.eq_of_beq_eq_true (h6 col hc)⟩

/-! ### Exact vectors against the stored midpoints -/

/-- Exact Givens leaf of an angle row. -/
noncomputable abbrev vecRow (row : Array ℕ) : Fin 76 → ℝ :=
  givensLeaf 15 (fun q : Fin 76 ↦ (row.getD q.val 0 : ℤ))

lemma liGivensLeaf_eq_vecRow {row : Array ℕ} (hsz : row.size = 75) :
    liGivensLeaf (fun j ↦ row.getD j.val 0) = vecRow row := by
  unfold liGivensLeaf vecRow
  congr 1
  funext p
  by_cases h : p.val < 75
  · rw [dif_pos h]
  · rw [dif_neg h]
    have hp : ¬ p.val < row.size := by omega
    simp [Array.getD, hp]

lemma range_of_row {row : Array ℕ} (hsz : row.size = 75)
    (h : ∀ j : Fin 75, row.getD j.val 0 < 16384) : ∀ k ∈ row.toList, k < 16384 := by
  intro k hk
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hk
  have hi' : i < 75 := by simpa [hsz] using hi
  have := h ⟨i, hi'⟩
  simpa [Array.getD, hsz, hi'] using this

lemma row_mid_diff_sq_le {row : Array ℕ} (hsz : row.size = 75)
    (hrange : ∀ k ∈ row.toList, k < 16384) {m : List ℤ}
    (hm : (givensLeafIv row.toList).map fastMidpoint = m)
    (hrad : ∀ iv ∈ givensLeafIv row.toList, radiusOk iv = true) :
    ∑ p : Fin 76, (vecRow row p - (m.getD p.val 0 : ℝ) / 1048576) ^ 2 ≤
      (768 / 1048576 : ℝ) ^ 2 := by
  subst hm
  have hcomp : ∀ p : Fin 76,
      (vecRow row p - (((givensLeafIv row.toList).map fastMidpoint).getD p.val 0 : ℝ) / 1048576) ^ 2 ≤
        (88 / 1048576 : ℝ) ^ 2 := by
    intro p
    obtain ⟨hivLen, hiv⟩ := givensLeafIv_sound (N := 75) row hsz hrange p
    have hpLt : p.val < (givensLeafIv row.toList).length := by omega
    have hivMem : (givensLeafIv row.toList).getD p.val (0, 0) ∈ givensLeafIv row.toList :=
      getD_mem_of_lt _ (0, 0) hpLt
    have hr := hrad _ hivMem
    simp only [radiusOk, decide_eq_true_eq] at hr
    obtain ⟨hhi, hlo⟩ := hr
    rw [map_getD fastMidpoint (0, 0) 0 _ p.val hpLt, fastMidpoint_eq]
    generalize (givensLeafIv row.toList).getD p.val (0, 0) = iv at hiv hhi hlo
    have hSr : ((ivScale : ℤ) : ℝ) = 1048576 := by norm_num [ivScale]
    have hiv1 : (iv.1 : ℝ) / 1048576 ≤ vecRow row p := by
      have h := hiv.1
      rw [hSr] at h
      exact h
    have hiv2 : vecRow row p ≤ (iv.2 : ℝ) / 1048576 := by
      have h := hiv.2
      rw [hSr] at h
      exact h
    have hhiR : (iv.2 : ℝ) - (((iv.1 + iv.2) / 2 : ℤ) : ℝ) ≤ 88 := by exact_mod_cast hhi
    have hloR : (((iv.1 + iv.2) / 2 : ℤ) : ℝ) - (iv.1 : ℝ) ≤ 88 := by exact_mod_cast hlo
    have habs : |vecRow row p - (((iv.1 + iv.2) / 2 : ℤ) : ℝ) / 1048576| ≤ 88 / 1048576 := by
      rw [abs_le]
      constructor <;> linarith
    calc (vecRow row p - (((iv.1 + iv.2) / 2 : ℤ) : ℝ) / 1048576) ^ 2
        = |vecRow row p - (((iv.1 + iv.2) / 2 : ℤ) : ℝ) / 1048576| ^ 2 := (sq_abs _).symm
      _ ≤ (88 / 1048576 : ℝ) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) habs 2
  calc ∑ p : Fin 76,
        (vecRow row p - (((givensLeafIv row.toList).map fastMidpoint).getD p.val 0 : ℝ) / 1048576) ^ 2
      ≤ ∑ _p : Fin 76, (88 / 1048576 : ℝ) ^ 2 := Finset.sum_le_sum fun p _ ↦ hcomp p
    _ ≤ (768 / 1048576 : ℝ) ^ 2 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        norm_num

lemma sliceRows_length_zero : (sliceRows 0).length = 76 := by
  simp [sliceRows, oneBodyAngleTableArr_size]

lemma sliceRows_length_succ {r : ℕ} (hr : r < 15) : (sliceRows (r + 1)).length = 57 := by
  simp only [sliceRows, List.length_take, List.length_drop, Array.length_toList,
    leafAngleTableArr_size]
  omega

lemma sliceRows_getD_zero (k : ℕ) :
    (sliceRows 0).getD k #[] = oneBodyAngleTableArr.getD k #[] := by
  simp only [sliceRows]
  rw [← array_getD_eq_toList_getD]

lemma sliceRows_getD_succ (r : ℕ) {b : ℕ} (hb : b < 57) :
    (sliceRows (r + 1)).getD b #[] = leafAngleTableArr.getD (57 * r + b) #[] := by
  simp only [sliceRows]
  rw [getD_take_drop _ _ _ _ _ hb, ← array_getD_eq_toList_getD]

/-- Real stored midpoint vector `j` of slice `s` (scale `2^20`). -/
noncomputable def midR (s j : ℕ) (p : Fin 76) : ℝ :=
  (((midSl s).getD j []).getD p.val 0 : ℝ) / 1048576

section Checks

variable (hrows : ∀ s, s < 16 → checkRows (sliceRows s) (midSl s) = true)

include hrows in
lemma oneBody_diff_sq (k : Fin 76) :
    ∑ p : Fin 76, (oneBodyVec k p - midR 0 k.val p) ^ 2 ≤ (768 / 1048576 : ℝ) ^ 2 := by
  obtain ⟨_, hall⟩ := checkRows_sound (hrows 0 (by norm_num))
  have hk : k.val < (sliceRows 0).length := by rw [sliceRows_length_zero]; exact k.isLt
  obtain ⟨hm, hrad⟩ := hall k.val hk
  rw [sliceRows_getD_zero] at hm hrad
  have hsz := oneBodyAngleTableArr_row_size k
  rw [oneBodyVec_eq_arr k, liGivensLeaf_eq_vecRow hsz]
  exact row_mid_diff_sq_le hsz (range_of_row hsz fun j ↦ oneBodyAngleTableArr_entry_lt k j 0) hm hrad

include hrows in
lemma leaf_diff_sq (μ : Fin 855) :
    ∑ p : Fin 76, (leafVec μ p - midR (μ.val / 57 + 1) (μ.val % 57) p) ^ 2 ≤
      (768 / 1048576 : ℝ) ^ 2 := by
  have hr : μ.val / 57 < 15 := by omega
  obtain ⟨_, hall⟩ := checkRows_sound (hrows (μ.val / 57 + 1) (by omega))
  have hb : μ.val % 57 < (sliceRows (μ.val / 57 + 1)).length := by
    rw [sliceRows_length_succ hr]; omega
  obtain ⟨hm, hrad⟩ := hall _ hb
  have hrow : (sliceRows (μ.val / 57 + 1)).getD (μ.val % 57) #[] =
      leafAngleTableArr.getD μ.val #[] := by
    rw [sliceRows_getD_succ _ (by omega : μ.val % 57 < 57), Nat.div_add_mod]
  rw [hrow] at hm hrad
  have hsz := leafAngleTableArr_row_size μ
  rw [leafVec_eq_arr μ, liGivensLeaf_eq_vecRow hsz]
  exact row_mid_diff_sq_le hsz (range_of_row hsz fun j ↦ leafAngleTableArr_entry_lt μ j 0) hm hrad

include hrows in
lemma midSl_length (s : ℕ) (hs : s < 16) : (midSl s).length = (sliceRows s).length :=
  (checkRows_sound (hrows s hs)).1.symm

end Checks

/-! ### The three one-body matrices -/

/-- Exact one-body matrix of the shape lemma. -/
noncomputable def h1Exact : Matrix (Fin 76) (Fin 76) ℝ :=
  (∑ k : Fin 76, (zTilde k : ℝ) • vecMulVec (oneBodyVec k) (oneBodyVec k)) +
    ∑ μ : Fin 855,
      (∑ c : Fin 19, (fOuter ⟨μ.val / 57, by omega⟩ c : ℝ) *
          (wTilde ⟨μ.val / 57, by omega⟩ c 57 : ℝ) *
          (wTilde ⟨μ.val / 57, by omega⟩ c ⟨μ.val % 57, by omega⟩ : ℝ)) •
        vecMulVec (leafVec μ) (leafVec μ)

/-- Midpoint approximation of `h1Exact`, from the stored midpoint vectors. -/
noncomputable def h1Hat : Matrix (Fin 76) (Fin 76) ℝ :=
  (∑ k : Fin 76, ((cOneInt k.val : ℝ) * uScale) • vecMulVec (midR 0 k.val) (midR 0 k.val)) +
    ∑ μ : Fin 855, ((cLeafInt μ.val : ℝ) * uScale) •
      vecMulVec (midR (μ.val / 57 + 1) (μ.val % 57)) (midR (μ.val / 57 + 1) (μ.val % 57))

lemma allCoeffsList_eq :
    allCoeffsList = (List.range 76).map cOneInt ++ (List.range 855).map cLeafInt := by
  simp only [allCoeffsList, withListInt_eq, withMatInt_eq]
  rfl

lemma sum_abs_coeffs_eq (hSAC : sumAbsC = 2500834705805) :
    (∑ k : Fin 76, |(cOneInt k.val : ℝ)|) + (∑ μ : Fin 855, |(cLeafInt μ.val : ℝ)|) =
      (2500834705805 : ℝ) := by
  have h1 : (∑ k : Fin 76, |(cOneInt k.val : ℝ)|) =
      (((List.range 76).map fun k ↦ ((cOneInt k).natAbs : ℤ)).sum : ℝ) := by
    simp_rw [← intNatAbs_cast]
    rw [sum_fin_eq_map_range_sum 76 (fun k ↦ (((cOneInt k).natAbs : ℤ) : ℝ)),
      int_cast_list_sum, List.map_map, Function.comp_def]
  have h2 : (∑ μ : Fin 855, |(cLeafInt μ.val : ℝ)|) =
      (((List.range 855).map fun μ ↦ ((cLeafInt μ).natAbs : ℤ)).sum : ℝ) := by
    simp_rw [← intNatAbs_cast]
    rw [sum_fin_eq_map_range_sum 855 (fun μ ↦ (((cLeafInt μ).natAbs : ℤ) : ℝ)),
      int_cast_list_sum, List.map_map, Function.comp_def]
  have h3 : (sumAbsC : ℝ) =
      (((List.range 76).map fun k ↦ ((cOneInt k).natAbs : ℤ)).sum : ℝ) +
        (((List.range 855).map fun μ ↦ ((cLeafInt μ).natAbs : ℤ)).sum : ℝ) := by
    simp only [sumAbsC, withListInt_eq, fastIntSum_eq, Int.ofNat_eq_natCast]
    rw [allCoeffsList_eq, List.map_append, List.sum_append,
      List.map_map, List.map_map, Function.comp_def, Function.comp_def, Int.cast_add]
  rw [h1, h2, ← h3, hSAC]
  norm_num

lemma oneBody_h1Exact_sub_h1Hat_le
    (hrows : ∀ s, s < 16 → checkRows (sliceRows s) (midSl s) = true)
    (hSAC : sumAbsC = 2500834705805) (ψ : Fin (2 ^ (2 * 76)) → ℂ) :
    |(star ψ ⬝ᵥ (oneBodyHamiltonian (h1Exact - h1Hat) *ᵥ ψ)).re| ≤
      ((4 * (768 / 1048576 : ℝ) + 2 * (768 / 1048576 : ℝ) ^ 2) *
        2500834705805 * uScale) * vecNormSq ψ := by
  have hε0 : (0 : ℝ) ≤ 768 / 1048576 := by norm_num
  have hsub : h1Exact - h1Hat =
      (∑ k : Fin 76, ((cOneInt k.val : ℝ) * uScale) •
          (vecMulVec (oneBodyVec k) (oneBodyVec k) - vecMulVec (midR 0 k.val) (midR 0 k.val))) +
        ∑ μ : Fin 855, ((cLeafInt μ.val : ℝ) * uScale) •
          (vecMulVec (leafVec μ) (leafVec μ) -
            vecMulVec (midR (μ.val / 57 + 1) (μ.val % 57)) (midR (μ.val / 57 + 1) (μ.val % 57))) := by
    dsimp only [h1Exact, h1Hat]
    rw [add_sub_add_comm, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    simp_rw [zTilde_real, leafCoeff_eq, ← smul_sub]
  have hone : ∀ k : Fin 76,
      |(star ψ ⬝ᵥ (oneBodyHamiltonian
          (((cOneInt k.val : ℝ) * uScale) •
            (vecMulVec (oneBodyVec k) (oneBodyVec k) -
              vecMulVec (midR 0 k.val) (midR 0 k.val))) *ᵥ ψ)).re| ≤
        |(cOneInt k.val : ℝ)| * (uScale * ((4 * (768 / 1048576 : ℝ) + 2 * (768 / 1048576 : ℝ) ^ 2) *
          vecNormSq ψ)) := by
    intro k
    have hv : ∑ p : Fin 76, oneBodyVec k p ^ 2 = 1 := by
      unfold oneBodyVec liGivensLeaf
      exact givensLeaf_sum_sq 15 _
    have hdiff := abs_re_oneBody_smul_vecMulVec_diff_le ((cOneInt k.val : ℝ) * uScale)
      hv hε0 (oneBody_diff_sq hrows k) ψ
    rwa [abs_mul, abs_of_nonneg uScale_nonneg, mul_assoc] at hdiff
  have hleaf : ∀ μ : Fin 855,
      |(star ψ ⬝ᵥ (oneBodyHamiltonian
          (((cLeafInt μ.val : ℝ) * uScale) •
            (vecMulVec (leafVec μ) (leafVec μ) -
              vecMulVec (midR (μ.val / 57 + 1) (μ.val % 57))
                (midR (μ.val / 57 + 1) (μ.val % 57)))) *ᵥ ψ)).re| ≤
        |(cLeafInt μ.val : ℝ)| * (uScale * ((4 * (768 / 1048576 : ℝ) + 2 * (768 / 1048576 : ℝ) ^ 2) *
          vecNormSq ψ)) := by
    intro μ
    have hv : ∑ p : Fin 76, leafVec μ p ^ 2 = 1 := by
      unfold leafVec liGivensLeaf
      exact givensLeaf_sum_sq 15 _
    have hdiff := abs_re_oneBody_smul_vecMulVec_diff_le ((cLeafInt μ.val : ℝ) * uScale)
      hv hε0 (leaf_diff_sq hrows μ) ψ
    rwa [abs_mul, abs_of_nonneg uScale_nonneg, mul_assoc] at hdiff
  rw [hsub, re_oneBody_add, re_oneBody_sum, re_oneBody_sum]
  refine ((abs_add_le _ _).trans (add_le_add
    ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ hone k))
    ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun μ _ ↦ hleaf μ)))).trans_eq ?_
  rw [← Finset.sum_mul, ← Finset.sum_mul, ← add_mul, sum_abs_coeffs_eq hSAC]
  ring

/-- Scaled witness column vector `col[p] / 2^20`. -/
noncomputable def colVecReal (col : List ℤ) (p : Fin 76) : ℝ :=
  (col.getD p.val 0 : ℝ) / 1048576

/-- Positive part `L₊ L₊ᵀ` (`2` rank-one terms). -/
noncomputable def h1Pos : Matrix (Fin 76) (Fin 76) ℝ :=
  ∑ k : Fin 2, vecMulVec (colVecReal (lPosCols.getD k.val [])) (colVecReal (lPosCols.getD k.val []))

/-- Negative part `L₋ L₋ᵀ` (`74` rank-one terms). -/
noncomputable def h1Neg : Matrix (Fin 76) (Fin 76) ℝ :=
  ∑ k : Fin 74, vecMulVec (colVecReal (lNegCols.getD k.val [])) (colVecReal (lNegCols.getD k.val []))

/-- Witness `L₊ L₊ᵀ - L₋ L₋ᵀ` approximating `h1Hat`. -/
noncomputable def h1Wit : Matrix (Fin 76) (Fin 76) ℝ :=
  h1Pos - h1Neg

lemma sum_pos_col_sq_eq (hsc : checkScalarTotals = true) :
    (∑ k : Fin 2, ∑ p : Fin 76, colVecReal (lPosCols.getD k.val []) p ^ 2) =
      (32408900658 : ℝ) / 1048576 ^ 2 := by
  obtain ⟨_, _, hsq, hposLen, _, hcolLen⟩ := scalar_facts hsc
  have hcol : ∀ k : Fin 2,
      (∑ p : Fin 76, colVecReal (lPosCols.getD k.val []) p ^ 2) =
        ((((lPosCols.getD k.val []).map fun x : ℤ ↦ x * x).sum : ℤ) : ℝ) / 1048576 ^ 2 := by
    intro k
    let col := lPosCols.getD k.val []
    have hkLt : k.val < lPosCols.length := by rw [hposLen]; exact k.isLt
    have hmem : col ∈ lPosCols ++ lNegCols :=
      List.mem_append_left _ (getD_mem_of_lt lPosCols [] hkLt)
    have hlen : col.length = 76 := hcolLen col hmem
    have h1 : (((col.map fun x : ℤ ↦ x * x).sum : ℤ) : ℝ) =
        ∑ p : Fin 76, (col.getD p.val 0 : ℝ) ^ 2 := by
      have hint : (col.map fun x : ℤ ↦ x * x).sum =
          ∑ p : Fin 76, col.getD p.val 0 * col.getD p.val 0 := by
        rw [map_sum_eq_sum_fin 0 col (fun x : ℤ ↦ x * x),
          sum_fin_cast hlen (fun i ↦ col.getD i 0 * col.getD i 0)]
      rw [hint]
      push_cast
      exact Finset.sum_congr rfl fun p _ ↦ by ring
    dsimp only [colVecReal, col] at h1 ⊢
    simp_rw [div_pow, ← Finset.sum_div, h1]
  simp_rw [hcol, ← Finset.sum_div]
  have htot : (∑ k : Fin 2, ((((lPosCols.getD k.val []).map fun x : ℤ ↦ x * x).sum : ℤ) : ℝ)) =
      32408900658 := by
    have hint : (∑ k : Fin 2, ((lPosCols.getD k.val []).map fun x : ℤ ↦ x * x).sum) =
        sumSqPos := by
      simp only [sumSqPos, withMatInt_eq, fastIntSum_eq, Int.mul_def]
      rw [map_sum_eq_sum_fin [] lPosCols (fun col ↦ (col.map fun x : ℤ ↦ x * x).sum),
        sum_fin_cast hposLen (fun i ↦ ((lPosCols.getD i []).map fun x : ℤ ↦ x * x).sum)]
    have hcast : (∑ k : Fin 2, ((((lPosCols.getD k.val []).map fun x : ℤ ↦ x * x).sum : ℤ) : ℝ)) =
        ((sumSqPos : ℤ) : ℝ) := by
      rw [← hint]
      push_cast
      rfl
    rw [hcast, hsq]
    norm_num
  rw [htot]

lemma oneBody_h1Wit_le (hsc : checkScalarTotals = true) (ψ : Fin (2 ^ (2 * 76)) → ℂ) :
    (star ψ ⬝ᵥ (oneBodyHamiltonian h1Wit *ᵥ ψ)).re ≤
      (2 * 32408900658 / 1048576 ^ 2 : ℝ) * vecNormSq ψ := by
  rw [h1Wit, re_oneBody_sub]
  have hneg : 0 ≤ (star ψ ⬝ᵥ (oneBodyHamiltonian h1Neg *ᵥ ψ)).re := by
    rw [h1Neg, re_oneBody_sum]
    exact Finset.sum_nonneg fun k _ ↦ re_oneBody_vecMulVec_self_nonneg _ ψ
  have hpos : (star ψ ⬝ᵥ (oneBodyHamiltonian h1Pos *ᵥ ψ)).re ≤
      (2 * 32408900658 / 1048576 ^ 2 : ℝ) * vecNormSq ψ := by
    rw [h1Pos, re_oneBody_sum]
    calc ∑ k : Fin 2, (star ψ ⬝ᵥ (oneBodyHamiltonian _ *ᵥ ψ)).re
        ≤ ∑ k : Fin 2,
            (2 * ∑ p : Fin 76, colVecReal (lPosCols.getD k.val []) p ^ 2) * vecNormSq ψ :=
          Finset.sum_le_sum fun k _ ↦ re_oneBody_vecMulVec_self_le _ ψ
      _ = (2 * ∑ k : Fin 2, ∑ p : Fin 76, colVecReal (lPosCols.getD k.val []) p ^ 2) *
            vecNormSq ψ := by
          simp_rw [← Finset.sum_mul, ← Finset.mul_sum]
      _ = (2 * 32408900658 / 1048576 ^ 2 : ℝ) * vecNormSq ψ := by
          rw [sum_pos_col_sq_eq hsc]
          ring
  linarith

lemma h1Wit_eq_gram_sum (hsc : checkScalarTotals = true) (p q : Fin 76) :
    h1Wit p q =
      (((List.zipWith (fun c v ↦ c * v.getD p.val 0 * v.getD q.val 0)
          witnessWeights (lPosCols ++ lNegCols)).sum : ℤ) : ℝ) / 1048576 ^ 2 := by
  obtain ⟨_, _, _, hposLen, hnegLen, _⟩ := scalar_facts hsc
  have hwLen : witnessWeights.length = 2 + 74 := by simp [witnessWeights]
  have hvLen : (lPosCols ++ lNegCols).length = 2 + 74 := by simp [hposLen, hnegLen]
  have hwv : witnessWeights.length = (lPosCols ++ lNegCols).length := by omega
  have hsum : (List.zipWith (fun c v ↦ c * v.getD p.val 0 * v.getD q.val 0)
        witnessWeights (lPosCols ++ lNegCols)).sum =
      (∑ k : Fin 2, witnessWeights.getD k.val 0 *
          ((lPosCols ++ lNegCols).getD k.val []).getD p.val 0 *
          ((lPosCols ++ lNegCols).getD k.val []).getD q.val 0) +
        ∑ k : Fin 74, witnessWeights.getD (2 + k.val) 0 *
          ((lPosCols ++ lNegCols).getD (2 + k.val) []).getD p.val 0 *
          ((lPosCols ++ lNegCols).getD (2 + k.val) []).getD q.val 0 := by
    rw [zipWith_sum_eq_sum_fin _ _ _ hwv,
      sum_fin_cast hwLen (fun j ↦ witnessWeights.getD j 0 *
        ((lPosCols ++ lNegCols).getD j []).getD p.val 0 *
        ((lPosCols ++ lNegCols).getD j []).getD q.val 0),
      sum_fin_add_eq 2 74 (fun j ↦ witnessWeights.getD j 0 *
        ((lPosCols ++ lNegCols).getD j []).getD p.val 0 *
        ((lPosCols ++ lNegCols).getD j []).getD q.val 0)]
  have hleft : ∀ k : Fin 2,
      witnessWeights.getD k.val 0 *
          ((lPosCols ++ lNegCols).getD k.val []).getD p.val 0 *
          ((lPosCols ++ lNegCols).getD k.val []).getD q.val 0 =
        (lPosCols.getD k.val []).getD p.val 0 *
          (lPosCols.getD k.val []).getD q.val 0 := by
    intro k
    have h1 : witnessWeights.getD k.val 0 = 1 := by
      dsimp only [witnessWeights]
      rw [getD_append_left _ _ 0 (by simp [k.isLt]), replicate_getD 2 1 0 k.val k.isLt]
    have h2 : (lPosCols ++ lNegCols).getD k.val [] = lPosCols.getD k.val [] :=
      getD_append_left _ _ [] (by rw [hposLen]; exact k.isLt)
    rw [h1, h2, one_mul]
  have hright : ∀ k : Fin 74,
      witnessWeights.getD (2 + k.val) 0 *
          ((lPosCols ++ lNegCols).getD (2 + k.val) []).getD p.val 0 *
          ((lPosCols ++ lNegCols).getD (2 + k.val) []).getD q.val 0 =
        -((lNegCols.getD k.val []).getD p.val 0 *
          (lNegCols.getD k.val []).getD q.val 0) := by
    intro k
    have h1 : witnessWeights.getD (2 + k.val) 0 = -1 := by
      dsimp only [witnessWeights]
      have happ := getD_append_right (List.replicate 2 (1 : ℤ))
        (List.replicate 74 (-1 : ℤ)) 0 k.val
      simp only [List.length_replicate] at happ
      rw [happ, replicate_getD 74 (-1) 0 k.val k.isLt]
    have h2 : (lPosCols ++ lNegCols).getD (2 + k.val) [] = lNegCols.getD k.val [] := by
      have happ := getD_append_right lPosCols lNegCols [] k.val
      rwa [hposLen] at happ
    rw [h1, h2]
    ring
  dsimp only [h1Wit, h1Pos, h1Neg]
  simp only [Matrix.sub_apply, Matrix.sum_apply, Matrix.vecMulVec_apply, colVecReal]
  rw [hsum, Finset.sum_congr rfl fun k _ ↦ hleft k, Finset.sum_congr rfl fun k _ ↦ hright k]
  push_cast
  rw [Finset.sum_neg_distrib, ← sub_eq_add_neg, sub_div, Finset.sum_div, Finset.sum_div]
  refine congrArg₂ HSub.hSub ?_ ?_
  · exact Finset.sum_congr rfl fun k _ ↦ by ring
  · exact Finset.sum_congr rfl fun k _ ↦ by ring

/-! ### Gram bookkeeping -/

lemma addRowInt_getD :
    ∀ (r s : List ℤ) (q : ℕ), (addRowInt r s).getD q 0 = r.getD q 0 + s.getD q 0
  | [], ys, q => by simp [addRowInt]
  | x :: xs, [], q => by simp [addRowInt]
  | x :: xs, y :: ys, 0 => by simp [addRowInt, forceInt_eq, Int.add_def]
  | x :: xs, y :: ys, q + 1 => by
      simp only [addRowInt, forceInt_eq, List.getD_cons_succ, addRowInt_getD xs ys q]

lemma addMatInt_getD :
    ∀ (A B : List (List ℤ)) (p q : ℕ),
      ((addMatInt A B).getD p []).getD q 0 =
        (A.getD p []).getD q 0 + (B.getD p []).getD q 0
  | [], Bs, p, q => by simp [addMatInt]
  | r :: rs, [], p, q => by simp [addMatInt]
  | r :: rs, s :: ss, 0, q => by
      simp only [addMatInt, withListInt_eq, List.getD_cons_zero, addRowInt_getD]
  | r :: rs, s :: ss, p + 1, q => by
      simp only [addMatInt, withListInt_eq, List.getD_cons_succ, addMatInt_getD rs ss p q]

lemma gramSumList_getD (p q : ℕ) :
    ∀ Gs : List (List (List ℤ)),
      ((gramSumList Gs).getD p []).getD q 0 = (Gs.map fun G ↦ (G.getD p []).getD q 0).sum
  | [] => by simp [gramSumList]
  | G :: Gs => by
      simp only [gramSumList, addMatInt_getD, gramSumList_getD p q Gs, List.map_cons,
        List.sum_cons]

lemma checkGramSlice_sound {cs : List ℤ} {vs target : List (List ℤ)}
    (h : checkGramSlice cs vs target = true) {p q : ℕ} (hp : p < 76) (hq : q < 76) :
    (target.getD p []).getD q 0 =
      (List.zipWith (fun c v ↦ c * v.getD p 0 * v.getD q 0) cs vs).sum := by
  unfold checkGramSlice at h
  cases hev : evalWeightedGram base96 76 1048576 bias58 cs vs with
  | none => rw [hev] at h; cases h
  | some rows =>
      rw [hev, matIntBeq_eq] at h
      subst h
      exact evalWeightedGram_sound hev hp hq

/-- The Gram entry identity used by the assembly. -/
def GramSumFact : Prop :=
  ∀ p, p < 76 → ∀ q, q < 76 →
    (gramTotal.getD p []).getD q 0 =
      ((List.range 16).map fun s ↦
        (List.zipWith (fun c v ↦ c * v.getD p 0 * v.getD q 0) (coeffsSl s) (midSl s)).sum).sum

lemma gramSumFact_of_checks (hcoef : ∀ s, s < 16 → coefOk s = true)
    (hgs : ∀ s, s < 16 → gramSliceOk s = true) (htot : gramTotalOk = true) : GramSumFact := by
  intro p hp q hq
  have htot' := matIntBeq_eq.mp htot
  rw [← htot', gramSumList_getD, List.map_map]
  refine congrArg List.sum (List.map_congr_left fun s hs ↦ ?_)
  have hs' := List.mem_range.1 hs
  have hc := listIntBeq_eq.mp (hcoef s hs')
  show ((gramSl s).getD p []).getD q 0 = _
  rw [hc]
  exact checkGramSlice_sound (hgs s hs') hp hq

lemma slice_sum (p q : ℕ) {cs : List ℤ} {vs : List (List ℤ)} {n : ℕ} (c' : ℕ → ℤ)
    (hc : cs.length = n) (hv : vs.length = n) (hcs : ∀ j, j < n → cs.getD j 0 = c' j) :
    (List.zipWith (fun c v ↦ c * v.getD p 0 * v.getD q 0) cs vs).sum =
      ∑ j : Fin n, c' j.val * (vs.getD j.val []).getD p 0 * (vs.getD j.val []).getD q 0 := by
  rw [zipWith_sum_eq_sum_fin _ _ _ (hc.trans hv.symm),
    sum_fin_cast hc (fun j ↦ cs.getD j 0 * (vs.getD j []).getD p 0 * (vs.getD j []).getD q 0)]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [hcs j.val j.isLt]

lemma coeffsSl_zero_length : (coeffsSl 0).length = 76 := by
  simp [coeffsSl, coeffsSlice0, withListInt_eq]

lemma coeffsSl_succ_length (r : ℕ) : (coeffsSl (r + 1)).length = 57 := by
  simp [coeffsSl, coeffsLeafSlice, withMatInt_eq]

lemma coeffsSl_zero_getD {k : ℕ} (hk : k < 76) : (coeffsSl 0).getD k 0 = cOneInt k := by
  simp only [coeffsSl, coeffsSlice0, withListInt_eq]
  rw [map_getD (cOneIntAux oneBodyIntList) 0 0 _ k (by simpa using hk), range_getD hk]
  rfl

lemma coeffsSl_succ_getD (r : ℕ) {b : ℕ} (hb : b < 57) :
    (coeffsSl (r + 1)).getD b 0 = cLeafInt (57 * r + b) := by
  simp only [coeffsSl, coeffsLeafSlice, withMatInt_eq]
  rw [map_getD (fun b ↦ cLeafIntAux fragIntMat innerIntMat (57 * r + b)) 0 0 _ b
    (by simpa using hb), range_getD hb]
  rfl

lemma gram_entry_int (hrows : ∀ s, s < 16 → checkRows (sliceRows s) (midSl s) = true)
    (hgram : GramSumFact) {p q : ℕ} (hp : p < 76) (hq : q < 76) :
    (gramTotal.getD p []).getD q 0 =
      (∑ k : Fin 76, cOneInt k.val * ((midSl 0).getD k.val []).getD p 0 *
          ((midSl 0).getD k.val []).getD q 0) +
        ∑ μ : Fin 855, cLeafInt μ.val *
          ((midSl (μ.val / 57 + 1)).getD (μ.val % 57) []).getD p 0 *
          ((midSl (μ.val / 57 + 1)).getD (μ.val % 57) []).getD q 0 := by
  refine (hgram p hp q hq).trans ?_
  rw [← sum_fin_eq_map_range_sum 16]
  rw [Fin.sum_univ_succ]
  refine congrArg₂ (· + ·) ?_ ?_
  · simp only [Fin.val_zero]
    exact slice_sum p q cOneInt coeffsSl_zero_length
      (by rw [midSl_length hrows 0 (by norm_num), sliceRows_length_zero])
      (fun j hj ↦ coeffsSl_zero_getD hj)
  · rw [← leafEquiv.sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp only [Fin.val_succ, leafEquiv_apply, leafIndex]
    rw [slice_sum p q (fun b ↦ cLeafInt (57 * r.val + b)) (coeffsSl_succ_length r.val)
      (by rw [midSl_length hrows (r.val + 1) (by omega), sliceRows_length_succ r.isLt])
      (fun j hj ↦ coeffsSl_succ_getD r.val hj)]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    have h1 : (57 * r.val + b.val) / 57 = r.val := by omega
    have h2 : (57 * r.val + b.val) % 57 = b.val := by omega
    rw [h1, h2]

lemma h1Hat_eq_gram_sum (hrows : ∀ s, s < 16 → checkRows (sliceRows s) (midSl s) = true)
    (hgram : GramSumFact) (p q : Fin 76) :
    h1Hat p q = ((gramTotal.getD p.val []).getD q.val 0 : ℝ) * (uScale / 1048576 ^ 2) := by
  rw [gram_entry_int hrows hgram p.isLt q.isLt]
  dsimp only [h1Hat]
  simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
    smul_eq_mul, midR]
  push_cast
  rw [add_mul, Finset.sum_mul, Finset.sum_mul]
  refine congrArg₂ HAdd.hAdd ?_ ?_
  · exact Finset.sum_congr rfl fun k _ ↦ by ring
  · exact Finset.sum_congr rfl fun μ _ ↦ by ring

lemma checkRowDiff_getD {cH cL : ℤ} {bnd : ℕ} :
    ∀ {n q : ℕ} {hr lr : List ℤ},
      checkRowDiff n hr lr cH cL bnd = true → q < n →
      (hr.getD q 0 * cH - lr.getD q 0 * cL).natAbs ≤ bnd
  | 0, _, _, _, _, hq => absurd hq (Nat.not_lt_zero _)
  | _ + 1, _, [], _, h, _ => by simp [checkRowDiff] at h
  | _ + 1, _, _ :: _, [], h, _ => by simp [checkRowDiff] at h
  | _ + 1, 0, h :: _, l :: _, hok, _ => by
      simp only [checkRowDiff, Bool.and_eq_true, Nat.ble_eq] at hok
      simp only [List.getD_cons_zero]
      have h1 := hok.1
      exact h1
  | _ + 1, q + 1, _ :: hs, _ :: ls, hok, hq => by
      simp only [checkRowDiff, Bool.and_eq_true] at hok
      simpa only [List.getD_cons_succ] using
        checkRowDiff_getD hok.2 (Nat.lt_of_succ_lt_succ hq)

lemma checkRowsDiff_getD {cH cL : ℤ} {bnd : ℕ} :
    ∀ {m n p q : ℕ} {hRows lRows : List (List ℤ)},
      checkRowsDiff m n hRows lRows cH cL bnd = true → p < m → q < n →
      ((hRows.getD p []).getD q 0 * cH - (lRows.getD p []).getD q 0 * cL).natAbs ≤ bnd
  | 0, _, _, _, _, _, _, hp, _ => absurd hp (Nat.not_lt_zero _)
  | _ + 1, _, _, _, [], _, h, _, _ => by simp [checkRowsDiff] at h
  | _ + 1, _, _, _, _ :: _, [], h, _, _ => by simp [checkRowsDiff] at h
  | _ + 1, _, 0, _, hr :: _, lr :: _, hok, _, hq => by
      simp only [checkRowsDiff, Bool.and_eq_true] at hok
      simpa only [List.getD_cons_zero] using checkRowDiff_getD hok.1 hq
  | _ + 1, _, p + 1, _, _ :: hrs, _ :: lrs, hok, hp, hq => by
      simp only [checkRowsDiff, Bool.and_eq_true] at hok
      simpa only [List.getD_cons_succ] using
        checkRowsDiff_getD hok.2 (Nat.lt_of_succ_lt_succ hp) hq

lemma entry_h1Hat_sub_h1Wit_le (hrows : ∀ s, s < 16 → checkRows (sliceRows s) (midSl s) = true)
    (hgram : GramSumFact) (hwit : checkGramWitDiff = true) (hsc : checkScalarTotals = true)
    (p q : Fin 76) :
    |(h1Hat - h1Wit) p q| ≤
      (79473030935264914968530031962525 : ℝ) / (44803599580178348641353728 * 1048576 ^ 2 : ℝ) := by
  have hg : checkGramDiffAux (some gramTotal)
      (evalWeightedGram base96 76 2097152 bias58 witnessWeights (lPosCols ++ lNegCols)) = true := by
    simpa only [checkGramWitDiff, withMatInt_eq] using hwit
  cases hL : evalWeightedGram base96 76 2097152 bias58 witnessWeights (lPosCols ++ lNegCols) with
  | none => rw [hL] at hg; cases hg
  | some lRows =>
      rw [hL] at hg
      simp only [checkGramDiffAux, forceInt_eq, forceNat_eq] at hg
      have hbnd := checkRowsDiff_getD hg p.isLt q.isLt
      have hsL := evalWeightedGram_sound hL p.isLt q.isLt
      have hsub : (h1Hat - h1Wit) p q =
          ((((gramTotal.getD p.val []).getD q.val 0 * 1580918079225663 -
            (lRows.getD p.val []).getD q.val 0 * 44803599580178348641353728 : ℤ)) : ℝ) /
            (44803599580178348641353728 * 1048576 ^ 2 : ℝ) := by
        rw [Matrix.sub_apply, h1Hat_eq_gram_sum hrows hgram p q, h1Wit_eq_gram_sum hsc p q,
          ← hsL, uScale_eq]
        push_cast
        field_simp
      have habsInt :
          |((((gramTotal.getD p.val []).getD q.val 0 * 1580918079225663 -
              (lRows.getD p.val []).getD q.val 0 * 44803599580178348641353728 : ℤ)) : ℝ)| ≤
            79473030935264914968530031962525 := by
        rw [← intNatAbs_cast]
        exact_mod_cast hbnd
      rw [hsub, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 44803599580178348641353728 * 1048576 ^ 2)]
      exact div_le_div_of_nonneg_right habsInt (by norm_num)

lemma oneBody_h1Hat_sub_h1Wit_le (hrows : ∀ s, s < 16 → checkRows (sliceRows s) (midSl s) = true)
    (hgram : GramSumFact) (hwit : checkGramWitDiff = true) (hsc : checkScalarTotals = true)
    (ψ : Fin (2 ^ (2 * 76)) → ℂ) :
    |(star ψ ⬝ᵥ (oneBodyHamiltonian (h1Hat - h1Wit) *ᵥ ψ)).re| ≤
      (2 * 76 * 76 * 79473030935264914968530031962525 /
        (44803599580178348641353728 * 1048576 ^ 2) : ℝ) * vecNormSq ψ := by
  have hsum : (∑ p : Fin 76, ∑ q : Fin 76, |(h1Hat - h1Wit) p q|) ≤
      76 * 76 * (79473030935264914968530031962525 : ℝ) /
        (44803599580178348641353728 * 1048576 ^ 2 : ℝ) := by
    calc ∑ p : Fin 76, ∑ q : Fin 76, |(h1Hat - h1Wit) p q|
        ≤ ∑ _p : Fin 76, ∑ _q : Fin 76,
            (79473030935264914968530031962525 : ℝ) /
              (44803599580178348641353728 * 1048576 ^ 2 : ℝ) :=
          Finset.sum_le_sum fun p _ ↦ Finset.sum_le_sum fun q _ ↦
            entry_h1Hat_sub_h1Wit_le hrows hgram hwit hsc p q
      _ = _ := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  refine (abs_re_oneBody_matrix_le (h1Hat - h1Wit) ψ).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (vecNormSq_nonneg ψ)
  linarith

/-- The quadratic-form bound `135`, given the kernel checks. -/
theorem liDfthc_quadForm_le_of_checks
    (hrows : ∀ s, s < 16 → checkRows (sliceRows s) (midSl s) = true)
    (hgram : GramSumFact) (hwit : checkGramWitDiff = true) (hsc : checkScalarTotals = true)
    (ψ : Fin (2 ^ (2 * 76)) → ℂ) :
    (star ψ ⬝ᵥ (thcHamiltonian liDfthc *ᵥ ψ)).re ≤ 135 * vecNormSq ψ := by
  obtain ⟨hTB, hSAC, _, _, _, _⟩ := scalar_facts hsc
  have hthc := liDfthc_shape_quadForm_le ψ
  rw [twoBody_sum_eq hTB] at hthc
  change _ ≤ (star ψ ⬝ᵥ (oneBodyHamiltonian h1Exact *ᵥ ψ)).re + _ at hthc
  have hsplit : h1Exact = (h1Exact - h1Hat) + (h1Hat - h1Wit) + h1Wit := by abel
  have hone : (star ψ ⬝ᵥ (oneBodyHamiltonian h1Exact *ᵥ ψ)).re =
      (star ψ ⬝ᵥ (oneBodyHamiltonian (h1Exact - h1Hat) *ᵥ ψ)).re +
        (star ψ ⬝ᵥ (oneBodyHamiltonian (h1Hat - h1Wit) *ᵥ ψ)).re +
        (star ψ ⬝ᵥ (oneBodyHamiltonian h1Wit *ᵥ ψ)).re := by
    conv_lhs => rw [hsplit]
    rw [re_oneBody_add, re_oneBody_add]
  have bVec := (le_abs_self _).trans (oneBody_h1Exact_sub_h1Hat_le hrows hSAC ψ)
  have bMat := (le_abs_self _).trans (oneBody_h1Hat_sub_h1Wit_le hrows hgram hwit hsc ψ)
  have bWit := oneBody_h1Wit_le hsc ψ
  have hnum :
      (1 / 2 : ℝ) * (7586870031124 * uScale) +
        (4 * (768 / 1048576 : ℝ) + 2 * (768 / 1048576 : ℝ) ^ 2) * 2500834705805 * uScale +
        2 * 76 * 76 * 79473030935264914968530031962525 /
          (44803599580178348641353728 * 1048576 ^ 2 : ℝ) +
        2 * 32408900658 / 1048576 ^ 2 ≤ 135 := by
    rw [uScale_eq]
    norm_num
  have hmul := mul_le_mul_of_nonneg_right hnum (vecNormSq_nonneg ψ)
  linarith

end QC14.RouteA.LiUpper
