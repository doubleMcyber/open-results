/-
Copyright 2026 QC14 contributors. Licensed under the Apache License, Version 2.0.
-/
module

public import THC.LookupKraus
public import THC.PrunedLookup

/-! P4.8a: one-pass phase leaf (design `workers_codex/cx_p48/DESIGN.md`, rank 1, first module).

`pfLeafCirc` is a drop-in replacement for `QC14.LookupKraus.lkLeafCirc` (same registers, same
Kraus action) at a lower T bound when the parity function vanishes from address `live` on.
Construction: write the low address `rXl` as a one-hot word into the clean bank `rD`
(`2^s - 2` ANDs), Hadamard the bank, run ONE prefix-pruned XOR lookup on the high address `rXh`
writing the `2^s` parity bits of row `u` (`PrunedLookup.plSteps`, `prunedAnds (m-s) blocks` ANDs),
Hadamard back, and undo the one-hot word with measured unANDs (0 T). For low address `l` the
bank picks up `(-1)^(f(l + 2^s u))` and returns to clean.

FROZEN on lead approval: `pfBlocks`, `pfT`, the signature (text before `:=`) of `pfLeafCirc`, and
the statements of `pfLeafCirc_kraus`, `pfLeafCirc_count_T`, `pfLeafCirc_count_TOFF`.
Worker-defined: the body of `pfLeafCirc` and every helper (prefix `pf`). -/

@[expose] public section

namespace QC14.PhaseLeaf

open QuantumComputation QuantumComputation.Specs
open Operator Matrix QProg Function
open TableLookupSteps SelectSwapImpl MbuImpl Mbl2Impl
open scoped Matrix ComplexOrder MatrixOrder

variable {n : ℕ}

/-- Number of live high-address rows: `ceil(live / 2^s)`. -/
def pfBlocks (s live : ℕ) : ℕ := (live + 2 ^ s - 1) / 2 ^ s

/-- T bound of the phase leaf: one-hot split ANDs plus one pruned high lookup, 4 T per AND. -/
def pfT (m s live : ℕ) : ℕ :=
  4 * ((2 ^ s - 2) + QC14.PrunedLookup.prunedAnds (m - s) (pfBlocks s live))

/-! ### Construction -/

/-- Bank wire `j` (`rD 0` out of range, never used there). -/
def pfD {s : ℕ} (rD : QRegister (2 ^ s * 1) n) (j : ℕ) : Wire n :=
  if h : j < 2 ^ s * 1 then rD ⟨j, h⟩ else rD ⟨0, by positivity⟩

/-- Low address wire `i` (a bank wire out of range, never used there). -/
def pfA {s : ℕ} (rXl : QRegister s n) (rD : QRegister (2 ^ s * 1) n) (i : ℕ) : Wire n :=
  if h : i < s then rXl ⟨i, h⟩ else pfD rD 0

/-- Split bank wire `p` at level `i`: right child `2^i + p` gets `p AND x_i`, then the left keeps
`p AND NOT x_i`. At level 0 the parent is the seeded `1`, so a CNOT from `x_0` suffices. -/
def pfPair {s : ℕ} (rXl : QRegister s n) (rD : QRegister (2 ^ s * 1) n) (i p : ℕ) :
    List (Step n) :=
  [if i = 0 then Step.cnot (pfA rXl rD i) (pfD rD (2 ^ i + p))
    else Step.and4t (pfD rD p) (pfA rXl rD i) (pfD rD (2 ^ i + p)),
   Step.cnot (pfD rD (2 ^ i + p)) (pfD rD p)]

/-- The first `q` splits of level `i`. -/
def pfLevel {s : ℕ} (rXl : QRegister s n) (rD : QRegister (2 ^ s * 1) n) (i : ℕ) :
    ℕ → List (Step n)
  | 0 => []
  | q + 1 => pfLevel rXl rD i q ++ pfPair rXl rD i q

/-- Seed and the first `k` levels of the one-hot encoder. -/
def pfHotK {s : ℕ} (rXl : QRegister s n) (rD : QRegister (2 ^ s * 1) n) : ℕ → List (Step n)
  | 0 => [Step.x (pfD rD 0)]
  | k + 1 => pfHotK rXl rD k ++ pfLevel rXl rD k (2 ^ k)

/-- One-hot encoder of the low address into the clean bank. -/
def pfHot {s : ℕ} (rXl : QRegister s n) (rD : QRegister (2 ^ s * 1) n) : List (Step n) :=
  pfHotK rXl rD s

/-- Hadamard on every wire of a register, wire 0 first. -/
def pfHreg : {k : ℕ} → QRegister k n → Circuit n
  | 0, _ => .identity
  | _ + 1, r => (Circuit.H (r 0)).seq (pfHreg (regTail r))

/-- Hadamard on every wire of a register, wire 0 last. -/
def pfHregR : {k : ℕ} → QRegister k n → Circuit n
  | 0, _ => .identity
  | _ + 1, r => (pfHregR (regTail r)).seq (Circuit.H (r 0))

/-- High row `u` of the phase table: the `2^s` parity bits of the addresses `j + 2^s u`. -/
def pfWord (s : ℕ) (f : ℕ → ℕ) (u : ℕ) : BitAssignment (2 ^ s * 1) :=
  fun j ↦ tableBits 1 f ((j : ℕ) + 2 ^ s * u) 0

/-- The single pruned high lookup, XOR-ing row `u` into the bank. -/
def pfLook (s m live : ℕ) (f : ℕ → ℕ) (rXh rW : QRegister (m - s) n)
    (rD : QRegister (2 ^ s * 1) n) : List (Step n) :=
  QC14.PrunedLookup.plSteps (2 ^ s * 1) rD (m - s) none rXh rW (pfWord s f) (pfBlocks s live)

/-- One-pass phase leaf: one-hot, H, pruned lookup, H, measured un-one-hot. -/
def pfLeafCirc {Var : Type} (v : Var) (m s live : ℕ) (f : ℕ → ℕ)
    (rXl : QRegister s n) (rXh rW : QRegister (m - s) n)
    (rD : QRegister (2 ^ s * 1) n) (ci : Wire n) : DynamicCircuit Var n :=
  .seq (compileList v (pfHot rXl rD))
    (.seq (.circuit (pfHreg rD))
      (.seq (compileList v (pfLook s m live f rXh rW rD))
        (.seq (.circuit (pfHregR rD))
          (compileList v ((pfHot rXl rD).reverse.map Step.inv)))))

/-! ### Counts -/

theorem pfHreg_count {a : ℕ} (g : PrimitiveGate a) (hg : ∀ q : Wire n, (Circuit.H q).count g = 0) :
    ∀ {k : ℕ} (r : QRegister k n), (pfHreg r).count g = 0 ∧ (pfHregR r).count g = 0 := by
  intro k
  induction k with
  | zero => intro r; exact ⟨rfl, rfl⟩
  | succ k ih =>
    intro r
    obtain ⟨h1, h2⟩ := ih (regTail r)
    exact ⟨by rw [pfHreg, Circuit.count_seq, hg, h1], by rw [pfHregR, Circuit.count_seq, hg, h2]⟩

theorem pfLevel_ac {s : ℕ} (rXl : QRegister s n) (rD : QRegister (2 ^ s * 1) n) (i : ℕ) :
    ∀ q, ((pfLevel rXl rD i q).map Step.andCount).sum = if i = 0 then 0 else q := by
  intro q
  induction q with
  | zero => simp [pfLevel]
  | succ q ih =>
    rw [pfLevel, List.map_append, List.sum_append, ih]
    by_cases hi : i = 0 <;> simp [pfPair, hi, Step.andCount]

theorem pfHotK_ac {s : ℕ} (rXl : QRegister s n) (rD : QRegister (2 ^ s * 1) n) :
    ∀ k, ((pfHotK rXl rD k).map Step.andCount).sum = 2 ^ k - 2 := by
  intro k
  induction k with
  | zero => simp [pfHotK, Step.andCount]
  | succ k ih =>
    rw [pfHotK, List.map_append, List.sum_append, ih, pfLevel_ac]
    by_cases hk : k = 0
    · subst hk; simp
    · rw [if_neg hk, pow_succ]
      have : 2 ≤ 2 ^ k := by
        calc 2 = 2 ^ 1 := rfl
          _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (Nat.one_le_iff_ne_zero.mpr hk)
      omega

theorem pfHotK_mem {s : ℕ} (rXl : QRegister s n) (rD : QRegister (2 ^ s * 1) n) :
    ∀ k, ∀ st ∈ pfHotK rXl rD k, st.NoUnxor ∧ st.inv.andCount = 0 := by
  have hL : ∀ i q, ∀ st ∈ pfLevel rXl rD i q, st.NoUnxor ∧ st.inv.andCount = 0 := by
    intro i q
    induction q with
    | zero => simp [pfLevel]
    | succ q ih =>
      intro st hst
      rw [pfLevel, List.mem_append] at hst
      rcases hst with h | h
      · exact ih st h
      · simp only [pfPair, List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl
        · split_ifs <;> exact ⟨trivial, rfl⟩
        · exact ⟨trivial, rfl⟩
  intro k
  induction k with
  | zero =>
    intro st hst
    simp only [pfHotK, List.mem_cons, List.not_mem_nil, or_false] at hst
    subst hst; exact ⟨trivial, rfl⟩
  | succ k ih =>
    intro st hst
    rw [pfHotK, List.mem_append] at hst
    rcases hst with h | h
    · exact ih st h
    · exact hL _ _ st h

theorem pfInv_ac (L : List (Step n)) (h : ∀ st ∈ L, st.inv.andCount = 0) :
    ((L.reverse.map Step.inv).map Step.andCount).sum = 0 := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    rw [List.reverse_cons, List.map_append, List.map_append, List.sum_append,
      ih (fun st hst ↦ h st (List.mem_cons_of_mem _ hst))]
    simp [h a List.mem_cons_self]

/-! ### One-hot run -/

/-- Bank contents from an `ℕ`-indexed bit function. -/
def pfC {K : ℕ} (g : ℕ → ZMod 2) : BitAssignment K := fun j ↦ g j

theorem pfC_apply {K : ℕ} (g : ℕ → ZMod 2) (j : Fin K) : (pfC g : BitAssignment K) j = g j := rfl

theorem pfC_update {K : ℕ} (g : ℕ → ZMod 2) (j : ℕ) (h : j < K) (v : ZMod 2) :
    Function.update (pfC g : BitAssignment K) ⟨j, h⟩ v = pfC (Function.update g j v) := by
  funext j'
  simp only [pfC, Function.update_apply, Fin.ext_iff]

/-- Indicator of `a`. -/
def pfOne (a : ℕ) : ℕ → ZMod 2 := fun j ↦ if j = a then 1 else 0

theorem pfUpd {k : ℕ} (β : BitAssignment n) (r : QRegister k n) (γ : BitAssignment k) (i : Fin k)
    (v : ZMod 2) :
    Function.update (writeReg β r γ) (r i) v = writeReg β r (Function.update γ i v) := by
  funext w
  by_cases hw : w ∈ Set.range r.wires
  · obtain ⟨j, rfl⟩ := hw
    rw [writeReg_apply_reg]
    by_cases hij : j = i
    · subst hij
      rw [Function.update_self, Function.update_self]
    · rw [Function.update_of_ne (fun h ↦ hij (r.wires.injective h)), writeReg_apply_reg,
        Function.update_of_ne hij]
  · rw [Function.update_of_ne (fun h ↦ hw ⟨i, h.symm⟩), writeReg_apply_of_not_mem _ _ _ _ hw,
      writeReg_apply_of_not_mem _ _ _ _ hw]

theorem pfWriteReg_clean {k : ℕ} (β : BitAssignment n) (r : QRegister k n)
    (h : ∀ i, β (r i) = 0) : writeReg β r (pfC (fun _ ↦ 0)) = β := by
  funext w
  by_cases hw : w ∈ Set.range r.wires
  · obtain ⟨j, rfl⟩ := hw
    rw [writeReg_apply_reg, pfC_apply]
    exact (h j).symm
  · exact writeReg_apply_of_not_mem _ _ _ _ hw

theorem pfRdA {s : ℕ} (rXl : QRegister s n) (rD : QRegister (2 ^ s * 1) n)
    (hDl : rD.DisjointWires rXl) (β : BitAssignment n) (γ : BitAssignment (2 ^ s * 1)) (i : Fin s) :
    writeReg β rD γ (rXl i) = β (rXl i) :=
  writeReg_apply_of_not_mem _ _ _ _ fun hw ↦ Set.disjoint_left.1 hDl hw ⟨i, rfl⟩

theorem pfPair_run {s : ℕ} (rXl : QRegister s n) (rD : QRegister (2 ^ s * 1) n)
    (hDl : rD.DisjointWires rXl) (β : BitAssignment n) (g : ℕ → ZMod 2) (i q : ℕ) (hi : i < s)
    (hq : q < 2 ^ i) (hR : g (2 ^ i + q) = 0) (h0 : i = 0 → g q = 1) :
    runList (pfPair rXl rD i q) (writeReg β rD (pfC g)) =
      some (writeReg β rD (pfC (Function.update (Function.update g (2 ^ i + q)
        (g q * β (rXl ⟨i, hi⟩))) q (g q * (1 + β (rXl ⟨i, hi⟩)))))) := by
  have hpow : 2 ^ (i + 1) ≤ 2 ^ s * 1 := by
    rw [mul_one]; exact Nat.pow_le_pow_right (by decide) hi
  have h2 : 2 ^ i + q < 2 ^ s * 1 := by rw [pow_succ] at hpow; omega
  have h1 : q < 2 ^ s * 1 := by omega
  have eL : pfD rD q = rD ⟨q, h1⟩ := dif_pos h1
  have eR : pfD rD (2 ^ i + q) = rD ⟨2 ^ i + q, h2⟩ := dif_pos h2
  have eA : pfA rXl rD i = rXl ⟨i, hi⟩ := dif_pos hi
  have hpos : 0 < 2 ^ i := by positivity
  have hLR : rD ⟨q, h1⟩ ≠ rD ⟨2 ^ i + q, h2⟩ := fun h ↦ by
    have := congrArg Fin.val (rD.wires.injective h); simp at this <;> omega
  have hAD : ∀ j, rXl ⟨i, hi⟩ ≠ rD j := fun j h ↦
    Set.disjoint_left.1 hDl ⟨j, rfl⟩ ⟨⟨i, hi⟩, h⟩
  have hqR : q ≠ 2 ^ i + q := by omega
  set x := β (rXl ⟨i, hi⟩) with hx
  have hxA : writeReg β rD (pfC g) (rXl ⟨i, hi⟩) = x := pfRdA rXl rD hDl β _ _
  have hRead : ∀ (g' : ℕ → ZMod 2) (j : ℕ) (hj : j < 2 ^ s * 1),
      writeReg β rD (pfC g') (rD ⟨j, hj⟩) = g' j := fun g' j hj ↦ by
    rw [writeReg_apply_reg, pfC_apply]
  have e2 : ∀ v : ZMod 2,
      (Step.cnot (rD ⟨2 ^ i + q, h2⟩) (rD ⟨q, h1⟩)).run
        (writeReg β rD (pfC (Function.update g (2 ^ i + q) v))) =
      some (writeReg β rD (pfC (Function.update (Function.update g (2 ^ i + q) v) q
        (g q + v)))) := fun v ↦ by
    rw [Step.run, if_pos (Ne.symm hLR)]
    simp only [hRead, Function.update_of_ne hqR, Function.update_self, pfUpd, pfC_update]
  by_cases hi0 : i = 0
  · have hg : g q = 1 := h0 hi0
    have e1 : (Step.cnot (rXl ⟨i, hi⟩) (rD ⟨2 ^ i + q, h2⟩)).run (writeReg β rD (pfC g)) =
        some (writeReg β rD (pfC (Function.update g (2 ^ i + q) x))) := by
      rw [Step.run, if_pos (hAD _)]
      simp only [hRead, hxA, hR, zero_add, pfUpd, pfC_update]
    simp only [pfPair, if_pos hi0, eL, eR, eA, runList_cons, runList_nil, e1, e2,
      Option.bind_some]
    rw [hg, one_mul, one_mul]
  · have e1 : (Step.and4t (rD ⟨q, h1⟩) (rXl ⟨i, hi⟩) (rD ⟨2 ^ i + q, h2⟩)).run
        (writeReg β rD (pfC g)) =
        some (writeReg β rD (pfC (Function.update g (2 ^ i + q) (g q * x)))) := by
      rw [Step.run, if_pos ⟨fun h ↦ hAD _ h.symm, hLR, hAD _⟩]
      simp only [hRead, hxA, hR, eq_self_iff_true, ↓reduceIte, pfUpd, pfC_update]
    simp only [pfPair, if_neg hi0, eL, eR, eA, runList_cons, runList_nil, e1, e2,
      Option.bind_some]
    rw [show g q + g q * x = g q * (1 + x) by ring]

/-- Level `i` after `q` splits, from the indicator of `a < 2^i`. -/
def pfMid (i a : ℕ) (x : ZMod 2) (q : ℕ) : ℕ → ZMod 2 := fun j ↦
  if j < q then pfOne a j * (1 + x)
  else if 2 ^ i ≤ j ∧ j < 2 ^ i + q then pfOne a (j - 2 ^ i) * x else pfOne a j

theorem pfLevel_run {s : ℕ} (rXl : QRegister s n) (rD : QRegister (2 ^ s * 1) n)
    (hDl : rD.DisjointWires rXl) (β : BitAssignment n) (i : ℕ) (hi : i < s) (a : ℕ)
    (ha : a < 2 ^ i) : ∀ q, q ≤ 2 ^ i →
    runList (pfLevel rXl rD i q) (writeReg β rD (pfC (pfOne a))) =
      some (writeReg β rD (pfC (pfMid i a (β (rXl ⟨i, hi⟩)) q))) := by
  intro q
  induction q with
  | zero =>
    intro _
    rw [pfLevel, runList_nil]
    congr 3
    funext j
    simp only [pfMid, Nat.not_lt_zero, if_false, Nat.add_zero]
    split_ifs with h
    · omega
    · rfl
  | succ q ih =>
    intro hq
    have hq' : q < 2 ^ i := by omega
    rw [pfLevel, runList_append, ih (by omega), Option.bind_some,
      pfPair_run rXl rD hDl β _ i q hi hq' ?_ ?_]
    · congr 3
      funext j
      simp only [Function.update_apply, pfMid, pfOne]
      split_ifs <;> first | rfl | (exfalso; omega) | ring | skip
      all_goals (subst_vars; simp_all; try omega)
    · simp only [pfMid, pfOne]
      split_ifs <;> first | rfl | (exfalso; omega)
    · intro hi0
      subst hi0
      have : q = 0 := by simpa using hq'
      have : a = 0 := by simpa using ha
      subst_vars
      simp [pfMid, pfOne]

theorem pfMid_full (i a : ℕ) (ha : a < 2 ^ i) (x : ZMod 2) :
    pfMid i a x (2 ^ i) = pfOne (a + 2 ^ i * x.val) := by
  funext j
  rcases bit_cases x with rfl | rfl
  · simp only [pfMid, pfOne, ZMod.val_zero, mul_zero, add_zero, mul_one]
    split_ifs <;> first | rfl | (exfalso; omega)
  · have h1 : (1 : ZMod 2).val = 1 := rfl
    simp only [pfMid, pfOne, h1, mul_one, one_add_one_zmod2, mul_zero]
    split_ifs <;> first | rfl | (exfalso; omega)

/-- Value of the first `k` low address bits. -/
def pfP {s : ℕ} (β : BitAssignment n) (rXl : QRegister s n) (k : ℕ) : ℕ :=
  ∑ j ∈ Finset.range k, (if h : j < s then (β (rXl ⟨j, h⟩)).val else 0) * 2 ^ j

theorem pfP_lt {s : ℕ} (β : BitAssignment n) (rXl : QRegister s n) (k : ℕ) :
    pfP β rXl k < 2 ^ k := by
  induction k with
  | zero => simp [pfP]
  | succ k ih =>
    rw [pfP, Finset.sum_range_succ, ← pfP, pow_succ]
    have hb : (if h : k < s then (β (rXl ⟨k, h⟩)).val else 0) ≤ 1 := by
      split_ifs
      · exact Nat.le_of_lt_succ (ZMod.val_lt _)
      · omega
    interval_cases (if h : k < s then (β (rXl ⟨k, h⟩)).val else 0) <;> omega

theorem pfP_eq {s : ℕ} (β : BitAssignment n) (rXl : QRegister s n) :
    pfP β rXl s = (localIdx rXl β : ℕ) := by
  rw [localIdx_val, pfP, Finset.sum_range]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [dif_pos i.isLt]

theorem pfHotK_run {s : ℕ} (rXl : QRegister s n) (rD : QRegister (2 ^ s * 1) n)
    (hDl : rD.DisjointWires rXl) (β : BitAssignment n) (hD : ∀ i, β (rD i) = 0) :
    ∀ k, k ≤ s → runList (pfHotK rXl rD k) β = some (writeReg β rD (pfC (pfOne (pfP β rXl k)))) := by
  intro k
  induction k with
  | zero =>
    intro _
    have h0 : 0 < 2 ^ s * 1 := by positivity
    have e0 : pfD rD 0 = rD ⟨0, h0⟩ := dif_pos h0
    rw [pfHotK, runList_cons, e0, Step.run, Option.bind_some, runList_nil, hD, zero_add]
    conv_lhs => rw [← pfWriteReg_clean β rD hD]
    rw [pfUpd, pfC_update]
    congr 3
    funext j
    simp only [Function.update_apply, pfOne, pfP, Finset.range_zero, Finset.sum_empty]
    by_cases hj : j = 0 <;> simp [hj]
  | succ k ih =>
    intro hk
    have hks : k < s := by omega
    rw [pfHotK, runList_append, ih (by omega), Option.bind_some,
      pfLevel_run rXl rD hDl β k hks _ (pfP_lt β rXl k) (2 ^ k) le_rfl, pfMid_full _ _ (pfP_lt β rXl k)]
    congr 4
    rw [pfP, pfP, Finset.sum_range_succ, dif_pos hks]
    ring

theorem pfHot_run {s : ℕ} (rXl : QRegister s n) (rD : QRegister (2 ^ s * 1) n)
    (hDl : rD.DisjointWires rXl) (β : BitAssignment n) (hD : ∀ i, β (rD i) = 0) :
    runList (pfHot rXl rD) β = some (writeReg β rD (pfC (pfOne (localIdx rXl β : ℕ)))) := by
  rw [pfHot, pfHotK_run rXl rD hDl β hD s le_rfl, pfP_eq]

/-! ### Hadamard layer and the character identity -/

theorem pfSign_add (a b : ZMod 2) : bitSign (a + b) = bitSign a * bitSign b := by
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  rcases bit_cases a with rfl | rfl <;> rcases bit_cases b with rfl | rfl <;>
    simp [bitSign, one_add_one_zmod2, h10]

theorem pfWriteReg_zero (β : BitAssignment n) (r : QRegister 0 n) (y : BitAssignment 0) :
    writeReg β r y = β := by
  funext w
  exact writeReg_apply_of_not_mem _ _ _ _ fun ⟨i, _⟩ ↦ i.elim0

theorem pfWriteReg_cons {k : ℕ} (β : BitAssignment n) (r : QRegister (k + 1) n) (b : ZMod 2)
    (y : BitAssignment k) :
    writeReg β r (Fin.cons b y) = writeReg (Function.update β (r 0) b) (regTail r) y := by
  funext w
  by_cases hw : w ∈ Set.range r.wires
  · obtain ⟨i, rfl⟩ := hw
    rw [writeReg_apply_reg]
    cases i using Fin.cases with
    | zero =>
      rw [Fin.cons_zero, writeReg_apply_of_not_mem, Function.update_self]
      rintro ⟨j, hj⟩
      rw [regTail_apply] at hj
      exact Fin.succ_ne_zero j (r.wires.injective hj)
    | succ j =>
      rw [Fin.cons_succ, ← regTail_apply, writeReg_apply_reg]
  · have hw' : w ∉ Set.range (regTail r).wires := fun ⟨j, hj⟩ ↦
      hw ⟨j.succ, by rw [← regTail_apply]; exact hj⟩
    rw [writeReg_apply_of_not_mem _ _ _ _ hw, writeReg_apply_of_not_mem _ _ _ _ hw',
      Function.update_of_ne (fun h ↦ hw ⟨0, h.symm⟩)]

theorem pfSum_cons {k : ℕ} {V : Type*} [AddCommMonoid V] (F : BitAssignment (k + 1) → V) :
    ∑ y, F y = ∑ y : BitAssignment k, F (Fin.cons (0 : ZMod 2) y : BitAssignment (k + 1)) +
      ∑ y : BitAssignment k, F (Fin.cons (1 : ZMod 2) y : BitAssignment (k + 1)) := by
  rw [← (Fin.consEquiv fun _ ↦ ZMod 2).sum_comp, Fintype.sum_prod_type,
    Fintype.sum_eq_add (0 : ZMod 2) 1 (by decide) (fun x hx ↦ by
      rcases bit_cases x with rfl | rfl
      · exact absurd rfl hx.1
      · exact absurd rfl hx.2)]
  rfl

/-- Character expansion of the Hadamard layer on a basis ket. -/
theorem pfHreg_ket : ∀ {k : ℕ} (r : QRegister k n) (β : BitAssignment n),
    (pfHreg r).eval.1 *ᵥ ket β = ((Real.sqrt (1 / 2) : ℂ) ^ k) •
      ∑ y : BitAssignment k, bitSign (∑ i, β (r i) * y i) • ket (writeReg β r y) := by
  intro k
  induction k with
  | zero =>
    intro r β
    rw [Fintype.sum_unique, pfWriteReg_zero, Finset.univ_eq_empty, Finset.sum_empty, pow_zero,
      one_smul, show pfHreg r = Circuit.identity from rfl, Circuit.eval_identity]
    simp only [bitSign, ↓reduceIte, one_smul, OneMemClass.coe_one, Matrix.one_mulVec]
  | succ k ih =>
    intro r β
    have hnot : ∀ i : Fin k, regTail r i ≠ r 0 := fun i h ↦ by
      rw [regTail_apply] at h; exact Fin.succ_ne_zero i (r.wires.injective h)
    have hupd : ∀ (b : ZMod 2) (i : Fin k),
        Function.update β (r 0) b (regTail r i) = β (r i.succ) := fun b i ↦ by
      rw [Function.update_of_ne (hnot i), regTail_apply]
    rw [pfHreg, Circuit.eval_seq, Submonoid.coe_mul, ← Matrix.mulVec_mulVec, ket_H,
      Matrix.mulVec_smul, Matrix.mulVec_add, Matrix.mulVec_smul, ih, ih]
    simp only [hupd]
    rw [pfSum_cons]
    simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
      pfWriteReg_cons, mul_zero, zero_add, mul_one, pfSign_add, ← smul_smul, ← Finset.smul_sum]
    module

theorem pfH_sq (q : Wire n) : (Circuit.H q).eval.1 * (Circuit.H q).eval.1 = 1 := by
  rw [← Submonoid.coe_mul, Circuit.H, Circuit.eval_single, ← QRegister.embedUnitary_mul,
    show PrimitiveGate.H.eval = Qubit.H from rfl, Qubit.H_sq, QRegister.embedUnitary_one,
    OneMemClass.coe_one]

theorem pfHH : ∀ {k : ℕ} (r : QRegister k n), (pfHregR r).eval.1 * (pfHreg r).eval.1 = 1 := by
  intro k
  induction k with
  | zero => intro r; simp [pfHreg, pfHregR]
  | succ k ih =>
    intro r
    rw [pfHregR, pfHreg, Circuit.eval_seq, Circuit.eval_seq, Submonoid.coe_mul,
      Submonoid.coe_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (pfHregR (regTail r)).eval.1,
      ih, Matrix.one_mul, pfH_sq]

/-- H-conjugated XOR: if `R` XORs `u` into the bank on every bank content, it multiplies the
Hadamard image of `ket δ` by the character `(-1)^(δ_bank · u)`. -/
theorem pfLook_H {k : ℕ} (rD : QRegister k n) (R : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
    (δ : BitAssignment n) (u : BitAssignment k)
    (hR : ∀ y, R *ᵥ ket (writeReg δ rD y) = ket (writeReg δ rD (y + u))) :
    R *ᵥ ((pfHreg rD).eval.1 *ᵥ ket δ) =
      bitSign (∑ j, δ (rD j) * u j) • ((pfHreg rD).eval.1 *ᵥ ket δ) := by
  have hre : (∑ y : BitAssignment k, bitSign (∑ j, δ (rD j) * y j) • ket (writeReg δ rD y)) =
      ∑ y : BitAssignment k, bitSign (∑ j, δ (rD j) * (y + u) j) • ket (writeReg δ rD (y + u)) :=
    (Equiv.sum_comp (Equiv.addRight u)
      (fun y ↦ bitSign (∑ j, δ (rD j) * y j) • ket (writeReg δ rD y))).symm
  rw [pfHreg_ket, Matrix.mulVec_smul, Matrix.mulVec_sum]
  simp only [Matrix.mulVec_smul, hR]
  rw [hre, Finset.smul_sum, Finset.smul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, pfSign_add, smul_smul]
  congr 1
  rcases bit_cases (∑ j, δ (rD j) * u j) with h | h <;> simp [h, bitSign] <;> split_ifs <;>
    simp

theorem pfLeafCirc_kraus {Var : Type} [DecidableEq Var] [NeZero (2 ^ n)]
    (v : Var) (m s live : ℕ) (f : ℕ → ℕ)
    (hf : ∀ x, live ≤ x → tableBits 1 f x 0 = 0)
    (rXl : QRegister s n) (rXh rW : QRegister (m - s) n)
    (rD : QRegister (2 ^ s * 1) n) (ci : Wire n)
    (hDl : rD.DisjointWires rXl) (hDh : rD.DisjointWires rXh) (hDW : rD.DisjointWires rW)
    (hhW : rXh.DisjointWires rW) (hiD : ci ∉ Set.range rD.wires)
    (hiXl : ci ∉ Set.range rXl.wires) :
    ∃ L, LowerKraus (pfLeafCirc v m s live f rXl rXh rW rD ci).compile L ∧
      ∀ β : BitAssignment n, (∀ i, β (rD i) = 0) → (∀ i, β (rW i) = 0) → β ci = 0 →
        L.mulVec (ket β) = bitSign (tableBits 1 f
          ((localIdx rXl β : ℕ) + 2 ^ s * (localIdx rXh β : ℕ)) 0) • ket β := by
  obtain ⟨R1, hK1, hR1, -⟩ := exists_lowerKraus_compileList v (pfHot rXl rD)
  obtain ⟨R2, hK2, hR2, -⟩ := exists_lowerKraus_compileList v (pfLook s m live f rXh rW rD)
  obtain ⟨R3, hK3, hR3, -⟩ :=
    exists_lowerKraus_compileList v ((pfHot rXl rD).reverse.map Step.inv)
  refine ⟨R3 * (pfHregR rD).eval.1 * R2 * (pfHreg rD).eval.1 * R1,
    hK1.qSeq ((lowerKraus_circuit _).qSeq (hK2.qSeq ((lowerKraus_circuit _).qSeq hK3))), ?_⟩
  intro β hD hW _
  have hrun := pfHot_run rXl rD hDl β hD
  set δ := writeReg β rD (pfC (pfOne (localIdx rXl β : ℕ))) with hδ
  have hδW : ∀ i, δ (rW i) = 0 := fun i ↦ by
    rw [hδ, writeReg_apply_of_not_mem _ _ _ _ fun hw ↦ Set.disjoint_left.1 hDW hw ⟨i, rfl⟩]
    exact hW i
  have hδh : localIdx rXh δ = localIdx rXh β := localIdx_writeReg_of_disjoint _ _ _ hDh _
  set u := pfWord s f (localIdx rXh β : ℕ) with hu
  have hK : 0 < 2 ^ s := by positivity
  have hz : ∀ j, j < 2 ^ (m - s) → pfBlocks s live ≤ j → pfWord s f j = 0 := by
    intro j _ hj
    funext i
    have hlj : live ≤ 2 ^ s * j := by
      by_contra hc
      push_neg at hc
      have h1 : (j + 1) * 2 ^ s ≤ live + 2 ^ s - 1 := by
        rw [Nat.add_mul, one_mul, mul_comm j]
        generalize 2 ^ s * j = t at *
        omega
      have := (Nat.le_div_iff_mul_le hK).2 h1
      unfold pfBlocks at hj
      omega
    exact hf _ (le_trans hlj (Nat.le_add_left _ _))
  have hR : ∀ y, R2 *ᵥ ket (writeReg δ rD y) = ket (writeReg δ rD (y + u)) := by
    intro y
    apply hR2
    have hcl : ∀ i, writeReg δ rD y (rW i) = 0 := fun i ↦ by
      rw [writeReg_apply_of_not_mem _ _ _ _ fun hw ↦ Set.disjoint_left.1 hDW hw ⟨i, rfl⟩]
      exact hδW i
    rw [pfLook, QC14.PrunedLookup.plRun (2 ^ s * 1) rD (m - s) none rXh rW (pfWord s f)
      (pfBlocks s live) hz hhW (QRegister.disjoint_comm.mp hDh) (QRegister.disjoint_comm.mp hDW)
      (fun _ ↦ ctrlNe_none _) (fun _ ↦ ctrlNe_none _) (fun _ ↦ ctrlNe_none _) _ hcl,
      writeReg_writeReg, localIdx_writeReg_of_disjoint _ _ _ hDh, hδh]
    congr 2
    funext i
    simp only [writeReg_apply_reg, ctrlVal, one_mul, Pi.add_apply, hu]
  have hl : (localIdx rXl β : ℕ) < 2 ^ s * 1 := by rw [mul_one]; exact (localIdx rXl β).isLt
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec, hR1 _ _ hrun, pfLook_H rD R2 δ u hR, Matrix.mulVec_smul,
    Matrix.mulVec_mulVec, pfHH, Matrix.one_mulVec, Matrix.mulVec_smul,
    hR3 _ _ (runList_inv (fun st hst ↦ (pfHotK_mem rXl rD s st hst).1) hrun)]
  congr 1
  rw [Finset.sum_eq_single ⟨_, hl⟩]
  · rw [hδ, writeReg_apply_reg, pfC_apply, hu]
    simp [pfOne, pfWord]
  · intro j _ hj
    rw [hδ, writeReg_apply_reg, pfC_apply, pfOne, if_neg (fun h ↦ hj (Fin.ext h)), zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem pfLeafCirc_count_T {Var : Type} (v : Var) (m s live : ℕ) (hs : s ≤ m) (f : ℕ → ℕ)
    (rXl : QRegister s n) (rXh rW : QRegister (m - s) n)
    (rD : QRegister (2 ^ s * 1) n) (ci : Wire n) :
    (pfLeafCirc v m s live f rXl rXh rW rD ci).count PrimitiveGate.T ≤ pfT m s live := by
  have h1 := count_T_compileList v (pfHot rXl rD)
  have h2 := count_T_compileList v (pfLook s m live f rXh rW rD)
  have h3 := count_T_compileList v ((pfHot rXl rD).reverse.map Step.inv)
  have e1 : ((pfHot rXl rD).map Step.andCount).sum = 2 ^ s - 2 := pfHotK_ac rXl rD s
  have e2 : ((pfLook s m live f rXh rW rD).map Step.andCount).sum ≤
      QC14.PrunedLookup.prunedAnds (m - s) (pfBlocks s live) :=
    QC14.PrunedLookup.plAndCount (2 ^ s * 1) rD (m - s) none rXh rW (pfWord s f) (pfBlocks s live)
  have e3 : (((pfHot rXl rD).reverse.map Step.inv).map Step.andCount).sum = 0 :=
    pfInv_ac _ fun st hst ↦ (pfHotK_mem rXl rD s st hst).2
  obtain ⟨hH, hHR⟩ := pfHreg_count PrimitiveGate.T (fun q ↦ by simp) rD
  simp only [pfLeafCirc, DynamicCircuit.count, hH, hHR]
  unfold pfT
  omega

theorem pfLeafCirc_count_TOFF {Var : Type} (v : Var) (m s live : ℕ) (f : ℕ → ℕ)
    (rXl : QRegister s n) (rXh rW : QRegister (m - s) n)
    (rD : QRegister (2 ^ s * 1) n) (ci : Wire n) :
    (pfLeafCirc v m s live f rXl rXh rW rD ci).count PrimitiveGate.TOFF = 0 := by
  obtain ⟨hH, hHR⟩ := pfHreg_count PrimitiveGate.TOFF (fun q ↦ by simp) rD
  simp only [pfLeafCirc, DynamicCircuit.count, hH, hHR, count_TOFF_compileList]

/-- Pins from the design: PREP erase at Reiher (m 16, s 8, live 61,504) and Li (17, 8, 101,568). -/
theorem pfT_reiher : pfT 16 8 61504 = 1988 := by decide
theorem pfT_li : pfT 17 8 101568 = 2616 := by decide

end QC14.PhaseLeaf
