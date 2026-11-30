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

Modified 2026 (QC14 route A): copied from DeepMind lean-discoveries a88de8f, Outer8TwoRotWalk.lean
(section `GroverL1` up to `sum_abs_normSq_sub_of_injective`, and `sum_normSq_unitary_col0`),
names prefixed `li`, plus the `a = 0, b = 6, K = 58` column of the Li inner Grover
(unit U6 phase 2).
-/
module

public import THC.RouteA.Prep.Inner.UniformDefs

/-!
# Li inner PREP, phase 2: Grover column amplitudes (all `y`)
-/

@[expose] public section

noncomputable section

namespace QC14.RouteA.Prep.Inner

open QuantumComputationSpecs QuantumComputationSpecs.Algorithms
  QuantumComputationSpecs.Algorithms.P450GroundEnergy
  QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution
open QuantumComputation.Specs QuantumComputation.Specs.P450
open QC14.RouteA.Prep.OuterWeights.GroverUniform
open Operator QProg Matrix Real
open scoped Matrix BigOperators

theorem liVal_lt_two_pow_iff_bits_zero {n m : ℕ} (g : Fin (2 ^ n)) :
    g.val < 2 ^ m ↔ ∀ i : Fin n, m ≤ i.val → basisBits n g i = 0 := by
  constructor
  · intro hlt i hi
    have hpow : 2 ^ m ≤ 2 ^ i.val := Nat.pow_le_pow_right (by omega) hi
    have hdiv : g.val / 2 ^ i.val = 0 :=
      Nat.div_eq_zero_iff.mpr (Or.inr (lt_of_lt_of_le hlt hpow))
    rw [basisBits_eq_div_mod, hdiv]; norm_num
  · intro hzero
    suffices heq : g.val = g.val % 2 ^ m by
      rw [heq]; exact Nat.mod_lt g.val (by positivity)
    apply Nat.eq_of_testBit_eq; intro k
    rw [Nat.testBit_mod_two_pow]
    by_cases hkm : k < m
    · simp [hkm]
    · simp only [hkm, decide_false, Bool.false_and]
      by_cases hkn : k < n
      · have hz := hzero ⟨k, hkn⟩ (Nat.le_of_not_lt hkm)
        rw [basisBits_eq_testBit] at hz; dsimp only at hz
        cases htb : g.val.testBit k
        · rfl
        · rw [htb] at hz; simp at hz
      · exact Nat.testBit_lt_two_pow
          (lt_of_lt_of_le g.isLt (Nat.pow_le_pow_right (by omega) (by omega)))

theorem liUAGrover_mulVec_zero_of_ge (b : ℕ) (W : Unitary 2)
    (y : Fin (2 ^ (b + 1))) (hy : 2 ^ b ≤ y.val) :
    ((uAGroverUnitary b W).1 *ᵥ Pi.single 0 1) y =
      (((1 / √2 : ℝ) ^ b : ℝ) : ℂ) * W.1 1 0 := by
  let r := QRegister.singleton (⟨b, by omega⟩ : Wire (b + 1))
  have hb1 : basisBits (b + 1) y ⟨b, by omega⟩ = 1 := by
    rcases SelectSwapQROM.bit_cases (basisBits (b + 1) y ⟨b, by omega⟩) with h0 | h1
    · exfalso
      have hlt : y.val < 2 ^ b := (liVal_lt_two_pow_iff_bits_zero y).mpr fun i hi ↦ by
        have hid : i = ⟨b, by omega⟩ := Fin.ext (by have := i.isLt; dsimp; omega)
        rwa [hid]
      omega
    · exact h1
  have hr_ext : r.extractIndex y = 1 := by
    apply (basisBits 1).injective
    funext i; fin_cases i
    change basisBits 1 (r.extractIndex y) 0 = basisBits 1 1 0
    have hb11 : basisBits 1 1 0 = 1 := by decide
    rw [r.basisBits_extractIndex, hb11]; simpa [r] using hb1
  have hr0_lt : (r.replaceIndex y 0).val < 2 ^ b := by
    rw [liVal_lt_two_pow_iff_bits_zero]
    intro i hi
    have hid : i = r 0 := Fin.ext (by have := i.isLt; simp [r]; omega)
    rw [hid, r.basisBits_replaceIndex_apply]; decide
  have hr1_not_lt : ¬ (r.replaceIndex y 1).val < 2 ^ b := by
    rw [liVal_lt_two_pow_iff_bits_zero]
    intro h
    have hz := h (r 0) (by simp [r])
    rw [r.basisBits_replaceIndex_apply] at hz
    exact absurd hz (by decide)
  have hsum2 (f : Fin (2 ^ 1) → ℂ) : (∑ i : Fin (2 ^ 1), f i) = f 0 + f 1 :=
    Fin.sum_univ_two f
  simp only [uAGroverUnitary, Submonoid.coe_mul, ← Matrix.mulVec_mulVec, QRegister.embedUnitary_val]
  rw [r.embedMatrix_mulVec_apply, hsum2]
  change W.1 (r.extractIndex y) 0 *
      ((hadamardPrefix b (b + 1) (by omega)).eval.1 *ᵥ Pi.single 0 1) (r.replaceIndex y 0) +
    W.1 (r.extractIndex y) 1 *
      ((hadamardPrefix b (b + 1) (by omega)).eval.1 *ᵥ Pi.single 0 1) (r.replaceIndex y 1) = _
  rw [hadamardPrefix_mulVec_zero _ _ _ (r.replaceIndex y 0),
    hadamardPrefix_mulVec_zero _ _ _ (r.replaceIndex y 1),
    ite_eq_left hr0_lt, ite_eq_right hr1_not_lt, hr_ext, mul_zero, add_zero, mul_comm]

theorem liCard_filter_val_lt {d M : ℕ} (hM : M ≤ d) :
    (Finset.univ.filter (fun g : Fin d ↦ g.val < M)).card = M := by
  have heq : Finset.univ.filter (fun g : Fin d ↦ g.val < M) =
      (Finset.range M).attach.map
        ⟨fun x ↦ ⟨x.1, lt_of_lt_of_le (Finset.mem_range.mp x.2) hM⟩,
         fun x y h ↦ Subtype.ext (Fin.mk.inj h)⟩ := by
    ext g
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Finset.mem_attach]
    refine ⟨fun hg ↦ ⟨⟨g.val, Finset.mem_range.mpr hg⟩, rfl⟩, ?_⟩
    rintro ⟨⟨x, hx⟩, rfl⟩
    exact Finset.mem_range.mp hx
  rw [heq, Finset.card_map, Finset.card_attach, Finset.card_range]

theorem liBlock_extractIndex_val (a m : ℕ) (h : a + m ≤ a + m) (g : Fin (2 ^ (a + m))) :
    ((QRegister.block a m h).extractIndex g).val = g.val / 2 ^ a := by
  have hlt : g.val / 2 ^ a < 2 ^ m :=
    Nat.div_lt_of_lt_mul (by rw [← pow_add]; exact g.isLt)
  suffices hfin : (QRegister.block a m h).extractIndex g = ⟨g.val / 2 ^ a, hlt⟩ by
    exact congrArg Fin.val hfin
  apply (basisBits m).injective
  funext i
  rw [QRegister.basisBits_extractIndex, basisBits_eq_div_mod, basisBits_eq_div_mod,
    QRegister.block_apply_val]
  dsimp only
  rw [Nat.pow_add 2 a i.val, Nat.div_div_eq_div_mul]

theorem liGrover_good_prob_eq (b K : ℕ) (hK : K ≤ 2 ^ b) (W : Unitary 2) :
    (∑ y : Fin (2 ^ (b + 1)),
      if decide (y.val < K) then
        Complex.normSq (((uAGroverUnitary b W).1 *ᵥ Pi.single 0 1) y)
      else 0) =
    (K : ℝ) / (2 ^ b : ℝ) * Complex.normSq (W.1 0 0) := by
  have hterm :
      (∑ y : Fin (2 ^ (b + 1)),
        if decide (y.val < K) then
          Complex.normSq (((uAGroverUnitary b W).1 *ᵥ Pi.single 0 1) y)
        else 0) =
      ∑ y : Fin (2 ^ (b + 1)),
        if y.val < K then ((1 / √2 : ℝ) ^ b) ^ 2 * Complex.normSq (W.1 0 0) else 0 := by
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    by_cases hy : y.val < K
    · rw [decide_eq_true hy, ite_eq_left rfl, ite_eq_left hy,
        uAGroverUnitary_mulVec_zero_of_lt b W y (lt_of_lt_of_le hy hK),
        map_mul, Complex.normSq_ofReal, sq]
    · simp [hy]
  have hK_le : K ≤ 2 ^ (b + 1) := le_trans hK (Nat.pow_le_pow_right (by omega) (by omega))
  have hs2_sq : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hpow_sq : ((1 / √2 : ℝ) ^ b) ^ 2 = 1 / (2 ^ b : ℝ) := by
    rw [← pow_mul, mul_comm b 2, pow_mul, div_pow, one_pow, hs2_sq, _root_.one_div_pow]
  rw [hterm, Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero,
    liCard_filter_val_lt hK_le, nsmul_eq_mul, hpow_sq]
  ring

theorem liHadamardPrefix_tensor (a b : ℕ) :
    (hadamardPrefix a (a + (b + 1)) (by omega)).eval.1 *ᵥ Pi.single 0 1 =
      (QRegister.block a (b + 1) (by omega)).tensorState (Pi.single 0 1)
        (fun _ ↦ (((1 / √2 : ℝ) ^ a : ℝ) : ℂ)) := by
  let rG : QRegister (b + 1) (a + (b + 1)) := QRegister.block a (b + 1) (by omega)
  funext x
  rw [hadamardPrefix_mulVec_zero]
  simp only [QRegister.tensorState, Pi.single_apply]
  have hzero : rG.extractIndex x = 0 ↔ x.val < 2 ^ a := by
    rw [Fin.ext_iff, liBlock_extractIndex_val a (b + 1) _ x, Fin.val_zero, Nat.div_eq_zero_iff]
    have h2a : 0 < 2 ^ a := by positivity
    omega
  by_cases hx : x.val < 2 ^ a
  · rw [ite_eq_left hx, ite_eq_left (hzero.mpr hx), one_mul]
  · rw [ite_eq_right hx, ite_eq_right (mt hzero.mp hx), zero_mul]

theorem liPrepGrover_mulVec_zero_of_mid (a b K : ℕ) (hK : K ≤ 2 ^ b) (W : Unitary 2)
    (g : Fin (2 ^ (a + (b + 1)))) (hlo : 2 ^ a * K ≤ g.val) (hhi : g.val < 2 ^ (a + b)) :
    let p : ℝ := (K : ℝ) / (2 ^ b : ℝ) * Complex.normSq (W.1 0 0)
    ((prepGroverUnitary a b K W).1 *ᵥ Pi.single 0 1) g =
      ((1 - 4 * p : ℝ) : ℂ) * (((1 / √2 : ℝ) ^ (a + b) : ℝ) : ℂ) * W.1 0 0 := by
  intro p
  have : NeZero (2 ^ (b + 1)) := ⟨Nat.pos_iff_ne_zero.mp (by positivity)⟩
  let rG : QRegister (b + 1) (a + (b + 1)) := QRegister.block a (b + 1) (by omega)
  have h2a : 0 < 2 ^ a := by positivity
  have hdiv_ge : K ≤ (rG.extractIndex g).val := by
    rw [liBlock_extractIndex_val a (b + 1) _ g]
    exact (Nat.le_div_iff_mul_le h2a).mpr (by simpa [mul_comm] using hlo)
  have hdiv_lt : (rG.extractIndex g).val < 2 ^ b := by
    rw [liBlock_extractIndex_val a (b + 1) _ g]
    exact Nat.div_lt_of_lt_mul (by rwa [← pow_add])
  have hnot_lt : ¬ (rG.extractIndex g).val < K := not_lt.mpr hdiv_ge
  simp only [prepGroverUnitary, Submonoid.coe_mul, ← Matrix.mulVec_mulVec,
    QRegister.embedUnitary_val]
  rw [liHadamardPrefix_tensor a b, rG.embedMatrix_mulVec_tensorState]
  simp only [QRegister.tensorState]
  rw [groverStepUnitary, groverStepGen_mulVec_single_zero, liGrover_good_prob_eq b K hK W]
  simp only [decide_eq_false hnot_lt, Bool.false_eq_true, ↓reduceIte,
    uAGroverUnitary_mulVec_zero_of_lt b W (rG.extractIndex g) hdiv_lt]
  have hpow_ab : (((1 / √2 : ℝ) ^ (a + b) : ℝ) : ℂ) =
      (((1 / √2 : ℝ) ^ a : ℝ) : ℂ) * (((1 / √2 : ℝ) ^ b : ℝ) : ℂ) := by
    rw [pow_add, Complex.ofReal_mul]
  dsimp only [p]; rw [hpow_ab]; ring

theorem liPrepGrover_mulVec_zero_of_ge (a b K : ℕ) (hK : K ≤ 2 ^ b) (W : Unitary 2)
    (g : Fin (2 ^ (a + (b + 1)))) (hge : 2 ^ (a + b) ≤ g.val) :
    let p : ℝ := (K : ℝ) / (2 ^ b : ℝ) * Complex.normSq (W.1 0 0)
    ((prepGroverUnitary a b K W).1 *ᵥ Pi.single 0 1) g =
      ((1 - 4 * p : ℝ) : ℂ) * (((1 / √2 : ℝ) ^ (a + b) : ℝ) : ℂ) * W.1 1 0 := by
  intro p
  have : NeZero (2 ^ (b + 1)) := ⟨Nat.pos_iff_ne_zero.mp (by positivity)⟩
  let rG : QRegister (b + 1) (a + (b + 1)) := QRegister.block a (b + 1) (by omega)
  have h2a : 0 < 2 ^ a := by positivity
  have hdiv_ge : 2 ^ b ≤ (rG.extractIndex g).val := by
    rw [liBlock_extractIndex_val a (b + 1) _ g]
    exact (Nat.le_div_iff_mul_le h2a).mpr (by rw [← pow_add]; simpa [add_comm] using hge)
  have hnot_lt : ¬ (rG.extractIndex g).val < K := not_lt.mpr (le_trans hK hdiv_ge)
  simp only [prepGroverUnitary, Submonoid.coe_mul, ← Matrix.mulVec_mulVec,
    QRegister.embedUnitary_val]
  rw [liHadamardPrefix_tensor a b, rG.embedMatrix_mulVec_tensorState]
  simp only [QRegister.tensorState]
  rw [groverStepUnitary, groverStepGen_mulVec_single_zero, liGrover_good_prob_eq b K hK W]
  simp only [decide_eq_false hnot_lt, Bool.false_eq_true, ↓reduceIte,
    liUAGrover_mulVec_zero_of_ge b W (rG.extractIndex g) hdiv_ge]
  have hpow_ab : (((1 / √2 : ℝ) ^ (a + b) : ℝ) : ℂ) =
      (((1 / √2 : ℝ) ^ a : ℝ) : ℂ) * (((1 / √2 : ℝ) ^ b : ℝ) : ℂ) := by
    rw [pow_add, Complex.ofReal_mul]
  dsimp only [p]; rw [hpow_ab]; ring

theorem liUnitary2_normSq_col0_sum (W : Unitary 2) :
    Complex.normSq (W.1 0 0) + Complex.normSq (W.1 1 0) = 1 := by
  have hcol : (W.1ᴴ * W.1) 0 0 = 1 := by
    have h1 : W.1ᴴ * W.1 = 1 := by rw [← Matrix.star_eq_conjTranspose]; exact W.2.1
    rw [h1]; rfl
  have hre := congrArg Complex.re hcol
  simpa only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply, RCLike.star_def,
    mul_comm (starRingEnd ℂ _) _, Complex.mul_conj, Complex.add_re, Complex.ofReal_re,
    Complex.one_re] using hre


theorem liSum_abs_normSq_sub_of_injective {ι β : Type*} [Fintype ι] [Fintype β] [DecidableEq β]
    (idx : ι → β) (hidx : Function.Injective idx)
    (a₁ a₂ : ι → ℂ) (v₁ v₂ : β → ℂ)
    (hv₁ : ∀ b, v₁ b = ∑ t : ι, if idx t = b then a₁ t else 0)
    (hv₂ : ∀ b, v₂ b = ∑ t : ι, if idx t = b then a₂ t else 0) :
    (∑ b : β, |Complex.normSq (v₁ b) - Complex.normSq (v₂ b)|) =
      ∑ t : ι, |Complex.normSq (a₁ t) - Complex.normSq (a₂ t)| := by
  have hpt (b : β) :
      |Complex.normSq (v₁ b) - Complex.normSq (v₂ b)| =
        ∑ t : ι, if idx t = b then |Complex.normSq (a₁ t) - Complex.normSq (a₂ t)| else 0 := by
    rw [hv₁ b, hv₂ b]
    by_cases hex : ∃ t₀ : ι, idx t₀ = b
    · obtain ⟨t₀, ht₀⟩ := hex
      have hs1 : (∑ t : ι, if idx t = b then a₁ t else 0) = a₁ t₀ := by
        rw [Finset.sum_eq_single t₀]
        · simp [ht₀]
        · intro t _ hne; exact ite_eq_right fun h ↦ hne (hidx (h.trans ht₀.symm))
        · intro h; exact (h (Finset.mem_univ t₀)).elim
      have hs2 : (∑ t : ι, if idx t = b then a₂ t else 0) = a₂ t₀ := by
        rw [Finset.sum_eq_single t₀]
        · simp [ht₀]
        · intro t _ hne; exact ite_eq_right fun h ↦ hne (hidx (h.trans ht₀.symm))
        · intro h; exact (h (Finset.mem_univ t₀)).elim
      have hsr : (∑ t : ι,
          if idx t = b then |Complex.normSq (a₁ t) - Complex.normSq (a₂ t)| else 0) =
          |Complex.normSq (a₁ t₀) - Complex.normSq (a₂ t₀)| := by
        rw [Finset.sum_eq_single t₀]
        · simp [ht₀]
        · intro t _ hne; exact ite_eq_right fun h ↦ hne (hidx (h.trans ht₀.symm))
        · intro h; exact (h (Finset.mem_univ t₀)).elim
      rw [hs1, hs2, hsr]
    · have hall : ∀ t : ι, idx t ≠ b := fun t h ↦ hex ⟨t, h⟩
      simp [hall]
  simp_rw [hpt]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  simp


theorem liSum_normSq_unitary_col0 {d : ℕ} [NeZero d] (U : Unitary d) :
    (∑ o : Fin d, Complex.normSq (U.1 o 0)) = 1 := by
  have h : (U.1ᴴ * U.1) 0 0 = 1 := by
    have h1 : U.1ᴴ * U.1 = 1 := by rw [← Matrix.star_eq_conjTranspose]; exact U.2.1
    rw [h1, Matrix.one_apply_eq]
  have hre := congrArg Complex.re h
  simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, RCLike.star_def,
    mul_comm (starRingEnd ℂ _) _, Complex.mul_conj, Complex.re_sum, Complex.ofReal_re,
    Complex.one_re] using hre

/-- `|u_y|²` of the Li inner Grover column (`a = 0`, `b = 6`, `K = 58`), `q = |W₀₀|²`. -/
noncomputable def liGroverNsq (q : ℝ) (y : ℕ) : ℝ :=
  if y < 58 then (3 - 4 * (29 / 32 * q)) ^ 2 * q / 64
  else if y < 64 then (1 - 4 * (29 / 32 * q)) ^ 2 * q / 64
  else (1 - 4 * (29 / 32 * q)) ^ 2 * (1 - q) / 64

theorem liPrepGrover_normSq (W : Unitary 2) (y : Fin (2 ^ 7)) :
    Complex.normSq ((prepGroverUnitary 0 6 58 W).1 y 0) =
      liGroverNsq (Complex.normSq (W.1 0 0)) y.val := by
  have hcol : (prepGroverUnitary 0 6 58 W).1 y 0 =
      ((prepGroverUnitary 0 6 58 W).1 *ᵥ Pi.single 0 1) y := by
    rw [Matrix.mulVec_single_one, Matrix.col_apply]
  have hs : (1 / √2 : ℝ) ^ (0 + 6) * (1 / √2 : ℝ) ^ (0 + 6) = 1 / 64 := by
    have h2 : (1 / √2 : ℝ) ^ 2 = 1 / 2 := by
      rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
    calc (1 / √2 : ℝ) ^ (0 + 6) * (1 / √2 : ℝ) ^ (0 + 6) = ((1 / √2 : ℝ) ^ 2) ^ 6 := by ring
      _ = 1 / 64 := by rw [h2]; norm_num
  have key : ∀ (c : ℝ) (z : ℂ), Complex.normSq (((c : ℝ) : ℂ) *
      (((1 / √2 : ℝ) ^ (0 + 6) : ℝ) : ℂ) * z) = c ^ 2 * Complex.normSq z / 64 := by
    intro c z
    rw [Complex.normSq_mul, Complex.normSq_mul, Complex.normSq_ofReal, Complex.normSq_ofReal,
      mul_assoc c c, hs]
    ring
  have hp : ((58 : ℕ) : ℝ) / (2 ^ 6 : ℝ) = 29 / 32 := by norm_num
  have hK : (58 : ℕ) ≤ 2 ^ 6 := by norm_num
  have hW := liUnitary2_normSq_col0_sum W
  rw [hcol]
  unfold liGroverNsq
  by_cases h1 : y.val < 58
  · rw [if_pos h1, prepGroverUnitary_mulVec_zero_of_lt 0 6 58 hK W y
      (by rw [show (2 : ℕ) ^ 0 * 58 = 58 by norm_num]; exact h1), prepGoodAmp]
    try dsimp only
    rw [key, hp]
  · rw [if_neg h1]
    by_cases h2 : y.val < 64
    · rw [if_pos h2]
      have hm := liPrepGrover_mulVec_zero_of_mid 0 6 58 hK W y
        (by rw [show (2 : ℕ) ^ 0 * 58 = 58 by norm_num]; omega)
        (by rw [show (2 : ℕ) ^ (0 + 6) = 64 by norm_num]; exact h2)
      try dsimp only at hm
      rw [hm, key, hp]
    · rw [if_neg h2]
      have hm := liPrepGrover_mulVec_zero_of_ge 0 6 58 hK W y
        (by rw [show (2 : ℕ) ^ (0 + 6) = 64 by norm_num]; omega)
      try dsimp only at hm
      rw [hm, key, hp, show Complex.normSq (W.1 1 0) = 1 - Complex.normSq (W.1 0 0) by linarith]

/-- The Grover column has the ideal profile `1/58` on `y < 58` when `|W₀₀|² = 8/29`. -/
theorem liGroverNsq_ideal (y : ℕ) :
    liGroverNsq (8 / 29) y = if y < 58 then 1 / 58 else 0 := by
  unfold liGroverNsq
  split_ifs <;> norm_num

/-- The `L¹` distance of the Grover column profile to the ideal one. -/
theorem liGroverNsq_L1 (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    58 * |(3 - 4 * (29 / 32 * q)) ^ 2 * q / 64 - 1 / 58| +
      6 * |(1 - 4 * (29 / 32 * q)) ^ 2 * q / 64 - 0| +
      64 * |(1 - 4 * (29 / 32 * q)) ^ 2 * (1 - q) / 64 - 0| =
    2 * (1 - 29 / 32 * q) * (1 - 4 * (29 / 32 * q)) ^ 2 := by
  set p : ℝ := 29 / 32 * q with hpdef
  have hq : q = 32 / 29 * p := by rw [hpdef]; ring
  have hp1 : p ≤ 29 / 32 := by rw [hpdef]; linarith
  have hA : (3 - 4 * p) ^ 2 * q / 64 - 1 / 58 = -((1 - p) * (1 - 4 * p) ^ 2 / 58) := by
    rw [hq]; ring
  have hB : 0 ≤ (1 - p) * (1 - 4 * p) ^ 2 :=
    mul_nonneg (by linarith) (sq_nonneg _)
  rw [hA, sub_zero, sub_zero, abs_neg, abs_of_nonneg (div_nonneg hB (by norm_num)),
    abs_of_nonneg (div_nonneg (mul_nonneg (sq_nonneg _) hq0) (by norm_num) :
      (0 : ℝ) ≤ (1 - 4 * p) ^ 2 * q / 64),
    abs_of_nonneg (div_nonneg (mul_nonneg (sq_nonneg _) (by linarith)) (by norm_num) :
      (0 : ℝ) ≤ (1 - 4 * p) ^ 2 * (1 - q) / 64)]
  rw [hq]; ring

end QC14.RouteA.Prep.Inner

end

end
