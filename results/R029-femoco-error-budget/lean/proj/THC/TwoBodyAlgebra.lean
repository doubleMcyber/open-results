/-
Copyright 2026 QC14 contributors. Licensed under the Apache License, Version 2.0.
-/
module

public import THC.OneBodyRank
public import THC.PauliRows

/-!
# The THC two-body term as orbital-reflection pairs (QC14 milestone C, C2)

With `n = (1 - R)/2` for the orbital reflection `R = orbitalReflection N χ σ` and `ζ` symmetric,
`(1/2) Σ_{στμν} ζ_{μν} n_{μσ} n_{ντ}` is `oneBody(Σ_{μν} ζ_{μν} χ^μ χ^μᵀ) - (1/2) Σ ζ + (1/8) Σ ζ R R`
(the linear terms turn back into number operators). Rows of the two-body part are `a = 2μ + σ`
in `Fin (2M)`. Grouping ordered row pairs into unordered ones, with `R_a² = 1`, gives the
diagonal constant `(1/4) Σ_μ ζ_{μμ}` and `Σ_{a<b} (ζ_{ab}/8)(R_a R_b + R_b R_a)`.
-/

@[expose] public section

namespace QC14.TwoBodyAlgebra

open QuantumComputation QuantumComputation.Specs Matrix Finset
open QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution.OrbitalBridge
  (orbitalReflection)
open QC14.OneBodyRank
open scoped Matrix

/-- Two-body row `a = 2μ + σ`: the reflection of leaf `χ^μ` on spin `σ`. -/
noncomputable def twoRow {N M : ℕ} (thc : THCFactorization N M) (a : Fin (2 * M)) :
    Operator (2 ^ (2 * N)) :=
  orbitalReflection N (thc.chi ⟨a.val / 2, by omega⟩) ⟨a.val % 2, by omega⟩

/-- Core weight of a row pair: `ζ_{a/2, b/2}`. -/
noncomputable def zeta2 {N M : ℕ} (thc : THCFactorization N M) (a b : Fin (2 * M)) : ℝ :=
  thc.zeta ⟨a.val / 2, by omega⟩ ⟨b.val / 2, by omega⟩

/-! ### Row indexing `a = 2μ + σ` -/

private def rowEquiv (M : ℕ) : Fin M × Fin 2 ≃ Fin (2 * M) where
  toFun x := ⟨2 * x.1.val + x.2.val, by have := x.1.isLt; have := x.2.isLt; omega⟩
  invFun a := (⟨a.val / 2, by omega⟩, ⟨a.val % 2, by omega⟩)
  left_inv x := by
    obtain ⟨⟨μ, hμ⟩, ⟨σ, hσ⟩⟩ := x
    refine Prod.ext (Fin.ext ?_) (Fin.ext ?_)
    · show (2 * μ + σ) / 2 = μ
      omega
    · show (2 * μ + σ) % 2 = σ
      omega
  right_inv a := by
    obtain ⟨a, ha⟩ := a
    refine Fin.ext ?_
    show 2 * (a / 2) + a % 2 = a
    omega

private lemma rowEquiv_val (M : ℕ) (μ : Fin M) (σ : Fin 2) :
    (rowEquiv M (μ, σ)).val = 2 * μ.val + σ.val := rfl

private lemma sumRows {β : Type*} [AddCommMonoid β] (M : ℕ) (f : Fin (2 * M) → β) :
    ∑ a, f a = ∑ μ : Fin M, ∑ σ : Fin 2, f (rowEquiv M (μ, σ)) := by
  rw [← (rowEquiv M).sum_comp f, Fintype.sum_prod_type]

private lemma sum4_perm {β : Type*} [AddCommMonoid β] {M : ℕ}
    (g : Fin M → Fin 2 → Fin M → Fin 2 → β) :
    ∑ μ, ∑ σ, ∑ ν, ∑ τ, g μ σ ν τ = ∑ σ, ∑ τ, ∑ μ, ∑ ν, g μ σ ν τ := by
  calc ∑ μ, ∑ σ, ∑ ν, ∑ τ, g μ σ ν τ = ∑ σ, ∑ μ, ∑ ν, ∑ τ, g μ σ ν τ := Finset.sum_comm
    _ = ∑ σ, ∑ μ, ∑ τ, ∑ ν, g μ σ ν τ :=
        Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun μ _ => Finset.sum_comm
    _ = ∑ σ, ∑ τ, ∑ μ, ∑ ν, g μ σ ν τ := Finset.sum_congr rfl fun σ _ => Finset.sum_comm

/-- Number operator of row `a`, so that `twoRow a = 1 - 2 nRow a`. -/
private noncomputable def nRow {N M : ℕ} (thc : THCFactorization N M) (a : Fin (2 * M)) :
    Operator (2 ^ (2 * N)) :=
  orbitalNumberOp N (thc.chi ⟨a.val / 2, by omega⟩) ⟨a.val % 2, by omega⟩

private lemma twoRow_eq_nRow {N M : ℕ} (thc : THCFactorization N M) (a : Fin (2 * M)) :
    twoRow thc a = 1 - (2 : ℂ) • nRow thc a := rfl

private lemma nRow_eq {N M : ℕ} (thc : THCFactorization N M) (a : Fin (2 * M)) (μ : Fin M)
    (σ : Fin 2) (h : a.val = 2 * μ.val + σ.val) :
    nRow thc a = orbitalNumberOp N (thc.chi μ) σ := by
  have h1 : ∀ h : a.val / 2 < M, (⟨a.val / 2, h⟩ : Fin M) = μ :=
    fun _ => Fin.ext (show a.val / 2 = μ.val by omega)
  have h2 : ∀ h : a.val % 2 < 2, (⟨a.val % 2, h⟩ : Fin 2) = σ :=
    fun _ => Fin.ext (show a.val % 2 = σ.val by omega)
  unfold nRow
  rw [h1, h2]

private lemma zeta2_eq {N M : ℕ} (thc : THCFactorization N M) (a b : Fin (2 * M))
    (μ ν : Fin M) (ha : a.val / 2 = μ.val) (hb : b.val / 2 = ν.val) :
    zeta2 thc a b = thc.zeta μ ν := by
  have h1 : ∀ h : a.val / 2 < M, (⟨a.val / 2, h⟩ : Fin M) = μ := fun _ => Fin.ext ha
  have h2 : ∀ h : b.val / 2 < M, (⟨b.val / 2, h⟩ : Fin M) = ν := fun _ => Fin.ext hb
  unfold zeta2
  rw [h1, h2]

private lemma nRow_equiv {N M : ℕ} (thc : THCFactorization N M) (μ : Fin M) (σ : Fin 2) :
    nRow thc (rowEquiv M (μ, σ)) = orbitalNumberOp N (thc.chi μ) σ :=
  nRow_eq thc _ μ σ (rowEquiv_val M μ σ)

private lemma zeta2_equiv {N M : ℕ} (thc : THCFactorization N M) (μ ν : Fin M) (σ τ : Fin 2) :
    zeta2 thc (rowEquiv M (μ, σ)) (rowEquiv M (ν, τ)) = thc.zeta μ ν :=
  zeta2_eq thc _ _ μ ν (by rw [rowEquiv_val]; omega) (by rw [rowEquiv_val]; omega)

private lemma zeta2_symm {N M : ℕ} (thc : THCFactorization N M) (a b : Fin (2 * M)) :
    zeta2 thc a b = zeta2 thc b a := by
  unfold zeta2
  exact (thc.zeta_symm.apply _ _).symm

/-! ### Abstract algebra over a ring with a `ℂ`-algebra structure -/

private lemma center_abs {A : Type*} [Ring A] [Algebra ℂ A] {K : ℕ}
    (w : Fin K → Fin K → ℂ) (hw : ∀ i j, w i j = w j i) (n : Fin K → A) :
    (2 : ℂ)⁻¹ • ∑ i, ∑ j, w i j • (n i * n j) =
      (2 : ℂ)⁻¹ • ∑ i, ∑ j, w i j • n i - ((8 : ℂ)⁻¹ * ∑ i, ∑ j, w i j) • (1 : A) +
        (8 : ℂ)⁻¹ • ∑ i, ∑ j, w i j • ((1 - (2 : ℂ) • n i) * (1 - (2 : ℂ) • n j)) := by
  have hpt : ∀ (z : ℂ) (a b : A), z • (a * b) = (-(z / 4)) • (1 : A) + (z / 2) • a +
      (z / 2) • b + (z / 4) • ((1 - (2 : ℂ) • a) * (1 - (2 : ℂ) • b)) := by
    intro z a b
    simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
    module
  have hsym : ∑ i, ∑ j, w i j • n j = ∑ i, ∑ j, w i j • n i :=
    Finset.sum_comm.trans (Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun i _ => by rw [hw i j])
  have h1 : ∑ i, ∑ j, (-(w i j / 4)) • (1 : A) =
      (-((4 : ℂ)⁻¹ * ∑ i, ∑ j, w i j)) • (1 : A) := by
    simp only [neg_smul, Finset.sum_neg_distrib, Finset.mul_sum, Finset.sum_smul, div_eq_inv_mul]
  have h2 : ∑ i, ∑ j, (w i j / 2) • n i = (2 : ℂ)⁻¹ • ∑ i, ∑ j, w i j • n i := by
    simp only [Finset.smul_sum, smul_smul, div_eq_inv_mul]
  have h3 : ∑ i, ∑ j, (w i j / 2) • n j = (2 : ℂ)⁻¹ • ∑ i, ∑ j, w i j • n j := by
    simp only [Finset.smul_sum, smul_smul, div_eq_inv_mul]
  have h4 : ∑ i, ∑ j, (w i j / 4) • ((1 - (2 : ℂ) • n i) * (1 - (2 : ℂ) • n j)) =
      (4 : ℂ)⁻¹ • ∑ i, ∑ j, w i j • ((1 - (2 : ℂ) • n i) * (1 - (2 : ℂ) • n j)) := by
    simp only [Finset.smul_sum, smul_smul, div_eq_inv_mul]
  have e1 : ∑ i, ∑ j, w i j • (n i * n j) = ∑ i, ∑ j, ((-(w i j / 4)) • (1 : A) +
      (w i j / 2) • n i + (w i j / 2) • n j +
      (w i j / 4) • ((1 - (2 : ℂ) • n i) * (1 - (2 : ℂ) • n j))) :=
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hpt _ _ _
  rw [e1]
  simp only [Finset.sum_add_distrib, h1, h2, h3, h4, hsym]
  module

private lemma pairs_abs {A : Type*} [Ring A] [Algebra ℂ A] {K : ℕ}
    (w : Fin K → Fin K → ℂ) (hw : ∀ i j, w i j = w j i) (R : Fin K → A)
    (hsq : ∀ i, R i * R i = 1) :
    ∑ i, ∑ j, w i j • (R i * R j) =
      (∑ i, w i i) • (1 : A) +
        ∑ i, ∑ j, if i < j then w i j • (R i * R j + R j * R i) else 0 := by
  have hsplit : ∀ i j, w i j • (R i * R j) =
      (if i = j then w i i • (1 : A) else 0) + (if i < j then w i j • (R i * R j) else 0) +
        (if j < i then w i j • (R i * R j) else 0) := by
    intro i j
    rcases lt_trichotomy i j with h | h | h
    · simp [h, h.ne, not_lt.mpr h.le]
    · subst h
      simp [hsq]
    · simp [h, h.ne', not_lt.mpr h.le]
  have hD : (∑ i, ∑ j, if i = j then w i i • (1 : A) else 0) = (∑ i, w i i) • (1 : A) := by
    rw [Finset.sum_smul]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp
  have hV : (∑ i, ∑ j, if j < i then w i j • (R i * R j) else 0) =
      ∑ i, ∑ j, if i < j then w i j • (R j * R i) else 0 := by
    refine Finset.sum_comm.trans (Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun i _ => ?_)
    rw [hw i j]
  have hU : (∑ i, ∑ j, if i < j then w i j • (R i * R j + R j * R i) else 0) =
      (∑ i, ∑ j, if i < j then w i j • (R i * R j) else 0) +
        ∑ i, ∑ j, if i < j then w i j • (R j * R i) else 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs
    · rw [smul_add]
    · rw [add_zero]
  calc ∑ i, ∑ j, w i j • (R i * R j)
      = ∑ i, ∑ j, ((if i = j then w i i • (1 : A) else 0) +
          (if i < j then w i j • (R i * R j) else 0) +
          (if j < i then w i j • (R i * R j) else 0)) :=
        Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hsplit i j
    _ = (∑ i, ∑ j, if i = j then w i i • (1 : A) else 0) +
          (∑ i, ∑ j, if i < j then w i j • (R i * R j) else 0) +
          ∑ i, ∑ j, if j < i then w i j • (R i * R j) else 0 := by
        simp only [Finset.sum_add_distrib]
    _ = _ := by
        rw [hD, hV, hU]
        abel

/-! ### The four statements -/

/-- Centered form of the THC Hamiltonian. -/
theorem thcHamiltonian_centered {N M : ℕ} (thc : THCFactorization N M) :
    thcHamiltonian thc =
      oneBodyHamiltonian (thcShiftedOneBody thc) -
        ((2⁻¹ * ∑ μ, ∑ ν, thc.zeta μ ν : ℝ) : ℂ) • (1 : Operator (2 ^ (2 * N))) +
        (8 : ℂ)⁻¹ • ∑ a : Fin (2 * M), ∑ b : Fin (2 * M),
          (zeta2 thc a b : ℂ) • (twoRow thc a * twoRow thc b) := by
  have hw : ∀ a b : Fin (2 * M), (zeta2 thc a b : ℂ) = (zeta2 thc b a : ℂ) :=
    fun a b => congrArg (fun x : ℝ => (x : ℂ)) (zeta2_symm thc a b)
  have habs : (2 : ℂ)⁻¹ • ∑ a : Fin (2 * M), ∑ b : Fin (2 * M),
        (zeta2 thc a b : ℂ) • (nRow thc a * nRow thc b) =
      (2 : ℂ)⁻¹ • ∑ a : Fin (2 * M), ∑ b : Fin (2 * M), (zeta2 thc a b : ℂ) • nRow thc a -
        ((8 : ℂ)⁻¹ * ∑ a : Fin (2 * M), ∑ b : Fin (2 * M), (zeta2 thc a b : ℂ)) •
          (1 : Operator (2 ^ (2 * N))) +
        (8 : ℂ)⁻¹ • ∑ a : Fin (2 * M), ∑ b : Fin (2 * M), (zeta2 thc a b : ℂ) •
          ((1 - (2 : ℂ) • nRow thc a) * (1 - (2 : ℂ) • nRow thc b)) :=
    center_abs (fun a b => (zeta2 thc a b : ℂ)) hw (nRow thc)
  have hQ : ∑ a : Fin (2 * M), ∑ b : Fin (2 * M),
        (zeta2 thc a b : ℂ) • (nRow thc a * nRow thc b) =
      ∑ σ : Fin 2, ∑ τ : Fin 2, ∑ μ : Fin M, ∑ ν : Fin M, (thc.zeta μ ν : ℂ) •
        (orbitalNumberOp N (thc.chi μ) σ * orbitalNumberOp N (thc.chi ν) τ) := by
    simp only [sumRows, nRow_equiv, zeta2_equiv]
    exact sum4_perm (fun μ σ ν τ => (thc.zeta μ ν : ℂ) •
      (orbitalNumberOp N (thc.chi μ) σ * orbitalNumberOp N (thc.chi ν) τ))
  have hL : ∑ a : Fin (2 * M), ∑ b : Fin (2 * M), (zeta2 thc a b : ℂ) • nRow thc a =
      (2 : ℂ) • ∑ μ : Fin M, ∑ ν : Fin M,
        (thc.zeta μ ν : ℂ) • ∑ σ : Fin 2, orbitalNumberOp N (thc.chi μ) σ := by
    simp only [sumRows, nRow_equiv, zeta2_equiv, Fin.sum_univ_two, smul_add,
      Finset.sum_add_distrib]
    module
  have hW : ∑ a : Fin (2 * M), ∑ b : Fin (2 * M), (zeta2 thc a b : ℂ) =
      4 * ∑ μ : Fin M, ∑ ν : Fin M, (thc.zeta μ ν : ℂ) := by
    simp only [sumRows, zeta2_equiv, Fin.sum_univ_two, Finset.sum_add_distrib]
    ring
  have hOB : oneBodyHamiltonian (thcShiftedOneBody thc) = oneBodyHamiltonian thc.h1eMod +
      ∑ μ : Fin M, ∑ ν : Fin M,
        (thc.zeta μ ν : ℂ) • ∑ σ : Fin 2, orbitalNumberOp N (thc.chi μ) σ := by
    have hT : thcShiftedOneBody thc = thc.h1eMod +
        ∑ μ : Fin M, ∑ ν : Fin M, thc.zeta μ ν • vecMulVec (thc.chi μ) (thc.chi μ) := by
      ext p q
      simp only [thcShiftedOneBody, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply,
        Matrix.vecMulVec_apply, smul_eq_mul, mul_assoc]
    rw [hT, oneBodyHamiltonian_add]
    congr 1
    simp only [oneBodyHamiltonian_sum, oneBodyHamiltonian_smul, oneBodyHamiltonian_vecMulVec]
  unfold thcHamiltonian
  simp only [twoRow_eq_nRow]
  rw [hOB, ← hQ, habs, hL, hW]
  push_cast
  module

/-- Ordered row pairs grouped into unordered ones. -/
theorem twoBody_pairs {N M : ℕ} (thc : THCFactorization N M)
    (hsq : ∀ a, twoRow thc a * twoRow thc a = 1) :
    (8 : ℂ)⁻¹ • ∑ a : Fin (2 * M), ∑ b : Fin (2 * M),
        (zeta2 thc a b : ℂ) • (twoRow thc a * twoRow thc b) =
      ((4⁻¹ * ∑ μ, thc.zeta μ μ : ℝ) : ℂ) • (1 : Operator (2 ^ (2 * N))) +
        ∑ a : Fin (2 * M), ∑ b : Fin (2 * M),
          if a < b then ((zeta2 thc a b / 8 : ℝ) : ℂ) •
            (twoRow thc a * twoRow thc b + twoRow thc b * twoRow thc a) else 0 := by
  have hw : ∀ a b : Fin (2 * M), (zeta2 thc a b : ℂ) = (zeta2 thc b a : ℂ) :=
    fun a b => congrArg (fun x : ℝ => (x : ℂ)) (zeta2_symm thc a b)
  have habs : ∑ a : Fin (2 * M), ∑ b : Fin (2 * M),
        (zeta2 thc a b : ℂ) • (twoRow thc a * twoRow thc b) =
      (∑ a : Fin (2 * M), (zeta2 thc a a : ℂ)) • (1 : Operator (2 ^ (2 * N))) +
        ∑ a : Fin (2 * M), ∑ b : Fin (2 * M), if a < b then (zeta2 thc a b : ℂ) •
          (twoRow thc a * twoRow thc b + twoRow thc b * twoRow thc a) else 0 :=
    pairs_abs (fun a b => (zeta2 thc a b : ℂ)) hw (twoRow thc) hsq
  have hdiag : ∑ a : Fin (2 * M), (zeta2 thc a a : ℂ) = 2 * ∑ μ : Fin M, (thc.zeta μ μ : ℂ) := by
    simp only [sumRows, zeta2_equiv, Fin.sum_univ_two]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun μ _ => by ring
  have hite : (8 : ℂ)⁻¹ • ∑ a : Fin (2 * M), ∑ b : Fin (2 * M), (if a < b then
        (zeta2 thc a b : ℂ) • (twoRow thc a * twoRow thc b + twoRow thc b * twoRow thc a)
        else 0) =
      ∑ a : Fin (2 * M), ∑ b : Fin (2 * M), if a < b then ((zeta2 thc a b / 8 : ℝ) : ℂ) •
        (twoRow thc a * twoRow thc b + twoRow thc b * twoRow thc a) else 0 := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    split_ifs
    · rw [smul_smul]
      congr 1
      push_cast
      ring
    · simp
  have hc : (8 : ℂ)⁻¹ * ∑ a : Fin (2 * M), (zeta2 thc a a : ℂ) =
      ((4⁻¹ * ∑ μ, thc.zeta μ μ : ℝ) : ℂ) := by
    rw [hdiag]
    push_cast
    ring
  rw [habs, smul_add, smul_smul, hc, hite]

/-- The THC Hamiltonian as identity, one-body rows and symmetrized two-body row pairs, given a
rank decomposition of the shifted one-body matrix. -/
theorem thcHamiltonian_rows {N M L : ℕ} (thc : THCFactorization N M) (t : Fin L → ℝ)
    (u : Fin L → Fin N → ℝ)
    (hT : thcShiftedOneBody thc = ∑ ℓ, t ℓ • vecMulVec (u ℓ) (u ℓ))
    (hsq : ∀ a, twoRow thc a * twoRow thc a = 1) :
    thcHamiltonian thc =
      ((∑ ℓ, t ℓ - 2⁻¹ * ∑ μ, ∑ ν, thc.zeta μ ν + 4⁻¹ * ∑ μ, thc.zeta μ μ : ℝ) : ℂ) •
          (1 : Operator (2 ^ (2 * N))) -
        ∑ ℓ, ∑ σ : Fin 2, ((t ℓ / 2 : ℝ) : ℂ) • orbitalReflection N (u ℓ) σ +
        ∑ a : Fin (2 * M), ∑ b : Fin (2 * M),
          if a < b then ((zeta2 thc a b / 8 : ℝ) : ℂ) •
            (twoRow thc a * twoRow thc b + twoRow thc b * twoRow thc a) else 0 := by
  rw [thcHamiltonian_centered thc, twoBody_pairs thc hsq, hT,
    oneBodyHamiltonian_eq_reflections t u]
  push_cast
  module

/-- The THC Hamiltonian preserves every electron-number sector. -/
theorem thcHamiltonian_comm_sector {N M : ℕ} (thc : THCFactorization N M) (η : ℕ) :
    thcHamiltonian thc * electronSectorProjector (2 * N) η =
      electronSectorProjector (2 * N) η * thcHamiltonian thc := by
  have hn : ∀ (χ : Fin N → ℝ) (σ : Fin 2),
      Commute (orbitalNumberOp N χ σ) (electronSectorProjector (2 * N) η) := fun χ σ ↦
    QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution.OrbitalBridge.orbitalNumberOp_comm_electronSectorProjector
      N η χ σ
  have h1 : Commute (oneBodyHamiltonian thc.h1eMod) (electronSectorProjector (2 * N) η) :=
    oneBody_comm_sector _ η
  have h2 : Commute (thcHamiltonian thc) (electronSectorProjector (2 * N) η) := by
    unfold thcHamiltonian
    refine h1.add_left (Commute.smul_left (Commute.sum_left _ _ _ fun σ _ ↦
      Commute.sum_left _ _ _ fun τ _ ↦ Commute.sum_left _ _ _ fun μ _ ↦
        Commute.sum_left _ _ _ fun ν _ ↦
          Commute.smul_left ((hn _ _).mul_left (hn _ _)) _) _)
  exact h2

end QC14.TwoBodyAlgebra
