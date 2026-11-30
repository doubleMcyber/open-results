/-
Copyright 2026 doubleMcyber. Licensed under the Apache License, Version 2.0.
-/
module

public import QuantumComputationSpecs.Primitives.THCFactorization
public import THC.Core.SpectrumAmp
public import THC.E8.Variational
public import THC.E8.DetFormula
public import THC.E8.FermionLift

/-!
# Route A step 8, generic part: rotated-determinant upper bounds for `thcHamiltonian` (QC14 P8)

FROZEN STATEMENTS (2026-11-27). The statements were fixed before the proofs were written; helper lemmas may be added above the frozen theorems.

A single Slater determinant in orbitals rotated by an exactly orthogonal `Q` (a product of rational Pythagorean Givens
rotations) is a normalized state of the electron sector whose `thcHamiltonian` energy is the closed formula
`rotDetEnergy`; with the variational bridge it bounds the sector ground energy from above. Fermionic lift and the
determinant formula follow DeepMind's P450 proofs (`../qc_common/lean-discoveries`, discoveries a88de8f,
`Solution/TightGapDeep63Base.lean`, Apache 2.0), which are proved for `N = 58` and copied here generically with
attribution. The Li instance (step-0 data, certificate, kernel check) is planned in
`E8Skel.lean`.
-/

@[expose] public section

namespace QC14.E8Generic

open QuantumComputation.Specs Matrix
open scoped Matrix

local instance (priority := 100000) instNeZeroTwoPowE8G (k : ℕ) : NeZero (2 ^ k) :=
  ⟨Nat.pos_iff_ne_zero.mp (Nat.two_pow_pos k)⟩

/-! ## Generic part (any `N`, `M`) -/

/-- Pythagorean Givens rotation on rows/columns `i ≠ j` with rational parameter `t`:
`c = (1 - t²)/(1 + t²)`, `s = 2t/(1 + t²)`, so `c² + s² = 1` exactly. -/
noncomputable def pyGivens (N : ℕ) (i j : Fin N) (t : ℚ) : Matrix (Fin N) (Fin N) ℝ :=
  let c : ℝ := ((1 - t ^ 2) / (1 + t ^ 2) : ℚ)
  let s : ℝ := ((2 * t) / (1 + t ^ 2) : ℚ)
  fun p q ↦
    if p = i ∧ q = i then c else if p = j ∧ q = j then c
    else if p = i ∧ q = j then -s else if p = j ∧ q = i then s
    else if p = q then 1 else 0

/-- Product of a list of Pythagorean Givens rotations (left to right). -/
noncomputable def pyGivensProd (N : ℕ) : List (Fin N × Fin N × ℚ) → Matrix (Fin N) (Fin N) ℝ
  | [] => 1
  | (i, j, t) :: gs => pyGivens N i j t * pyGivensProd N gs

/-- Real rotation matrix with entries `c`, `s` in the plane `(i, j)` (helper). -/
noncomputable def rotMatE8 (N : ℕ) (i j : Fin N) (c s : ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  fun p q ↦
    if p = i ∧ q = i then c else if p = j ∧ q = j then c
    else if p = i ∧ q = j then -s else if p = j ∧ q = i then s
    else if p = q then 1 else 0

lemma rotMatE8_apply_eq (N : ℕ) (i j : Fin N) (hij : i ≠ j) (c s : ℝ) (r p : Fin N) :
    rotMatE8 N i j c s r p =
      (if r = i then (if p = i then c else if p = j then -s else 0) else 0) +
      (if r = j then (if p = i then s else if p = j then c else 0) else 0) +
      (if r = p then (if p = i ∨ p = j then 0 else 1) else 0) := by
  unfold rotMatE8
  by_cases hri : r = i <;> by_cases hrj : r = j <;> by_cases hpi : p = i <;>
    by_cases hpj : p = j <;> subst_vars <;> simp_all [eq_comm]

lemma rotMatE8_orthogonal (N : ℕ) (i j : Fin N) (hij : i ≠ j) (c s : ℝ)
    (hcs : c ^ 2 + s ^ 2 = 1) : (rotMatE8 N i j c s)ᵀ * rotMatE8 N i j c s = 1 := by
  ext p q
  simp only [mul_apply, transpose_apply, rotMatE8_apply_eq N i j hij, add_mul, mul_add,
    Finset.sum_add_distrib, ite_mul, mul_ite, zero_mul, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, one_apply]
  by_cases hpi : p = i <;> by_cases hpj : p = j <;> by_cases hqi : q = i <;>
    by_cases hqj : q = j <;> subst_vars <;> simp_all [eq_comm] <;> nlinarith [hcs]

lemma pyGivens_eq_rotMatE8 (N : ℕ) (i j : Fin N) (t : ℚ) :
    pyGivens N i j t =
      rotMatE8 N i j (((1 - t ^ 2) / (1 + t ^ 2) : ℚ) : ℝ) (((2 * t) / (1 + t ^ 2) : ℚ) : ℝ) :=
  rfl

lemma pyGivens_orthogonal (N : ℕ) (i j : Fin N) (t : ℚ) (hij : i ≠ j) :
    (pyGivens N i j t)ᵀ * pyGivens N i j t = 1 := by
  rw [pyGivens_eq_rotMatE8]
  refine rotMatE8_orthogonal N i j hij _ _ ?_
  have hd : (1 + t ^ 2 : ℚ) ≠ 0 := by positivity
  have hq : ((1 - t ^ 2) / (1 + t ^ 2)) ^ 2 + ((2 * t) / (1 + t ^ 2)) ^ 2 = (1 : ℚ) := by
    field_simp
    ring
  exact_mod_cast hq

/-- Exact orthogonality of the rational Givens product (replaces DeepMind's Cayley certificate). -/
theorem pyGivensProd_orthogonal (N : ℕ) (gs : List (Fin N × Fin N × ℚ))
    (hne : ∀ g ∈ gs, g.1 ≠ g.2.1) :
    (pyGivensProd N gs)ᵀ * pyGivensProd N gs = 1 := by
  induction gs with
  | nil => simp [pyGivensProd]
  | cons g gs ih =>
    obtain ⟨i, j, t⟩ := g
    have hG := pyGivens_orthogonal N i j t (hne _ List.mem_cons_self)
    have hP := ih fun g hg ↦ hne g (List.mem_cons_of_mem _ hg)
    simp only [pyGivensProd]
    rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (pyGivens N i j t)ᵀ, hG,
      Matrix.one_mul, hP]

/-- Energy of the determinant occupying orbitals `occ 0` (alpha) and `occ 1` (beta) of the rotated
basis `Q`, i.e. columns of `Q`:
`Σ_σ Σ_{p ∈ occ σ} (Qᵀ h' Q)_pp + ½ Σ_{σ,τ} Σ_{μ,ν} ζ_μν (n_μσ n_ντ + [σ = τ] x_μνσ)` with
`u_μ = Qᵀ χ^μ`, `n_μσ = Σ_{p ∈ occ σ} u_μp²`,
`x_μνσ = (Σ_{p ∈ occ σ} u_μp u_νp) (Σ_{q ∉ occ σ} u_μq u_νq)`. -/
noncomputable def rotDetEnergy {N M : ℕ} (thc : THCFactorization N M) (Q : Matrix (Fin N) (Fin N) ℝ)
    (occ : Fin 2 → Finset (Fin N)) : ℝ :=
  let u : Fin M → Fin N → ℝ := fun μ ↦ Qᵀ *ᵥ thc.chi μ
  let h := Qᵀ * thc.h1eMod * Q
  let n : Fin M → Fin 2 → ℝ := fun μ σ ↦ ∑ p ∈ occ σ, u μ p ^ 2
  let x : Fin M → Fin M → Fin 2 → ℝ := fun μ ν σ ↦
    (∑ p ∈ occ σ, u μ p * u ν p) * (∑ q ∈ (occ σ)ᶜ, u μ q * u ν q)
  (∑ σ : Fin 2, ∑ p ∈ occ σ, h p p) +
    (1 / 2 : ℝ) * ∑ σ : Fin 2, ∑ τ : Fin 2, ∑ μ : Fin M, ∑ ν : Fin M,
      thc.zeta μ ν * (n μ σ * n ν τ + if σ = τ then x μ ν σ else 0)

/-- Rotated determinant expectation (generic): the fermionic lift `U` of `Q` applied to the basis
determinant of `occ` is a normalized state in the `|occ 0| + |occ 1|` sector with energy
`rotDetEnergy`. Sources: DeepMind `exists_fermionic_lift_of_orthogonal` (generic `N`, private) and
`re_thcHamiltonian_detVec_gen` (generic determinant formula). -/
theorem exists_state_rotDetEnergy {N M : ℕ} (thc : THCFactorization N M)
    (Q : Matrix (Fin N) (Fin N) ℝ) (hQ : Qᵀ * Q = 1) (occ : Fin 2 → Finset (Fin N)) :
    ∃ ψ : Fin (2 ^ (2 * N)) → ℂ,
      electronSectorProjector (2 * N) ((occ 0).card + (occ 1).card) *ᵥ ψ = ψ ∧
      ∑ i, Complex.normSq (ψ i) = 1 ∧
      (star ψ ⬝ᵥ (thcHamiltonian thc *ᵥ ψ)).re = rotDetEnergy thc Q occ := by
  classical
  let b : Fin (2 * N) → Bool := fun w ↦
    decide (∃ p : Fin N, ∃ σ : Fin 2, spinOrbital N p σ = w ∧ p ∈ occ σ)
  have hb : ∀ (p : Fin N) (σ : Fin 2), b (spinOrbital N p σ) = decide (p ∈ occ σ) := by
    intro p σ
    simp only [b, decide_eq_decide]
    constructor
    · rintro ⟨p', σ', h, hp⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (QC14.E8.spinOrbital_pair_injective h)
      exact hp
    · intro h
      exact ⟨p, σ, rfl, h⟩
  have hbij : Function.Bijective (fun ps : Fin N × Fin 2 ↦ spinOrbital N ps.1 ps.2) :=
    (Fintype.bijective_iff_injective_and_card _).mpr
      ⟨QC14.E8.spinOrbital_pair_injective, by simp [Fintype.card_prod, mul_comm]⟩
  have hwt : (∑ w : Fin (2 * N), if b w then 1 else 0) = (occ 0).card + (occ 1).card := by
    rw [← Fintype.sum_bijective _ hbij (fun ps : Fin N × Fin 2 ↦ if ps.1 ∈ occ ps.2 then 1 else 0)
      (fun w ↦ if b w then 1 else 0) (fun ps ↦ by simp [hb])]
    rw [Fintype.sum_prod_type, Finset.sum_comm, Fin.sum_univ_two]
    simp
  have hsec := QC14.E8.electronSectorProjector_mulVec_detVec b hwt
  obtain ⟨ψ, hP, hN, hE⟩ := QC14.E8.exists_state_of_rotThcGen thc Q hQ _ (QC14.E8.detVec b) hsec
    (QC14.E8.detVec_normSq_sum b)
  refine ⟨ψ, hP, hN, ?_⟩
  rw [hE, QC14.E8.re_thcHamiltonian_detVec_any]
  have hocc : ∀ (σ : Fin 2) (u v : Fin N → ℝ),
      QC14.E8.occDot b σ u v = ∑ p ∈ occ σ, u p * v p := by
    intro σ u v
    simp only [QC14.E8.occDot, hb, decide_eq_true_eq]
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  have hvirt : ∀ (σ : Fin 2) (u v : Fin N → ℝ),
      QC14.E8.virtDot b σ u v = ∑ p ∈ (occ σ)ᶜ, u p * v p := by
    intro σ u v
    simp only [QC14.E8.virtDot, hb]
    rw [← Finset.sum_filter]
    congr 1
    ext p
    simp
  have hdiag : ∀ (σ : Fin 2) (A : Matrix (Fin N) (Fin N) ℝ),
      (∑ p : Fin N, if b (spinOrbital N p σ) then A p p else 0) = ∑ p ∈ occ σ, A p p := by
    intro σ A
    simp only [hb, decide_eq_true_eq]
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  simp only [hocc, hvirt, hdiag, rotDetEnergy, QC14.E8.rotThcGen, sq, one_div]

/-- Variational bridge (generic): a normalized sector state with energy at most `e` gives a sector
eigenvector with eigenvalue at most `e`. Source: DeepMind `exists_eigen_of_variational` plus
Hermiticity and sector commutation of `thcHamiltonian` (Parts 1 and 2, about 320 lines). -/
theorem exists_eigen_of_state {N M : ℕ} (thc : THCFactorization N M) (η : ℕ) (e : ℝ)
    (ψ : Fin (2 ^ (2 * N)) → ℂ) (hψP : electronSectorProjector (2 * N) η *ᵥ ψ = ψ)
    (hψ1 : ∑ i, Complex.normSq (ψ i) = 1) (hE : (star ψ ⬝ᵥ (thcHamiltonian thc *ᵥ ψ)).re ≤ e) :
    ∃ (E₀ : ℝ) (φ₀ : Fin (2 ^ (2 * N)) → ℂ),
      thcHamiltonian thc *ᵥ φ₀ = (E₀ : ℂ) • φ₀ ∧
        electronSectorProjector (2 * N) η *ᵥ φ₀ = φ₀ ∧ φ₀ ≠ 0 ∧ E₀ ≤ e := by
  obtain ⟨E₀, φ₀, h1, h2, h3, _, h5⟩ := QC14.E8.exists_eigen_of_variational
    (QC14.E8.thcHamiltonian_isHermitian thc) (QC14.E8.electronSectorProjector_isHermitian _ _)
    (QC14.E8.electronSectorProjector_mul_self _ _)
    (QC14.E8.thcHamiltonian_comm_electronSectorProjector thc η) hψP hψ1 hE
  exact ⟨E₀, φ₀, h1, h2, h3, h5⟩

end QC14.E8Generic
