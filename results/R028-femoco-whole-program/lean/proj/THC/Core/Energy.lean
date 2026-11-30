/-
Copyright 2026 doubleMcyber. Licensed under the Apache License, Version 2.0.
-/
module

public import QuantumComputationSpecs.Primitives.THCFactorization
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import THC.RouteA.Engine.JordanWignerOrbitalAlgebra

/-!
# P5 T3(b) and T3(d): phase-estimation resolution and the THC factorization error

FROZEN STATEMENTS (2026-11-26). The statements were fixed before the proofs were written.

(b) The spec charges `qpeWalkSteps α ε = ⌈π α / (2 ε)⌉` walk steps. A walk eigenphase `φ = ± arccos((E - c)/α)`
(proved for the accepted encoding in `QC14.CoreWalk.thc_walk_eigen`) estimated to within `π / (2 S)`, with
`S = qpeWalkSteps α ε`, gives the energy `c + α cos φ_est` to within `ε`. This is the resolution relation behind
the step count; the success probability of a particular phase-estimation circuit is not part of it.

(d) The THC factorization error as a hypothesis: a Hermitian `Htrue` that agrees with the THC Hamiltonian on
the `η`-electron sector to spectral norm `εTHC` (the spec's own `AgreesOnElectronSector`). Then every sector
eigenvalue of the THC Hamiltonian lies within `εTHC` of a sector eigenvalue of `Htrue`, and the energy
estimate of (b) is within `ε + εTHC` of a sector eigenvalue of `Htrue`.
-/

@[expose] public section

namespace QC14.CoreEnergy

open QuantumComputation QuantumComputation.Specs Matrix Operator
open scoped Matrix Real

/-- `S = qpeWalkSteps α ε` is positive for positive `α`, `ε`. -/
theorem qpeWalkSteps_pos {α ε : ℝ} (hα : 0 < α) (hε : 0 < ε) : 0 < qpeWalkSteps α ε := by
  unfold qpeWalkSteps
  exact Nat.ceil_pos.mpr (div_pos (mul_pos Real.pi_pos hα) (by positivity))

/-- (b) Phase resolution `π / (2 S)` is energy resolution `ε`. -/
theorem qpe_resolution {α ε : ℝ} (hα : 0 < α) (hε : 0 < ε) {φ φ' : ℝ}
    (h : |φ - φ'| ≤ π / (2 * (qpeWalkSteps α ε : ℝ))) :
    |α * Real.cos φ - α * Real.cos φ'| ≤ ε := by
  have hS : 0 < (qpeWalkSteps α ε : ℝ) := by exact_mod_cast qpeWalkSteps_pos hα hε
  have hceil : π * α / (2 * ε) ≤ (qpeWalkSteps α ε : ℝ) := Nat.le_ceil _
  have hprod := (div_le_iff₀ (by positivity : 0 < 2 * ε)).mp hceil
  rw [← mul_sub, abs_mul, abs_of_pos hα]
  calc
    α * |Real.cos φ - Real.cos φ'| ≤ α * (π / (2 * (qpeWalkSteps α ε : ℝ))) :=
      mul_le_mul_of_nonneg_left ((Real.abs_cos_sub_cos_le φ φ').trans h) hα.le
    _ ≤ ε := by
      rw [← mul_div_assoc, div_le_iff₀ (by positivity : 0 < 2 * (qpeWalkSteps α ε : ℝ))]
      simpa only [mul_comm, mul_left_comm, mul_assoc] using hprod

/-- (b) Energy from an estimate of either walk eigenphase `s · arccos((E - c)/α)`, `s = ±1`. -/
theorem qpe_energy_error {α ε c E φest s : ℝ} (hα : 0 < α) (hε : 0 < ε)
    (hE : |(E - c) / α| ≤ 1) (hs : s = 1 ∨ s = -1)
    (h : |φest - s * Real.arccos ((E - c) / α)| ≤ π / (2 * (qpeWalkSteps α ε : ℝ))) :
    |(c + α * Real.cos φest) - E| ≤ ε := by
  have hcos : Real.cos (s * Real.arccos ((E - c) / α)) = (E - c) / α := by
    rcases hs with rfl | rfl <;>
      simpa only [one_mul, neg_one_mul, Real.cos_neg] using
        Real.cos_arccos (abs_le.mp hE).1 (abs_le.mp hE).2
  have herr := qpe_resolution hα hε h
  rw [hcos, mul_div_cancel₀ _ hα.ne'] at herr
  rwa [show c + α * Real.cos φest - E = α * Real.cos φest - (E - c) by ring]

open scoped InnerProductSpace

/-- A residual of relative norm at most `ε` has a gap at most `ε` on the support of `x`. -/
theorem exists_small_gap {ι V : Type*} [Fintype ι] [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] (b : OrthonormalBasis ι ℂ V) (gap : ι → ℝ)
    {x r : V} {ε : ℝ} (hx : x ≠ 0) (hε : 0 ≤ ε) (hr : ‖r‖ ≤ ε * ‖x‖)
    (hcoord : ∀ i, ‖⟪b i, r⟫_ℂ‖ = gap i * ‖⟪b i, x⟫_ℂ‖) :
    ∃ i, ⟪b i, x⟫_ℂ ≠ 0 ∧ gap i ≤ ε := by
  classical
  obtain ⟨j, hj⟩ : ∃ j, ⟪b j, x⟫_ℂ ≠ 0 := by
    by_contra! hall
    exact hx (by simpa [hall] using (b.sum_repr' x).symm)
  by_contra h
  have hstrict (i : ι) (hi : ⟪b i, x⟫_ℂ ≠ 0) :
      (ε * ‖⟪b i, x⟫_ℂ‖) ^ 2 < ‖⟪b i, r⟫_ℂ‖ ^ 2 := by
    apply (sq_lt_sq₀ (mul_nonneg hε (norm_nonneg _)) (norm_nonneg _)).mpr
    rw [hcoord i]
    exact mul_lt_mul_of_pos_right (lt_of_not_ge fun hle ↦ h ⟨i, hi, hle⟩)
      (norm_pos_iff.mpr hi)
  have hsum : (∑ i, (ε * ‖⟪b i, x⟫_ℂ‖) ^ 2) < ∑ i, ‖⟪b i, r⟫_ℂ‖ ^ 2 := by
    refine Finset.sum_lt_sum ?_ ⟨j, Finset.mem_univ j, hstrict j hj⟩
    intro i _
    by_cases hi : ⟪b i, x⟫_ℂ = 0
    · simpa only [hi, norm_zero, mul_zero, zero_pow (by decide : 2 ≠ 0)] using
        (sq_nonneg ‖⟪b i, r⟫_ℂ‖)
    · exact (hstrict i hi).le
  simp_rw [mul_pow] at hsum
  rw [← Finset.mul_sum, b.sum_sq_norm_inner_right, b.sum_sq_norm_inner_right,
    ← mul_pow] at hsum
  exact (not_lt_of_ge ((sq_le_sq₀ (norm_nonneg r) (mul_nonneg hε (norm_nonneg x))).mpr hr)) hsum

open QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution.OrbitalBridge
  (electronSectorProjector_conjTranspose electronSectorProjector_mul_self)

open scoped Matrix.Norms.L2Operator in
/-- (d) Eigenvalue perturbation on the electron sector. -/
theorem sector_eigen_perturb {N η : ℕ} {A B : Operator (2 ^ (2 * N))} {ε : ℝ}
    (hA : A.IsHermitian) (hAB : AgreesOnElectronSector N η A B ε)
    {ψ : Fin (2 ^ (2 * N)) → ℂ} (hψ : ψ ≠ 0)
    (hPψ : electronSectorProjector (2 * N) η *ᵥ ψ = ψ) {E : ℝ} (hBψ : B *ᵥ ψ = (E : ℂ) • ψ) :
    ∃ (φ : Fin (2 ^ (2 * N)) → ℂ) (E' : ℝ), φ ≠ 0 ∧
      electronSectorProjector (2 * N) η *ᵥ φ = φ ∧ A *ᵥ φ = (E' : ℂ) • φ ∧ |E - E'| ≤ ε := by
  classical
  let P := electronSectorProjector (2 * N) η
  have hfix : P *ᵥ ψ = ψ := hPψ
  have hcomm : A * P = P * A := hAB.1
  have hbound : ‖P * (A - B) * P‖ ≤ ε := hAB.2
  have commute (v : Fin (2 ^ (2 * N)) → ℂ) : A *ᵥ (P *ᵥ v) = P *ᵥ (A *ᵥ v) := by
    simp only [Matrix.mulVec_mulVec, hcomm]
  have hres : (P * (A - B) * P) *ᵥ ψ = A *ᵥ ψ - (E : ℂ) • ψ := by
    rw [← Matrix.mulVec_mulVec, hfix, ← Matrix.mulVec_mulVec, Matrix.sub_mulVec,
      Matrix.mulVec_sub, ← commute, hfix, hBψ, Matrix.mulVec_smul, hfix]
  let x : EuclideanSpace ℂ (Fin (2 ^ (2 * N))) := WithLp.toLp 2 ψ
  let r := Matrix.toEuclideanLin A x - (E : ℂ) • x
  have hx : x ≠ 0 := fun hz ↦ hψ ((WithLp.toLp_eq_zero 2).mp hz)
  have hr : ‖r‖ ≤ ε * ‖x‖ := by
    have hop := Matrix.l2_opNorm_mulVec (P * (A - B) * P) x
    change ‖WithLp.toLp 2 ((P * (A - B) * P) *ᵥ ψ)‖ ≤ ‖P * (A - B) * P‖ * ‖x‖ at hop
    rw [hres] at hop
    exact hop.trans (mul_le_mul_of_nonneg_right hbound (norm_nonneg x))

  let b := hA.eigenvectorBasis
  have heig (i : Fin (2 ^ (2 * N))) :
      A *ᵥ (b i).ofLp = (hA.eigenvalues i : ℂ) • (b i).ofLp := by
    show A *ᵥ (hA.eigenvectorBasis i).ofLp = (hA.eigenvalues i : ℂ) • (hA.eigenvectorBasis i).ofLp
    rw [hA.mulVec_eigenvectorBasis i]
    ext j
    simp only [Pi.smul_apply, Complex.real_smul, smul_eq_mul]
  have hcoord (i : Fin (2 ^ (2 * N))) :
      ‖⟪b i, r⟫_ℂ‖ = |E - hA.eigenvalues i| * ‖⟪b i, x⟫_ℂ‖ := by
    have heig' : Matrix.toEuclideanLin A (b i) = (hA.eigenvalues i : ℂ) • b i :=
      (WithLp.ext_iff 2).mpr (heig i)
    dsimp only [r]
    rw [inner_sub_right, ← (Matrix.isSymmetric_toEuclideanLin_iff.mpr hA) (b i) x,
      heig', inner_smul_left, Complex.conj_ofReal, inner_smul_right,
      ← sub_mul, ← Complex.ofReal_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_sub_comm (hA.eigenvalues i) E]
  obtain ⟨i, hi, hclose⟩ := exists_small_gap b (fun i ↦ |E - hA.eigenvalues i|)
    hx ((norm_nonneg _).trans hbound) hr hcoord

  -- Project the selected basis vector back into the sector. Its overlap with x is preserved.
  refine ⟨P *ᵥ (b i).ofLp, hA.eigenvalues i, ?_, ?_, ?_, hclose⟩
  · intro hz
    have hHerm : P.IsHermitian := electronSectorProjector_conjTranspose _ _
    have hPv : Matrix.toEuclideanLin P (b i) = 0 := (WithLp.ext_iff 2).mpr hz
    have hPx : Matrix.toEuclideanLin P x = x := (WithLp.ext_iff 2).mpr hfix
    have hinner := (Matrix.isSymmetric_toEuclideanLin_iff.mpr hHerm) (b i) x
    rw [hPv, hPx, inner_zero_left] at hinner
    exact hi hinner.symm
  · have hPP : P * P = P := electronSectorProjector_mul_self _ _
    rw [Matrix.mulVec_mulVec, hPP]
  · rw [commute, heig, Matrix.mulVec_smul]

/-- (b) + (d) Error budget: the phase-estimation energy for a sector eigenvector of the THC Hamiltonian is
within `ε + εTHC` of a sector eigenvalue of any Hermitian `Htrue` that agrees with it to `εTHC`. -/
theorem thc_energy_budget {N M η : ℕ} (thc : THCFactorization N M) {Htrue : Operator (2 ^ (2 * N))}
    {εTHC α ε c E φest s : ℝ} (hH : Htrue.IsHermitian)
    (hAgree : AgreesOnElectronSector N η Htrue (thcHamiltonian thc) εTHC)
    {ψ : Fin (2 ^ (2 * N)) → ℂ} (hψ : ψ ≠ 0)
    (hPψ : electronSectorProjector (2 * N) η *ᵥ ψ = ψ)
    (hEψ : thcHamiltonian thc *ᵥ ψ = (E : ℂ) • ψ)
    (hα : 0 < α) (hε : 0 < ε) (hE : |(E - c) / α| ≤ 1) (hs : s = 1 ∨ s = -1)
    (h : |φest - s * Real.arccos ((E - c) / α)| ≤ π / (2 * (qpeWalkSteps α ε : ℝ))) :
    ∃ (φ : Fin (2 ^ (2 * N)) → ℂ) (E' : ℝ), φ ≠ 0 ∧
      electronSectorProjector (2 * N) η *ᵥ φ = φ ∧ Htrue *ᵥ φ = (E' : ℂ) • φ ∧
      |(c + α * Real.cos φest) - E'| ≤ ε + εTHC := by
  obtain ⟨φ, E', hφ, hPφ, hHφ, hEE'⟩ := sector_eigen_perturb hH hAgree hψ hPψ hEψ
  refine ⟨φ, E', hφ, hPφ, hHφ, ?_⟩
  exact (abs_sub_le _ E _).trans (add_le_add (qpe_energy_error hα hε hE hs h) hEE')

end QC14.CoreEnergy
