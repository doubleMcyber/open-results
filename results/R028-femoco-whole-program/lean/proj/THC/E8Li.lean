/-
Copyright 2026 doubleMcyber. Licensed under the Apache License, Version 2.0.
-/
module

public import THC.E8Generic
public import THC.E8.LiHyp
public import THC.E8.LiKernel

/-!
# Route A step 8: a Lean-proved upper bound on the rounded Li ground energy (QC14 P8, E8)

FROZEN STATEMENTS (QC14 P8, 2026-11-27; statement text from the scope skeleton
`E8Skel.lean`). The statements were fixed before the proofs were written.

`liDfthc` and `liEcore` are the frozen rounded Li DFTHC operator and its constant (`THC.E8.LiSpec`,
`thcHamiltonian liDfthc + liEcore` is the rounded Hamiltonian on the full Fock space). The bound `liEUpper` is
`-22139.895` Ha (`THC.E8.LiInst`). The certificate is one Slater determinant (`liOcc`, 113 electrons) in the
orbitals of `pyGivensProd 76 liGivens` (`THC.E8.LiCert`).
-/

@[expose] public section

namespace QC14.E8.LiInst

open Finset Matrix QuantumComputation.Specs QC14.E8Generic QC14.E8Eval QC14.E8.LiSpec QC14.E8.LiCert
open scoped Matrix

/-- Arithmetic from the integer kernel bound to the real energy bound (any scale `S`). -/
lemma li_bound_arith (e : ℤ) (up core : ℚ) (rot : ℝ) (S : ℕ) (hS : 0 < S) (h1 : rot ≤ (e : ℝ) / (2 * S))
    (h2 : e ≤ ⌊2 * (S : ℚ) * (up - core)⌋) : (core : ℝ) + rot ≤ (up : ℝ) := by
  have h3 : (e : ℚ) ≤ 2 * (S : ℚ) * (up - core) := Int.le_floor.mp h2
  have h4 : (e : ℝ) ≤ 2 * (S : ℝ) * ((up : ℝ) - (core : ℝ)) := by exact_mod_cast h3
  have hS' : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS
  have h5 : (e : ℝ) / (2 * S) ≤ (up : ℝ) - (core : ℝ) := by
    rw [div_le_iff₀ (mul_pos two_pos hS')]
    linarith
  linarith

/-- Determinant bound. -/
theorem li_rotDet_le :
    liEcore + rotDetEnergy liDfthc (pyGivensProd 76 liGivens) liOcc ≤ liEUpper := by
  have h1 : rotDetEnergy liDfthc (pyGivensProd 76 liGivens) liOcc ≤ (liEvIn.evalUp : ℝ) / (2 * eS) :=
    liEvIn.rotDetEnergy_le_evalUp' (M := 855) liDfthc (pyGivensProd 76 liGivens) liGivens_orthogonal
      liOcc liVl li_virtOK li_colsOK (show 0 < 76 by norm_num) li_M li_chi li_h1 li_zeta
  have h2 : liEvIn.evalUp ≤ ⌊2 * (eS : ℚ) * (liEUpperQ - liEcoreQ)⌋ := by
    have h := li_evalUp_le
    unfold liBoundZ at h
    exact h
  unfold liEcore liEUpper
  exact li_bound_arith _ _ _ _ eS eS_pos h1 h2

/-- State form. -/
theorem li_state_le :
    ∃ ψ : Fin (2 ^ (2 * 76)) → ℂ,
      electronSectorProjector (2 * 76) 113 *ᵥ ψ = ψ ∧ ∑ i, Complex.normSq (ψ i) = 1 ∧
      liEcore + (star ψ ⬝ᵥ (thcHamiltonian liDfthc *ᵥ ψ)).re ≤ liEUpper := by
  obtain ⟨ψ, hP, hN, hE⟩ := exists_state_rotDetEnergy liDfthc (pyGivensProd 76 liGivens)
    liGivens_orthogonal liOcc
  rw [liOcc_card] at hP
  refine ⟨ψ, hP, hN, ?_⟩
  rw [hE]
  exact li_rotDet_le

/-- Eigen form, as consumed by `MeasuresLowEnergies (thcHamiltonian liDfthc) 113 Δ ε`. -/
theorem li_eigen_le :
    ∃ (E₀ : ℝ) (φ₀ : Fin (2 ^ (2 * 76)) → ℂ),
      thcHamiltonian liDfthc *ᵥ φ₀ = (E₀ : ℂ) • φ₀ ∧
        electronSectorProjector (2 * 76) 113 *ᵥ φ₀ = φ₀ ∧ φ₀ ≠ 0 ∧ liEcore + E₀ ≤ liEUpper := by
  obtain ⟨ψ, hP, hN, hE⟩ := li_state_le
  obtain ⟨E₀, φ₀, h1, h2, h3, h4⟩ := exists_eigen_of_state liDfthc 113 (liEUpper - liEcore) ψ hP hN
    (by linarith)
  exact ⟨E₀, φ₀, h1, h2, h3, by linarith⟩

/-- Reference-bound form with window `Δ` (the shape of DeepMind's `P450RefVarBound`). -/
theorem li_refVarBound (Δ : ℝ) :
    ∀ T : ℝ, (∀ (E' : ℝ) (φ : Fin (2 ^ (2 * 76)) → ℂ),
      (thcHamiltonian liDfthc *ᵥ φ = (E' : ℂ) • φ ∧
        electronSectorProjector (2 * 76) 113 *ᵥ φ = φ ∧ φ ≠ 0) → T ≤ liEcore + E' + Δ) →
      T ≤ liEUpper + Δ := by
  intro T hT
  obtain ⟨E₀, φ₀, h1, h2, h3, h4⟩ := li_eigen_le
  have h := hT E₀ φ₀ ⟨h1, h2, h3⟩
  linarith

end QC14.E8.LiInst
