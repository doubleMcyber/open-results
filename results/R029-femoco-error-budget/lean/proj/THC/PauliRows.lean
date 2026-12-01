/-
Copyright 2026 QC14 contributors. Licensed under the Apache License, Version 2.0.
-/
module

public import THC.JWPauli

/-!
# The one-body Hamiltonian as a sum over `4N²` signed Pauli rows

Rows are indexed by `(σ, p, q, x)`. Row `(σ, p, q, x)` with `p ≠ q` is the hopping string
`X Z ⋯ Z X` (`x = 0`) or `Y Z ⋯ Z Y` (`x = 1`) between spin orbitals `(min p q, σ)` and
`(max p q, σ)`, with coefficient `g p q / 4`; row `(σ, p, p, x)` is `Z` on `(p, σ)` with coefficient
`-g p p / 4`. For symmetric `g`, `oneBodyHamiltonian g = tr g • 1 + ∑ rows`.
-/

@[expose] public section

namespace QC14
open QuantumComputation QuantumComputation.Specs Finset Matrix
open scoped Matrix

/-- Row index. -/
abbrev RowIdx (N : ℕ) : Type := Fin 2 × Fin N × Fin N × Fin 2

/-- The Pauli string of a row. -/
def pRow (N : ℕ) : RowIdx N → Fin (2 * N) → SelectPauli.Pauli
  | (σ, p, q, x) =>
    if p = q then zRow (2 * N) (spinOrbital N p σ)
    else hopRow (2 * N) (spinOrbital N (min p q) σ) (spinOrbital N (max p q) σ)
      (if x = 0 then .X else .Y)

/-- The coefficient of a row. -/
noncomputable def coef {N : ℕ} (g : Matrix (Fin N) (Fin N) ℝ) : RowIdx N → ℝ
  | (_, p, q, _) => if p = q then -(g p p) / 4 else g p q / 4

/-- The two `x` rows of a diagonal entry. -/
theorem rows_diag {N : ℕ} (g : Matrix (Fin N) (Fin N) ℝ) (σ : Fin 2) (p : Fin N) :
    ∑ x : Fin 2, ((coef g (σ, p, p, x) : ℝ) : ℂ) • (selectPauliString (pRow N (σ, p, p, x))).1 =
      (-((g p p : ℂ) * (2 : ℂ)⁻¹)) • (selectPauliString (zRow (2 * N) (spinOrbital N p σ))).1 := by
  simp only [Fin.sum_univ_two, coef, pRow, if_true]
  push_cast
  module

/-- The `2 × 2` rows of an off-diagonal pair `p < q`. -/
theorem rows_hop {N : ℕ} (g : Matrix (Fin N) (Fin N) ℝ) (hs : g.IsSymm) (σ : Fin 2)
    {p q : Fin N} (hpq : p < q) :
    ∑ x : Fin 2, ((coef g (σ, p, q, x) : ℝ) : ℂ) • (selectPauliString (pRow N (σ, p, q, x))).1 +
      ∑ x : Fin 2, ((coef g (σ, q, p, x) : ℝ) : ℂ) • (selectPauliString (pRow N (σ, q, p, x))).1 =
      ((g p q : ℂ) * (2 : ℂ)⁻¹) •
        ((selectPauliString (hopRow (2 * N) (spinOrbital N p σ) (spinOrbital N q σ) .X)).1 +
          (selectPauliString (hopRow (2 * N) (spinOrbital N p σ) (spinOrbital N q σ) .Y)).1) := by
  have h1 : p ≠ q := hpq.ne
  have h2 : q ≠ p := hpq.ne'
  have hsym : g q p = g p q := hs.apply p q
  simp only [Fin.sum_univ_two, coef, pRow, if_neg h1, if_neg h2, min_eq_left hpq.le,
    max_eq_right hpq.le, min_eq_right hpq.le, max_eq_left hpq.le, hsym]
  simp only [Fin.isValue, if_true, one_ne_zero, if_false, Fin.one_eq_zero_iff, OfNat.ofNat_ne_zero]
  push_cast
  module

theorem oneBody_eq_rows {N : ℕ} (g : Matrix (Fin N) (Fin N) ℝ) (hs : g.IsSymm) :
    oneBodyHamiltonian g =
      ((g.trace : ℝ) : ℂ) • (1 : Matrix (Fin (2 ^ (2 * N))) (Fin (2 ^ (2 * N))) ℂ) +
        ∑ r : RowIdx N, ((coef g r : ℝ) : ℂ) • (selectPauliString (pRow N r)).1 := by
  rw [oneBodyHamiltonian_eq_pauli N g hs]
  simp only [Fintype.sum_prod_type]
  have hσ : ∀ σ : Fin 2,
      (∑ p : Fin N, ((g p p : ℂ) * (2 : ℂ)⁻¹) •
            (1 - (selectPauliString (zRow (2 * N) (spinOrbital N p σ))).1) +
          ∑ p : Fin N, ∑ q ∈ Finset.univ.filter (fun q : Fin N ↦ p < q),
            ((g p q : ℂ) * (2 : ℂ)⁻¹) •
              ((selectPauliString (hopRow (2 * N) (spinOrbital N p σ) (spinOrbital N q σ) .X)).1 +
                (selectPauliString (hopRow (2 * N) (spinOrbital N p σ) (spinOrbital N q σ) .Y)).1)) =
        ∑ p : Fin N, ((g p p : ℂ) * (2 : ℂ)⁻¹) •
            (1 : Matrix (Fin (2 ^ (2 * N))) (Fin (2 ^ (2 * N))) ℂ) +
          ∑ p : Fin N, ∑ q : Fin N, ∑ x : Fin 2,
            ((coef g (σ, p, q, x) : ℝ) : ℂ) • (selectPauliString (pRow N (σ, p, q, x))).1 := by
    intro σ
    rw [sum_sum_split (fun p q ↦ ∑ x : Fin 2, ((coef g (σ, p, q, x) : ℝ) : ℂ) •
      (selectPauliString (pRow N (σ, p, q, x))).1)]
    have hD : ∑ p : Fin N, ((g p p : ℂ) * (2 : ℂ)⁻¹) •
            (1 - (selectPauliString (zRow (2 * N) (spinOrbital N p σ))).1) =
        ∑ p : Fin N, ((g p p : ℂ) * (2 : ℂ)⁻¹) •
            (1 : Matrix (Fin (2 ^ (2 * N))) (Fin (2 ^ (2 * N))) ℂ) +
          ∑ p : Fin N, ∑ x : Fin 2,
            ((coef g (σ, p, p, x) : ℝ) : ℂ) • (selectPauliString (pRow N (σ, p, p, x))).1 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [rows_diag, smul_sub, neg_smul]
      abel
    have hH : ∑ p : Fin N, ∑ q ∈ Finset.univ.filter (fun q : Fin N ↦ p < q),
            ((g p q : ℂ) * (2 : ℂ)⁻¹) •
              ((selectPauliString (hopRow (2 * N) (spinOrbital N p σ) (spinOrbital N q σ) .X)).1 +
                (selectPauliString (hopRow (2 * N) (spinOrbital N p σ) (spinOrbital N q σ) .Y)).1) =
        ∑ p : Fin N, ∑ q ∈ Finset.univ.filter (fun q : Fin N ↦ p < q), ∑ x : Fin 2,
            ((coef g (σ, p, q, x) : ℝ) : ℂ) • (selectPauliString (pRow N (σ, p, q, x))).1 +
          ∑ p : Fin N, ∑ q ∈ Finset.univ.filter (fun q : Fin N ↦ p < q), ∑ x : Fin 2,
            ((coef g (σ, q, p, x) : ℝ) : ℂ) • (selectPauliString (pRow N (σ, q, p, x))).1 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun q hq ↦ ?_
      rw [rows_hop g hs σ (Finset.mem_filter.mp hq).2]
    rw [hD, hH]
    abel
  rw [Finset.sum_congr rfl fun σ _ ↦ hσ σ, Finset.sum_add_distrib]
  have htr : ∑ σ : Fin 2, ∑ p : Fin N, ((g p p : ℂ) * (2 : ℂ)⁻¹) •
        (1 : Matrix (Fin (2 ^ (2 * N))) (Fin (2 ^ (2 * N))) ℂ) =
      ((g.trace : ℝ) : ℂ) • (1 : Matrix (Fin (2 ^ (2 * N))) (Fin (2 ^ (2 * N))) ℂ) := by
    have e : ((g.trace : ℝ) : ℂ) = ∑ p, (g p p : ℂ) := by
      simp [Matrix.trace, Complex.ofReal_sum]
    rw [e, Fin.sum_univ_two, ← Finset.sum_add_distrib, Finset.sum_smul]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [← add_smul]
    congr 1
    ring
  rw [htr]

open QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution.OrbitalBridge in
theorem oneBody_comm_sector {N : ℕ} (g : Matrix (Fin N) (Fin N) ℝ) (η : ℕ) :
    oneBodyHamiltonian g * electronSectorProjector (2 * N) η =
      electronSectorProjector (2 * N) η * oneBodyHamiltonian g := by
  unfold oneBodyHamiltonian
  simp only [Finset.sum_mul, Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul]
  refine Finset.sum_congr rfl fun σ _ ↦ Finset.sum_congr rfl fun p _ ↦
    Finset.sum_congr rfl fun q _ ↦ ?_
  rw [jwHop_comm_electronSectorProjector]

open scoped Matrix.Norms.L2Operator in
theorem norm_selectPauliString_le {k : ℕ} (row : Fin k → SelectPauli.Pauli) :
    ‖(selectPauliString row).1‖ ≤ 1 := by
  have : NeZero (2 ^ k) := ⟨by positivity⟩
  exact (CStarRing.norm_of_mem_unitary (E := Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℂ)
    (selectPauliString row).2).le

open scoped Matrix.Norms.L2Operator in
theorem norm_rows_le {N : ℕ} (a : RowIdx N → ℝ) :
    ‖∑ r : RowIdx N, ((a r : ℝ) : ℂ) • (selectPauliString (pRow N r)).1‖ ≤ ∑ r, |a r| := by
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r _ ↦ ?_)
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
  calc |a r| * ‖(selectPauliString (pRow N r)).1‖ ≤ |a r| * 1 :=
        mul_le_mul_of_nonneg_left (norm_selectPauliString_le _) (abs_nonneg _)
    _ = |a r| := mul_one _

open QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution.OrbitalBridge in
open scoped Matrix.Norms.L2Operator in
theorem norm_sector_le {N : ℕ} (η : ℕ) (A : Matrix (Fin (2 ^ (2 * N))) (Fin (2 ^ (2 * N))) ℂ) :
    ‖electronSectorProjector (2 * N) η * A * electronSectorProjector (2 * N) η‖ ≤ ‖A‖ := by
  set P := electronSectorProjector (2 * N) η with hP
  have h1 : ‖P‖ * ‖P‖ = ‖P‖ := by
    have e := CStarRing.norm_star_mul_self (x := P)
    rw [Matrix.star_eq_conjTranspose, hP, electronSectorProjector_conjTranspose,
      electronSectorProjector_mul_self] at e
    exact e.symm
  have hn := norm_nonneg P
  have h2 : ‖P‖ ≤ 1 := by nlinarith
  have h3 : ‖P‖ * ‖P‖ ≤ 1 := by nlinarith
  calc ‖P * A * P‖ ≤ ‖P * A‖ * ‖P‖ := norm_mul_le _ _
    _ ≤ ‖P‖ * ‖A‖ * ‖P‖ := by gcongr; exact norm_mul_le _ _
    _ = ‖A‖ * (‖P‖ * ‖P‖) := by ring
    _ ≤ ‖A‖ * 1 := mul_le_mul_of_nonneg_left h3 (norm_nonneg _)
    _ = ‖A‖ := mul_one _

end QC14
