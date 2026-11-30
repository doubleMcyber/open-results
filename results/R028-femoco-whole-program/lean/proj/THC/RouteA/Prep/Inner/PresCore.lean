/-
QC14 route A (unit U8d): generic wire-preservation lemmas for the Li inner
walk contract. The mux sandwich argument follows the P450 proof of
`preservesWiresDirectXo7Sandwich18_out_scr_midZero` (lean-discoveries Inner18SuperWalk.lean),
rewritten for `Prep.LiPreservesWires`; nothing from P450 or work/ is imported.
-/
module

public import THC.RouteA.Prep.Column.Pres
public import THC.RouteA.Select.IdealLayout

/-!
# Wire preservation under conjugation by multiplexed unitaries

`wcPres_mux_conj`: if `X` preserves `T`, the mux control wires lie in `T`, and every branch
conjugate `F c⁻¹ X F c` preserves `G`, then the mux conjugate preserves `G`.
-/

@[expose] public section

namespace QC14.RouteA.Prep.Inner

open QuantumComputationSpecs QuantumComputationSpecs.Algorithms
  QuantumComputationSpecs.Algorithms.P450GroundEnergy
  QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution
open QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution.BlockEncodingCore (muxUnitary)
open QuantumComputation.Specs QuantumComputation.Specs.P450
open Operator Matrix
open scoped Matrix ComplexOrder MatrixOrder

theorem wcPres_sum {N : ℕ} {ι : Type*} (s : Finset ι) {A : ι → Operator (2 ^ N)}
    {T : Finset (Wire N)} (hA : ∀ c ∈ s, LiPreservesWires (A c) T) :
    LiPreservesWires (∑ c ∈ s, A c) T := by
  intro i j h
  rw [Matrix.sum_apply]
  exact Finset.sum_eq_zero fun c hc ↦ hA c hc i j h

theorem wcPres_diag {N : ℕ} (d : Fin (2 ^ N) → ℂ) (T : Finset (Wire N)) :
    LiPreservesWires (Matrix.diagonal d) T := by
  intro i j ⟨w, _, hij⟩
  have hne : i ≠ j := by rintro rfl; exact hij rfl
  exact Matrix.diagonal_apply_ne d hne

theorem wcPres_proj {N k : ℕ} (r : QRegister k N) (c : Fin (2 ^ k)) (T : Finset (Wire N)) :
    LiPreservesWires (r.basisOutcomeProjector c) T := by
  rw [QRegister.basisOutcomeProjector_eq_diagonal]
  exact wcPres_diag _ T

theorem wcPres_mono {N : ℕ} {A : Operator (2 ^ N)} {S T : Finset (Wire N)}
    (h : LiPreservesWires A T) (hST : S ⊆ T) : LiPreservesWires A S :=
  fun i j ⟨w, hw, hij⟩ ↦ h i j ⟨w, hST hw, hij⟩

/-- An operator preserving `T` commutes with every outcome projector read off wires in `T`. -/
theorem wcPres_comm_proj {N k : ℕ} {X : Operator (2 ^ N)} {T : Finset (Wire N)}
    (hX : LiPreservesWires X T) (r : QRegister k N) (hr : r.image ⊆ T) (c : Fin (2 ^ k)) :
    X * r.basisOutcomeProjector c = r.basisOutcomeProjector c * X := by
  rw [QRegister.basisOutcomeProjector_eq_diagonal]
  ext i j
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  by_cases hij : ∃ w ∈ T, basisBits N i w ≠ basisBits N j w
  · rw [hX i j hij, zero_mul, mul_zero]
  · simp only [not_exists, not_and, not_not] at hij
    have he : r.extractIndex i = r.extractIndex j := by
      unfold QRegister.extractIndex
      congr 1
      funext t
      exact hij _ (hr ((QRegister.mem_image r _).mpr ⟨t, rfl⟩))
    rw [he, mul_comm]

/-- Conjugation by a unitary on wires disjoint from `T` keeps `T`. -/
theorem wcPres_conj_disjoint {N k : ℕ} {X : Operator (2 ^ N)} {T : Finset (Wire N)}
    (hX : LiPreservesWires X T) (r : QRegister k N) (hD : Disjoint r.image T)
    (U : Unitary (2 ^ k)) :
    LiPreservesWires ((r.embedUnitary U)⁻¹.1 * X * (r.embedUnitary U).1) T := by
  rw [← QRegister.embedUnitary_inv, QRegister.embedUnitary_val, QRegister.embedUnitary_val]
  exact liPres_mul (liPres_mul (liPres_embed_disjoint r _ T hD) hX)
    (liPres_embed_disjoint r _ T hD)

/-- Conjugation by a basis permutation on wires inside `T` keeps `T`. -/
theorem wcPres_conj_perm {N k : ℕ} {A : Operator (2 ^ N)} {T : Finset (Wire N)}
    (hA : LiPreservesWires A T) (r : QRegister k N) (hSub : r.image ⊆ T)
    (σ : Equiv.Perm (Fin (2 ^ k))) :
    LiPreservesWires ((r.embedUnitary (Operator.permutationUnitary σ))⁻¹.1 * A *
      (r.embedUnitary (Operator.permutationUnitary σ)).1) T :=
  liPres_conj_embedEquiv hA r hSub _ (((basisBits k).symm.trans σ).trans (basisBits k))
    fun γ ↦ by
      change (Operator.permutationUnitary σ).1 *ᵥ Pi.single ((basisBits k).symm γ) 1 =
        Pi.single ((basisBits k).symm (basisBits k (σ ((basisBits k).symm γ)))) 1
      rw [Operator.permutationUnitary_mulVec_single, Equiv.symm_apply_apply]

theorem wcConj_mul {m : ℕ} (U V : Unitary m) (X : Operator m) :
    (U * V)⁻¹.1 * X * (U * V).1 = (V⁻¹).1 * ((U⁻¹).1 * X * U.1) * V.1 := by
  rw [_root_.mul_inv_rev]
  change (V⁻¹).1 * (U⁻¹).1 * X * (U.1 * V.1) = _
  simp only [Matrix.mul_assoc]

theorem wcProj_mul_eq_ite {k n : ℕ} (r : QRegister k n) (a b : Fin (2 ^ k)) :
    r.basisOutcomeProjector a * r.basisOutcomeProjector b =
      if a = b then r.basisOutcomeProjector a else 0 := by
  by_cases hab : a = b
  · subst hab; simp [r.basisOutcomeProjector_mul_self]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hab), QRegister.basisOutcomeProjector_eq_diagonal,
      QRegister.basisOutcomeProjector_eq_diagonal, Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst hij
      by_cases ha : r.extractIndex i = a <;> simp [ha, hab]
    · simp [Matrix.diagonal_apply_ne _ hij]

theorem wcAlg {R : Type*} [Monoid R] (Pc Pd Ei Ed X : R) (hXP : X * Pd = Pd * X)
    (hEP : Ei * Pd = Pd * Ei) : Pc * Ei * X * (Pd * Ed) = (Pc * Pd) * (Ei * X * Ed) := by
  calc Pc * Ei * X * (Pd * Ed) = Pc * (Ei * (X * Pd)) * Ed := by simp only [mul_assoc]
    _ = Pc * ((Ei * Pd) * X) * Ed := by rw [hXP]; simp only [mul_assoc]
    _ = Pc * ((Pd * Ei) * X) * Ed := by rw [hEP]
    _ = (Pc * Pd) * (Ei * X * Ed) := by simp only [mul_assoc]

/-- Conjugation by a multiplexed unitary (embedded through `rUB`). -/
theorem wcPres_mux_conj {N n kc kt : ℕ} (rUB : QRegister n N) (rC : QRegister kc n)
    (rT : QRegister kt n) (h : rC.DisjointWires rT) (F : Fin (2 ^ kc) → Unitary (2 ^ kt))
    {X : Operator (2 ^ N)} {T G : Finset (Wire N)} (hX : LiPreservesWires X T)
    (hCT : (rUB.compose rC).image ⊆ T)
    (hF : ∀ c, LiPreservesWires (((rUB.compose rT).embedUnitary (F c))⁻¹.1 * X *
      ((rUB.compose rT).embedUnitary (F c)).1) G) :
    LiPreservesWires ((rUB.embedUnitary (muxUnitary rC rT h F))⁻¹.1 * X *
      (rUB.embedUnitary (muxUnitary rC rT h F)).1) G := by
  have hdisj : (rUB.compose rC).DisjointWires (rUB.compose rT) :=
    QRegister.disjoint_iff.mpr fun i j hij ↦
      (QRegister.disjoint_iff.mp h) i j (rUB.wires.injective hij)
  have hgen : ∀ F' : Fin (2 ^ kc) → Unitary (2 ^ kt),
      (rUB.embedUnitary (muxUnitary rC rT h F')).1 =
        ∑ c, (rUB.compose rC).basisOutcomeProjector c *
          (rUB.compose rT).embedMatrix (F' c).1 := by
    intro F'
    rw [QRegister.embedUnitary_val]
    change rUB.embedMatrix (∑ c, rC.basisOutcomeProjector c * rT.embedMatrix (F' c).1) = _
    rw [QRegister.embedMatrix_sum]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [QRegister.embedMatrix_mul, CleanDyn.compose_basisOutcomeProjector,
      QRegister.embedMatrix_compose]
  have hinv : ∀ c, ((rUB.compose rT).embedUnitary (F c))⁻¹.1 =
      (rUB.compose rT).embedMatrix ((F c)⁻¹).1 := fun c ↦ by
    rw [← QRegister.embedUnitary_inv, QRegister.embedUnitary_val]
  have hMinv : ((rUB.embedUnitary (muxUnitary rC rT h F))⁻¹).1 =
      ∑ c, (rUB.compose rC).basisOutcomeProjector c *
        (rUB.compose rT).embedMatrix ((F c)⁻¹).1 := by
    rw [← QRegister.embedUnitary_inv, Select.muxUnitary_inv, hgen]
  have hPE : ∀ c (A : Operator (2 ^ kt)),
      (rUB.compose rC).basisOutcomeProjector c * (rUB.compose rT).embedMatrix A =
        (rUB.compose rT).embedMatrix A * (rUB.compose rC).basisOutcomeProjector c :=
    fun c A ↦ (rUB.compose rC).embedMatrix_comm_of_disjoint (rUB.compose rT) hdisj _ A
  have hterm : ∀ c d,
      (rUB.compose rC).basisOutcomeProjector c * (rUB.compose rT).embedMatrix ((F c)⁻¹).1 * X *
          ((rUB.compose rC).basisOutcomeProjector d * (rUB.compose rT).embedMatrix (F d).1) =
        if c = d then (rUB.compose rC).basisOutcomeProjector c *
          ((rUB.compose rT).embedMatrix ((F c)⁻¹).1 * X * (rUB.compose rT).embedMatrix (F c).1)
        else 0 := by
    intro c d
    rw [wcAlg _ _ _ _ _ (wcPres_comm_proj hX _ hCT d) (hPE d _).symm, wcProj_mul_eq_ite]
    split_ifs with hcd
    · subst hcd; rfl
    · rw [zero_mul]
  have hexp : ((rUB.embedUnitary (muxUnitary rC rT h F))⁻¹).1 * X *
      (rUB.embedUnitary (muxUnitary rC rT h F)).1 =
        ∑ c, (rUB.compose rC).basisOutcomeProjector c *
          ((rUB.compose rT).embedMatrix ((F c)⁻¹).1 * X *
            (rUB.compose rT).embedMatrix (F c).1) := by
    rw [hMinv, hgen F, Finset.sum_mul, Finset.sum_mul]
    simp_rw [Finset.mul_sum, hterm]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [hexp]
  refine wcPres_sum _ fun c _ ↦ liPres_mul (wcPres_proj _ c G) ?_
  have hc := hF c
  rwa [hinv c, QRegister.embedUnitary_val] at hc

end QC14.RouteA.Prep.Inner
