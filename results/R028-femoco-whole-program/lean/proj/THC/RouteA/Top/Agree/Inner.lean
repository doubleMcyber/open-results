/-
Copyright 2026 doubleMcyber. Licensed under the Apache License, Version 2.0.
-/
module

public import THC.RouteA.Top.Agree.Exact
public import THC.RouteA.Prep.Inner.UniformSpec

/-!
# Inner sector agreement of the Li SOS block encoding (QC14 route A, unit U8a)

`QC14.RouteA.Top.liInner_agree_of` is the Pending stand-in `Top.Pending.liInner_agree`
(`Top/Pending.lean:427`, commit d675b77) with `Prep.Pending.liPrepOutIdeal` generalised to any
`prepOutIdeal` satisfying `Prep.LiPrepOutValidPerm512 Select.liXoEquiv`.
Once U5 phase F is proved: `liInner_agree := liInner_agree_of Prep.liPrepOutIdeal Prep.liIdealValid`.
-/

@[expose] public section

namespace QC14.RouteA.Top.Agree

open QuantumComputationSpecs QuantumComputationSpecs.Algorithms
  QuantumComputationSpecs.Algorithms.P450GroundEnergy
  QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution
open QuantumComputation.Specs QuantumComputation.Specs.P450
open QC14.E8.LiSpec QC14.E8.LiData QC14.RouteA.LiDataArrays
open QC14.RouteA.Select
open Operator Matrix
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator

theorem liXo9_extractIndex (o' : Fin (2 ^ mOutUB 9)) :
    (rXo9Loc 9).extractIndex o' = (rXoLoc 9).extractIndex o' := by
  have h : rXo9Loc 9 = rXoLoc 9 :=
    QRegister.ext (Function.Embedding.ext fun i ↦ Fin.ext (by simp [rXo9Loc, rXoLoc]))
  rw [h]

/-- On a physical row the full half-step operator is the inner sum over branch unitaries. -/
theorem liM_eq (o' : Fin (2 ^ mOutUB 9)) (h : ((rXoLoc 9).extractIndex o').val < 361) :
    fullHalfSystemOp (fun rc ↦ Prep.Inner.liMainInner (liFragEquiv rc)) (liSelectBranch 9 18) o' =
      ∑ m : Fin (2 ^ mMidUB 18),
        (Complex.normSq ((Prep.Inner.liMainInner ((rXoLoc 9).extractIndex o')).1 m 0) : ℂ) •
          (liBranchUnitary (liXoEquiv ((rXoLoc 9).extractIndex o')) ((rSigOutLoc 9).extractIndex o')
            ((rBLoc 18).extractIndex m) ((rSigInLoc 18).extractIndex m)).1 := by
  unfold fullHalfSystemOp
  rw [liXo9_extractIndex]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  unfold liSelectBranch
  rw [if_pos h]
  rfl

/-- Per physical row, the full half-step operator is within `2 / 10 ^ 12` of the exact one. -/
theorem liHalf_norm_sub_le (o' : Fin (2 ^ mOutUB 9))
    (h : ((rXoLoc 9).extractIndex o').val < 361) :
    ‖fullHalfSystemOp (fun rc ↦ Prep.Inner.liMainInner (liFragEquiv rc)) (liSelectBranch 9 18) o' -
      liExHalf ((rXoLoc 9).extractIndex o') ((rSigOutLoc 9).extractIndex o')‖ ≤ 2 / 10 ^ 12 := by
  rw [liM_eq o' h]
  by_cases hx : ((rXoLoc 9).extractIndex o').val < 285
  · unfold liExHalf
    rw [dif_pos hx]
    exact (liHalf_frag_norm_le Prep.Inner.liInnerQuantImpl _ hx _).trans
      (Prep.Inner.liInnerMarginalL1_word21 _)
  · rw [liHalf_oneBody_eq Prep.Inner.liInnerQuantImpl _ (by omega) h]
    unfold liExHalf
    rw [dif_neg hx, dif_pos h, sub_self, norm_zero]
    norm_num

/-- `‖Mᴴ M - Eᴴ E‖ ≤ 3 ε` when `‖M‖ ≤ 1`, `‖M - E‖ ≤ ε ≤ 1`. -/
theorem liNorm_sq_sub_le {M E : Operator (2 ^ (2 * 76))} {ε : ℝ} (hM : ‖M‖ ≤ 1)
    (hε : ‖M - E‖ ≤ ε) (hε1 : ε ≤ 1) :
    ‖Mᴴ * M - Eᴴ * E‖ ≤ 3 * ε := by
  have hsplit : Mᴴ * M - Eᴴ * E = Mᴴ * (M - E) + (M - E)ᴴ * E := by
    rw [Matrix.conjTranspose_sub, Matrix.mul_sub, Matrix.sub_mul]; abel
  have hE : ‖E‖ ≤ 2 := by
    have hE' : E = M - (M - E) := by abel
    have := norm_sub_le M (M - E)
    rw [← hE'] at this
    linarith
  have hε0 : 0 ≤ ε := (norm_nonneg _).trans hε
  have h1 : ‖Mᴴ * (M - E)‖ ≤ ε := by
    refine (liOpNorm_mul_le _ _).trans ?_
    rw [Matrix.l2_opNorm_conjTranspose]
    calc ‖M‖ * ‖M - E‖ ≤ 1 * ε := mul_le_mul hM hε (norm_nonneg _) zero_le_one
      _ = ε := one_mul ε
  have h2 : ‖(M - E)ᴴ * E‖ ≤ ε * 2 := by
    refine (liOpNorm_mul_le _ _).trans ?_
    rw [Matrix.l2_opNorm_conjTranspose]
    exact mul_le_mul hε hE (norm_nonneg _) hε0
  rw [hsplit]
  refine (norm_add_le _ _).trans ?_
  linarith

theorem liLambda_le_180 : liLambda ≤ 180 := by
  have h : lamOuter ≤ (180 : ℚ) := by
    unfold lamOuter
    norm_num
  unfold liLambda
  exact_mod_cast h

/-- Operator-norm distance between the ideal full quantised Hamiltonian and `liHBlocked`. -/
theorem liNorm_fullQuant_sub_hBlocked_le (prepOutIdeal : Unitary (2 ^ mOutUB 9))
    (hValid : Prep.LiPrepOutValidPerm512 liXoEquiv prepOutIdeal) :
    ‖liFullQuantHBlocked prepOutIdeal (fun rc ↦ Prep.Inner.liMainInner (liFragEquiv rc))
        (liSelectBranch 9 18) - liHBlocked‖ ≤ 2 * liLambda * (3 * (2 / 10 ^ 12)) := by
  have hdiff : liFullQuantHBlocked prepOutIdeal (fun rc ↦ Prep.Inner.liMainInner (liFragEquiv rc))
        (liSelectBranch 9 18) - liHBlocked =
      ((2 * liLambda : ℝ) : ℂ) • ∑ o' : Fin (2 ^ mOutUB 9),
        (Complex.normSq (prepOutIdeal.1 o' 0) : ℂ) •
          ((fullHalfSystemOp (fun rc ↦ Prep.Inner.liMainInner (liFragEquiv rc))
              (liSelectBranch 9 18) o')ᴴ *
            fullHalfSystemOp (fun rc ↦ Prep.Inner.liMainInner (liFragEquiv rc))
              (liSelectBranch 9 18) o' -
            liExT ((rXoLoc 9).extractIndex o') ((rSigOutLoc 9).extractIndex o')) := by
    rw [liHBlocked_eq_exHalf prepOutIdeal hValid]
    unfold liFullQuantHBlocked
    rw [add_sub_add_left_eq_sub, ← smul_sub, ← Finset.sum_sub_distrib]
    refine congrArg (((2 * liLambda : ℝ) : ℂ) • ·) (Finset.sum_congr rfl fun o' _ ↦ ?_)
    rw [smul_sub]
  rw [hdiff, norm_smul, Complex.norm_real, Real.norm_of_nonneg two_liLambda_nonneg]
  refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans ?_) two_liLambda_nonneg
  have hterm : ∀ o' : Fin (2 ^ mOutUB 9),
      ‖(Complex.normSq (prepOutIdeal.1 o' 0) : ℂ) •
          ((fullHalfSystemOp (fun rc ↦ Prep.Inner.liMainInner (liFragEquiv rc))
              (liSelectBranch 9 18) o')ᴴ *
            fullHalfSystemOp (fun rc ↦ Prep.Inner.liMainInner (liFragEquiv rc))
              (liSelectBranch 9 18) o' -
            liExT ((rXoLoc 9).extractIndex o') ((rSigOutLoc 9).extractIndex o'))‖ ≤
        Complex.normSq (prepOutIdeal.1 o' 0) * (3 * (2 / 10 ^ 12)) := by
    intro o'
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (Complex.normSq_nonneg _)]
    by_cases h : ((rXoLoc 9).extractIndex o').val < 361
    · refine mul_le_mul_of_nonneg_left ?_ (Complex.normSq_nonneg _)
      exact liNorm_sq_sub_le (liNorm_fullHalfSystemOp_le_one _ _ o') (liHalf_norm_sub_le o' h)
        (by norm_num)
    · rw [hValid.1 o' (by omega), map_zero, zero_mul, zero_mul]
  refine (Finset.sum_le_sum fun o' _ ↦ hterm o').trans_eq ?_
  rw [← Finset.sum_mul, liSum_normSq_col0, one_mul]

end QC14.RouteA.Top.Agree

namespace QC14.RouteA.Top

open QuantumComputationSpecs QuantumComputationSpecs.Algorithms
  QuantumComputationSpecs.Algorithms.P450GroundEnergy
  QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution
open QuantumComputation.Specs QuantumComputation.Specs.P450
open QC14.RouteA.Qpe.TopIntegrationBridge (PulledSOSBlockEncoding)
open Operator Matrix
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator

theorem liInner_agree_of (prepOutIdeal : Unitary (2 ^ Select.mOutUB 9))
    (hValid : Prep.LiPrepOutValidPerm512 Select.liXoEquiv prepOutIdeal) :
    ∃ H₁ : Operator (2 ^ (2 * 76)), H₁.IsHermitian ∧
    PulledSOSBlockEncoding (Select.mOutUB 9) (Select.mMidUB 18) H₁ liLowerBound liLambda
      (Select.liUbDirectXo9PureUnitary prepOutIdeal
        (fun rc ↦ Prep.Inner.liMainInner (Select.liFragEquiv rc)) (Select.liIdealSelect 9 18)) ∧
    AgreesOnElectronSector 76 113 H₁ liHBlocked (4 / 10 ^ 6 - 2 * liLambda * (8 / 10 ^ 10)) := by
  refine ⟨Select.liFullQuantHBlocked prepOutIdeal
    (fun rc ↦ Prep.Inner.liMainInner (Select.liFragEquiv rc)) (Select.liSelectBranch 9 18),
    ?_, Select.liPulledSOSBlockEncoding_fullQuant prepOutIdeal Prep.Inner.liMainInner, ?_⟩
  · unfold Select.liFullQuantHBlocked
    simp only [Matrix.IsHermitian, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_one, Matrix.conjTranspose_sum, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, RCLike.star_def, Complex.conj_ofReal]
  · let P := electronSectorProjector (2 * 76) 113
    have hP : ‖P‖ ≤ 1 := Agree.liNorm_electronSectorProjector_le_one (2 * 76) 113
    have hop := Agree.liNorm_fullQuant_sub_hBlocked_le prepOutIdeal hValid
    have hΛ := Agree.liLambda_le_180
    refine ⟨Agree.liFullQuant_comm_electronSectorProjector _ _ _ 113
      (fun o' m ↦ Select.liSelectBranch_comm_electronSectorProjector 9 18 o' m 113), ?_⟩
    change ‖P * (Select.liFullQuantHBlocked prepOutIdeal
      (fun rc ↦ Prep.Inner.liMainInner (Select.liFragEquiv rc)) (Select.liSelectBranch 9 18) -
        liHBlocked) * P‖ ≤ _
    calc _ ≤ ‖P * (Select.liFullQuantHBlocked prepOutIdeal
            (fun rc ↦ Prep.Inner.liMainInner (Select.liFragEquiv rc))
              (Select.liSelectBranch 9 18) - liHBlocked)‖ * ‖P‖ := Agree.liOpNorm_mul_le _ _
      _ ≤ (‖P‖ * ‖Select.liFullQuantHBlocked prepOutIdeal
            (fun rc ↦ Prep.Inner.liMainInner (Select.liFragEquiv rc))
              (Select.liSelectBranch 9 18) - liHBlocked‖) * 1 :=
          mul_le_mul (Agree.liOpNorm_mul_le _ _) hP (norm_nonneg _)
            (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      _ ≤ (1 * (2 * liLambda * (3 * (2 / 10 ^ 12)))) * 1 := by
          refine mul_le_mul_of_nonneg_right ?_ zero_le_one
          exact mul_le_mul hP hop (norm_nonneg _) zero_le_one
      _ ≤ 4 / 10 ^ 6 - 2 * liLambda * (8 / 10 ^ 10) := by
          linarith

end QC14.RouteA.Top
