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

Modified 2026 (QC14 route A): adapted from DeepMind lean-discoveries a88de8f, NoNegSOSAndSuperWalk.lean and PureSelect55Bridge.lean, for the Li instance.
-/
module

public import THC.RouteA.Select.OneBodyKernel
public import THC.RouteA.Select.SOSInterface
public import THC.RouteA.Qpe.TwoGearEst

/-!
# `WalkInv`: zero-error Li walk reflection on the post-`PREP_out` invariant (U7 phase I, A5)

`liWalkRefl2InvErrLe_ideal` shows the asymmetric catalysed `R_2` implementation `asymURefl2`
equals the ideal pulled reflection of `U_B = M_s⁻¹ SEL_ideal M_s PREP_out` on the invariant
`PREP_out⁻¹ PostOutInv`. `liWalkKStepRefl2InvErrLe_zero_of_exact` lifts one zero-error step to
`K ≥ 1` walk steps.
-/

@[expose] public section

namespace QC14.RouteA.Select

open QuantumComputationSpecs QuantumComputationSpecs.Algorithms
  QuantumComputationSpecs.Algorithms.P450GroundEnergy
  QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution
open QuantumComputation.Specs QuantumComputation.Specs.P450
open QC14.RouteA.Qpe.TopIntegrationBridge (walkWidth walkCatWidth rSysInWalk rMidInWalk
  rAllInWalk rWalkInWalkCat rCatInWalkCat inMidWalkCat inAllWalkCat tensorWalkCat
  embedMatrix_rWalkInWalkCat_mulVec)
open QC14.RouteA.Qpe.TwoGearQPEPhase5 (InvCatRel invCatRel_mul invCatRel_pow
  tgEmbedUnitary_rWalkInWalkCat_reflIn)
open QC14.RouteA.Prep.Inner (PrepMidSpinFactored liInnerSpinCancel liBXo15UB)
open QC14.RouteA.Select.Pass
open Operator Matrix Circuit QProg
open scoped Matrix ComplexOrder MatrixOrder Circuit.Notation

/-- Li-width copy of the Qpe `WalkRefl2InvErrLe` (body verbatim, widths `x : 9`, `b : 6`). -/
noncomputable def WalkRefl2InvErrLe (wOuter wInner2 : ℕ) (uB : Unitary (2 ^ nUB wOuter wInner2))
    (uRefl2 : Unitary (2 ^ walkCatWidth 11 (mOutUB wOuter) (mMidUB wInner2))) (δStep : ℝ) : Prop :=
  ∃ P_inv : (Fin (2 ^ nUB wOuter wInner2) → ℂ) → Prop,
    (∀ ψ : Fin (2 ^ (2 * 76)) → ℂ,
      P_inv ((rSysInWalk (mOutUB wOuter) (mMidUB wInner2)).tensorState ψ (Pi.single 0 1))) ∧
    (∀ v, P_inv v →
      P_inv ((QubitisedWalk.reflInUnitary (rAllInWalk (mOutUB wOuter) (mMidUB wInner2))).1 *ᵥ v)) ∧
    (∀ v, P_inv v →
      P_inv ((QubitisedWalk.reflPulledUnitary (rMidInWalk (mOutUB wOuter) (mMidUB wInner2)) uB).1 *ᵥ
        v)) ∧
    (∀ v, P_inv v →
      ‖WithLp.toLp 2
          (uRefl2.1 *ᵥ tensorWalkCat v (CircuitModular.phaseGradientLowFactor 11 3) -
            tensorWalkCat
              ((QubitisedWalk.reflPulledUnitary (rMidInWalk (mOutUB wOuter) (mMidUB wInner2)) uB).1
                *ᵥ v)
              (CircuitModular.phaseGradientLowFactor 11 3))‖ ≤
        δStep * ‖WithLp.toLp 2 (tensorWalkCat v (CircuitModular.phaseGradientLowFactor 11 3))‖)

namespace TailShiftThreeGear

/-- Li-width copy of the Qpe `WalkKStepRefl2InvErrLe` (body verbatim, widths `x : 9`, `b : 6`). -/
noncomputable def WalkKStepRefl2InvErrLe (wOuter wInner2 K : ℕ) (uB : Unitary (2 ^ nUB wOuter
    wInner2))
    (uSuper : Unitary (2 ^ walkCatWidth 11 (mOutUB wOuter) (mMidUB wInner2))) (δSuper : ℝ) : Prop :=
  ∃ P_inv : (Fin (2 ^ nUB wOuter wInner2) → ℂ) → Prop,
    (∀ ψ : Fin (2 ^ (2 * 76)) → ℂ,
      P_inv ((rSysInWalk (mOutUB wOuter) (mMidUB wInner2)).tensorState ψ (Pi.single 0 1))) ∧
    (∀ x, P_inv x →
      P_inv ((QubitisedWalk.reflInUnitary (rAllInWalk (mOutUB wOuter) (mMidUB wInner2))).1 *ᵥ x)) ∧
    (∀ x, P_inv x →
      P_inv ((QubitisedWalk.reflPulledUnitary (rMidInWalk (mOutUB wOuter) (mMidUB wInner2)) uB).1 *ᵥ
        x)) ∧
    (∀ x, P_inv x →
      let R₁ := QubitisedWalk.reflInUnitary (rAllInWalk (mOutUB wOuter) (mMidUB wInner2))
      let R₂ := QubitisedWalk.reflPulledUnitary (rMidInWalk (mOutUB wOuter) (mMidUB wInner2)) uB
      let R_K := R₁ * (R₁ * R₂) ^ K
      ‖WithLp.toLp 2 (uSuper.1 *ᵥ tensorWalkCat x (CircuitModular.phaseGradientLowFactor 11 3) -
          tensorWalkCat (R_K.1 *ᵥ x) (CircuitModular.phaseGradientLowFactor 11 3))‖ ≤
        δSuper * ‖WithLp.toLp 2 (tensorWalkCat x (CircuitModular.phaseGradientLowFactor 11 3))‖)

end TailShiftThreeGear

theorem liWalkRefl2InvErrLe_ideal {wOuter wInner2 : ℕ} (prepOutImpl : Unitary (2 ^ mOutUB
    wOuter))
    {prepMid : Fin (2 ^ 9) → Unitary (2 ^ mMidUB wInner2)} (hSpin : PrepMidSpinFactored prepMid)
    (hB58 : ∀ (rc : Fin 285) (m : Fin (2 ^ mMidUB wInner2)),
      58 ≤ ((rBLoc wInner2).extractIndex m).val → (prepMid ⟨rc.val, by omega⟩).1 m 0 = 0)
    {dBit : Fin (2 ^ 9) → Fin (2 ^ 6) → Bool} (hd : LiValidDNegBit dBit)
    {sF sB : Unitary (2 ^ (nUB wOuter wInner2 + 11))}
    (hsF : LiSelCatEqOuterInner wOuter wInner2 sF (liPassFwd wOuter wInner2))
    (hsB : LiSelCatEqOuterInner wOuter wInner2 sB (liPassBwd wOuter wInner2)) :
    WalkRefl2InvErrLe wOuter wInner2
      (liUbDirectXo9PureUnitary prepOutImpl (fun rc ↦ prepMid (liFragEquiv rc))
        (liIdealSelect wOuter wInner2))
      (asymURefl2 prepOutImpl prepMid dBit sF sB) 0 := by
  let Out := (rOutUB wOuter wInner2).embedUnitary prepOutImpl
  let M_s := prepMidDirectXo9MuxUnitary wOuter wInner2 (fun rc ↦ prepMid (liFragEquiv rc))
  let U_ref := M_s⁻¹ * liIdealSelect wOuter wInner2 * M_s
  let K_ref := U_ref * QubitisedWalk.reflMidUnitary (rMidUB wOuter wInner2) * U_ref
  let P_inv : (Fin (2 ^ nUB wOuter wInner2) → ℂ) → Prop := fun v ↦
    PostOutInv wOuter wInner2 prepMid false (Out.1 *ᵥ v)
  have hZ0 (ξ : Fin (2 ^ (2 * 76)) → ℂ) : P_inv (embedKet ξ 0 0) := by
    dsimp only [P_inv, Out]
    rw [QRegister.embedUnitary_val, embedMatrix_rOutUB_mulVec_embedKet]
    exact PostOutInv.sum Finset.univ _ fun o' _ ↦
      .smul _ (.midZero ξ o' fun h ↦ Bool.noConfusion h)
  have hUref_sq : U_ref * U_ref = 1 := by
    have hAssoc : U_ref * U_ref =
        M_s⁻¹ * liIdealSelect wOuter wInner2 * (M_s * M_s⁻¹) *
          liIdealSelect wOuter wInner2 * M_s := by
      dsimp only [U_ref]
      simp only [mul_assoc]
    rw [hAssoc, mul_inv_cancel, mul_one, mul_assoc (M_s⁻¹),
      liIdealSelect_mul_self, mul_one, inv_mul_cancel]
  have hR2Eq : QubitisedWalk.reflPulledUnitary (rMidInWalk (mOutUB wOuter) (mMidUB wInner2))
      (liUbDirectXo9PureUnitary prepOutImpl (fun rc ↦ prepMid (liFragEquiv rc))
        (liIdealSelect wOuter wInner2)) = Out⁻¹ * K_ref * Out := by
    have hrM : rMidInWalk (mOutUB wOuter) (mMidUB wInner2) = rMidUB wOuter wInner2 :=
      CoherentAlias.qreg_ext fun _ ↦ rfl
    have huB : liUbDirectXo9PureUnitary prepOutImpl (fun rc ↦ prepMid (liFragEquiv rc))
        (liIdealSelect wOuter wInner2) = U_ref * Out := rfl
    rw [QubitisedWalk.reflPulledUnitary, QubitisedWalk.reflPulledPair, hrM, huB, _root_.mul_inv_rev,
      inv_eq_of_mul_eq_one_right hUref_sq]
    simp only [K_ref, mul_assoc]
  refine ⟨P_inv, fun ψ ↦ ?_, fun v hv ↦ ?_, fun v hv ↦ ?_, fun v hv ↦ ?_⟩
  · rw [show rSysInWalk (mOutUB wOuter) (mMidUB wInner2) = rSysUB wOuter wInner2 from
      CoherentAlias.qreg_ext fun _ ↦ rfl, ← embedKet_zero_zero_eq_tensorState]
    exact hZ0 ψ
  · dsimp only [P_inv]
    rw [show rAllInWalk (mOutUB wOuter) (mMidUB wInner2) = rAllUB wOuter wInner2 from
        CoherentAlias.qreg_ext fun _ ↦ rfl, QubitisedWalk.reflInUnitary_val, Matrix.sub_mulVec,
      Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_add_neg, Matrix.mulVec_add,
      Matrix.mulVec_smul, ← neg_one_smul ℂ v, Matrix.mulVec_smul]
    refine .add (.smul 2 ?_) (.smul (-1) hv)
    have hv_sum : v = ∑ g : Fin (2 ^ nUB wOuter wInner2), v g • Pi.single g 1 := by
      ext i
      simp [Pi.single_apply]
    rw [hv_sum, Matrix.mulVec_sum, Matrix.mulVec_sum]
    refine PostOutInv.sum Finset.univ _ fun g _ ↦ ?_
    rw [Matrix.mulVec_smul, Matrix.mulVec_smul, single_eq_embedKet g]
    change PostOutInv _ _ _ _ (v g • (Out.1 *ᵥ ((rAllUB wOuter wInner2).basisOutcomeProjector 0 *ᵥ
      _)))
    rw [projAll_mulVec_embedKet]
    by_cases hc : (rOutUB wOuter wInner2).extractIndex g =
        0 ∧ (rMidUB wOuter wInner2).extractIndex g = 0
    · rw [ite_eq_left hc]
      exact .smul (v g) (hZ0 _)
    · rw [ite_eq_right hc, Matrix.mulVec_zero, smul_zero]
      exact .zero
  · obtain ⟨hKId, _⟩ := liKernelStep hSpin hB58 hd hv
    have hOutMulInv : Out.1 * (Out⁻¹).1 = 1 := congrArg Subtype.val (mul_inv_cancel Out)
    dsimp only [P_inv]
    rw [hR2Eq, Submonoid.coe_mul, Submonoid.coe_mul, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec, Matrix.mulVec_mulVec _ Out.1 (Out⁻¹).1, hOutMulInv,
      Matrix.one_mulVec]
    exact hKId
  · obtain ⟨_, hKAs⟩ := liKernelStep hSpin hB58 hd hv
    rw [zero_mul, liURefl2_mulVec_walkCat prepOutImpl prepMid dBit hsF hsB v, hR2Eq]
    let M_a := asymMidMux wOuter wInner2 prepMid
    let K_asym :=
      M_a⁻¹ * (liPassBwd wOuter wInner2 * liDNegUB wOuter wInner2 dBit) * M_a *
      QubitisedWalk.reflMidUnitary (rMidUB wOuter wInner2) *
      (M_a⁻¹ * (liDNegUB wOuter wInner2 dBit * liPassFwd wOuter wInner2) * M_a)
    have hVecEq : (Out⁻¹ * K_asym * Out).1 *ᵥ v = (Out⁻¹ * K_ref * Out).1 *ᵥ v := by
      simp only [Submonoid.coe_mul, ← Matrix.mulVec_mulVec]
      rw [hKAs]
    rw [hVecEq, sub_self, WithLp.toLp_zero, norm_zero]

theorem liWalkKStepRefl2InvErrLe_zero_of_exact {wOuter wInner2 K : ℕ} (hK : 1 ≤ K)
    {uB : Unitary (2 ^ nUB wOuter wInner2)}
    {uRefl2 : Unitary (2 ^ walkCatWidth 11 (mOutUB wOuter) (mMidUB wInner2))}
    (h : WalkRefl2InvErrLe wOuter wInner2 uB uRefl2 0) :
    let R₁c := QubitisedWalk.reflInUnitary (inAllWalkCat 11 (mOutUB wOuter) (mMidUB wInner2))
    TailShiftThreeGear.WalkKStepRefl2InvErrLe wOuter wInner2 K uB
      (uRefl2 * (R₁c * uRefl2) ^ (K - 1)) 0 := by
  intro R₁c
  obtain ⟨P_inv, hInit, hR1, hR2, hErr⟩ := h
  refine ⟨P_inv, hInit, hR1, hR2, ?_⟩
  let mOut := mOutUB wOuter
  let mMid := mMidUB wInner2
  let cat := CircuitModular.phaseGradientLowFactor 11 3
  let R₁ := QubitisedWalk.reflInUnitary (rAllInWalk mOut mMid)
  let R₂ := QubitisedWalk.reflPulledUnitary (rMidInWalk mOut mMid) uB
  have hRelR₁ : InvCatRel P_inv cat R₁c R₁ 0 := by
    refine ⟨hR1, fun v _ ↦ ?_⟩
    rw [zero_mul]
    have heq : R₁c.1 *ᵥ tensorWalkCat v cat = tensorWalkCat (R₁.1 *ᵥ v) cat := by
      dsimp only [R₁c]
      rw [tgEmbedUnitary_rWalkInWalkCat_reflIn, QRegister.embedUnitary_val]
      exact embedMatrix_rWalkInWalkCat_mulVec R₁.1 v cat
    rw [heq, sub_self, WithLp.toLp_zero, norm_zero]
  have hRelR₂ : InvCatRel P_inv cat uRefl2 R₂ 0 := ⟨hR2, hErr⟩
  have hRelW : InvCatRel P_inv cat (R₁c * uRefl2) (R₁ * R₂) 0 := by
    simpa only [zero_add] using invCatRel_mul hRelR₁ hRelR₂
  have hRelSup := invCatRel_mul hRelR₂ (invCatRel_pow hRelW (K - 1))
  have hIdEq : R₁ * (R₁ * R₂) ^ K = R₂ * (R₁ * R₂) ^ (K - 1) := by
    have hm : K = (K - 1) + 1 := by omega
    conv_lhs => rw [hm, pow_succ']
    calc R₁ * ((R₁ * R₂) * (R₁ * R₂) ^ (K - 1))
        = (R₁ * R₁) * R₂ * (R₁ * R₂) ^ (K - 1) := by simp only [mul_assoc]
      _ = R₂ * (R₁ * R₂) ^ (K - 1) := by rw [QubitisedWalk.reflInUnitary_mul_self, one_mul]
  intro v hv
  have hSupV := hRelSup.2 v hv
  rw [← hIdEq] at hSupV
  simpa only [mul_zero, add_zero] using hSupV

end QC14.RouteA.Select
