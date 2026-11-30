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

Modified 2026 (QC14 route A): adapted from DeepMind lean-discoveries a88de8f, MobiusSubcubeWalk.lean, NoNegSOSWalkAux.lean and NoNegSOSAndSuperWalk.lean, for the Li instance.
-/
module

public import THC.RouteA.Select.IdealMux

/-!
# `SOSInterface`: the asymmetric catalyzed walk reflection (QC14 route A, U7 phase I)

`ubCustomMuxCatUnitary`, `asymURefl2` and the factorisation of `asymURefl2` on product states
`v ⊗ cat` through the pure asymmetric kernel.
-/

@[expose] public section

namespace QC14.RouteA.Select

open QuantumComputationSpecs QuantumComputationSpecs.Algorithms
  QuantumComputationSpecs.Algorithms.P450GroundEnergy
  QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution
open QuantumComputation.Specs QuantumComputation.Specs.P450
open QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution.BlockEncodingCore
  (muxUnitary muxUnitary_mulVec_of_proj)
open QC14.RouteA.Qpe.TopIntegrationBridge (walkWidth walkCatWidth rSysInWalk rMidInWalk
  rAllInWalk rWalkInWalkCat rCatInWalkCat inMidWalkCat inAllWalkCat tensorWalkCat)
open QC14.RouteA.Select.Pass
open Operator Matrix Circuit QProg
open scoped Matrix ComplexOrder MatrixOrder Circuit.Notation

/-- `U_B` with a custom mid preparation `M_impl` around a catalyzed `selectCat`. -/
noncomputable def ubCustomMuxCatUnitary {wOuter wInner2 kCat : ℕ} (M_impl : Unitary (2 ^ nUB wOuter
    wInner2))
    (prepOutImpl : Unitary (2 ^ mOutUB wOuter)) (selectCat : Unitary (2 ^ (nUB wOuter wInner2 +
      kCat))) :
    Unitary (2 ^ (nUB wOuter wInner2 + kCat)) :=
  (rUBInCat wOuter wInner2 kCat).embedUnitary M_impl⁻¹ * selectCat *
    (rUBInCat wOuter wInner2 kCat).embedUnitary M_impl *
    ((rUBInCat wOuter wInner2 kCat).compose (rOutUB wOuter wInner2)).embedUnitary prepOutImpl

/-- Asymmetric two-pass catalyzed walk reflection with `D_neg` on both halves. -/
noncomputable abbrev asymURefl2 {wOuter wInner2 : ℕ} (prepOutImpl : Unitary (2 ^ mOutUB wOuter))
    (prepMid : Fin (2 ^ 9) → Unitary (2 ^ mMidUB wInner2)) (dBit : Fin (2 ^ 9) → Fin (2 ^ 6) → Bool)
    (sF sB : Unitary (2 ^ (nUB wOuter wInner2 + 11))) :
    Unitary (2 ^ walkCatWidth 11 (mOutUB wOuter) (mMidUB wInner2)) :=
  QubitisedWalk.reflPulledPair (inMidWalkCat 11 (mOutUB wOuter) (mMidUB wInner2))
    (ubCustomMuxCatUnitary (asymMidMux wOuter wInner2 prepMid) prepOutImpl (dNegCat wOuter wInner2
      dBit * sF))
    (ubCustomMuxCatUnitary (asymMidMux wOuter wInner2 prepMid) prepOutImpl
      (sB * dNegCat wOuter wInner2 dBit)⁻¹)⁻¹

theorem liTensorWalkCat_eq_tensorUBCat {wOuter wInner2 : ℕ}
    (u : Fin (2 ^ nUB wOuter wInner2) → ℂ) (cat : Fin (2 ^ 11) → ℂ) :
    tensorWalkCat (bCat := 11) (mOut := mOutUB wOuter) (mMid := mMidUB wInner2) u cat =
      tensorUBCat u cat :=
  rfl

theorem liURefl2_mulVec_walkCat {wOuter wInner2 : ℕ} (prepOutImpl :
    Unitary (2 ^ mOutUB wOuter))
    (prepMid : Fin (2 ^ 9) → Unitary (2 ^ mMidUB wInner2)) (dBit : Fin (2 ^ 9) → Fin (2 ^ 6) → Bool)
    {sF sB : Unitary (2 ^ (nUB wOuter wInner2 + 11))}
    (hsF : LiSelCatEqOuterInner wOuter wInner2 sF (liPassFwd wOuter wInner2))
    (hsB : LiSelCatEqOuterInner wOuter wInner2 sB (liPassBwd wOuter wInner2))
    (v : Fin (2 ^ nUB wOuter wInner2) → ℂ) :
    let M_a := asymMidMux wOuter wInner2 prepMid
    let Out := (rOutUB wOuter wInner2).embedUnitary prepOutImpl
    let K_asym :=
      M_a⁻¹ * (liPassBwd wOuter wInner2 * liDNegUB wOuter wInner2 dBit) * M_a *
      QubitisedWalk.reflMidUnitary (rMidUB wOuter wInner2) *
      (M_a⁻¹ * (liDNegUB wOuter wInner2 dBit * liPassFwd wOuter wInner2) * M_a)
    let cat := Solution.CircuitModular.phaseGradientLowFactor 11 3
    (asymURefl2 prepOutImpl prepMid dBit sF sB).1 *ᵥ tensorWalkCat v cat =
      tensorWalkCat ((Out⁻¹ * K_asym * Out).1 *ᵥ v) cat := by
  intro M_a Out K_asym cat
  let rMidCat := inMidWalkCat 11 (mOutUB wOuter) (mMidUB wInner2)
  have hemb (A : Unitary (2 ^ nUB wOuter wInner2)) (x : Fin (2 ^ nUB wOuter wInner2) → ℂ) :
      ((rUBInCat wOuter wInner2 11).embedUnitary A).1 *ᵥ tensorUBCat x cat = tensorUBCat (A.1 *ᵥ
        x) cat :=
    embedMatrix_rUBInCat_mulVec_tensorUBCat A.1 x cat
  have hRmidCat (u : Fin (2 ^ nUB wOuter wInner2) → ℂ) : (QubitisedWalk.reflMidUnitary rMidCat).1 *ᵥ
      tensorUBCat u cat = tensorUBCat ((QubitisedWalk.reflMidUnitary (rMidUB wOuter wInner2)).1 *ᵥ
          u) cat := by
    have hrMid : rMidCat = (rUBInCat wOuter wInner2 11).compose (rMidUB wOuter wInner2) :=
      CoherentAlias.qreg_ext fun i ↦ by
        simp [rMidCat, inMidWalkCat, rUBInCat, rMidUB, rWalkInWalkCat, rMidInWalk]
    have hP : QubitisedWalk.projMid rMidCat =
        (rUBInCat wOuter wInner2 11).embedMatrix (QubitisedWalk.projMid
            (rMidUB wOuter wInner2)) := by
      dsimp only [QubitisedWalk.projMid, QRegister.basisOutcomeProjector]
      rw [hrMid, QRegister.embedMatrix_compose]
    rw [QubitisedWalk.reflMidUnitary_val, QubitisedWalk.reflMidUnitary_val, Matrix.sub_mulVec,
      Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
      Matrix.smul_mulVec, hP, embedMatrix_rUBInCat_mulVec_tensorUBCat]
    ext g
    dsimp only [tensorUBCat, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hBwdInv : (ubCustomMuxCatUnitary M_a prepOutImpl (sB * dNegCat wOuter wInner2 dBit)⁻¹)⁻¹ =
      (rUBInCat wOuter wInner2 11).embedUnitary Out⁻¹ *
        (rUBInCat wOuter wInner2 11).embedUnitary M_a⁻¹ * sB *
        dNegCat wOuter wInner2 dBit * (rUBInCat wOuter wInner2 11).embedUnitary M_a := by
    dsimp only [ubCustomMuxCatUnitary, Out]
    rw [QRegister.embedUnitary_compose]
    simp only [_root_.mul_inv_rev, inv_inv, QRegister.embedUnitary_inv, mul_assoc]
  rw [liTensorWalkCat_eq_tensorUBCat, liTensorWalkCat_eq_tensorUBCat]
  dsimp only [asymURefl2, QubitisedWalk.reflPulledPair]
  change (_ * QubitisedWalk.reflMidUnitary rMidCat *
    ubCustomMuxCatUnitary M_a prepOutImpl (dNegCat wOuter wInner2 dBit * sF)).1 *ᵥ _ = _
  rw [hBwdInv]
  dsimp only [ubCustomMuxCatUnitary, dNegCat, Out]
  rw [QRegister.embedUnitary_compose]
  simp only [Submonoid.coe_mul, ← Matrix.mulVec_mulVec]
  rw [hemb, hemb, hsF, hemb, hemb, hRmidCat, hemb, hemb, hsB, hemb, hemb]
  dsimp only [K_asym]
  simp only [Submonoid.coe_mul, ← Matrix.mulVec_mulVec]

end QC14.RouteA.Select
