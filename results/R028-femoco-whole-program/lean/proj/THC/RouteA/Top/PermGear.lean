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

Modified 2026 (QC14 route A, U8c): new file.
-/
module

public import THC.RouteA.Top.PermIdeal

/-!
# The Li gear closure on the Li zero-prefix layout (item 5)

`realizesEst_liGear_of_liBox` is `realizesEst_liGear_of_box` with the walk contract on the Li
layout (`LiCleanWalkRefl2At`) and the walk family wrapped in the wire swap `liPermDyn`. The
transfer hypothesis `hTrans` stays for `uB`; the swap is absorbed by `tsTransfer_liPerm`, which
needs the declared extra hypothesis `hEst` (estimator invariant under the ancilla swap; holds for
`p450TailShiftEst`, see `p450TailShiftEst_liPerm`).
-/

@[expose] public section

namespace QC14.RouteA.Top.Perm
open QuantumComputationSpecs QuantumComputationSpecs.Algorithms
  QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution
open QuantumComputation.Specs QuantumComputation.Specs.P450
open Operator QProg Matrix HermitianMat Circuit Real
open QC14.RouteA.Qpe.BlockEncodingCore
open QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution.XMeasCircuit
  (dynOnRegister count_dynOnRegister)
open QC14.RouteA.Qpe.TopIntegrationBridge
open QC14.RouteA.Qpe.Cat11CompactPhase2Bridge
open QC14.RouteA.Qpe.DihedralWalkQPE
open QC14.RouteA.Qpe.DihedralWalkQPE.BlockReflection
open QC14.RouteA.Qpe.DihedralWalkQPE.ApproxIqft16
open QC14.RouteA.Qpe.DihedralWalkQPE.PhaseSwar
open QC14.RouteA.Qpe.DihedralWalkQPE.SineWindowFlexM
open QC14.RouteA.Qpe.DihedralWalkQPE.MultiGearQPE (
  outRemWidth outZeroPrefixReg combARem combAncillas combQubits combWalkCatReg
  combWalkReflRegs combWalkReflCovers comb_hbScr16
  CleanWalkRefl2 WalkRefl2ErrLe P450RefVarBound ReordSosHyp RealizesP450GroundQPE
  tensorWalkCat_smul_right
  approxPhaseGrad11Ray exactPhaseGrad11RayUnitary norm_phaseGrad11RayScalar
  exactPhaseGrad11RayUnitary_mulVec_zero approxPhaseGrad11Ray_count_toff
  approxPhaseGrad11Ray_count_t norm_approxPhaseGrad11Ray_sub_le
)
open QC14.RouteA.Qpe.TwoGearBox
open QC14.RouteA.Qpe.TailShiftBox
open QC14.RouteA.Qpe.TwoGearQPEPhase5
open QC14.RouteA.Qpe.TwoGearBondDefer
open QC14.RouteA.Qpe.TailShiftWindow46847
open QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution.Comparators hiding CleanRealizes
open QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution.Comparators.ComparatorProofs
open scoped Matrix BigOperators Matrix.Norms.L2Operator
open QC14.RouteA.Qpe.TailShiftThreeGear
open QC14.RouteA.Qpe.SevenGearBondDefer
open QC14.RouteA.Qpe.SevenGearBondDefer
open QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution.XMeasCircuit
open QC14.RouteA.Top.Layout QC14.RouteA.Top.Gear

theorem realizesEst_liGear_of_liBox {Var : Type} [Fintype Var] [DecidableEq Var] {n : ℕ}
    [NeZero (2 ^ n)] (sRem : ℕ) (v : Var) (pWalk : (s : ℕ) → ℕ → DynamicCircuit Var (liN s))
    (Hblk Hex : Operator (2 ^ (2 * 76)))
    (uB : Unitary (2 ^ nUB 10 19)) {eLB Λ : ℝ}
    (estimate : Fin (2 ^ combAncillasB 10 19 5 14 sRem) → ℝ)
    (rSys : QRegister (2 * 76) n) (rAnc : QRegister (combAncillasB 10 19 5 14 sRem) n)
    (hdisj : rSys.DisjointWires rAnc) (hsRem : 46 ≤ sRem)
    (hWin : threeGearWin_Li_11_8.toCirc = threeGearWinCirc_Li_11_8)
    (hIqft : ∃ (ζ : ℂ) (hζ : ‖ζ‖ = 1),
      ‖fastIqft17Circuit.eval.1 - (phasedIqftUnitary 17 ζ hζ).1‖ ≤ 42 / 10 ^ 9)
    (hBox : TailShiftRayQuantSuperBox 68095 32 11 8 cLi w5 0 0 0 0 dhLi eLi gLi fLi kpLi)
    (hGap : (eLi + 0.1) - eLB ≤ gLi) (hEff : spectralAmpEffNorm Λ gLi ≤ fLi)
    (hWalk : ∀ s, s = sRem ∨ s = sRem - 6 → ∀ K, 1 ≤ K →
      ∃ uK : Unitary (2 ^ walkCatWidth 11 (mOutUB 10) (mMidUB 19)),
      LiCleanWalkRefl2At 17 0 s v uK (pWalk s K) ∧
      QC14.RouteA.Qpe.TailShiftThreeGear.WalkKStepRefl2InvErrLe 10 19 K uB uK 0)
    (hTrans : TailShiftEstTransferHyp Hblk Hex (fswapUninterleave 76).eval eLB Λ 10 19 5 14 68095
      sRem uB threeGearWin_Li_11_8.base.uIdeal dhLi eLi gLi kpLi estimate)
    (hEst : ∀ a, estimate ((liAncReg sRem).extractIndex a) = estimate a) :
    RealizesP450GroundQPETS Hex rSys rAnc hdisj estimate
      (liGearProg sRem v (fun s K ↦ liPermDyn s (pWalk s K)) rSys rAnc) := by
  refine realizesEst_liGear_of_box sRem v (fun s K ↦ liPermDyn s (pWalk s K)) Hblk Hex
    (liUBPerm uB) estimate rSys rAnc hdisj hsRem hWin hIqft hBox hGap hEff ?_
    (tsTransfer_liPerm hEst hTrans)
  intro s hs K hK
  obtain ⟨uK, c, e⟩ := hWalk s hs K hK
  exact ⟨liCatPerm uK, cleanWalkRefl2At_liPerm s v c, walkKStep_liPerm K uB uK 0 e⟩

theorem liPermGearProg_count_toff {Var : Type} {n : ℕ} (sRem : ℕ) (v : Var)
    (pWalk : (s : ℕ) → ℕ → DynamicCircuit Var (liN s))
    (rSys : QRegister (2 * 76) n) (rAnc : QRegister (combAncillasB 10 19 5 14 sRem) n)
    (hWalk0 : ∀ s K, (pWalk s K).count .TOFF = 0) :
    (liGearProg sRem v (fun s K ↦ liPermDyn s (pWalk s K)) rSys rAnc).count .TOFF = 0 :=
  liGearProg_count_toff sRem v _ rSys rAnc fun s K ↦ (liPermDyn_count s _ _).trans (hWalk0 s K)

theorem liPermGearProg_count_t {Var : Type} {n : ℕ} (sRem : ℕ) (v : Var)
    (pWalk : (s : ℕ) → ℕ → DynamicCircuit Var (liN s))
    (rSys : QRegister (2 * 76) n) (rAnc : QRegister (combAncillasB 10 19 5 14 sRem) n)
    {tStep tRefl : ℕ} (hRefl : 58 ≤ tRefl)
    (hWalkT : ∀ s K, 1 ≤ K → (pWalk s K).count .T ≤ K * tStep + (K - 1) * tRefl) :
    (liGearProg sRem v (fun s K ↦ liPermDyn s (pWalk s K)) rSys rAnc).count .T ≤
      liGearTCount tStep tRefl :=
  liGearProg_count_t sRem v _ rSys rAnc hRefl fun s K hK ↦
    (liPermDyn_count s _ _).le.trans (hWalkT s K hK)

end QC14.RouteA.Top.Perm
