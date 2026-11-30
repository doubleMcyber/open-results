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

Modified 2026 (QC14 route A): the reduced input reflection `R₀` of the Li walk,
adapted from DeepMind lean-discoveries a88de8f, BellPersistCore.lean (`reflInSliceDyn`,
`cleanRealizesSetReflInSliceDyn`), on the Li zero prefixes of `Top/Layout.lean`.
-/
module

public import THC.RouteA.Top.Layout
public import THC.RouteA.Top.GearProg

/-!
# The Li reduced reflection `liReflIn`

`liReflIn v sRem` is `QubitisedWalk.reflInDyn` on the 25 active `(out, mid)` wires of the Li
layout (`Layout.liWalkReflRegs.inAll`) with the clean scratch block `rScrLoc` as scratch. It has
`4 * (25 - 2) = 92` `T` gates and no Toffoli gates (`liReflIn_count_t`, `liReflIn_count_toff`).
`liReflIn_clean` shows it realizes the full input reflection `reflInUnitary (inAllWalkCat ..)`
on the Li clean subspace (`Layout.LiCleanWalkRefl2At`).
-/

@[expose] public section

namespace QC14.RouteA.Top
open QuantumComputationSpecs QuantumComputationSpecs.Algorithms
  QuantumComputationSpecs.Algorithms.P450GroundEnergy
  QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution
open QuantumComputation.Specs QuantumComputation.Specs.P450
open Operator QProg Matrix
open QC14.RouteA.Qpe.BlockEncodingCore
open QC14.RouteA.Qpe.TopIntegrationBridge
open QC14.RouteA.Qpe.Cat11CompactPhase2Bridge
open QC14.RouteA.Qpe.DihedralWalkQPE.MultiGearQPE
open QC14.RouteA.Qpe.TwoGearQPEPhase5
open QC14.RouteA.Top.Gear (liN)
open QC14.RouteA.Top.Layout

/-- Li reduced input reflection `R₀` on `liN sRem` (`92` `T`, `0` `TOFF`). -/
noncomputable def liReflIn {Var : Type} (v : Var) (sRem : ℕ) :
    DynamicCircuit Var (liN sRem) :=
  QubitisedWalk.reflInDyn v
    ((combWalkCatRegAt 17 10 19 5 14 0 sRem).compose liWalkReflRegs.inAll)
    (rScrLoc 17 11 (mOutUB 10) (mMidUB 19) 0 (combARem 10 19 5 14) (midRemWidth 19 14) sRem)
    liWalkReflRegs.haPos
    (scr_ge_reflIn 17 0 (combARem 10 19 5 14) (midRemWidth 19 14) sRem)
    (QubitisedWalk.disjointWires_compose_left
      (rWalkCatLoc_disjoint_rScrLoc 17 11 (mOutUB 10) (mMidUB 19) 0 (combARem 10 19 5 14)
        (midRemWidth 19 14) sRem))

theorem liReflIn_count_toff {Var : Type} (v : Var) (sRem : ℕ) :
    (liReflIn v sRem).count .TOFF = 0 := by
  rw [liReflIn, QubitisedWalk.reflInDyn_count_toff]

theorem liReflIn_count_t {Var : Type} (v : Var) (sRem : ℕ) :
    (liReflIn v sRem).count .T = 92 := by
  rw [liReflIn, QubitisedWalk.reflInDyn_count_t]; decide

/-- `liReflIn` realizes the full input reflection on the Li clean subspace. -/
theorem liReflIn_clean {Var : Type} [Fintype Var] [DecidableEq Var] (v : Var) (sRem : ℕ) :
    LiCleanWalkRefl2At 17 0 sRem v
      (QubitisedWalk.reflInUnitary (inAllWalkCat 11 (mOutUB 10) (mMidUB 19)))
      (liReflIn v sRem) := by
  let aRem := combARem 10 19 5 14
  let mRem := midRemWidth 19 14
  let refl := liWalkReflRegs
  let rMain := combWalkCatRegAt 17 10 19 5 14 0 sRem
  let rScr := rScrLoc 17 11 (mOutUB 10) (mMidUB 19) 0 aRem mRem sRem
  let rFull := rFullZeroLoc 17 11 (mOutUB 10) (mMidUB 19) 0 aRem mRem sRem liAncZero
  have hBase : XMeasCircuit.CleanRealizes v rMain rScr
      (QubitisedWalk.reflInUnitary refl.inAll) (liReflIn v sRem) :=
    QubitisedWalk.reflInDyn_cleanRealizes v rMain refl.inAll rScr refl.haPos
      (scr_ge_reflIn 17 0 aRem mRem sRem)
      (QubitisedWalk.disjointWires_compose_left
        (rWalkCatLoc_disjoint_rScrLoc 17 11 (mOutUB 10) (mMidUB 19) 0 aRem mRem sRem))
  have hEmb {w : ℕ} (sub : QRegister w (walkCatWidth 11 (mOutUB 10) (mMidUB 19))) :
      (rMain.embedUnitary (QubitisedWalk.reflInUnitary sub)).1 =
        (2 : ℂ) • (rMain.compose sub).basisOutcomeProjector 0 - 1 := by
    change rMain.embedMatrix ((2 : ℂ) • sub.basisOutcomeProjector 0 - 1) = _
    rw [QubitisedWalk.embedMatrix_sub_local, QRegister.embedMatrix_smul, QRegister.embedMatrix_one,
      CleanDyn.compose_basisOutcomeProjector]
  have hComm : (rMain.embedUnitary (QubitisedWalk.reflInUnitary refl.inAll)).1 *
      rFull.basisOutcomeProjector 0 =
      rFull.basisOutcomeProjector 0 *
        (rMain.embedUnitary (QubitisedWalk.reflInUnitary refl.inAll)).1 := by
    rw [hEmb, SelectSwapQROM.basisOutcomeProjector_zero_eq_zeroProjOn,
      SelectSwapQROM.basisOutcomeProjector_zero_eq_zeroProjOn,
      Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
      smul_mul_assoc, mul_smul_comm, SelectSwapQROM.zeroProjOn_mul_union,
      Finset.union_comm, ← SelectSwapQROM.zeroProjOn_mul_union]
  have hCov2 := (liWalkReflCovers 17 0 sRem).2
  refine (XMeasCircuit.CleanRealizes.absorbCleanActive hBase
    (by rw [image_rFullZeroLoc]; exact Finset.subset_union_left) rfl
    (by rw [← Matrix.mul_assoc, ← hComm, Matrix.mul_assoc,
          rFull.basisOutcomeProjector_mul_self 0])).congrUnitary ?_
  rw [hEmb, hEmb, Matrix.sub_mul, Matrix.sub_mul, Matrix.one_mul, smul_mul_assoc, smul_mul_assoc,
    SelectSwapQROM.basisOutcomeProjector_zero_eq_zeroProjOn,
    SelectSwapQROM.basisOutcomeProjector_zero_eq_zeroProjOn,
    SelectSwapQROM.basisOutcomeProjector_zero_eq_zeroProjOn,
    SelectSwapQROM.zeroProjOn_mul_union, SelectSwapQROM.zeroProjOn_mul_union, hCov2]

end QC14.RouteA.Top
