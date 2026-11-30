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

Modified 2026 (QC14 route A): composition skeleton of U8 and U10.
Statements copied from the frozen statement files of units still in progress, as `sorry`
stand-ins.
-/
module

public import THC.RouteA.Select.PassWit
public import THC.RouteA.Select.PassCount
public import THC.RouteA.Select.PassBranches
public import THC.RouteA.Select.PassComm
public import THC.RouteA.Select.SliceClean
public import THC.RouteA.Prep.OuterExports
public import THC.RouteA.Select.IdealBlock
public import THC.RouteA.Select.IdealMux
public import THC.RouteA.Qpe.DWBase
public import THC.RouteA.Qpe.TailShiftThreeGear
public import THC.RouteA.Qpe.TailShiftThreeGearC
public import THC.RouteA.Qpe.LiWindow
public import THC.RouteA.Qpe.LiBoxes
public import THC.RouteA.Qpe.LiIqftCheck
public import THC.RouteA.Prep.Layout
public import THC.RouteA.Prep.Inner.Layout
public import THC.RouteA.Prep.Inner.UniformDefs
public import THC.RouteA.Prep.Uniform.Word16
public import THC.RouteA.Prep.Uniform.Ideal
public import THC.RouteA.Engine.FermionPerm
public import THC.RouteA.LiSosTables
public import THC.RouteA.LiRefVar
public import THC.RouteA.Top.GearProg
public import THC.RouteA.Top.GearReal
public import THC.RouteA.Prep.Inner.Legs.Fwd
public import THC.RouteA.Prep.Inner.Legs.Turn
public import THC.RouteA.Prep.Inner.Legs.Bwd
public import THC.RouteA.Top.Refl
public import THC.RouteA.Prep.Inner.Spec5
public import THC.RouteA.Top.AgreeDefs
public import THC.RouteA.Top.Agree.Outer
public import THC.RouteA.Top.Agree.Inner

/-!
# Pending stand-ins for the U8 + U10 skeleton

Every `sorry` in this file is a stand-in for a declaration of a unit still in progress, tagged
`-- PENDING <unit>`. Names are kept, under a `Pending` sub-namespace of the source namespace.
`liHBlocked` now comes from `Top/AgreeDefs` (U8a, identical text).
-/

@[expose] public section


/-! ## U7 phase J: proved and rechecked (Select/Slice, commit dee334f; Select/SliceClean,
commit d48d5f6); the stand-ins are replaced by the imports above. -/

/-! ## U6 phase 5: the leg defs `liInnerFwd/Turn/Bwd` and their six counts (`Prep/Inner/Spec5`) are proved; those stand-ins are replaced by the import. `liInnerFwd_wp` is proved (`Prep/Inner/Legs/Fwd`) and imported (the DistKetCol helper `liHi` was renamed `liHiCol`). The Turn and Bwd wp theorems are proved (`Prep/Inner/Legs/Turn`, `Legs/Bwd`) and imported. -/

namespace QC14.RouteA.Prep.Inner.Pending
open QuantumComputationSpecs QuantumComputationSpecs.Algorithms
  QuantumComputationSpecs.Algorithms.P450GroundEnergy
  QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution
open QC14.RouteA.Select (mMidUB nUB rMidUB asymMidMux)
open Operator Matrix QProg

-- U6 liInnerFwd_wp: proved in Prep/Inner/Legs/Fwd.lean (commit 15ed9db), imported;
-- the liHi clash is resolved by renaming the DistKetCol helper to liHiCol.

-- U6 liInnerTurn_wp and liInnerBwd_wp: proved in Prep/Inner/Legs/Turn.lean and Legs/Bwd.lean
-- (commit 2b80e4d), imported; the stand-ins are removed.

end QC14.RouteA.Prep.Inner.Pending

/-! ## U5 phase F: proved and rechecked (Prep/OuterExports, commit 13c5d01); the 13
stand-ins are replaced by that import. U8a: `liAgreesOnElectronSector_fullQuant` is proved in
`Top/Agree/Outer.lean` (namespace `QC14.RouteA.Prep`) and `liInner_agree` is
`Top.liInner_agree_of Prep.liPrepOutIdeal Prep.liIdealValid` (`Top/Agree/Inner.lean`); the stand-ins are
removed. -/

/-! ### Top-level pending interfaces (U8)

The reduced reflection `liReflIn`, the walk-level composition `liWalk_contract` and the refvar bound have no
importable source yet. The U10 closure (`liN`, `liGearTCount`, `liGearProg` and its theorems) is proved in
`Top/GearProg` and `Top/GearReal` (namespace `QC14.RouteA.Top.Gear`) and imported. -/

namespace QC14.RouteA.Top.Pending

open QuantumComputationSpecs QuantumComputationSpecs.Algorithms
  QuantumComputationSpecs.Algorithms.P450GroundEnergy
  QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution
open QuantumComputation.Specs QuantumComputation.Specs.P450
open Operator QProg Matrix HermitianMat Circuit Real
open QC14.RouteA.Qpe.BlockEncodingCore
open QC14.RouteA.Qpe.TopIntegrationBridge
open QC14.RouteA.Qpe.Cat11CompactPhase2Bridge
open QC14.RouteA.Qpe.DihedralWalkQPE
open QC14.RouteA.Qpe.DihedralWalkQPE.MultiGearQPE (exactPhaseGrad11RayUnitary)
open QC14.RouteA.Qpe.TwoGearBox
open QC14.RouteA.Qpe.TailShiftBox
open QC14.RouteA.Qpe.TwoGearQPEPhase5
open QC14.RouteA.Qpe.TailShiftWindow46847
open QC14.RouteA.Qpe.TailShiftThreeGear (TailShiftEstTransferHyp RealizesP450GroundQPETS)
open QC14.E8.LiSpec
open scoped Matrix BigOperators Matrix.Norms.L2Operator

open QC14.RouteA.Top.Gear (liN)

-- U8 liReflIn and its counts (T 92, TOFF 0): proved in Top/Refl.lean (namespace QC14.RouteA.Top,
--, commit 68b4fef), imported; the stand-ins are removed.

/-- Pure `U_B` of the Li walk: implemented outer word `liWord16`, inner `liMainInner`,
ideal select at Select widths `(9, 18)`. -/
noncomputable abbrev liUB : Unitary (2 ^ Select.nUB 9 18) :=
  Select.liUbDirectXo9PureUnitary (Prep.liPrepOutWordImpl Prep.liWord16)
    (fun rc ↦ Prep.Inner.liMainInner (Select.liFragEquiv rc)) (Select.liIdealSelect 9 18)

/-- Walk-local registers. -/
abbrev liRMain (sRem : ℕ) : QRegister (Select.nUB 9 18 + 11) (liN sRem) :=
  combWalkCatRegAt 17 10 19 5 14 0 sRem

abbrev liRScr (sRem : ℕ) : QRegister sRem (liN sRem) :=
  combScrUbRegAt 17 10 19 5 14 0 sRem

-- U8 walk contract: the Qpe-layout stand-in (false for the Li legs, finding M4) is removed. The
-- proved Li-layout contract is Top.WClose.liWalk_contract_li, carried to the P450 layout of
-- the gear closure by Top.Perm.realizesEst_liGear_of_liBox.

-- U10-refvar swapped in: `QC14.RouteA.li_refVarBound_dec` (THC/RouteA/LiRefVar.lean:57)
-- is imported directly; THC/Core/Energy, GivensPlane, JWPauli, OneBodyRank, SpinBlock now import
-- THC.RouteA.Engine.* in place of the identical THC.Reuse.* copies, so no clash remains.

end QC14.RouteA.Top.Pending

end
