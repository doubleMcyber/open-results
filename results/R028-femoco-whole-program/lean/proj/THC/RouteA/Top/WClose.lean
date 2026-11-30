/-
QC14 route A (unit U8d): close the Li walk contract. `liWalk_contract_li` is
`liWalk_contract_of` with `rUB := lsUB sRem`, `rOut := lsOut sRem`, and `hRUB`, `hROut`,
`hInTurn`, `hInBwd` (U6, `liInnerTurn_wp`, `liInnerBwd_wp`) and `hPresIn` discharged.
-/
module

public import THC.RouteA.Top.WalkContract
public import THC.RouteA.Prep.Inner.Legs.Turn
public import THC.RouteA.Prep.Inner.Legs.Bwd
public import THC.RouteA.Prep.Inner.PresIn

@[expose] public section

namespace QC14.RouteA.Top.WClose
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
open QC14.RouteA.Top (wLiRMain wLiRScr wLiUB liReflIn liWalkKStep_ideal)
open QC14.RouteA.Top.WalkStep
open QC14.RouteA.Top.WalkLi

open QC14.RouteA.Top.WalkContract

/-! ## Registers (Top/Top.lean `liRUB`, `liROut`, expanded; Top.lean is not imported) -/

/-- `liRUB s` is the walk-local `U_B` block `lsUB s`, for any proof `h` of the block bound. -/
theorem liRUB_eq_lsUB (s : ℕ) (h : 0 + Select.nUB 9 18 ≤ Select.nUB 9 18 + 11) :
    (combWalkCatRegAt 17 10 19 5 14 0 s).compose (QRegister.block 0 (Select.nUB 9 18) h) =
      lsUB s := rfl

/-- `liROut s` is the walk-local out block `lsOut s`. -/
theorem liROut_eq_lsOut (s : ℕ) (h : 0 + Select.nUB 9 18 ≤ Select.nUB 9 18 + 11) :
    ((combWalkCatRegAt 17 10 19 5 14 0 s).compose
      (QRegister.block 0 (Select.nUB 9 18) h)).compose (Select.rOutUB 9 18) = lsOut s := rfl

/-- The same equalities with both sides fully expanded. -/
theorem liRUB_eq_expanded (s : ℕ) (h : 0 + Select.nUB 9 18 ≤ Select.nUB 9 18 + 11) :
    (combWalkCatRegAt 17 10 19 5 14 0 s).compose (QRegister.block 0 (Select.nUB 9 18) h) =
      (wLiRMain s).compose (Select.Pass.rUBInCat 9 18 11) := rfl

theorem liROut_eq_expanded (s : ℕ) (h : 0 + Select.nUB 9 18 ≤ Select.nUB 9 18 + 11) :
    ((combWalkCatRegAt 17 10 19 5 14 0 s).compose
      (QRegister.block 0 (Select.nUB 9 18) h)).compose (Select.rOutUB 9 18) =
      ((wLiRMain s).compose (Select.Pass.rUBInCat 9 18 11)).compose (Select.rOutUB 9 18) := rfl

/-! ## `hPresIn` -/

/-- `hPresIn` of `liWalk_contract_of`, exactly as stated there. -/
theorem liPresIn (sRem : ℕ) : ∀ V : Unitary (2 ^ (Select.nUB 9 18 + 11)),
      Prep.LiPreservesWires ((wLiRMain sRem).embedUnitary V).1
        ((((wLiRMain sRem).compose (Select.Pass.rUBInCat 9 18 11)).compose
          (Select.rAllUB 9 18)).image ∪ (wLiRScr sRem).image) →
      Prep.LiPreservesWires
        ((wLiRMain sRem).embedUnitary
          (lsPulled (Select.asymMidMux 9 18 Prep.Inner.liMainInner) V)).1
        ((lsOut sRem).image ∪ lsExt sRem) := fun V hV ↦
  Prep.Inner.liPresIn_gen (wLiRMain sRem) (wLiRScr sRem).image
    (SelectSwapQROM.disjoint_image_of_disjointWires (ls_ub_scr sRem)) V hV

/-! ## The closed Li walk contract -/

theorem liWalk_contract_li {Var : Type} [Fintype Var] [DecidableEq Var] (sRem : ℕ)
    (hs : 4096 ≤ sRem) (v : Var) (K : ℕ) (hK : 1 ≤ K)
    (hdisj : (wLiRMain sRem).DisjointWires (wLiRScr sRem))
    (rScr5 : QRegister 112 (liN sRem))
    (hOS : (lsOut sRem).DisjointWires rScr5) (hUS : (lsUB sRem).DisjointWires (wLiRScr sRem))
    (hFwd : SelectSwapQROM.CleanRealizesSet v (wLiRScr sRem).image
      ((lsOut sRem).embedUnitary (Prep.liPrepOutWordImpl Prep.liWord16))
      (Prep.liPrepOutFwd Prep.liWord16 v (lsOut sRem) rScr5 le_rfl hOS))
    (hBwd : SelectSwapQROM.CleanUnloadsSet v
      ((wLiRScr sRem).image ∪ ((lsOut sRem).compose Prep.liTag5Loc).image)
      ((lsOut sRem).compose Prep.liTag5Loc).image
      ((lsOut sRem).embedUnitary (Prep.liPrepOutWordImpl Prep.liWord16)) 1
      (Prep.liPrepOutBwd Prep.liWord16 v (lsOut sRem) rScr5 (by norm_num) hOS))
    (hInFwd : SelectSwapQROM.CleanRealizesSet v (wLiRScr sRem).image
      ((lsUB sRem).embedUnitary (Select.asymMidMux 9 18 Prep.Inner.liMainInner))
      (Prep.Inner.liInnerFwd (lsUB sRem) (wLiRScr sRem) 768 le_rfl (by omega) hUS v)) :
    ∃ uK : Unitary (2 ^ walkCatWidth 11 (mOutUB 10) (mMidUB 19)),
      LiCleanWalkRefl2At 17 0 sRem v uK
        (Select.Slice.liSelectRun 9 18 K (by decide) hs v (wLiRMain sRem) (wLiRScr sRem)
          (liReflIn v sRem)
          (Prep.liPrepOutFwd Prep.liWord16 v (lsOut sRem) rScr5 le_rfl hOS)
          (Prep.liPrepOutBwd Prep.liWord16 v (lsOut sRem) rScr5 (by norm_num) hOS)
          (Prep.Inner.liInnerFwd (lsUB sRem) (wLiRScr sRem) 768 le_rfl (by omega) hUS v)
          (Prep.Inner.liInnerTurn (lsUB sRem) (wLiRScr sRem) 768 le_rfl (by omega) hUS v)
          (Prep.Inner.liInnerBwd (lsUB sRem) (wLiRScr sRem) 768 le_rfl (by omega) hUS v)) ∧
      QC14.RouteA.Qpe.TailShiftThreeGear.WalkKStepRefl2InvErrLe 10 19 K wLiUB uK 0 :=
  liWalk_contract_of sRem hs v K hK hdisj (lsUB sRem) (lsOut sRem) rScr5 hOS hUS hFwd hBwd hInFwd
    rfl rfl
    (Prep.Inner.liInnerTurn_wp (lsUB sRem) (wLiRScr sRem) 768 le_rfl (by omega) hUS v)
    (Prep.Inner.liInnerBwd_wp (lsUB sRem) (wLiRScr sRem) 768 le_rfl (by omega) hUS v)
    (liPresIn sRem)

end QC14.RouteA.Top.WClose
