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

Modified 2026 (QC14 route A): the Li walk contract from the leg contracts,
adapted from DeepMind lean-discoveries a88de8f, Inner18SuperWalk.lean (`BellAsymLegs.ofDNeg`
discharge) and NoNegSOSWalkAux.lean (`preservesWiresDNegCat`).
-/
module

public import THC.RouteA.Top.WalkLi

/-!
# The Li walk contract from the leg contracts

`liWalk_contract_of` is the `Top/Pending` `liWalk_contract` conclusion (exact, `δ = 0`) with the
same leg hypotheses plus:

* `hRUB`, `hROut`: the inner and outer PREP registers are the walk-local `U_B` and out blocks;
* `hInTurn`, `hInBwd`: the U6 turnaround and unload contracts in the
  `Spec_frozen.lean` form (`liInnerTurn_wp`, `liInnerBwd_wp`);
* `hPresIn`: the Li analogue of the P450 `preservesWiresAsymMidSandwich` step (the inner-mux
  sandwich of a wire-preserving catalysed `V` keeps the out block and the Li clean set).

The clean contract is `Layout.LiCleanWalkRefl2At` (Li zero prefixes, GLUE M4), not the Qpe
`CleanWalkRefl2At`.
-/

@[expose] public section

namespace QC14.RouteA.Top.WalkContract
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

/-- The catalysed `D_neg` preserves every wire (port of `preservesWiresDNegCat`). -/
theorem ls_pres_dNeg {N : ℕ} (rMain : QRegister (Select.nUB 9 18 + 11) N)
    (dBit : Fin (2 ^ 9) → Fin (2 ^ 6) → Bool) (T : Finset (Wire N)) :
    Prep.LiPreservesWires (rMain.embedUnitary (lsCat (Prep.Inner.dNegUB 9 18 dBit))).1 T := by
  unfold lsCat Prep.Inner.dNegUB
  rw [← QRegister.embedUnitary_compose, ← QRegister.embedUnitary_compose,
    QRegister.embedUnitary_val]
  dsimp only [Prep.Inner.liInnerPhaseUnit, SelectSwapQROM.diagPhaseUnitary]
  rw [QRegister.embedMatrix_diagonal]
  exact wsPres_diag _ T

/-- The Li walk contract, exact (`δ = 0`), from the leg contracts. -/
theorem liWalk_contract_of {Var : Type} [Fintype Var] [DecidableEq Var] (sRem : ℕ)
    (hs : 4096 ≤ sRem) (v : Var) (K : ℕ) (hK : 1 ≤ K)
    (hdisj : (wLiRMain sRem).DisjointWires (wLiRScr sRem))
    (rUB : QRegister (Select.nUB 9 18) (liN sRem))
    (rOut : QRegister (Select.mOutUB 9) (liN sRem)) (rScr5 : QRegister 112 (liN sRem))
    (hOS : rOut.DisjointWires rScr5) (hUS : rUB.DisjointWires (wLiRScr sRem))
    (hFwd : SelectSwapQROM.CleanRealizesSet v (wLiRScr sRem).image
      (rOut.embedUnitary (Prep.liPrepOutWordImpl Prep.liWord16))
      (Prep.liPrepOutFwd Prep.liWord16 v rOut rScr5 le_rfl hOS))
    (hBwd : SelectSwapQROM.CleanUnloadsSet v
      ((wLiRScr sRem).image ∪ (rOut.compose Prep.liTag5Loc).image)
      (rOut.compose Prep.liTag5Loc).image
      (rOut.embedUnitary (Prep.liPrepOutWordImpl Prep.liWord16)) 1
      (Prep.liPrepOutBwd Prep.liWord16 v rOut rScr5 (by norm_num) hOS))
    (hInFwd : SelectSwapQROM.CleanRealizesSet v (wLiRScr sRem).image
      (rUB.embedUnitary (Select.asymMidMux 9 18 Prep.Inner.liMainInner))
      (Prep.Inner.liInnerFwd rUB (wLiRScr sRem) 768 le_rfl (by omega) hUS v))
    (hRUB : rUB = lsUB sRem) (hROut : rOut = lsOut sRem)
    (hInTurn : Prep.Inner.CleanTurnaroundWp v
      ((wLiRScr sRem).image ∪
        ((rUB.compose (Select.rMidUB 9 18)).compose
          (Prep.Inner.midZeroPrefixReg 18 14 (by decide))).image)
      (rUB.embedUnitary (Prep.Inner.dNegUB 9 18 Prep.Inner.liInnerDBit *
        Select.asymMidMux 9 18 Prep.Inner.liMainInner))
      ((rUB.embedUnitary (Prep.Inner.dNegUB 9 18 Prep.Inner.liInnerDBit *
        Select.asymMidMux 9 18 Prep.Inner.liMainInner)) *
        rUB.embedUnitary (QubitisedWalk.reflMidUnitary (Select.rMidUB 9 18)))
      (Prep.Inner.liInnerTurn rUB (wLiRScr sRem) 768 le_rfl (by omega) hUS v))
    (hInBwd : Prep.Inner.CleanUnloadsWp v
      ((wLiRScr sRem).image ∪
        ((rUB.compose (Select.rMidUB 9 18)).compose
          (Prep.Inner.midZeroPrefixReg 18 14 (by decide))).image)
      (rUB.embedUnitary (Select.asymMidMux 9 18 Prep.Inner.liMainInner))
      (Prep.Inner.liInnerBwd rUB (wLiRScr sRem) 768 le_rfl (by omega) hUS v))
    (hPresIn : ∀ V : Unitary (2 ^ (Select.nUB 9 18 + 11)),
      Prep.LiPreservesWires ((wLiRMain sRem).embedUnitary V).1
        ((((wLiRMain sRem).compose (Select.Pass.rUBInCat 9 18 11)).compose
          (Select.rAllUB 9 18)).image ∪ (wLiRScr sRem).image) →
      Prep.LiPreservesWires
        ((wLiRMain sRem).embedUnitary
          (lsPulled (Select.asymMidMux 9 18 Prep.Inner.liMainInner) V)).1
        ((lsOut sRem).image ∪ lsExt sRem)) :
    ∃ uK : Unitary (2 ^ walkCatWidth 11 (mOutUB 10) (mMidUB 19)),
      LiCleanWalkRefl2At 17 0 sRem v uK
        (Select.Slice.liSelectRun 9 18 K (by decide) hs v (wLiRMain sRem) (wLiRScr sRem)
          (liReflIn v sRem)
          (Prep.liPrepOutFwd Prep.liWord16 v rOut rScr5 le_rfl hOS)
          (Prep.liPrepOutBwd Prep.liWord16 v rOut rScr5 (by norm_num) hOS)
          (Prep.Inner.liInnerFwd rUB (wLiRScr sRem) 768 le_rfl (by omega) hUS v)
          (Prep.Inner.liInnerTurn rUB (wLiRScr sRem) 768 le_rfl (by omega) hUS v)
          (Prep.Inner.liInnerBwd rUB (wLiRScr sRem) 768 le_rfl (by omega) hUS v)) ∧
      QC14.RouteA.Qpe.TailShiftThreeGear.WalkKStepRefl2InvErrLe 10 19 K wLiUB uK 0 := by
  subst hRUB hROut
  obtain ⟨s0F, hs1, hPF0, hsF, -, -, -⟩ := Select.Slice.cleanRealizesSetLiSelectSlice false hs v
    9 18 (by decide) (wLiRMain sRem) (wLiRScr sRem) hdisj
  obtain ⟨s0B, hs2, hPB0, hsB, -, -, -⟩ := Select.Slice.cleanRealizesSetLiSelectSlice true hs v
    9 18 (by decide) (wLiRMain sRem) (wLiRScr sRem) hdisj
  have hD : (Prep.Inner.dNegUB 9 18 Prep.Inner.liInnerDBit)⁻¹ =
      Prep.Inner.dNegUB 9 18 Prep.Inner.liInnerDBit :=
    Select.liDNegUB_inv 9 18 Prep.Inner.liInnerDBit
  have hPF := hPresIn (lsCat (Prep.Inner.dNegUB 9 18 Prep.Inner.liInnerDBit) * s0F) (by
    rw [QRegister.embedUnitary_mul]
    exact Prep.liPres_mul (ls_pres_dNeg _ Prep.Inner.liInnerDBit _) hPF0)
  have hPB := hPresIn (s0B * lsCat (Prep.Inner.dNegUB 9 18 Prep.Inner.liInnerDBit)) (by
    rw [QRegister.embedUnitary_mul]
    exact Prep.liPres_mul hPB0 (ls_pres_dNeg _ Prep.Inner.liInnerDBit _))
  have hPresOut : Prep.LiPreservesWires
      ((wLiRMain sRem).embedUnitary
        (lsPulled (Select.asymMidMux 9 18 Prep.Inner.liMainInner)
            (s0B * lsCat (Prep.Inner.dNegUB 9 18 Prep.Inner.liInnerDBit)) * lsRMid *
          lsPulled (Select.asymMidMux 9 18 Prep.Inner.liMainInner)
            (lsCat (Prep.Inner.dNegUB 9 18 Prep.Inner.liInnerDBit) * s0F))).1
      (lsOut sRem).image := by
    rw [QRegister.embedUnitary_mul, QRegister.embedUnitary_mul]
    exact Prep.liPres_mul (Prep.liPres_mul (wsPres_mono hPB Finset.subset_union_left)
      (wsPres_embed_reflMid _ _ _)) (wsPres_mono hPF Finset.subset_union_left)
  exact ⟨_, cleanWalkRefl2At_liSelectRun_asym sRem hs v K _ _ hD _ s0F s0B hs1 hs2 hFwd hBwd
    (Prep.liPrepOutWordPreserves Prep.liWord16) hInFwd hInTurn hInBwd
    (wsPres_mono hPF Finset.subset_union_right) (wsPres_mono hPB Finset.subset_union_right)
    hPresOut, liWalkKStep_ideal K hK hsF hsB⟩

end QC14.RouteA.Top.WalkContract
