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

public import THC.RouteA.Top.PermLi

/-!
# Transfer hypothesis under the Li swap (item 4)

`TailShiftEstTransferHyp` for `uB` gives the same hypothesis for `liUBPerm uB`, provided the
estimator is invariant under the ancilla swap `liAncReg` (`hEst`). The swap moves measured
ancilla wires (out/mid tag wires), so a generic estimator need not be invariant; so invariance is a hypothesis. The estimator `p450TailShiftEst` reads only the QPE bits and is
invariant (`p450TailShiftEst_liPerm`).

Proof: the ideal blocked unitary for `liUBPerm uB` is the swap conjugate of the one for `uB`
(`blocked_liPerm`), so `ImplQPEPertHyp` for `(liUBPerm uB, wBlk)` is `ImplQPEPertHyp` for
`(uB, liAReg.embedUnitary wBlk)` (`implPert_liPerm`). The resulting measurement statement is for
the swap conjugate of the target unitary, and a swap that fixes the system wires and permutes the
ancilla wires preserves `MeasuresLowEnergiesTS` for a swap-invariant estimator
(`measuresTS_embed`).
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

/-! ## Swap registers on the active, combined, total and ancilla layouts -/

theorem act_le_combB (sRem : ℕ) :
    actAncillas 17 11 (mOutUB 10) (mMidUB 19) ≤ combAncillasB 10 19 5 14 sRem :=
  Nat.le_add_right _ _

theorem actAnc_eq : actAncillas 17 11 (mOutUB 10) (mMidUB 19) = 72 := rfl

/-- The swap `160 ↔ 165`, `176 ↔ 190` on the active register. -/
def liAReg : QRegister (actWidth 17 11 (mOutUB 10) (mMidUB 19))
    (actWidth 17 11 (mOutUB 10) (mMidUB 19)) :=
  tfReg _ 160 165 176 190 (by norm_num) (by norm_num) (by norm_num) (by decide)

/-- The same swap on the `(QPE, walk-cat)` combined register (offset `17`). -/
def liRhoReg : QRegister (17 + walkCatWidth 11 (mOutUB 10) (mMidUB 19))
    (17 + walkCatWidth 11 (mOutUB 10) (mMidUB 19)) :=
  tfReg _ 177 182 193 207 (by norm_num) (by norm_num) (by norm_num) (by decide)

/-- The same swap on `system + ancillas`. -/
def liTReg (sRem : ℕ) : QRegister (2 * 76 + combAncillasB 10 19 5 14 sRem)
    (2 * 76 + combAncillasB 10 19 5 14 sRem) :=
  tfReg _ 160 165 176 190 (by norm_num) (by norm_num) (by norm_num)
    (by have := act_le_combB sRem; rw [actAnc_eq] at this; omega)

/-- The same swap on the ancilla register (offset `-152`). -/
def liAncReg (sRem : ℕ) : QRegister (combAncillasB 10 19 5 14 sRem)
    (combAncillasB 10 19 5 14 sRem) :=
  tfReg _ 8 13 24 38 (by norm_num) (by norm_num) (by norm_num)
    (by have := act_le_combB sRem; rw [actAnc_eq] at this; omega)

@[simp] theorem liAReg_apply_val (i : Fin (actWidth 17 11 (mOutUB 10) (mMidUB 19))) :
    (liAReg i).val = tf 160 165 176 190 i.val := rfl

@[simp] theorem liRhoReg_apply_val (i : Fin (17 + walkCatWidth 11 (mOutUB 10) (mMidUB 19))) :
    (liRhoReg i).val = tf 177 182 193 207 i.val := rfl

@[simp] theorem liTReg_apply_val (sRem : ℕ) (i : Fin (2 * 76 + combAncillasB 10 19 5 14 sRem)) :
    (liTReg sRem i).val = tf 160 165 176 190 i.val := rfl

@[simp] theorem liAncReg_apply_val (sRem : ℕ) (i : Fin (combAncillasB 10 19 5 14 sRem)) :
    (liAncReg sRem i).val = tf 8 13 24 38 i.val := rfl

theorem liA_invol : liAReg.compose liAReg = QRegister.whole (actWidth 17 11 (mOutUB 10) (mMidUB 19)) :=
  tfReg_compose_self _ _ _ _

theorem liT_invol (sRem : ℕ) :
    (liTReg sRem).compose (liTReg sRem) = QRegister.whole (2 * 76 + combAncillasB 10 19 5 14 sRem) :=
  tfReg_compose_self _ _ _ _

theorem liAnc_invol (sRem : ℕ) :
    (liAncReg sRem).compose (liAncReg sRem) = QRegister.whole (combAncillasB 10 19 5 14 sRem) :=
  tfReg_compose_self _ _ _ _

/-- The system register inside the active register. -/
def sysAct : QRegister (2 * 76) (actWidth 17 11 (mOutUB 10) (mMidUB 19)) :=
  QRegister.block 0 (2 * 76) (sys_le_actWidth _ _)

/-! ## Register identities -/

theorem liA_compose_sysAct : liAReg.compose sysAct = sysAct := by
  apply qreg_ext_val
  intro i
  have hi : i.val < 152 := i.isLt
  simp only [sysAct, QRegister.compose_apply, QRegister.block_apply_val, liAReg_apply_val,
    zero_add]
  unfold tf
  split_ifs <;> omega

theorem liA_compose_qpe :
    liAReg.compose (rQPEInAct 17 11 (mOutUB 10) (mMidUB 19)) =
      rQPEInAct 17 11 (mOutUB 10) (mMidUB 19) := by
  apply qreg_ext_val
  intro i
  have hi : i.val < 17 := i.isLt
  simp only [rQPEInAct, QRegister.compose_apply, QRegister.block_apply_val, liAReg_apply_val,
    walkCatWidth, walkWidth, walkAncillas, QC14.RouteA.Qpe.systemQubits_local, mOutUB, mMidUB]
  unfold tf
  split_ifs <;> omega

theorem liA_compose_cat :
    liAReg.compose (rCatInAct 17 11 (mOutUB 10) (mMidUB 19)) =
      rCatInAct 17 11 (mOutUB 10) (mMidUB 19) := by
  apply qreg_ext_val
  intro i
  have hi : i.val < 11 := i.isLt
  simp only [rCatInAct, QRegister.compose_apply, QRegister.block_apply_val, liAReg_apply_val,
    walkWidth, walkAncillas, QC14.RouteA.Qpe.systemQubits_local, mOutUB, mMidUB]
  unfold tf
  split_ifs <;> omega

theorem liA_compose_concat :
    liAReg.compose ((rQPEInAct 17 11 (mOutUB 10) (mMidUB 19)).concat
      (rWalkCatInAct 17 11 (mOutUB 10) (mMidUB 19))
      (rQPEInAct_disjoint_rWalkCatInAct 17 11 (mOutUB 10) (mMidUB 19))) =
    ((rQPEInAct 17 11 (mOutUB 10) (mMidUB 19)).concat
      (rWalkCatInAct 17 11 (mOutUB 10) (mMidUB 19))
      (rQPEInAct_disjoint_rWalkCatInAct 17 11 (mOutUB 10) (mMidUB 19))).compose liRhoReg := by
  apply qreg_ext_val
  intro j
  induction j using Fin.addCases with
  | left i =>
    have hi : i.val < 17 := i.isLt
    have e : liRhoReg (Fin.castAdd _ i) = Fin.castAdd _ i := Fin.ext (by
      simp only [liRhoReg_apply_val, Fin.val_castAdd]
      unfold tf
      split_ifs <;> omega)
    rw [QRegister.compose_apply, QRegister.compose_apply, e, QRegister.concat_apply_left]
    simp only [rQPEInAct, QRegister.block_apply_val, liAReg_apply_val, walkCatWidth, walkWidth,
      walkAncillas, QC14.RouteA.Qpe.systemQubits_local, mOutUB, mMidUB]
    unfold tf
    split_ifs <;> omega
  | right i =>
    have hi : i.val < 207 := i.isLt
    have e : liRhoReg (Fin.natAdd 17 i) = Fin.natAdd 17 (liCReg i) := Fin.ext (by
      simp only [liRhoReg_apply_val, liCReg_apply_val, Fin.val_natAdd]
      unfold tf
      split_ifs <;> omega)
    rw [QRegister.compose_apply, QRegister.compose_apply, e, QRegister.concat_apply_right,
      QRegister.concat_apply_right]
    simp only [rWalkCatInAct, QRegister.block_apply_val, liAReg_apply_val, liCReg_apply_val,
      zero_add]

theorem liRho_compose_qpe :
    liRhoReg.compose (QubitisedWalk.qpeInCombined 17 (walkCatWidth 11 (mOutUB 10) (mMidUB 19))) =
      QubitisedWalk.qpeInCombined 17 (walkCatWidth 11 (mOutUB 10) (mMidUB 19)) := by
  apply qreg_ext_val
  intro i
  have hi : i.val < 17 := i.isLt
  simp only [QubitisedWalk.qpeInCombined, QRegister.compose_apply, QRegister.block_apply_val,
    liRhoReg_apply_val, zero_add]
  unfold tf
  split_ifs <;> omega

theorem liRho_compose_walk :
    liRhoReg.compose (QubitisedWalk.walkInCombined 17 (walkCatWidth 11 (mOutUB 10) (mMidUB 19))) =
      (QubitisedWalk.walkInCombined 17 (walkCatWidth 11 (mOutUB 10) (mMidUB 19))).compose
        liCReg := by
  apply qreg_ext_val
  intro i
  have hi : i.val < 207 := i.isLt
  simp only [QubitisedWalk.walkInCombined, QRegister.compose_apply, QRegister.block_apply_val,
    liRhoReg_apply_val, liCReg_apply_val]
  unfold tf
  split_ifs <;> omega

theorem liC_image_all :
    (liCReg.compose (inAllWalkCat 11 (mOutUB 10) (mMidUB 19))).image =
      (inAllWalkCat 11 (mOutUB 10) (mMidUB 19)).image := by
  apply image_compose_eq
  intro i
  have hi : i.val < 44 := i.isLt
  refine ⟨⟨tf 160 165 176 190 (152 + i.val) - 152, by
    simp only [mOutUB, mMidUB]; unfold tf; split_ifs <;> omega⟩, Fin.ext ?_⟩
  simp only [inAllWalkCat, rWalkInWalkCat, rAllInWalk, QRegister.compose_apply,
    QRegister.block_apply_val, liCReg_apply_val, QC14.RouteA.Qpe.systemQubits_local, zero_add]
  unfold tf
  split_ifs <;> omega

theorem liC_image_mid :
    (liCReg.compose (inMidWalkCat 11 (mOutUB 10) (mMidUB 19))).image =
      (inMidWalkCat 11 (mOutUB 10) (mMidUB 19)).image := by
  apply image_compose_eq
  intro i
  have hi : i.val < 25 := i.isLt
  refine ⟨⟨tf 160 165 176 190 (171 + i.val) - 171, by
    simp only [mMidUB]; unfold tf; split_ifs <;> omega⟩, Fin.ext ?_⟩
  simp only [inMidWalkCat, rWalkInWalkCat, rMidInWalk, QRegister.compose_apply,
    QRegister.block_apply_val, liCReg_apply_val, QC14.RouteA.Qpe.systemQubits_local, mOutUB,
    zero_add]
  unfold tf
  split_ifs <;> omega

theorem liT_compose_rAct (sRem : ℕ) :
    (liTReg sRem).compose (rActLoc 17 11 (mOutUB 10) (mMidUB 19) 0 (combARem 10 19 5 14)
      (midRemWidth 19 14) sRem) =
    (rActLoc 17 11 (mOutUB 10) (mMidUB 19) 0 (combARem 10 19 5 14) (midRemWidth 19 14)
      sRem).compose liAReg := by
  apply qreg_ext_val
  intro i
  simp only [rActLoc, QRegister.compose_apply, QRegister.block_apply_val, liTReg_apply_val,
    liAReg_apply_val, zero_add]

theorem liT_compose_sys (sRem : ℕ) :
    (liTReg sRem).compose (QRegister.block 0 (2 * 76) (by omega)) =
      QRegister.block 0 (2 * 76) (by omega) := by
  apply qreg_ext_val
  intro i
  have hi : i.val < 152 := i.isLt
  simp only [QRegister.compose_apply, QRegister.block_apply_val, liTReg_apply_val, zero_add]
  unfold tf
  split_ifs <;> omega

theorem liT_compose_anc (sRem : ℕ) :
    (liTReg sRem).compose (QRegister.block (2 * 76) (combAncillasB 10 19 5 14 sRem) le_rfl) =
      (QRegister.block (2 * 76) (combAncillasB 10 19 5 14 sRem) le_rfl).compose
        (liAncReg sRem) := by
  apply qreg_ext_val
  intro i
  simp only [QRegister.compose_apply, QRegister.block_apply_val, liTReg_apply_val,
    liAncReg_apply_val]
  unfold tf
  split_ifs <;> omega

/-! ## The ideal blocked unitary under the swap -/

theorem qpeMux_conj {b k : ℕ} (ρ : QRegister (b + k) (b + k)) (σ : QRegister k k)
    (hq : ρ.compose (QubitisedWalk.qpeInCombined b k) = QubitisedWalk.qpeInCombined b k)
    (hw : ρ.compose (QubitisedWalk.walkInCombined b k) =
      (QubitisedWalk.walkInCombined b k).compose σ)
    (F : Fin (2 ^ b) → Unitary (2 ^ k)) :
    ρ.embedUnitary (QubitisedWalk.qpeMuxUnitary F) =
      QubitisedWalk.qpeMuxUnitary (fun m ↦ σ.embedUnitary (F m)) := by
  apply Subtype.ext
  change ρ.embedMatrix (QubitisedWalk.qpeMuxMatrix (fun m ↦ (F m).1)) =
    QubitisedWalk.qpeMuxMatrix (fun m ↦ (σ.embedUnitary (F m)).1)
  unfold QubitisedWalk.qpeMuxMatrix
  rw [QRegister.embedMatrix_sum]
  refine Finset.sum_congr rfl (fun m _ ↦ ?_)
  rw [QRegister.embedMatrix_mul, ← CleanDyn.compose_basisOutcomeProjector, hq,
    ← QRegister.embedMatrix_compose, hw, QRegister.embedMatrix_compose]
  rfl

theorem liC_walkEmbed (uB : Unitary (2 ^ nUB 10 19)) :
    liCReg.embedUnitary ((rWalkInWalkCat 11 (mOutUB 10) (mMidUB 19)).embedUnitary uB) =
      (rWalkInWalkCat 11 (mOutUB 10) (mMidUB 19)).embedUnitary (liUBPerm uB) := by
  rw [← QRegister.embedUnitary_compose, liC_compose_walk, QRegister.embedUnitary_compose]
  rfl

theorem liC_reflIn :
    liCReg.embedUnitary (QubitisedWalk.reflInUnitary (inAllWalkCat 11 (mOutUB 10) (mMidUB 19))) =
      QubitisedWalk.reflInUnitary (inAllWalkCat 11 (mOutUB 10) (mMidUB 19)) :=
  embedUnitary_reflIn liCReg _ _ liC_image_all

theorem liC_walkOp (uB : Unitary (2 ^ nUB 10 19)) :
    liCReg.embedUnitary
      (QubitisedWalk.reflInUnitary (inAllWalkCat 11 (mOutUB 10) (mMidUB 19)) *
        QubitisedWalk.reflPulledUnitary (inMidWalkCat 11 (mOutUB 10) (mMidUB 19))
          ((rWalkInWalkCat 11 (mOutUB 10) (mMidUB 19)).embedUnitary uB)) =
    QubitisedWalk.reflInUnitary (inAllWalkCat 11 (mOutUB 10) (mMidUB 19)) *
      QubitisedWalk.reflPulledUnitary (inMidWalkCat 11 (mOutUB 10) (mMidUB 19))
        ((rWalkInWalkCat 11 (mOutUB 10) (mMidUB 19)).embedUnitary (liUBPerm uB)) := by
  rw [QRegister.embedUnitary_mul, liC_reflIn, embedUnitary_reflPulled liCReg _ _ liC_image_mid,
    liC_walkEmbed]

theorem blocked_liPerm (M : ℕ) (cat : Unitary (2 ^ 11)) (uB : Unitary (2 ^ nUB 10 19))
    (uWin uIqft : Unitary (2 ^ 17)) :
    liAReg.embedUnitary
      (BlockReflection.blockedIdealUnitary 17 11 (mOutUB 10) (mMidUB 19) 17 M cat uB uWin uIqft) =
    BlockReflection.blockedIdealUnitary 17 11 (mOutUB 10) (mMidUB 19) 17 M cat (liUBPerm uB) uWin
      uIqft := by
  have hq : ∀ U : Unitary (2 ^ 17), liAReg.embedUnitary
      ((rQPEInAct 17 11 (mOutUB 10) (mMidUB 19)).embedUnitary U) =
      (rQPEInAct 17 11 (mOutUB 10) (mMidUB 19)).embedUnitary U := fun U ↦ by
    rw [← QRegister.embedUnitary_compose, liA_compose_qpe]
  have hc : ∀ U : Unitary (2 ^ 11), liAReg.embedUnitary
      ((rCatInAct 17 11 (mOutUB 10) (mMidUB 19)).embedUnitary U) =
      (rCatInAct 17 11 (mOutUB 10) (mMidUB 19)).embedUnitary U := fun U ↦ by
    rw [← QRegister.embedUnitary_compose, liA_compose_cat]
  have hm : ∀ U : Unitary (2 ^ (17 + walkCatWidth 11 (mOutUB 10) (mMidUB 19))),
      liAReg.embedUnitary (((rQPEInAct 17 11 (mOutUB 10) (mMidUB 19)).concat
        (rWalkCatInAct 17 11 (mOutUB 10) (mMidUB 19))
        (rQPEInAct_disjoint_rWalkCatInAct 17 11 (mOutUB 10) (mMidUB 19))).embedUnitary U) =
      ((rQPEInAct 17 11 (mOutUB 10) (mMidUB 19)).concat
        (rWalkCatInAct 17 11 (mOutUB 10) (mMidUB 19))
        (rQPEInAct_disjoint_rWalkCatInAct 17 11 (mOutUB 10) (mMidUB 19))).embedUnitary
          (liRhoReg.embedUnitary U) := fun U ↦ by
    rw [← QRegister.embedUnitary_compose, liA_compose_concat, QRegister.embedUnitary_compose]
  have hmux : liRhoReg.embedUnitary (QubitisedWalk.qpeMuxUnitary
      (affineScheduleFiber 17 M
        (QubitisedWalk.reflInUnitary (inAllWalkCat 11 (mOutUB 10) (mMidUB 19)) *
          QubitisedWalk.reflPulledUnitary (inMidWalkCat 11 (mOutUB 10) (mMidUB 19))
            ((rWalkInWalkCat 11 (mOutUB 10) (mMidUB 19)).embedUnitary uB))
        (QubitisedWalk.reflInUnitary (inAllWalkCat 11 (mOutUB 10) (mMidUB 19))))) =
      QubitisedWalk.qpeMuxUnitary
      (affineScheduleFiber 17 M
        (QubitisedWalk.reflInUnitary (inAllWalkCat 11 (mOutUB 10) (mMidUB 19)) *
          QubitisedWalk.reflPulledUnitary (inMidWalkCat 11 (mOutUB 10) (mMidUB 19))
            ((rWalkInWalkCat 11 (mOutUB 10) (mMidUB 19)).embedUnitary (liUBPerm uB)))
        (QubitisedWalk.reflInUnitary (inAllWalkCat 11 (mOutUB 10) (mMidUB 19)))) := by
    refine (qpeMux_conj (b := 17) (k := walkCatWidth 11 (mOutUB 10) (mMidUB 19)) liRhoReg liCReg
      liRho_compose_qpe liRho_compose_walk _).trans (congrArg QubitisedWalk.qpeMuxUnitary ?_)
    funext m
    rw [embedUnitaryAffineScheduleFiber, liC_walkOp, liC_reflIn]
  unfold BlockReflection.blockedIdealUnitary
  rw [QRegister.embedUnitary_mul, QRegister.embedUnitary_mul, QRegister.embedUnitary_mul, hq, hm,
    hq, hc, hmux]

/-! ## `ImplQPEPertHyp` under the swap -/

theorem implPert_liPerm {Hblk : Operator (2 ^ (2 * 76))} {M : ℕ} {cat : Unitary (2 ^ 11)}
    {uB : Unitary (2 ^ nUB 10 19)} {uWin uIqft : Unitary (2 ^ 17)}
    {wBlk : Unitary (2 ^ (2 * 76 + actAncillas 17 11 (mOutUB 10) (mMidUB 19)))} {δ : ℝ}
    (h : MultiGearQPE.ImplQPEPertHyp Hblk 10 19 M cat (liUBPerm uB) uWin uIqft wBlk δ) :
    MultiGearQPE.ImplQPEPertHyp Hblk 10 19 M cat uB uWin uIqft (liAReg.embedUnitary wBlk) δ := by
  intro E ψ hE hn sys wIdBlk init
  have h1 : ‖WithLp.toLp 2 (wBlk.1 *ᵥ init -
      (BlockReflection.blockedIdealUnitary 17 11 (mOutUB 10) (mMidUB 19) 17 M cat (liUBPerm uB)
        uWin uIqft).1 *ᵥ init)‖ ≤ δ := h E ψ hE hn
  have hinit : init ∘ liAReg.extractIndex = init :=
    tensorState_single_comp liAReg liA_invol sys liA_compose_sysAct ψ
  have hId : wIdBlk = liAReg.embedUnitary
      (BlockReflection.blockedIdealUnitary 17 11 (mOutUB 10) (mMidUB 19) 17 M cat (liUBPerm uB)
        uWin uIqft) := by
    show BlockReflection.blockedIdealUnitary 17 11 (mOutUB 10) (mMidUB 19) 17 M cat uB uWin uIqft =
      _
    rw [← blocked_liPerm, embedUnitary_invol liAReg liA_invol]
  rw [hId, embedUnitary_mulVec liAReg liA_invol, embedUnitary_mulVec liAReg liA_invol, hinit,
    comp_sub_comp, norm_toLp_comp liAReg liA_invol]
  exact h1

/-! ## Measurement predicate under a system-fixing ancilla swap -/

theorem measuresTS_embed {k m : ℕ} {H : Operator (2 ^ k)} {η : ℕ} {Δ ε : ℝ}
    {estimate : Fin (2 ^ m) → ℝ} {W : Unitary (2 ^ (k + m))}
    (σ : QRegister (k + m) (k + m)) (hσ : σ.compose σ = QRegister.whole (k + m))
    (τ : QRegister m m) (hτ : τ.compose τ = QRegister.whole m)
    (hsys : σ.compose (QRegister.block 0 k (by omega)) = QRegister.block 0 k (by omega))
    (hanc : σ.compose (QRegister.block k m le_rfl) = (QRegister.block k m le_rfl).compose τ)
    (hEst : ∀ a, estimate (τ.extractIndex a) = estimate a)
    (hW : MeasuresLowEnergiesTS H η Δ ε estimate W) :
    MeasuresLowEnergiesTS H η Δ ε estimate (σ.embedUnitary W) := by
  intro T hT E ψ hE hn out
  have h := hW T hT E ψ hE hn
  have hout : out = (W.1 *ᵥ (QRegister.block 0 k (by omega)).tensorState ψ (Pi.single 0 1)) ∘
      σ.extractIndex := by
    show (σ.embedUnitary W).1 *ᵥ (QRegister.block 0 k (by omega)).tensorState ψ (Pi.single 0 1) = _
    rw [embedUnitary_mulVec σ hσ, tensorState_single_comp σ hσ _ hsys]
  rw [hout]
  refine Eq.trans_le ?_ h
  refine Eq.trans ?_ (Equiv.sum_comp (invEquiv τ hτ) _)
  refine Finset.sum_congr rfl (fun a _ ↦ ?_)
  show (QRegister.block k m le_rfl).basisOutcomeProbability a
      ((W.1 *ᵥ (QRegister.block 0 k (by omega)).tensorState ψ (Pi.single 0 1)) ∘ σ.extractIndex) *
      (min (estimate a) T - min E T) ^ 2 =
    (QRegister.block k m le_rfl).basisOutcomeProbability (τ.extractIndex a)
      (W.1 *ᵥ (QRegister.block 0 k (by omega)).tensorState ψ (Pi.single 0 1)) *
      (min (estimate (τ.extractIndex a)) T - min E T) ^ 2
  rw [prob_comp σ hσ τ hτ _ hanc a, hEst]

/-! ## Item 4: the transfer theorem -/

theorem tsTransfer_liPerm {Hblk Hex : Operator (2 ^ (2 * 76))} {uF : Unitary (2 ^ (2 * 76))}
    {eLB Λ : ℝ} {M sRem : ℕ} {uB : Unitary (2 ^ nUB 10 19)} {uWin : Unitary (2 ^ 17)}
    {δH eRef gUb kp : ℝ} {estimate : Fin (2 ^ combAncillasB 10 19 5 14 sRem) → ℝ}
    (hEst : ∀ a, estimate ((liAncReg sRem).extractIndex a) = estimate a)
    (hT : TailShiftEstTransferHyp Hblk Hex uF eLB Λ 10 19 5 14 M sRem uB uWin δH eRef gUb kp
      estimate) :
    TailShiftEstTransferHyp Hblk Hex uF eLB Λ 10 19 5 14 M sRem (liUBPerm uB) uWin δH eRef gUb kp
      estimate := by
  intro ζ hζ wBlk δWUb h0 hBox hgap hδ hδH hsum hImpl
  have h1 := hT ζ hζ (liAReg.embedUnitary wBlk) h0 hBox hgap hδ hδH hsum (implPert_liPerm hImpl)
  have h2 := measuresTS_embed (W := (rActLoc 17 11 (mOutUB 10) (mMidUB 19) 0 (combARem 10 19 5 14)
      (midRemWidth 19 14) sRem).embedUnitary
      (sysAct.embedUnitary uF⁻¹ * liAReg.embedUnitary wBlk * sysAct.embedUnitary uF))
    (liTReg sRem) (liT_invol sRem) (liAncReg sRem) (liAnc_invol sRem) (liT_compose_sys sRem)
    (liT_compose_anc sRem) hEst h1
  have hS : ∀ U : Unitary (2 ^ (2 * 76)),
      liAReg.embedUnitary (sysAct.embedUnitary U) = sysAct.embedUnitary U := fun U ↦ by
    rw [← QRegister.embedUnitary_compose, liA_compose_sysAct]
  have hX : sysAct.embedUnitary uF⁻¹ * liAReg.embedUnitary wBlk * sysAct.embedUnitary uF =
      liAReg.embedUnitary (sysAct.embedUnitary uF⁻¹ * wBlk * sysAct.embedUnitary uF) := by
    rw [QRegister.embedUnitary_mul, QRegister.embedUnitary_mul, hS, hS]
  have hR : ∀ X : Unitary (2 ^ actWidth 17 11 (mOutUB 10) (mMidUB 19)),
      (rActLoc 17 11 (mOutUB 10) (mMidUB 19) 0 (combARem 10 19 5 14) (midRemWidth 19 14)
        sRem).embedUnitary (liAReg.embedUnitary X) =
      (liTReg sRem).embedUnitary ((rActLoc 17 11 (mOutUB 10) (mMidUB 19) 0 (combARem 10 19 5 14)
        (midRemWidth 19 14) sRem).embedUnitary X) := fun X ↦ by
    rw [← QRegister.embedUnitary_compose, ← QRegister.embedUnitary_compose, liT_compose_rAct]
  rw [hX, hR, embedUnitary_invol (liTReg sRem) (liT_invol sRem)] at h2
  exact h2

/-! ## The QPE-bit estimator is swap invariant -/

theorem p450TailShiftEst_liPerm (eLB Λ : ℝ) (sRem : ℕ)
    (a : Fin (2 ^ combAncillasB 10 19 5 14 sRem)) :
    p450TailShiftEst eLB Λ 10 19 5 14 sRem ((liAncReg sRem).extractIndex a) =
      p450TailShiftEst eLB Λ 10 19 5 14 sRem a := by
  have hB : 0 + actAncillas 17 11 (mOutUB 10) (mMidUB 19) ≤ combAncillasB 10 19 5 14 sRem := by
    rw [Nat.zero_add]; exact act_le_combB sRem
  have hreg : ((liAncReg sRem).compose
      (QRegister.block 0 (actAncillas 17 11 (mOutUB 10) (mMidUB 19)) hB)).compose
        (rQPEInAnc 17 11 (mOutUB 10) (mMidUB 19)) =
      (QRegister.block 0 (actAncillas 17 11 (mOutUB 10) (mMidUB 19)) hB).compose
        (rQPEInAnc 17 11 (mOutUB 10) (mMidUB 19)) := by
    apply qreg_ext_val
    intro i
    have hi : i.val < 17 := i.isLt
    simp only [QRegister.compose_apply, QRegister.block_apply_val, liAncReg_apply_val, rQPEInAnc,
      walkAncillas, mOutUB, mMidUB, zero_add]
    unfold tf
    split_ifs <;> omega
  have e1 := congrArg (fun r ↦ QRegister.extractIndex r a) hreg
  simp only [QRegister.extractIndex_compose] at e1
  simp only [p450TailShiftEst, qpeEstimate]
  rw [e1]

end QC14.RouteA.Top.Perm
