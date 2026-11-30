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

public import THC.RouteA.Top.PermCore
public import THC.RouteA.Top.Layout
public import THC.RouteA.Top.GearReal

/-!
# The Li walk on the Qpe zero-prefix layout

The Li walk keeps its clean-zero tag wires at out offsets `9 .. 13` and mid offsets `6 .. 19`
(global `161 .. 165`, `177 .. 190`); the Qpe layout uses out `8 .. 12` and mid `5 .. 18`
(global `160 .. 164`, `176 .. 189`). The involution swapping `160 ↔ 165` and `176 ↔ 190`
moves the first set onto the second. This file defines the permuted program `liPermDyn`, the
conjugated unitaries `liCatPerm`, `liUBPerm`, and transports both halves of the Li walk
contract.
-/

@[expose] public section

namespace QC14.RouteA.Top.Perm
open QuantumComputationSpecs QuantumComputationSpecs.Algorithms
  QuantumComputationSpecs.Algorithms.P450GroundEnergy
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

/-! ## Registers -/

theorem liN_ge (s : ℕ) : 207 ≤ liN s := by
  have h := Fintype.card_le_of_embedding (combWalkCatRegAt 17 10 19 5 14 0 s).wires
  rw [Fintype.card_fin, Fintype.card_fin] at h
  have e : nUB 10 19 + 11 = 207 := by decide
  show 207 ≤ combQubitsAt 17 10 19 5 14 0 s
  omega

/-- The swap `160 ↔ 165`, `176 ↔ 190` on the Li walk layout `liN s`. -/
def liGReg (s : ℕ) : QRegister (liN s) (liN s) :=
  tfReg (liN s) 160 165 176 190 (by norm_num) (by norm_num) (by norm_num)
    (by have := liN_ge s; omega)

/-- The same swap on the catalyzed walk register. -/
def liCReg : QRegister (walkCatWidth 11 (mOutUB 10) (mMidUB 19))
    (walkCatWidth 11 (mOutUB 10) (mMidUB 19)) :=
  tfReg _ 160 165 176 190 (by norm_num) (by norm_num) (by norm_num) (by decide)

/-- The same swap on the uncatalyzed walk register. -/
def liWReg : QRegister (nUB 10 19) (nUB 10 19) :=
  tfReg _ 160 165 176 190 (by norm_num) (by norm_num) (by norm_num) (by decide)

@[simp] theorem liGReg_apply_val (s : ℕ) (i : Fin (liN s)) :
    (liGReg s i).val = tf 160 165 176 190 i.val := rfl

@[simp] theorem liCReg_apply_val (i : Fin (walkCatWidth 11 (mOutUB 10) (mMidUB 19))) :
    (liCReg i).val = tf 160 165 176 190 i.val := rfl

@[simp] theorem liWReg_apply_val (i : Fin (nUB 10 19)) :
    (liWReg i).val = tf 160 165 176 190 i.val := rfl

theorem liG_invol (s : ℕ) : (liGReg s).compose (liGReg s) = QRegister.whole (liN s) :=
  tfReg_compose_self _ _ _ _

theorem liC_invol : liCReg.compose liCReg =
    QRegister.whole (walkCatWidth 11 (mOutUB 10) (mMidUB 19)) :=
  tfReg_compose_self _ _ _ _

theorem liW_invol : liWReg.compose liWReg = QRegister.whole (nUB 10 19) :=
  tfReg_compose_self _ _ _ _

/-! ## Owned definitions -/

/-- The Li walk program `P` relabeled by the swap register. -/
def liPermDyn {Var : Type} (s : ℕ) (P : DynamicCircuit Var (liN s)) :
    DynamicCircuit Var (liN s) :=
  dynOnRegister (liGReg s) P

theorem liPermDyn_count {Var : Type} (s : ℕ) (P : DynamicCircuit Var (liN s)) {a : ℕ}
    (g : PrimitiveGate a) : (liPermDyn s P).count g = P.count g :=
  count_dynOnRegister g (liGReg s) P

/-- Conjugation of a catalyzed walk unitary by the swap. -/
noncomputable def liCatPerm (u : Unitary (2 ^ walkCatWidth 11 (mOutUB 10) (mMidUB 19))) :
    Unitary (2 ^ walkCatWidth 11 (mOutUB 10) (mMidUB 19)) :=
  liCReg.embedUnitary u

/-- Conjugation of a block-encoding unitary by the swap. -/
noncomputable def liUBPerm (uB : Unitary (2 ^ nUB 10 19)) : Unitary (2 ^ nUB 10 19) :=
  liWReg.embedUnitary uB

/-! ## Register identities -/

theorem liG_compose_walkCat (s : ℕ) :
    (liGReg s).compose (combWalkCatRegAt 17 10 19 5 14 0 s) =
      (combWalkCatRegAt 17 10 19 5 14 0 s).compose liCReg := by
  apply qreg_ext_val
  intro i
  simp only [combWalkCatRegAt, rWalkCatLoc, rActLoc, rWalkCatInAct, QRegister.compose_apply,
    QRegister.block_apply_val, liGReg_apply_val, liCReg_apply_val, zero_add]

theorem liC_compose_walk :
    liCReg.compose (rWalkInWalkCat 11 (mOutUB 10) (mMidUB 19)) =
      (rWalkInWalkCat 11 (mOutUB 10) (mMidUB 19)).compose liWReg := by
  apply qreg_ext_val
  intro i
  simp only [rWalkInWalkCat, QRegister.compose_apply, QRegister.block_apply_val,
    liCReg_apply_val, liWReg_apply_val, zero_add]

theorem liC_compose_cat :
    liCReg.compose (rCatInWalkCat 11 (mOutUB 10) (mMidUB 19)) =
      rCatInWalkCat 11 (mOutUB 10) (mMidUB 19) := by
  apply qreg_ext_val
  intro i
  have hi : i.val < 11 := i.isLt
  simp only [rCatInWalkCat, QRegister.compose_apply, QRegister.block_apply_val,
    liCReg_apply_val, walkWidth, walkAncillas, QC14.RouteA.Qpe.systemQubits_local, mOutUB, mMidUB]
  unfold tf
  split_ifs <;> omega

theorem liW_compose_sys :
    liWReg.compose (rSysInWalk (mOutUB 10) (mMidUB 19)) = rSysInWalk (mOutUB 10) (mMidUB 19) := by
  apply qreg_ext_val
  intro i
  have hi : i.val < 152 := i.isLt
  simp only [rSysInWalk, QRegister.compose_apply, QRegister.block_apply_val, liWReg_apply_val,
    zero_add]
  unfold tf
  split_ifs <;> omega

theorem liW_image_all :
    (liWReg.compose (rAllInWalk (mOutUB 10) (mMidUB 19))).image =
      (rAllInWalk (mOutUB 10) (mMidUB 19)).image := by
  apply image_compose_eq
  intro i
  have hi : i.val < 44 := i.isLt
  refine ⟨⟨tf 160 165 176 190 (152 + i.val) - 152, by
    simp only [mOutUB, mMidUB]; unfold tf; split_ifs <;> omega⟩, Fin.ext ?_⟩
  simp only [rAllInWalk, QRegister.block_apply_val, liWReg_apply_val, QC14.RouteA.Qpe.systemQubits_local]
  unfold tf
  split_ifs <;> omega

theorem liW_image_mid :
    (liWReg.compose (rMidInWalk (mOutUB 10) (mMidUB 19))).image =
      (rMidInWalk (mOutUB 10) (mMidUB 19)).image := by
  apply image_compose_eq
  intro i
  have hi : i.val < 25 := i.isLt
  refine ⟨⟨tf 160 165 176 190 (171 + i.val) - 171, by
    simp only [mMidUB]; unfold tf; split_ifs <;> omega⟩, Fin.ext ?_⟩
  simp only [rMidInWalk, QRegister.block_apply_val, liWReg_apply_val, QC14.RouteA.Qpe.systemQubits_local,
    mOutUB]
  unfold tf
  split_ifs <;> omega

/-- The swap carries the Li clean-zero register onto the Qpe one (as wire sets). -/
theorem liZero_image (s : ℕ) :
    ((liGReg s).compose (rFullZeroLoc 17 11 (mOutUB 10) (mMidUB 19) 0 (combARem 10 19 5 14)
      (midRemWidth 19 14) s liAncZero)).image =
    (rFullZeroLoc 17 11 (mOutUB 10) (mMidUB 19) 0 (combARem 10 19 5 14) (midRemWidth 19 14) s
      (liftOutMidZeroToAnc (mOutUB 10) (mMidUB 19) (outZeroPrefixReg 10 5 (by decide))
        (midZeroPrefixReg 19 14 (by decide)))).image := by
  apply image_compose_eq
  intro i
  induction i using Fin.addCases with
  | left i =>
    refine ⟨Fin.castAdd _ i, Fin.ext ?_⟩
    simp only [rFullZeroLoc, rScrLoc, QRegister.concat_apply_left, QRegister.block_apply_val,
      liGReg_apply_val, actWidth, actAncillas, walkAncillas, QC14.RouteA.Qpe.systemQubits_local, mOutUB, mMidUB]
    unfold tf
    split_ifs <;> omega
  | right k =>
    induction k using Fin.addCases with
    | left a =>
      have ha : a.val < 5 := a.isLt
      refine ⟨Fin.natAdd _ (Fin.castAdd 14
        (⟨if a.val = 4 then 0 else a.val + 1, by split_ifs <;> omega⟩ : Fin 5)), Fin.ext ?_⟩
      simp only [rFullZeroLoc, rAncZeroLoc, rScrLoc, rWalkCatLoc, rActLoc, rWalkCatInAct,
        inAllWalkCat, rWalkInWalkCat, rAllInWalk, liAncZero, liOutZeroReg, liMidZeroReg,
        liftOutMidZeroToAnc, outZeroPrefixReg, midZeroPrefixReg, blockZeroReg,
        QRegister.compose_apply, QRegister.concat_apply_left, QRegister.concat_apply_right,
        QRegister.block_apply_val, liGReg_apply_val, QC14.RouteA.Qpe.systemQubits_local, mOutUB, mMidUB,
        zero_add]
      unfold tf
      split_ifs <;> omega
    | right b =>
      have hb : b.val < 14 := b.isLt
      refine ⟨Fin.natAdd _ (Fin.natAdd 5
        (⟨if b.val = 13 then 0 else b.val + 1, by split_ifs <;> omega⟩ : Fin 14)), Fin.ext ?_⟩
      simp only [rFullZeroLoc, rAncZeroLoc, rScrLoc, rWalkCatLoc, rActLoc, rWalkCatInAct,
        inAllWalkCat, rWalkInWalkCat, rAllInWalk, liAncZero, liOutZeroReg, liMidZeroReg,
        liftOutMidZeroToAnc, outZeroPrefixReg, midZeroPrefixReg, blockZeroReg,
        QRegister.compose_apply, QRegister.concat_apply_left, QRegister.concat_apply_right,
        QRegister.block_apply_val, liGReg_apply_val, QC14.RouteA.Qpe.systemQubits_local, mOutUB, mMidUB,
        zero_add]
      unfold tf
      split_ifs <;> omega

theorem cleanRealizes_image_congr {Var : Type} [Fintype Var] [DecidableEq Var] {N k s : ℕ}
    {v : Var} {rAct : QRegister k N} {rScr rScr' : QRegister s N}
    {U : Unitary (2 ^ k)} {P : DynamicCircuit Var N}
    (h : XMeasCircuit.CleanRealizes v rAct rScr U P) (himg : rScr.image = rScr'.image) :
    XMeasCircuit.CleanRealizes v rAct rScr' U P :=
  cleanRealizes_enlargeZero h (fun w hw ↦ himg ▸ hw)
    (by rw [himg, Finset.sdiff_self]; exact Finset.disjoint_empty_right _)

/-! ## Transport of the clean realization (item 3, first half) -/

theorem cleanWalkRefl2At_liPerm {Var : Type} [Fintype Var] [DecidableEq Var] (s : ℕ) (v : Var)
    {uK : Unitary (2 ^ walkCatWidth 11 (mOutUB 10) (mMidUB 19))}
    {P : DynamicCircuit Var (liN s)} (h : LiCleanWalkRefl2At 17 0 s v uK P) :
    CleanWalkRefl2At 17 10 19 5 14 0 s (by decide) (by decide) v (liCatPerm uK)
      (liPermDyn s P) := by
  unfold LiCleanWalkRefl2At at h
  have h1 := XMeasCircuit.CleanRealizes.onRegister (liGReg s) h
  rw [liG_compose_walkCat s] at h1
  exact cleanRealizes_image_congr (XMeasCircuit.CleanRealizes.liftActive h1) (liZero_image s)

/-! ## Transport of the walk-step bound (item 3, second half) -/

theorem tensorWalkCat_eq_comp (x : Fin (2 ^ nUB 10 19) → ℂ) (cat : Fin (2 ^ 11) → ℂ) :
    tensorWalkCat (bCat := 11) (mOut := mOutUB 10) (mMid := mMidUB 19) x cat =
      tensorWalkCat (bCat := 11) (mOut := mOutUB 10) (mMid := mMidUB 19)
        (x ∘ liWReg.extractIndex) cat ∘ liCReg.extractIndex := by
  have a1 : ∀ g, (rWalkInWalkCat 11 (mOutUB 10) (mMidUB 19)).extractIndex
      (liCReg.extractIndex g) =
      liWReg.extractIndex ((rWalkInWalkCat 11 (mOutUB 10) (mMidUB 19)).extractIndex g) :=
    fun g ↦ by rw [← QRegister.extractIndex_compose, liC_compose_walk,
      QRegister.extractIndex_compose]
  have a2 : ∀ g, (rCatInWalkCat 11 (mOutUB 10) (mMidUB 19)).extractIndex
      (liCReg.extractIndex g) = (rCatInWalkCat 11 (mOutUB 10) (mMidUB 19)).extractIndex g :=
    fun g ↦ by rw [← QRegister.extractIndex_compose, liC_compose_cat]
  funext g
  simp only [tensorWalkCat, Function.comp_apply, a1, a2, invol_extractIndex liWReg liW_invol]

theorem tensorWalkCat_comp (z : Fin (2 ^ nUB 10 19) → ℂ) (cat : Fin (2 ^ 11) → ℂ) :
    tensorWalkCat (bCat := 11) (mOut := mOutUB 10) (mMid := mMidUB 19)
        (z ∘ liWReg.extractIndex) cat =
      tensorWalkCat (bCat := 11) (mOut := mOutUB 10) (mMid := mMidUB 19) z cat ∘
        liCReg.extractIndex := by
  rw [tensorWalkCat_eq_comp, comp_invol liWReg liW_invol]

theorem liCatPerm_mulVec_comp (u : Unitary (2 ^ walkCatWidth 11 (mOutUB 10) (mMidUB 19)))
    (T : Fin (2 ^ walkCatWidth 11 (mOutUB 10) (mMidUB 19)) → ℂ) :
    (liCatPerm u).1 *ᵥ (T ∘ liCReg.extractIndex) = (u.1 *ᵥ T) ∘ liCReg.extractIndex := by
  unfold liCatPerm
  rw [embedUnitary_mulVec liCReg liC_invol, comp_invol liCReg liC_invol]

theorem liW_reflIn :
    liWReg.embedUnitary (QubitisedWalk.reflInUnitary (rAllInWalk (mOutUB 10) (mMidUB 19))) =
      QubitisedWalk.reflInUnitary (rAllInWalk (mOutUB 10) (mMidUB 19)) :=
  embedUnitary_reflIn liWReg _ _ liW_image_all

theorem liW_reflPulled (uB : Unitary (2 ^ nUB 10 19)) :
    liWReg.embedUnitary (QubitisedWalk.reflPulledUnitary (rMidInWalk (mOutUB 10) (mMidUB 19)) uB) =
      QubitisedWalk.reflPulledUnitary (rMidInWalk (mOutUB 10) (mMidUB 19)) (liUBPerm uB) :=
  embedUnitary_reflPulled liWReg _ _ liW_image_mid uB

theorem walkKStep_liPerm (K : ℕ) (uB : Unitary (2 ^ nUB 10 19))
    (uK : Unitary (2 ^ walkCatWidth 11 (mOutUB 10) (mMidUB 19))) (δ : ℝ)
    (h : QC14.RouteA.Qpe.TailShiftThreeGear.WalkKStepRefl2InvErrLe 10 19 K uB uK δ) :
    QC14.RouteA.Qpe.TailShiftThreeGear.WalkKStepRefl2InvErrLe 10 19 K (liUBPerm uB)
      (liCatPerm uK) δ := by
  obtain ⟨P, h0, h1, h2, h3⟩ := h
  refine ⟨fun x ↦ P (x ∘ liWReg.extractIndex), fun ψ ↦ ?_, fun x hx ↦ ?_, fun x hx ↦ ?_,
    fun x hx ↦ ?_⟩
  · have e := tensorState_single_comp liWReg liW_invol (rSysInWalk (mOutUB 10) (mMidUB 19))
      liW_compose_sys ψ
    exact (congrArg P e).mpr (h0 ψ)
  · have e : ((QubitisedWalk.reflInUnitary (rAllInWalk (mOutUB 10) (mMidUB 19))).1 *ᵥ x) ∘
        liWReg.extractIndex =
        (QubitisedWalk.reflInUnitary (rAllInWalk (mOutUB 10) (mMidUB 19))).1 *ᵥ
          (x ∘ liWReg.extractIndex) := by
      rw [← embedUnitary_mulVec_comp liWReg liW_invol, liW_reflIn]
    exact (congrArg P e).mpr (h1 _ hx)
  · have e : ((QubitisedWalk.reflPulledUnitary (rMidInWalk (mOutUB 10) (mMidUB 19))
        (liUBPerm uB)).1 *ᵥ x) ∘ liWReg.extractIndex =
        (QubitisedWalk.reflPulledUnitary (rMidInWalk (mOutUB 10) (mMidUB 19)) uB).1 *ᵥ
          (x ∘ liWReg.extractIndex) := by
      rw [← liW_reflPulled, embedUnitary_mulVec_comp liWReg liW_invol]
    exact (congrArg P e).mpr (h2 _ hx)
  · have hRK : QubitisedWalk.reflInUnitary (rAllInWalk (mOutUB 10) (mMidUB 19)) *
        (QubitisedWalk.reflInUnitary (rAllInWalk (mOutUB 10) (mMidUB 19)) *
          QubitisedWalk.reflPulledUnitary (rMidInWalk (mOutUB 10) (mMidUB 19)) (liUBPerm uB)) ^ K =
        liWReg.embedUnitary (QubitisedWalk.reflInUnitary (rAllInWalk (mOutUB 10) (mMidUB 19)) *
          (QubitisedWalk.reflInUnitary (rAllInWalk (mOutUB 10) (mMidUB 19)) *
            QubitisedWalk.reflPulledUnitary (rMidInWalk (mOutUB 10) (mMidUB 19)) uB) ^ K) := by
      rw [QRegister.embedUnitary_mul, embedUnitary_pow', QRegister.embedUnitary_mul, liW_reflIn,
        liW_reflPulled]
    have h4 := h3 _ hx
    intro R₁ R₂ R_K
    have hRK' : R_K = liWReg.embedUnitary
        (QubitisedWalk.reflInUnitary (rAllInWalk (mOutUB 10) (mMidUB 19)) *
          (QubitisedWalk.reflInUnitary (rAllInWalk (mOutUB 10) (mMidUB 19)) *
            QubitisedWalk.reflPulledUnitary (rMidInWalk (mOutUB 10) (mMidUB 19)) uB) ^ K) := hRK
    rw [hRK', embedUnitary_mulVec liWReg liW_invol, tensorWalkCat_comp, tensorWalkCat_eq_comp x,
      liCatPerm_mulVec_comp, comp_sub_comp, norm_toLp_comp liCReg liC_invol,
      norm_toLp_comp liCReg liC_invol]
    exact h4

end QC14.RouteA.Top.Perm
