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

Modified 2026 (QC14 route A): the Li gear QPE program (U10 closure) on the
-/
module

public import THC.RouteA.Qpe.SevenGearD2
public import THC.RouteA.Top.GearProg
public import THC.RouteA.Qpe.LiBoxes

/-!
# Realization of the Li gear QPE program

The relabeling bridge `cleanWalkRefl2At_gearOn` moves a clean two-reflection contract of a walk
on the 17-bit layout `liN s` onto the gear layout `(b, sUb)` through `gearOn`, absorbing the
QPE and scratch wires the walk does not touch into the larger clean-zero register.
-/

@[expose] public section

namespace QC14.RouteA.Top.Gear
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
  (cleanFinsetProj cleanFinsetProj_mul_union cleanFinsetProj_comm cleanFinsetProj_mul_self
    basisOutcomeProjector_zero_eq_cleanFinsetProj embedMatrix_comm_cleanFinsetProj)

/-- Enlarge the clean-zero register of a `CleanRealizes` contract by wires disjoint from the
active register. -/
theorem cleanRealizes_enlargeZero {Var : Type} [Fintype Var] [DecidableEq Var] {N k s s' : ℕ}
    {v : Var} {rAct : QRegister k N} {rScr : QRegister s N} {rScr' : QRegister s' N}
    {U : Unitary (2 ^ k)} {P : DynamicCircuit Var N}
    (h : XMeasCircuit.CleanRealizes v rAct rScr U P) (hsub : rScr.image ⊆ rScr'.image)
    (hdisj : Disjoint rAct.image (rScr'.image \ rScr.image)) :
    XMeasCircuit.CleanRealizes v rAct rScr' U P := by
  refine XMeasCircuit.CleanRealizes.absorbCleanActive h hsub rfl ?_
  have hpres := cleanRealizes_preserves_zeroProj h
  have hunion : rScr'.image = rScr.image ∪ (rScr'.image \ rScr.image) :=
    (Finset.union_sdiff_of_subset hsub).symm
  have hP' : rScr'.basisOutcomeProjector 0 =
      rScr.basisOutcomeProjector 0 * cleanFinsetProj (rScr'.image \ rScr.image) := by
    rw [basisOutcomeProjector_zero_eq_cleanFinsetProj, basisOutcomeProjector_zero_eq_cleanFinsetProj,
      cleanFinsetProj_mul_union, ← hunion]
  have hcomm : (rAct.embedUnitary U).1 * cleanFinsetProj (rScr'.image \ rScr.image) =
      cleanFinsetProj (rScr'.image \ rScr.image) * (rAct.embedUnitary U).1 := by
    rw [QRegister.embedUnitary_val]
    exact embedMatrix_comm_cleanFinsetProj rAct _ hdisj U.1
  have hAB : rScr.basisOutcomeProjector 0 * cleanFinsetProj (rScr'.image \ rScr.image) =
      cleanFinsetProj (rScr'.image \ rScr.image) * rScr.basisOutcomeProjector 0 := by
    rw [basisOutcomeProjector_zero_eq_cleanFinsetProj]; exact cleanFinsetProj_comm _ _
  have hBB := cleanFinsetProj_mul_self (rScr'.image \ rScr.image)
  rw [hP']
  generalize rScr.basisOutcomeProjector 0 = A at hpres hAB ⊢
  generalize cleanFinsetProj (rScr'.image \ rScr.image) = B at hcomm hAB hBB ⊢
  generalize (rAct.embedUnitary U).1 = E at hpres hcomm ⊢
  have h1 : B * (E * (A * B)) = E * (A * B) := by
    calc B * (E * (A * B)) = (B * E) * (A * B) := (Matrix.mul_assoc _ _ _).symm
      _ = (E * B) * (A * B) := by rw [hcomm]
      _ = E * ((B * A) * B) := by simp only [Matrix.mul_assoc]
      _ = E * ((A * B) * B) := by rw [hAB]
      _ = E * (A * B) := by rw [Matrix.mul_assoc A B B, hBB]
  calc A * B * (E * (A * B)) = A * (B * (E * (A * B))) := Matrix.mul_assoc _ _ _
    _ = A * (E * (A * B)) := by rw [h1]
    _ = (A * (E * A)) * B := by simp only [Matrix.mul_assoc]
    _ = E * A * B := by rw [hpres]
    _ = E * (A * B) := Matrix.mul_assoc _ _ _

theorem qreg_eq_of_val {k n : ℕ} {r r' : QRegister k n} (h : ∀ i, (r i).val = (r' i).val) :
    r = r' :=
  QRegister.ext (Function.Embedding.ext fun i ↦ Fin.ext (h i))

/-- Relabel a clean two-reflection walk contract from the 17-bit layout `liN s` onto the gear
layout `(b, sUb)` with `gearOn`. -/
theorem cleanWalkRefl2At_gearOn {Var : Type} [Fintype Var] [DecidableEq Var] (b sUb s : ℕ)
    (hb : b ≤ 17) (hle : liN s ≤ combQubitsAt b 10 19 5 14 0 sUb) (v : Var)
    {u : Unitary (2 ^ walkCatWidth 11 (mOutUB 10) (mMidUB 19))}
    {P : DynamicCircuit Var (liN s)}
    (h : CleanWalkRefl2At 17 10 19 5 14 0 s (by decide) (by decide) v u P) :
    CleanWalkRefl2At b 10 19 5 14 0 sUb (by decide) (by decide) v u (gearOn b sUb s P) := by
  unfold gearOn
  rw [dif_pos hle]
  have hle' : 0 + liN s ≤ combQubitsAt b 10 19 5 14 0 sUb := by rw [Nat.zero_add]; exact hle
  have h1 := XMeasCircuit.CleanRealizes.onRegister (QRegister.block 0 (liN s) hle') h
  have hW : (QRegister.block 0 (liN s) hle').compose (combWalkCatRegAt 17 10 19 5 14 0 s) =
      combWalkCatRegAt b 10 19 5 14 0 sUb := by
    apply qreg_eq_of_val; intro i
    simp only [combWalkCatRegAt, rWalkCatLoc, rActLoc, rWalkCatInAct, QRegister.compose_apply,
      QRegister.block_apply_val, zero_add]
  rw [hW] at h1
  have hle2 := hle
  simp only [liN, combQubitsAt, cat11TotalQubits, totalQubits, totalAncillas, actAncillas,
    walkAncillas, actWidth, walkCatWidth, walkWidth, nUB, mAncUB] at hle2
  refine cleanRealizes_enlargeZero h1 ?_ ?_
  · intro w hw
    rw [QRegister.mem_image] at hw
    obtain ⟨j, rfl⟩ := hw
    rw [image_rFullZeroLoc, Finset.mem_union]
    induction j using Fin.addCases with
    | left i =>
      left
      rw [QRegister.mem_image]
      have hi := i.isLt
      refine ⟨⟨(17 - b) + i.val, by omega⟩, Fin.ext ?_⟩
      simp only [rFullZeroLoc, rAncZeroLoc, rScrLoc, combWalkCatRegAt, rWalkCatLoc, rActLoc,
        rWalkCatInAct, inAllWalkCat, rWalkInWalkCat, rAllInWalk, QRegister.compose_apply,
        QRegister.concat_apply_left, QRegister.concat_apply_right, QRegister.block_apply_val,
        zero_add]
      simp only [actWidth, actAncillas, walkAncillas, walkCatWidth, walkWidth]
      omega
    | right k =>
      right
      rw [QRegister.mem_image]
      refine ⟨k, Fin.ext ?_⟩
      simp only [rFullZeroLoc, rAncZeroLoc, rScrLoc, combWalkCatRegAt, rWalkCatLoc, rActLoc,
        rWalkCatInAct, inAllWalkCat, rWalkInWalkCat, rAllInWalk, QRegister.compose_apply,
        QRegister.concat_apply_left, QRegister.concat_apply_right, QRegister.block_apply_val,
        zero_add]
  · rw [Finset.disjoint_left]
    intro w hw1 hw2
    rw [Finset.mem_sdiff] at hw2
    obtain ⟨hz, hn⟩ := hw2
    apply hn
    rw [image_rFullZeroLoc, Finset.mem_union] at hz
    rw [QRegister.mem_image] at hw1 ⊢
    obtain ⟨i, rfl⟩ := hw1
    rcases hz with hz | hz <;> rw [QRegister.mem_image] at hz <;> obtain ⟨j, hj⟩ := hz
    · exfalso
      have hv := congrArg Fin.val hj
      have hi := i.isLt
      simp only [rFullZeroLoc, rAncZeroLoc, rScrLoc, combWalkCatRegAt, rWalkCatLoc, rActLoc,
        rWalkCatInAct, inAllWalkCat, rWalkInWalkCat, rAllInWalk, QRegister.compose_apply,
        QRegister.concat_apply_left, QRegister.concat_apply_right, QRegister.block_apply_val,
        zero_add] at hv
      simp only [actWidth, actAncillas, walkAncillas, walkCatWidth, walkWidth, nUB,
        mAncUB, QC14.RouteA.Qpe.systemQubits_local] at hv hi
      omega
    · refine ⟨Fin.natAdd _ j, ?_⟩
      rw [← hj]
      apply Fin.ext
      simp only [rFullZeroLoc, rAncZeroLoc, rScrLoc, combWalkCatRegAt, rWalkCatLoc, rActLoc,
        rWalkCatInAct, inAllWalkCat, rWalkInWalkCat, rAllInWalk, QRegister.compose_apply,
        QRegister.concat_apply_left, QRegister.concat_apply_right, QRegister.block_apply_val,
        zero_add]

/-- A `K = 1` walk-step bound is a double-reflection bound (`R₁ (R₁ R₂) = R₂`). -/
theorem walkRefl2InvErrLe_of_kStep_one {wOuter wInner2 : ℕ} {uB : Unitary (2 ^ nUB wOuter wInner2)}
    {u : Unitary (2 ^ walkCatWidth 11 (mOutUB wOuter) (mMidUB wInner2))} {δ : ℝ}
    (h : WalkKStepRefl2InvErrLe wOuter wInner2 1 uB u δ) : WalkRefl2InvErrLe wOuter wInner2 uB u δ := by
  obtain ⟨P, h0, h1, h2, h3⟩ := h
  refine ⟨P, h0, h1, h2, fun x hx ↦ ?_⟩
  have h4 := h3 x hx
  dsimp only at h4
  rwa [pow_one, ← mul_assoc, QubitisedWalk.reflInUnitary_mul_self, one_mul] at h4

/-- Width comparison behind every `gearOn` relabeling of `liGearProg`. -/
theorem liN_le_combQubitsAt (b s sUb : ℕ) (hb2 : 2 ≤ b) (hb : b ≤ 17) (hs : 40 ≤ s)
    (hsUb : s + 17 = sUb + b) : liN s ≤ combQubitsAt b 10 19 5 14 0 sUb := by
  have hA := combARem_Li
  have hM : midRemWidth 19 14 ≤ 20 := by decide
  simp only [liN, combQubitsAt, cat11TotalQubits, totalQubits, totalAncillas, actAncillas,
    walkAncillas, scrAncillas, chunkedCtrlScrNeed, hA]
  omega

/-- The Li gear QPE program realizes its estimator (restated form of the U10 stand-in). -/
theorem realizesEst_liGear_of_box {Var : Type} [Fintype Var] [DecidableEq Var] {n : ℕ}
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
      CleanWalkRefl2At 17 10 19 5 14 0 s (by decide) (by decide) v uK (pWalk s K) ∧
      QC14.RouteA.Qpe.TailShiftThreeGear.WalkKStepRefl2InvErrLe 10 19 K uB uK 0)
    (hTrans : TailShiftEstTransferHyp Hblk Hex (fswapUninterleave 76).eval eLB Λ 10 19 5 14 68095
      sRem uB threeGearWin_Li_11_8.base.uIdeal dhLi eLi gLi kpLi estimate) :
    RealizesP450GroundQPETS Hex rSys rAnc hdisj estimate
      (liGearProg sRem v pWalk rSys rAnc) := by
  have hW := fun K hK ↦ hWalk sRem (Or.inl rfl) K hK
  obtain ⟨u0A, c0A, e0A⟩ := hW 32768 (by decide)
  obtain ⟨u0B, c0B, e0B⟩ := hW 2560 (by decide)
  obtain ⟨u1A, c1A, e1A⟩ := hW 16384 (by decide)
  obtain ⟨u2A, c2A, e2A⟩ := hW 8192 (by decide)
  obtain ⟨u3A, c3A, e3A⟩ := hW 4096 (by decide)
  obtain ⟨u4A, c4A, e4A⟩ := hW 1536 (by decide)
  obtain ⟨u4B, c4B, e4B⟩ := hW 512 (by decide)
  obtain ⟨uF, cF, eF⟩ := hW 1 le_rfl
  obtain ⟨uM, cM, eM⟩ := hWalk (sRem - 6) (Or.inr rfl) 256 (by decide)
  have hK0A : peelK 4 = 32768 := by decide
  have hK0B : peelTail 32 512 4 = 2560 := by decide
  have hK1A : peelStepA 32 512 3 = 16384 := by decide
  have hK2A : peelStepA 32 512 2 = 8192 := by decide
  have hK3A : peelStepA 32 512 1 = 4096 := by decide
  have hK4A : peelStepA 32 512 0 = 1536 := by decide
  have hK4B : peelStepB 32 512 0 = 512 := by decide
  have hL : ∀ b, 2 ≤ b → b ≤ 17 → liN sRem ≤ combQubitsAt b 10 19 5 14 0 (sRem + (17 - b)) :=
    fun b hb2 hb ↦ liN_le_combQubitsAt b sRem _ hb2 hb (by omega) (by omega)
  have hLM : liN (sRem - 6) ≤ combQubitsAt 3 10 19 5 14 0 (sRem + 8) :=
    liN_le_combQubitsAt 3 (sRem - 6) _ (by decide) (by decide) (by omega) (by omega)
  unfold liGearProg
  refine realizesEst_p450SymbolicSevenGear_of_box Hblk Hex 10 19 5 14 sRem _ _ _ _ _ _
    (by decide) (by decide) (by decide) le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl regData_Li_8
    threeGearWinCirc_Li_11_8 threeGearWin_Li_11_8 hWin hw10_c_Li (tailShiftParams_Li_11 8) v
    (fswapUninterleave 76) (fswapUninterleave_count_toff 76)
    (fswapUninterleave_inverse_count_toff 76) fastIqft17Circuit fastIqft17Circuit_count_toff
    (δIqft := 42 / 10 ^ 9) (ci := cLi) (wUb := w5) (d0AUb := 0) (d0BUb := 0) (d1AUb := 0)
    (d1BUb := 0) (d2AUb := 0) (d2BUb := 0) (d3AUb := 0) (d3BUb := 0) (d4AUb := 0) (d4BUb := 0)
    (dStdUb := 0) (dTailUb := 0) (dMUb := 0) (dFUb := 0) (δH := dhLi) (eRef := eLi)
    (eUb := eLi) (gUb := gLi) (effUb := fLi) (kp := kpLi)
    (by norm_num) (by norm_num) (by simp [threeGearWin_Li_11_8_δWin]) hGap hEff hIqft estimate
    rSys rAnc hdisj ?_ (by norm_num) hBox hTrans
  refine ⟨⟨u0A, u0B, u1A, u2A, u3A, u4A, uM, uF, 0, 0, 0, 0, 0, 0, 0, 0, ?_⟩⟩
  refine ⟨cleanWalkRefl2At_gearOn 2 _ sRem (by decide) (hL 2 (by decide) (by decide)) v c0A,
    cleanWalkRefl2At_gearOn 2 _ sRem (by decide) (hL 2 (by decide) (by decide)) v c0B,
    cleanWalkRefl2At_gearOn 3 _ sRem (by decide) (hL 3 (by decide) (by decide)) v c1A,
    cleanWalkRefl2At_gearOn 4 _ sRem (by decide) (hL 4 (by decide) (by decide)) v c2A,
    cleanWalkRefl2At_gearOn 5 _ sRem (by decide) (hL 5 (by decide) (by decide)) v c3A,
    cleanWalkRefl2At_gearOn 6 _ sRem (by decide) (hL 6 (by decide) (by decide)) v c4A,
    cleanWalkRefl2At_gearOn 3 _ (sRem - 6) (by decide) hLM v cM, cF,
    le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl,
    by rw [hK0A]; exact e0A, by rw [hK0B]; exact e0B, by rw [hK1A]; exact e1A,
    by rw [hK2A]; exact e2A, by rw [hK3A]; exact e3A, by rw [hK4A]; exact e4A, eM,
    walkRefl2InvErrLe_of_kStep_one eF,
    le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl,
    PeelSlotBCert.of_even _ _ _ _ _ (by decide) le_rfl,
    PeelSlotBCert.of_even _ _ _ _ _ (by decide) le_rfl,
    PeelSlotBCert.of_even _ _ _ _ _ (by decide) le_rfl,
    PeelSlotBCert.of_odd
      (cleanWalkRefl2At_gearOn 6 _ sRem (by decide) (hL 6 (by decide) (by decide)) v c4B) le_rfl
      (by rw [hK4B]; exact e4B) le_rfl⟩

end QC14.RouteA.Top.Gear
