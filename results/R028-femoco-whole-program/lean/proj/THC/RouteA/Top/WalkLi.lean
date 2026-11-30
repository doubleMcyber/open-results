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

Modified 2026 (QC14 route A): A6 at Li widths, adapted from DeepMind
lean-discoveries a88de8f, BellAsymCore.lean (`pull_fwd_dneg`, `pull_bwd_dneg`, `BellAsymLegs`),
BellPersistCore.lean (`union_outMidZero_eq_rAncZeroLoc`), MobiusSubcubeWalk.lean
(`outerSandwich_eq_reflPulledPair_customMux`) and MobiusZeroCmp20.lean
(`embed_reflMidUnitary_congr`), restated on the Li registers of `Top/Layout.lean`.
-/
module

public import THC.RouteA.Top.WalkStep

/-!
# A6 at Li widths: one clean Li walk step and the clean `K`-step run

* `liWalkStep_clean`: the seven Li legs (outer PREP forward, inner PREP forward, SELECT slice,
  turnaround, SELECT slice, inner unload, outer unload) realize the asymmetric reflection
  `reflPulledPair` on the Li clean subspace (`LiCleanWalkRefl2At`).
* `cleanWalkRefl2At_liSelectRun_asym`: the `K`-step run `Select.Slice.liSelectRun`.
-/

@[expose] public section

namespace QC14.RouteA.Top.WalkLi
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
open QC14.RouteA.Top (wLiRMain wLiRScr liWalkStep liSelectRun_clean_of_step liR0)
open QC14.RouteA.Top.WalkStep

/-! ## Li walk-local registers -/

/-- `U_B` block of the walk register. -/
abbrev lsUB (sRem : ℕ) : QRegister (Select.nUB 9 18) (liN sRem) :=
  (wLiRMain sRem).compose (Select.Pass.rUBInCat 9 18 11)

/-- Outer ancilla block (19 wires). -/
abbrev lsOut (sRem : ℕ) : QRegister (Select.mOutUB 9) (liN sRem) :=
  (lsUB sRem).compose (Select.rOutUB 9 18)

/-- Li clean mid prefix (alternate and keep wires, 14). -/
abbrev lsMidZ (sRem : ℕ) : QRegister 14 (liN sRem) :=
  ((lsUB sRem).compose (Select.rMidUB 9 18)).compose
    (Prep.Inner.midZeroPrefixReg 18 14 (by decide))

/-- Li clean out prefix (tag wires, 5). -/
abbrev lsOutZ (sRem : ℕ) : QRegister 5 (liN sRem) :=
  (lsOut sRem).compose Prep.liTag5Loc

/-- Clean set of the inner legs: scratch and the mid prefix. -/
abbrev lsExt (sRem : ℕ) : Finset (Wire (liN sRem)) :=
  (wLiRScr sRem).image ∪ (lsMidZ sRem).image

/-- Catalysed embedding of a `U_B` unitary. -/
noncomputable abbrev lsCat (U : Unitary (2 ^ Select.nUB 9 18)) :
    Unitary (2 ^ (Select.nUB 9 18 + 11)) :=
  (Select.Pass.rUBInCat 9 18 11).embedUnitary U

/-- `M⁻¹ s M` on the catalysed register. -/
noncomputable abbrev lsPulled (M : Unitary (2 ^ Select.nUB 9 18))
    (s : Unitary (2 ^ (Select.nUB 9 18 + 11))) : Unitary (2 ^ (Select.nUB 9 18 + 11)) :=
  (Select.Pass.rUBInCat 9 18 11).embedUnitary M⁻¹ * s * (Select.Pass.rUBInCat 9 18 11).embedUnitary M

/-- Mid reflection on the catalysed register. -/
noncomputable abbrev lsRMid : Unitary (2 ^ walkCatWidth 11 (Select.mOutUB 9) (Select.mMidUB 18)) :=
  QubitisedWalk.reflMidUnitary (inMidWalkCat 11 (Select.mOutUB 9) (Select.mMidUB 18))

/-- The asymmetric reflection for `U_B` mux `M`, outer `impl` and SELECT unitaries `sF`, `sB`
(`Select.asymURefl2` with `D_neg` folded into `sF`, `sB`). -/
noncomputable abbrev lsURefl2 (M : Unitary (2 ^ Select.nUB 9 18))
    (impl : Unitary (2 ^ Select.mOutUB 9)) (sF sB : Unitary (2 ^ (Select.nUB 9 18 + 11))) :
    Unitary (2 ^ walkCatWidth 11 (Select.mOutUB 9) (Select.mMidUB 18)) :=
  QubitisedWalk.reflPulledPair (inMidWalkCat 11 (Select.mOutUB 9) (Select.mMidUB 18))
    (Select.ubCustomMuxCatUnitary M impl sF) (Select.ubCustomMuxCatUnitary M impl sB⁻¹)⁻¹

/-! ## Disjointness and images -/

theorem wsDisj_image {N a b : ℕ} {r : QRegister a N} {s : QRegister b N}
    (h : r.DisjointWires s) : Disjoint r.image s.image :=
  Finset.disjoint_left.mpr fun w hr hs ↦ by
    obtain ⟨i, rfl⟩ := (QRegister.mem_image _ _).mp hr
    obtain ⟨j, hj⟩ := (QRegister.mem_image _ _).mp hs
    exact h.ne i j hj.symm

theorem ls_main_scr (sRem : ℕ) : (wLiRMain sRem).DisjointWires (wLiRScr sRem) :=
  (rWalkCatLoc_disjoint_rScrLoc 17 11 (mOutUB 10) (mMidUB 19) 0 (combARem 10 19 5 14)
    (midRemWidth 19 14) sRem).compose_right _

theorem ls_ub_scr (sRem : ℕ) : (lsUB sRem).DisjointWires (wLiRScr sRem) :=
  (ls_main_scr sRem).compose_left _

theorem ls_midZ_scr (sRem : ℕ) : (lsMidZ sRem).DisjointWires (wLiRScr sRem) :=
  ((ls_ub_scr sRem).compose_left _).compose_left _

theorem ls_scr_midZ (sRem : ℕ) : (wLiRScr sRem).DisjointWires (lsMidZ sRem) :=
  QRegister.disjoint_iff.mpr fun i j h ↦ (ls_midZ_scr sRem).ne j i h.symm

theorem ls_out_midZ (sRem : ℕ) : (lsOut sRem).DisjointWires (lsMidZ sRem) :=
  QRegister.disjoint_iff.mpr fun i j hij ↦
    ((Select.disjoint_rOutUB_rMidUB 9 18).compose_right
      (Prep.Inner.midZeroPrefixReg 18 14 (by decide))).ne i j ((lsUB sRem).wires.injective hij)

theorem ls_out_ext (sRem : ℕ) : Disjoint (lsOut sRem).image (lsExt sRem) :=
  Finset.disjoint_union_right.mpr
    ⟨wsDisj_image ((ls_ub_scr sRem).compose_left _), wsDisj_image (ls_out_midZ sRem)⟩

theorem ls_clean_image (sRem : ℕ) :
    ((wLiRScr sRem).concat (lsMidZ sRem) (ls_scr_midZ sRem)).image = lsExt sRem :=
  QRegister.image_concat _ _ _

/-- The Li zero ancillas are the out tag prefix and the mid prefix (port of
`union_outMidZero_eq_rAncZeroLoc`). -/
theorem ls_ancZero_image (sRem : ℕ) :
    (rAncZeroLoc 17 11 (mOutUB 10) (mMidUB 19) 0 (combARem 10 19 5 14) (midRemWidth 19 14) sRem
      liAncZero).image = (lsOutZ sRem).image ∪ (lsMidZ sRem).image := by
  have hO (i : Fin 5) : (lsOutZ sRem) i =
      (rAncZeroLoc 17 11 (mOutUB 10) (mMidUB 19) 0 (combARem 10 19 5 14) (midRemWidth 19 14) sRem
        liAncZero) (Fin.castAdd 14 i) := by
    simp only [rAncZeroLoc, liAncZero, liftOutMidZeroToAnc, QRegister.compose_apply,
      QRegister.concat_apply_left]
    ext; simp [rWalkCatLoc, rActLoc, rWalkCatInAct, inAllWalkCat, rWalkInWalkCat,
      rAllInWalk, Select.Pass.rUBInCat, Select.rOutUB, QC14.RouteA.Qpe.systemQubits_local,
      add_assoc, liOutZeroReg, blockZeroReg, Prep.liTag5Loc, Prep.liOutZeroPrefixReg]
    <;> omega
  have hM (j : Fin 14) : (lsMidZ sRem) j =
      (rAncZeroLoc 17 11 (mOutUB 10) (mMidUB 19) 0 (combARem 10 19 5 14) (midRemWidth 19 14) sRem
        liAncZero) (Fin.natAdd 5 j) := by
    simp only [rAncZeroLoc, liAncZero, liftOutMidZeroToAnc, QRegister.compose_apply,
      QRegister.concat_apply_right]
    ext; simp [rWalkCatLoc, rActLoc, rWalkCatInAct, inAllWalkCat, rWalkInWalkCat,
      rAllInWalk, Select.Pass.rUBInCat, Select.rMidUB, QC14.RouteA.Qpe.systemQubits_local,
      add_assoc, liMidZeroReg, blockZeroReg, Prep.Inner.midZeroPrefixReg]
    <;> omega
  ext w; simp only [Finset.mem_union, QRegister.mem_image]
  refine ⟨fun ⟨u, hu⟩ ↦ ?_, fun h ↦ ?_⟩
  · rcases Comparators.fin_eq_castAdd_or_natAdd u with ⟨i, rfl⟩ | ⟨j, rfl⟩
    · exact Or.inl ⟨i, (hO i).trans hu⟩
    · exact Or.inr ⟨j, (hM j).trans hu⟩
  · rcases h with ⟨i, rfl⟩ | ⟨j, rfl⟩
    · exact ⟨Fin.castAdd 14 i, (hO i).symm⟩
    · exact ⟨Fin.natAdd 5 j, (hM j).symm⟩

theorem ls_ubZero_image (sRem : ℕ) :
    (rUbZeroLoc 17 11 (mOutUB 10) (mMidUB 19) 0 (combARem 10 19 5 14) (midRemWidth 19 14) sRem
      liAncZero).image = lsExt sRem ∪ (lsOutZ sRem).image := by
  rw [image_rUbZeroLoc, ls_ancZero_image, Finset.union_comm (lsOutZ sRem).image,
    ← Finset.union_assoc]

/-! ## The mid reflection on `U_B` and on the walk register -/

theorem ls_embed_reflMid_val {N k m : ℕ} (r : QRegister k N) (s : QRegister m k) :
    (r.embedUnitary (QubitisedWalk.reflMidUnitary s)).1 =
      1 - (2 : ℂ) • SelectSwapQROM.zeroProjOn (r.compose s).image := by
  change r.embedMatrix (1 - (2 : ℂ) • s.basisOutcomeProjector 0) = _
  rw [QubitisedWalk.embedMatrix_sub_local, QRegister.embedMatrix_one, QRegister.embedMatrix_smul,
    ← CleanDyn.compose_basisOutcomeProjector,
    SelectSwapQROM.basisOutcomeProjector_zero_eq_zeroProjOn]

theorem ls_reflMid (sRem : ℕ) :
    (lsUB sRem).embedUnitary (QubitisedWalk.reflMidUnitary (Select.rMidUB 9 18)) =
      (wLiRMain sRem).embedUnitary lsRMid := by
  have hreg : (lsUB sRem).compose (Select.rMidUB 9 18) =
      (wLiRMain sRem).compose (inMidWalkCat 11 (Select.mOutUB 9) (Select.mMidUB 18)) :=
    CoherentAlias.qreg_ext fun i ↦ by
      simp [Select.Pass.rUBInCat, Select.rMidUB, inMidWalkCat, rWalkInWalkCat, rMidInWalk]
  apply Subtype.ext
  rw [ls_embed_reflMid_val, ls_embed_reflMid_val, hreg]

/-! ## Pull-through and the outer sandwich -/

theorem ls_pull_fwd {N : ℕ} (rMain : QRegister (Select.nUB 9 18 + 11) N)
    (M D : Unitary (2 ^ Select.nUB 9 18)) (s : Unitary (2 ^ (Select.nUB 9 18 + 11)))
    (hDInv : D⁻¹ = D) :
    rMain.embedUnitary s * (rMain.compose (Select.Pass.rUBInCat 9 18 11)).embedUnitary M =
      (rMain.compose (Select.Pass.rUBInCat 9 18 11)).embedUnitary (D * M) *
        rMain.embedUnitary (lsPulled M (lsCat D * s)) := by
  rw [QRegister.embedUnitary_compose, QRegister.embedUnitary_compose,
    ← QRegister.embedUnitary_mul, ← QRegister.embedUnitary_mul]
  refine congrArg _ ?_
  have hD2 : lsCat D * lsCat D = 1 := by
    rw [lsCat, ← QRegister.embedUnitary_mul]
    nth_rw 1 [← hDInv]
    rw [inv_mul_cancel, QRegister.embedUnitary_one]
  simp only [lsPulled, lsCat, QRegister.embedUnitary_mul, QRegister.embedUnitary_inv] at hD2 ⊢
  simp only [mul_assoc, mul_inv_cancel_left]
  rw [← mul_assoc, hD2, one_mul]

theorem ls_pull_bwd {N : ℕ} (rMain : QRegister (Select.nUB 9 18 + 11) N)
    (M D : Unitary (2 ^ Select.nUB 9 18)) (s : Unitary (2 ^ (Select.nUB 9 18 + 11))) :
    rMain.embedUnitary s * (rMain.compose (Select.Pass.rUBInCat 9 18 11)).embedUnitary (D * M) =
      (rMain.compose (Select.Pass.rUBInCat 9 18 11)).embedUnitary M *
        rMain.embedUnitary (lsPulled M (s * lsCat D)) := by
  rw [QRegister.embedUnitary_compose, QRegister.embedUnitary_compose,
    ← QRegister.embedUnitary_mul, ← QRegister.embedUnitary_mul]
  refine congrArg _ ?_
  simp only [lsPulled, lsCat, QRegister.embedUnitary_mul, QRegister.embedUnitary_inv, mul_assoc,
    mul_inv_cancel_left]

/-- Port of `outerSandwich_eq_reflPulledPair_customMux`. -/
theorem ls_sandwich_eq {N : ℕ} (rMain : QRegister (Select.nUB 9 18 + 11) N)
    (M : Unitary (2 ^ Select.nUB 9 18)) (impl : Unitary (2 ^ Select.mOutUB 9))
    (sF sB : Unitary (2 ^ (Select.nUB 9 18 + 11))) :
    (((rMain.compose (Select.Pass.rUBInCat 9 18 11)).compose (Select.rOutUB 9 18)).embedUnitary
        impl)⁻¹ * rMain.embedUnitary (lsPulled M sB * lsRMid * lsPulled M sF) *
      ((rMain.compose (Select.Pass.rUBInCat 9 18 11)).compose (Select.rOutUB 9 18)).embedUnitary
        impl =
    rMain.embedUnitary (lsURefl2 M impl sF sB) := by
  have hOutAssoc : (rMain.compose (Select.Pass.rUBInCat 9 18 11)).compose (Select.rOutUB 9 18) =
      rMain.compose ((Select.Pass.rUBInCat 9 18 11).compose (Select.rOutUB 9 18)) :=
    CoherentAlias.qreg_ext fun _ ↦ rfl
  have hBwdInv : (Select.ubCustomMuxCatUnitary M impl sB⁻¹)⁻¹ =
      (((Select.Pass.rUBInCat 9 18 11).compose (Select.rOutUB 9 18)).embedUnitary impl)⁻¹ *
        (Select.Pass.rUBInCat 9 18 11).embedUnitary M⁻¹ * sB *
        (Select.Pass.rUBInCat 9 18 11).embedUnitary M := by
    dsimp only [Select.ubCustomMuxCatUnitary]; simp [_root_.mul_inv_rev, mul_assoc]
  rw [lsURefl2, QubitisedWalk.reflPulledPair, hBwdInv, hOutAssoc]
  dsimp only [Select.ubCustomMuxCatUnitary]
  simp only [QRegister.embedUnitary_compose, QRegister.embedUnitary_mul, QRegister.embedUnitary_inv,
    mul_assoc]

/-! ## Reassociation -/

theorem wsReassoc {Var : Type} [Fintype Var] [DecidableEq Var] {N : ℕ} [NeZero (2 ^ N)]
    {v : Var} {S : Finset (Wire N)} {U : Unitary (2 ^ N)} {P Q : DynamicCircuit Var N}
    (h : SelectSwapQROM.CleanRealizesSet v S U P)
    (hc : Q.count PrimitiveGate.TOFF = P.count PrimitiveGate.TOFF)
    (hw : ∀ Θ : QCAssertion Var (2 ^ N), wp Q.compile Θ = wp P.compile Θ) :
    SelectSwapQROM.CleanRealizesSet v S U Q := by
  refine ⟨hc.trans h.1, fun Θ hΘ ↦ ?_, fun Θ hΘ ↦ ?_, fun Θ ↦ ?_⟩
  · simp only [hw]; exact h.2.1 Θ hΘ
  · rw [hw]; exact h.2.2.1 Θ hΘ
  · rw [hw, hw]; exact h.2.2.2 Θ

theorem wsAssoc7_count {Var : Type} {N : ℕ} (a b c d e f g : DynamicCircuit Var N) :
    (DynamicCircuit.seq a (.seq b (.seq c (.seq d (.seq e (.seq f g)))))).count
        PrimitiveGate.TOFF =
      (DynamicCircuit.seq (.seq a (.seq b (.seq (.seq c (.seq d e)) f))) g).count
        PrimitiveGate.TOFF := by
  simp only [DynamicCircuit.count]; omega

theorem wsAssoc7_wp {Var : Type} [DecidableEq Var] {N : ℕ} [NeZero (2 ^ N)]
    (a b c d e f g : DynamicCircuit Var N) (Θ : QCAssertion Var (2 ^ N)) :
    wp (DynamicCircuit.seq a (.seq b (.seq c (.seq d (.seq e (.seq f g)))))).compile Θ =
      wp (DynamicCircuit.seq (.seq a (.seq b (.seq (.seq c (.seq d e)) f))) g).compile Θ := rfl

theorem wsPres_union {N : ℕ} {A : Operator (2 ^ N)} {S T : Finset (Wire N)}
    (hS : Prep.LiPreservesWires A S) (hT : Prep.LiPreservesWires A T) :
    Prep.LiPreservesWires A (S ∪ T) := by
  intro i j ⟨w, hw, hne⟩
  rcases Finset.mem_union.mp hw with h | h
  · exact hS i j ⟨w, h, hne⟩
  · exact hT i j ⟨w, h, hne⟩

/-! ## One clean Li walk step -/

/-- A6 one-step at Li widths (Li analogue of the P450 `BellAsymLegs` step, `D_neg` mode). -/
theorem liWalkStep_clean {Var : Type} [Fintype Var] [DecidableEq Var] (sRem : ℕ)
    (hs : 4096 ≤ sRem) (v : Var) (M D : Unitary (2 ^ Select.nUB 9 18)) (hDInv : D⁻¹ = D)
    (impl : Unitary (2 ^ Select.mOutUB 9)) (s0F s0B : Unitary (2 ^ (Select.nUB 9 18 + 11)))
    {pOutFwd pOutBwd P_1 pTurn P_4 : DynamicCircuit Var (liN sRem)}
    (hs1 : SelectSwapQROM.CleanRealizesSet v (wLiRScr sRem).image
      ((wLiRMain sRem).embedUnitary s0F)
      (Select.Slice.liSelectSlice false hs v 9 18 (by decide) (wLiRMain sRem) (wLiRScr sRem)))
    (hs2 : SelectSwapQROM.CleanRealizesSet v (wLiRScr sRem).image
      ((wLiRMain sRem).embedUnitary s0B)
      (Select.Slice.liSelectSlice true hs v 9 18 (by decide) (wLiRMain sRem) (wLiRScr sRem)))
    (hFwd : SelectSwapQROM.CleanRealizesSet v (wLiRScr sRem).image
      ((lsOut sRem).embedUnitary impl) pOutFwd)
    (hBwd : SelectSwapQROM.CleanUnloadsSet v ((wLiRScr sRem).image ∪ (lsOutZ sRem).image)
      (lsOutZ sRem).image ((lsOut sRem).embedUnitary impl) 1 pOutBwd)
    (hConj : Prep.OuterConjPreservesZero 9 5 (by decide) impl)
    (h1 : SelectSwapQROM.CleanRealizesSet v (wLiRScr sRem).image ((lsUB sRem).embedUnitary M) P_1)
    (hTurn : Prep.Inner.CleanTurnaroundWp v (lsExt sRem) ((lsUB sRem).embedUnitary (D * M))
      ((lsUB sRem).embedUnitary (D * M) *
        (lsUB sRem).embedUnitary (QubitisedWalk.reflMidUnitary (Select.rMidUB 9 18))) pTurn)
    (h4 : Prep.Inner.CleanUnloadsWp v (lsExt sRem) ((lsUB sRem).embedUnitary M) P_4)
    (hPres1 : Prep.LiPreservesWires
      ((wLiRMain sRem).embedUnitary (lsPulled M (lsCat D * s0F))).1 (lsExt sRem))
    (hPres2 : Prep.LiPreservesWires
      ((wLiRMain sRem).embedUnitary (lsPulled M (s0B * lsCat D))).1 (lsExt sRem))
    (hPresOut : Prep.LiPreservesWires
      ((wLiRMain sRem).embedUnitary
        (lsPulled M (s0B * lsCat D) * lsRMid * lsPulled M (lsCat D * s0F))).1
      (lsOut sRem).image) :
    LiCleanWalkRefl2At 17 0 sRem v (lsURefl2 M impl (lsCat D * s0F) (s0B * lsCat D))
      (liWalkStep sRem hs v pOutFwd pOutBwd P_1 pTurn P_4) := by
  have hCImg := ls_clean_image sRem
  have hW2 : ((lsUB sRem).embedUnitary (D * M)).1 *
      SelectSwapQROM.zeroProjOn (wLiRScr sRem).image =
      SelectSwapQROM.zeroProjOn (wLiRScr sRem).image * ((lsUB sRem).embedUnitary (D * M)).1 :=
    Prep.embedUnitary_comm_zeroProjOn (lsUB sRem) _ (wsDisj_image (ls_ub_scr sRem)) _
  have hFive := wsFiveStep (v := v) ((wLiRScr sRem).concat (lsMidZ sRem) (ls_scr_midZ sRem))
    (S₀ := (wLiRScr sRem).image) (by rw [hCImg]; exact Finset.subset_union_left)
    ((lsUB sRem).embedUnitary M) ((lsUB sRem).embedUnitary (D * M))
    ((lsUB sRem).embedUnitary (D * M)) ((lsUB sRem).embedUnitary M)
    ((wLiRMain sRem).embedUnitary s0F) ((wLiRMain sRem).embedUnitary s0B)
    ((wLiRMain sRem).embedUnitary (lsPulled M (lsCat D * s0F)))
    ((wLiRMain sRem).embedUnitary (lsPulled M (s0B * lsCat D)))
    ((lsUB sRem).embedUnitary (QubitisedWalk.reflMidUnitary (Select.rMidUB 9 18)))
    h1 hs1 (wsTurn_congr hCImg rfl rfl hTurn) hs2 (wsUnloads_congr hCImg rfl h4) hW2
    (ls_pull_fwd (wLiRMain sRem) M D s0F hDInv) (ls_pull_bwd (wLiRMain sRem) M D s0B)
    (wsPres_congr hCImg hPres1) (wsPres_embed_reflMid _ _ _) (wsPres_congr hCImg hPres2)
  have hCoreU : (wLiRMain sRem).embedUnitary
      (lsPulled M (s0B * lsCat D) * lsRMid * lsPulled M (lsCat D * s0F)) =
      (wLiRMain sRem).embedUnitary (lsPulled M (s0B * lsCat D)) *
        (lsUB sRem).embedUnitary (QubitisedWalk.reflMidUnitary (Select.rMidUB 9 18)) *
        (wLiRMain sRem).embedUnitary (lsPulled M (lsCat D * s0F)) := by
    rw [QRegister.embedUnitary_mul, QRegister.embedUnitary_mul, ls_reflMid]
  have hCore := wsSet_congr hCImg.symm hCoreU hFive
  have hPresExt : Prep.LiPreservesWires ((wLiRMain sRem).embedUnitary
      (lsPulled M (s0B * lsCat D) * lsRMid * lsPulled M (lsCat D * s0F))).1 (lsExt sRem) := by
    rw [QRegister.embedUnitary_mul, QRegister.embedUnitary_mul]
    exact Prep.liPres_mul (Prep.liPres_mul hPres2 (wsPres_embed_reflMid _ _ _)) hPres1
  have hcW := Prep.embedUnitary_comm_zeroProjOn (lsOut sRem) (lsExt sRem) (ls_out_ext sRem) impl
  have hTP := hConj (lsOut sRem) (lsExt sRem) (ls_out_ext sRem) (wsPres_union hPresOut hPresExt)
  have hSand := wsSandwich (wLiRScr sRem) (lsExt sRem) (lsOutZ sRem).image
    (rUbZeroLoc 17 11 (mOutUB 10) (mMidUB 19) 0 (combARem 10 19 5 14) (midRemWidth 19 14) sRem
      liAncZero) (ls_ubZero_image sRem) Finset.subset_union_left
    ((lsOut sRem).embedUnitary impl) _ hcW hFwd (wsUnloads_of_set hBwd) hCore hTP
  have hSet := wsSet_congr ((image_rUbZeroLoc 17 11 (mOutUB 10) (mMidUB 19) 0
      (combARem 10 19 5 14) (midRemWidth 19 14) sRem liAncZero).symm.trans (ls_ubZero_image sRem))
    (ls_sandwich_eq (wLiRMain sRem) M impl (lsCat D * s0F) (s0B * lsCat D)).symm hSand
  exact cleanRealizes_rFullZeroLoc_of_set 17 11 (mOutUB 10) (mMidUB 19) 0 (combARem 10 19 5 14)
    (midRemWidth 19 14) sRem v liAncZero
    (wsReassoc (Q := liWalkStep sRem hs v pOutFwd pOutBwd P_1 pTurn P_4) hSet
      (wsAssoc7_count _ _ _ _ _ _ _) (wsAssoc7_wp _ _ _ _ _ _ _))

/-- A6 at Li widths: the clean `K`-step `liSelectRun` from the Li legs. -/
theorem cleanWalkRefl2At_liSelectRun_asym {Var : Type} [Fintype Var] [DecidableEq Var] (sRem : ℕ)
    (hs : 4096 ≤ sRem) (v : Var) (K : ℕ) (M D : Unitary (2 ^ Select.nUB 9 18)) (hDInv : D⁻¹ = D)
    (impl : Unitary (2 ^ Select.mOutUB 9)) (s0F s0B : Unitary (2 ^ (Select.nUB 9 18 + 11)))
    {pOutFwd pOutBwd P_1 pTurn P_4 : DynamicCircuit Var (liN sRem)}
    (hs1 : SelectSwapQROM.CleanRealizesSet v (wLiRScr sRem).image
      ((wLiRMain sRem).embedUnitary s0F)
      (Select.Slice.liSelectSlice false hs v 9 18 (by decide) (wLiRMain sRem) (wLiRScr sRem)))
    (hs2 : SelectSwapQROM.CleanRealizesSet v (wLiRScr sRem).image
      ((wLiRMain sRem).embedUnitary s0B)
      (Select.Slice.liSelectSlice true hs v 9 18 (by decide) (wLiRMain sRem) (wLiRScr sRem)))
    (hFwd : SelectSwapQROM.CleanRealizesSet v (wLiRScr sRem).image
      ((lsOut sRem).embedUnitary impl) pOutFwd)
    (hBwd : SelectSwapQROM.CleanUnloadsSet v ((wLiRScr sRem).image ∪ (lsOutZ sRem).image)
      (lsOutZ sRem).image ((lsOut sRem).embedUnitary impl) 1 pOutBwd)
    (hConj : Prep.OuterConjPreservesZero 9 5 (by decide) impl)
    (h1 : SelectSwapQROM.CleanRealizesSet v (wLiRScr sRem).image ((lsUB sRem).embedUnitary M) P_1)
    (hTurn : Prep.Inner.CleanTurnaroundWp v (lsExt sRem) ((lsUB sRem).embedUnitary (D * M))
      ((lsUB sRem).embedUnitary (D * M) *
        (lsUB sRem).embedUnitary (QubitisedWalk.reflMidUnitary (Select.rMidUB 9 18))) pTurn)
    (h4 : Prep.Inner.CleanUnloadsWp v (lsExt sRem) ((lsUB sRem).embedUnitary M) P_4)
    (hPres1 : Prep.LiPreservesWires
      ((wLiRMain sRem).embedUnitary (lsPulled M (lsCat D * s0F))).1 (lsExt sRem))
    (hPres2 : Prep.LiPreservesWires
      ((wLiRMain sRem).embedUnitary (lsPulled M (s0B * lsCat D))).1 (lsExt sRem))
    (hPresOut : Prep.LiPreservesWires
      ((wLiRMain sRem).embedUnitary
        (lsPulled M (s0B * lsCat D) * lsRMid * lsPulled M (lsCat D * s0F))).1
      (lsOut sRem).image) :
    LiCleanWalkRefl2At 17 0 sRem v
      (lsURefl2 M impl (lsCat D * s0F) (s0B * lsCat D) *
        (liR0 * lsURefl2 M impl (lsCat D * s0F) (s0B * lsCat D)) ^ (K - 1))
      (Select.Slice.liSelectRun 9 18 K (by decide) hs v (wLiRMain sRem) (wLiRScr sRem)
        (liReflIn v sRem) pOutFwd pOutBwd P_1 pTurn P_4) :=
  liSelectRun_clean_of_step sRem hs v K _ pOutFwd pOutBwd P_1 pTurn P_4
    (liWalkStep_clean sRem hs v M D hDInv impl s0F s0B hs1 hs2 hFwd hBwd hConj h1 hTurn h4
      hPres1 hPres2 hPresOut)

end QC14.RouteA.Top.WalkLi
