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

QC14 route A, unit U6 phase 5.
-/
module

public import THC.RouteA.Prep.Inner.Legs.BwdUnload

/-!
# Li inner PREP, phase 5: the backward middle behind the inverse half word

On the context `ctxOp liQS 1 liG0` (ideal load, swap and spin flip applied to a clean state),
the legs `RowEnc; Spin; Route; Unload; RowDec` of `liInnerBwd` reach the clean context, one
`StepV` per leg, all behind the inverse half word on the spin wire.
-/

@[expose] public section

namespace QC14.RouteA.Prep.Inner
open QuantumComputationSpecs QuantumComputationSpecs.Algorithms
  QuantumComputationSpecs.Algorithms.P450GroundEnergy
  QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution
open QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution.SelectSwapQROM hiding czCircuit
open QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution.CoherentAlias (ctrlHHalf)
open QC14.RouteA.Select.Prefix (ketMapOp SubspaceStepU ketMapOp_congr)
open QC14.RouteA.Select (mMidUB nUB rMidUB asymMidMux liSpinCancelUBMux)
open Operator Matrix QProg
open scoped Matrix ComplexOrder MatrixOrder Circuit.Notation

local instance (priority := 1000000) instNeZeroTwoPowP14U6E3M (k : ℕ) : NeZero (2 ^ k) :=
  ⟨(Nat.two_pow_pos k).ne'⟩

theorem liZ2_add_add (x y : ZMod 2) : x + y + y = x := by
  revert x y
  decide

theorem liMulComm {n : ℕ} {A B : Operator (2 ^ n)} (h : A * B = B * A) (T : Operator (2 ^ n)) :
    A * (B * T) = B * (A * T) := by
  rw [← Matrix.mul_assoc, h, Matrix.mul_assoc]

section
variable {N wOuter sUb : ℕ} (rUB : QRegister (nUB wOuter 18) N) (rScrUb : QRegister sUb N)
  (h : 768 ≤ sUb) (hDisj : rUB.DisjointWires rScrUb)

include hDisj in
theorem liUB_ne_scr (i : Fin (nUB wOuter 18)) (j : Fin sUb) : rUB i ≠ rScrUb j :=
  QRegister.disjoint_iff.1 hDisj i j

theorem liAux_apply (i : Fin 55) :
    liLegAux rScrUb h i = rScrUb ⟨713 + i.val, by have := i.isLt; omega⟩ := by
  unfold liLegAux
  rw [QRegister.compose_apply]
  apply liU_eq
  simp only [QRegister.block_apply_val]

/-- The half word on the spin wire commutes with the zero projector of a register avoiding it. -/
theorem liBOP_comm_Fc {k : ℕ} (r : QRegister k N) (hr : ∀ i, r i ≠ liLegSpinW rUB) :
    r.basisOutcomeProjector 0 * (liFc rUB).eval.1 =
      (liFc rUB).eval.1 * r.basisOutcomeProjector 0 := by
  rw [liFc_eval, QRegister.embedUnitary_val]
  exact QubitisedWalk.basisOutcomeProjector_comm_embedMatrix r _
    (QRegister.disjoint_iff.mpr fun i j e ↦ hr i e) 0 _

/-- The half word commutes with the embedded mid swap. -/
theorem liSw_comm (V : Unitary (2 ^ 1)) :
    ((QRegister.singleton (liLegSpinW rUB)).embedUnitary V).1 *
        (rUB.embedUnitary ((rMidUB wOuter 18).embedUnitary
          (liSwap24Loc.embedUnitary liInnerSwap))).1 =
      (rUB.embedUnitary ((rMidUB wOuter 18).embedUnitary
          (liSwap24Loc.embedUnitary liInnerSwap))).1 *
        ((QRegister.singleton (liLegSpinW rUB)).embedUnitary V).1 := by
  have hd : (QRegister.singleton (liLegSpinW rUB)).DisjointWires
      ((rUB.compose (rMidUB wOuter 18)).compose liSwap24Loc) :=
    QRegister.disjoint_iff.mpr fun i j e ↦
      QRegister.disjoint_iff.1 (liCompose_disj (liLegMid rUB) liSigIn_swap_disj) 0 j e
  have hE : rUB.embedUnitary ((rMidUB wOuter 18).embedUnitary
      (liSwap24Loc.embedUnitary liInnerSwap)) =
      ((rUB.compose (rMidUB wOuter 18)).compose liSwap24Loc).embedUnitary liInnerSwap := by
    simp only [QRegister.embedUnitary_compose]
  rw [hE, QRegister.embedUnitary_val, QRegister.embedUnitary_val]
  exact QRegister.embedMatrix_comm_of_disjoint _ _ hd _ _

/-- After the ideal load and the swap. -/
noncomputable def liGs (β : BitAssignment N) : BitAssignment N :=
  liSwN rUB (liGi rUB rScrUb h hDisj β)

/-- After the spin flip. -/
noncomputable def liG0 (β : BitAssignment N) : BitAssignment N :=
  Function.update (liGs rUB rScrUb h hDisj β) (liLegSpinW rUB)
    (liGs rUB rScrUb h hDisj β (liLegSpinW rUB) +
      if liInnerSpinCancel ((basisBits 9).symm fun i ↦ liGs rUB rScrUb h hDisj β (liHi rUB i))
      then 1 else 0)

theorem liGs_scr (β : BitAssignment N) (hβ : liQS rUB rScrUb β) (w : Wire N)
    (hw : w ∈ rScrUb.image) : liGs rUB rScrUb h hDisj β w = 0 := by
  obtain ⟨j, rfl⟩ := (QRegister.mem_image _ _).1 hw
  unfold liGs
  rw [liSwN_off rUB _ _ (fun i ↦ by rw [liMid_apply]; exact liUB_ne_scr rUB rScrUb hDisj _ j),
    liGi_off rUB rScrUb h hDisj β _
      (fun k ↦ by rw [liP14_apply]; exact liUB_ne_scr rUB rScrUb hDisj _ j)]
  exact hβ _ (Finset.mem_union_left _ hw)

theorem liG0_scr (β : BitAssignment N) (hβ : liQS rUB rScrUb β) (w : Wire N)
    (hw : w ∈ rScrUb.image) : liG0 rUB rScrUb h hDisj β w = 0 := by
  obtain ⟨j, rfl⟩ := (QRegister.mem_image _ _).1 hw
  unfold liG0
  rw [Function.update_of_ne (by rw [liSpinW_eq]; exact (liUB_ne_scr rUB rScrUb hDisj _ j).symm)]
  exact liGs_scr rUB rScrUb h hDisj β hβ _ hw

theorem liG1_G0 (β : BitAssignment N) :
    liG1 rUB rScrUb h (liG0 rUB rScrUb h hDisj β) =
      Function.update (liG1 rUB rScrUb h (liGs rUB rScrUb h hDisj β)) (liLegSpinW rUB)
        (liGs rUB rScrUb h hDisj β (liLegSpinW rUB) +
          if liInnerSpinCancel ((basisBits 9).symm fun i ↦ liGs rUB rScrUb h hDisj β (liHi rUB i))
          then 1 else 0) := by
  unfold liG1 liG0
  exact ClassBank.out_update _ _ _ _ _ _ (fun k _ ↦ liS_ne_spin rUB rScrUb h hDisj k)
    (fun i ↦ by unfold liRowA; exact liIdx_ne_spin rUB _)

/-- The spin CNOT undoes the spin flip. -/
theorem liSpin_back (β : BitAssignment N) :
    Function.update (liG1 rUB rScrUb h (liG0 rUB rScrUb h hDisj β)) (liLegSpinW rUB)
      (liG1 rUB rScrUb h (liG0 rUB rScrUb h hDisj β) (liLegSpinW rUB) +
        liG1 rUB rScrUb h (liG0 rUB rScrUb h hDisj β) (liLegS rScrUb h (liRowBank.rail 285))) =
      liG1 rUB rScrUb h (liGs rUB rScrUb h hDisj β) := by
  have hhi : (fun i ↦ liG0 rUB rScrUb h hDisj β (liHi rUB i)) =
      fun i ↦ liGs rUB rScrUb h hDisj β (liHi rUB i) := funext fun i ↦ by
    unfold liG0
    exact Function.update_of_ne (liSpin_ne_hi rUB i).symm _ _
  have hoff : liG1 rUB rScrUb h (liGs rUB rScrUb h hDisj β) (liLegSpinW rUB) =
      liGs rUB rScrUb h hDisj β (liLegSpinW rUB) :=
    liG1_off rUB rScrUb h _ _ (fun k _ ↦ liS_ne_spin rUB rScrUb h hDisj k)
  rw [liSpinRow rUB rScrUb h hDisj, hhi, liG1_G0, Function.update_self, Function.update_idem,
    ← hoff, liZ2_add_add, Function.update_eq_self]

end

/-! ## The five legs behind the inverse half word -/

section
variable {Var : Type} [Fintype Var] [DecidableEq Var]
  {N wOuter sUb : ℕ} (rUB : QRegister (nUB wOuter 18) N) (rScrUb : QRegister sUb N)
  (h : 768 ≤ sUb) (hDisj : rUB.DisjointWires rScrUb)

include hDisj in
theorem liBwd_enc (v : Var) :
    StepV v
      ((liFc rUB).eval.1 * ClassBank.ctxOp (liQS rUB rScrUb) (fun _ ↦ 1)
        (liG0 rUB rScrUb h hDisj))
      ((liFc rUB).eval.1 * ClassBank.ctxOp (liQS rUB rScrUb) (fun _ ↦ 1)
        fun β ↦ liG1 rUB rScrUb h (liG0 rUB rScrUb h hDisj β))
      (liLegRowEnc rUB rScrUb h) := by
  have hb : ∀ k, liLegS rScrUb h k ≠ liLegSpinW rUB := liS_ne_spin rUB rScrUb h hDisj
  have hRA : ∀ i, liRowA (liLegIdx rUB) i ≠ liLegSpinW rUB := fun i ↦ by
    unfold liRowA
    exact liIdx_ne_spin rUB _
  exact StepV.of_stepU (StoreFree.encDyn v liRowBank _ _)
    (liStep_mul_left _ (liDisj_avoid _ (liSupp_encDyn_aux (Var := Var)
        (S := liLegS rScrUb h) (b := liLegSpinW rUB) (hS := hb) (B := liRowBank)
        (A' := liRowA (liLegIdx rUB)) (hA' := hRA)) _)
      (ClassBank.encDyn_ctx liRowBank _ _ liRowBank_ok (liLegRow_placed rUB rScrUb h hDisj)
        (liQS rUB rScrUb) (liG0 rUB rScrUb h hDisj) (fun _ ↦ 1) (fun β hβ ↦ by
          unfold ClassBank.clean
          intro k _
          exact liG0_scr rUB rScrUb h hDisj β hβ _ (liS_mem rScrUb h k))))

theorem liBwd_spin (v : Var) :
    StepV v
      ((liFc rUB).eval.1 * ClassBank.ctxOp (liQS rUB rScrUb) (fun _ ↦ 1)
        fun β ↦ liG1 rUB rScrUb h (liG0 rUB rScrUb h hDisj β))
      ((liFc rUB).eval.1 * ClassBank.ctxOp (liQS rUB rScrUb) (fun _ ↦ 1)
        fun β ↦ liG1 rUB rScrUb h (liGs rUB rScrUb h hDisj β))
      (liLegSpin rUB rScrUb h hDisj) := by
  have hEE : ((QRegister.singleton (liLegSpinW rUB)).embedUnitary ctrlHHalf.eval).1 *
      ((QRegister.singleton (liLegSpinW rUB)).embedUnitary ctrlHHalf.eval⁻¹).1 = 1 := by
    have := congrArg Subtype.val
      (liEmbU_mul_inv (QRegister.singleton (liLegSpinW rUB)) ctrlHHalf.eval)
    simpa only [Submonoid.coe_mul, Submonoid.coe_one] using this
  refine StepV.of_stepU (StoreFree.circuit v _) (SubspaceStepU.of_circuit _ ?_)
  rw [liSpin_eval, liFc_eval]
  simp only [Submonoid.coe_mul, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc ((QRegister.singleton (liLegSpinW rUB)).embedUnitary ctrlHHalf.eval).1,
    hEE, Matrix.one_mul]
  rw [ClassBank.ctx_mul (liQS rUB rScrUb) (fun _ ↦ 1)
    (fun β ↦ liG1 rUB rScrUb h (liG0 rUB rScrUb h hDisj β))
    (fun β ↦ liG1 rUB rScrUb h (liGs rUB rScrUb h hDisj β)) _
    (fun β _ ↦ (ket_CNOT' (liLegS rScrUb h (liRowBank.rail 285)) (liLegSpinW rUB)
      (liLegSpin_ne rUB rScrUb h hDisj) _).trans
      (congrArg XMeasCircuit.ket (liSpin_back rUB rScrUb h hDisj β)))]

theorem liBwd_route (v : Var) :
    StepV v
      ((liFc rUB).eval.1 * ClassBank.ctxOp (liQS rUB rScrUb) (fun _ ↦ 1)
        fun β ↦ liG1 rUB rScrUb h (liGs rUB rScrUb h hDisj β))
      ((liFc rUB).eval.1 * ClassBank.ctxOp (liQS rUB rScrUb) (fun _ ↦ 1)
        fun β ↦ liG1 rUB rScrUb h (liGi rUB rScrUb h hDisj β))
      (liLegRoute v rUB rScrUb h) := by
  have hc := (cleanRealizes_iff_set v (liLegMid rUB) (liLegAux rScrUb h) _ _).1
    (liInnerRoute_clean v (liLegMid rUB) (liLegAux rScrUb h) (by omega)
      (liLegMid_aux_disj rUB rScrUb h hDisj))
  have hU : (liLegMid rUB).embedUnitary (liSwap24Loc.embedUnitary liInnerSwap) =
      rUB.embedUnitary ((rMidUB wOuter 18).embedUnitary (liSwap24Loc.embedUnitary liInnerSwap)) :=
    QRegister.embedUnitary_compose rUB (rMidUB wOuter 18) _
  have hSwF : (rUB.embedUnitary ((rMidUB wOuter 18).embedUnitary
      (liSwap24Loc.embedUnitary liInnerSwap))).1 * (liFc rUB).eval.1 =
      (liFc rUB).eval.1 * (rUB.embedUnitary ((rMidUB wOuter 18).embedUnitary
        (liSwap24Loc.embedUnitary liInnerSwap))).1 := by
    rw [liFc_eval]
    exact (liSw_comm rUB _).symm
  have hAs : ∀ i, liLegAux rScrUb h i ≠ liLegSpinW rUB := fun i ↦ by
    rw [liAux_apply, liSpinW_eq]
    exact (liUB_ne_scr rUB rScrUb hDisj _ _).symm
  refine StepV.congr rfl ?_ (StepV.of_clean hc ?_)
  · rw [hU, ← Matrix.mul_assoc, hSwF, Matrix.mul_assoc,
      ClassBank.ctx_mul _ _ _ (fun β ↦ liG1 rUB rScrUb h (liGi rUB rScrUb h hDisj β)) _ ?_]
    intro β _
    rw [liSw_ket]
    unfold liG1
    rw [liSwN_row rUB rScrUb h hDisj]
    unfold liGs
    rw [liSwN_swN]
  · rw [← SelectSwapQROM.basisOutcomeProjector_zero_eq_zeroProjOn (liLegAux rScrUb h),
      ← Matrix.mul_assoc, liBOP_comm_Fc rUB _ hAs, Matrix.mul_assoc,
      SelectSwapQROM.basisOutcomeProjector_zero_eq_zeroProjOn (liLegAux rScrUb h),
      liZeroProj_ctx _ _ _ _ ?_]
    intro β hβ w hw
    obtain ⟨i, rfl⟩ := (QRegister.mem_image _ _).1 hw
    rw [liG1_off rUB rScrUb h _ _ (fun k hk ↦ by
      rw [liS_apply, liAux_apply]
      apply liU_ne
      dsimp only
      omega)]
    exact liGs_scr rUB rScrUb h hDisj β hβ _ (by
      rw [liAux_apply]
      exact (QRegister.mem_image _ _).2 ⟨_, rfl⟩)

include hDisj in
theorem liBwd_dec (v : Var) :
    StepV v
      ((liFc rUB).eval.1 * ClassBank.ctxOp (liQS rUB rScrUb) (fun _ ↦ 1)
        fun β ↦ liG1 rUB rScrUb h β)
      ((liFc rUB).eval.1 * ClassBank.ctxOp (liQS rUB rScrUb) (fun _ ↦ 1) fun β ↦ β)
      (liLegRowDec v rUB rScrUb h) := by
  have hb : ∀ k, liLegS rScrUb h k ≠ liLegSpinW rUB := liS_ne_spin rUB rScrUb h hDisj
  have hRA : ∀ i, liRowA (liLegIdx rUB) i ≠ liLegSpinW rUB := fun i ↦ by
    unfold liRowA
    exact liIdx_ne_spin rUB _
  exact StepV.of_stepU (StoreFree.decDyn v liRowBank _ _)
    (liStep_mul_left _ (liDisj_avoid _ (liSupp_decDyn_aux (Var := Var)
        (S := liLegS rScrUb h) (b := liLegSpinW rUB) (hS := hb) (v := v) (B := liRowBank)
        (A' := liRowA (liLegIdx rUB)) (hA' := hRA)) _)
      (ClassBank.decDyn_ctx v liRowBank _ _ liRowBank_ok (liLegRow_placed rUB rScrUb h hDisj)
        (liQS rUB rScrUb) (fun β ↦ β) (fun _ ↦ 1)
        (fun β hβ ↦ liClean_row rScrUb h β (liQS_Q rUB rScrUb β hβ))))

end

end QC14.RouteA.Prep.Inner
