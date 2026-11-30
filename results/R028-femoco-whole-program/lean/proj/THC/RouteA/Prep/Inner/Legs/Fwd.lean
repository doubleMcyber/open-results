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

public import THC.RouteA.Prep.Inner.Legs.FwdKet
public import THC.RouteA.Prep.Inner.Legs.Load
public import THC.RouteA.Prep.Inner.Legs.Mux
public import THC.RouteA.Prep.Inner.Legs.Reduce
public import THC.RouteA.Prep.Inner.Legs.CountS
public import THC.RouteA.Prep.Inner.Legs.CountL
public import THC.RouteA.Prep.Inner.Plane.Leaf

/-!
# Li inner PREP, phase 5: the forward leg

The middle `RowEnc; Spin; Load; RowDec` of `liInnerFwd` is tracked on the clean context
`ctxOp Q 1 id` behind the inverse half word on the spin wire (`liFwd_main`). Conjugating by the
half word gives the clean step of `liSpinCancelUBMux * liIdealLoadMux` (`liFwd_step`), hence
`liInnerFwd_wp` through `liInnerFwd_wp_of_middle`.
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

local instance (priority := 1000000) instNeZeroTwoPowP13U6E2F (k : ℕ) : NeZero (2 ^ k) :=
  ⟨(Nat.two_pow_pos k).ne'⟩

theorem liSpinBit (x : Fin (2 ^ 9)) :
    (if liRowClass x.val = 285 then (1 : ZMod 2) else 0) =
      if liInnerSpinCancel x then 1 else 0 := by
  have hx := x.isLt
  unfold liRowClass liInnerSpinCancel
  by_cases h1 : x.val < 285
  · rw [if_pos h1, if_neg (by omega), if_neg (by simp only [decide_eq_true_eq]; omega)]
  · by_cases h2 : x.val < 361
    · rw [if_neg h1, if_pos h2, if_pos rfl, if_pos (by simp only [decide_eq_true_eq]; omega)]
    · rw [if_neg h1, if_neg h2, if_neg (by omega),
        if_neg (by simp only [decide_eq_true_eq]; omega)]

section
variable {N : ℕ}

/-- Clean scratch predicate. -/
def liQ {sUb : ℕ} (rScrUb : QRegister sUb N) (β : BitAssignment N) : Prop :=
  ∀ w ∈ rScrUb.image, β w = 0

/-- Inverse half word on the spin wire. -/
def liFc {wOuter : ℕ} (rUB : QRegister (nUB wOuter 18) N) : Circuit N :=
  (Circuit.inverse ctrlHHalf).onRegister (QRegister.singleton (liLegSpinW rUB))

theorem liFc_eval {wOuter : ℕ} (rUB : QRegister (nUB wOuter 18) N) :
    (liFc rUB).eval = (QRegister.singleton (liLegSpinW rUB)).embedUnitary ctrlHHalf.eval⁻¹ := by
  unfold liFc
  rw [Circuit.eval_onRegister, Circuit.eval_inverse]
  try rfl

end

section
variable {N wOuter sUb : ℕ} (rUB : QRegister (nUB wOuter 18) N) (rScrUb : QRegister sUb N)
  (h : 768 ≤ sUb)

/-- After the row bank. -/
def liG1 (β : BitAssignment N) : BitAssignment N :=
  liRowBank.out (liRowA (liLegIdx rUB)) (liLegS rScrUb h) β

/-- After the spin CNOT. -/
def liG2 (β : BitAssignment N) : BitAssignment N :=
  Function.update (liG1 rUB rScrUb h β) (liLegSpinW rUB)
    (liG1 rUB rScrUb h β (liLegSpinW rUB) +
      liG1 rUB rScrUb h β (liLegS rScrUb h (liRowBank.rail 285)))

/-- After the column bank. -/
def liG3 (β : BitAssignment N) : BitAssignment N :=
  liColBank.out (liColA (liLegIdx rUB)) (liColS (liLegS rScrUb h)) (liG2 rUB rScrUb h β)

theorem liQ_S (β : BitAssignment N) (hβ : liQ rScrUb β) (k : ℕ) : β (liLegS rScrUb h k) = 0 :=
  hβ _ (liS_mem rScrUb h k)

theorem liG1_off (β : BitAssignment N) (q : Wire N)
    (hq : ∀ k, k < 593 → liLegS rScrUb h k ≠ q) : liG1 rUB rScrUb h β q = β q := by
  unfold liG1
  exact ClassBank.out_off _ _ _ β q (by rw [liRowBank_shape.2.2.1]; exact hq)

theorem liCol_off (γ : BitAssignment N) (q : Wire N)
    (hq : ∀ k, k < 119 → liLegS rScrUb h (k + 593) ≠ q) :
    liColBank.out (liColA (liLegIdx rUB)) (liColS (liLegS rScrUb h)) γ q = γ q :=
  ClassBank.out_off _ _ _ γ q (by rw [liColBank_shape.2.2.1]; exact hq)

theorem liClean_row (β : BitAssignment N) (hβ : liQ rScrUb β) :
    liRowBank.clean (liLegS rScrUb h) β := by
  unfold ClassBank.clean
  intro k _
  exact liQ_S rScrUb h β hβ k

end

section
variable {N wOuter sUb : ℕ} (rUB : QRegister (nUB wOuter 18) N) (rScrUb : QRegister sUb N)
  (h : 768 ≤ sUb) (hDisj : rUB.DisjointWires rScrUb)

/-- After the load planes. -/
def liG4 (β : BitAssignment N) : BitAssignment N :=
  addPaysA (liLegPl rUB rScrUb h hDisj) (liWord rUB β) (List.finRange 14) (liG3 rUB rScrUb h β)

/-- After the column erase. -/
def liG5 (β : BitAssignment N) : BitAssignment N :=
  addPaysA (liLegPl rUB rScrUb h hDisj) (liWord rUB β) (List.finRange 14) (liG2 rUB rScrUb h β)

/-- After the row erase. -/
def liGf (β : BitAssignment N) : BitAssignment N :=
  addPaysA (liLegPl rUB rScrUb h hDisj) (liWord rUB β) (List.finRange 14)
    (Function.update β (liLegSpinW rUB)
      (β (liLegSpinW rUB) + liG1 rUB rScrUb h β (liLegS rScrUb h (liRowBank.rail 285))))

include hDisj in
theorem liG2_S (β : BitAssignment N) (hβ : liQ rScrUb β) (k : ℕ) (hk : 593 ≤ k)
    (hk' : k < 768) : liG2 rUB rScrUb h β (liLegS rScrUb h k) = 0 := by
  unfold liG2
  rw [Function.update_of_ne (liS_ne_spin rUB rScrUb h hDisj k),
    liG1_off rUB rScrUb h β _ (fun j hj ↦ liS_ne rScrUb h j k (by omega) hk' (by omega))]
  exact liQ_S rScrUb h β hβ k

include hDisj in
theorem liClean_col (β : BitAssignment N) (hβ : liQ rScrUb β) :
    liColBank.clean (liColS (liLegS rScrUb h)) (liG2 rUB rScrUb h β) := by
  unfold ClassBank.clean
  intro k hk
  rw [liColBank_shape.2.2.1] at hk
  exact liG2_S rUB rScrUb h hDisj β hβ (k + 593) (by omega) (by omega)

include hDisj in
theorem liG2_addr (β : BitAssignment N) :
    addrNum (liColA (liLegIdx rUB)) (liG2 rUB rScrUb h β) = addrNum (liColA (liLegIdx rUB)) β := by
  unfold addrNum
  refine ClassBank.topVal_congr _ (fun i ↦ ?_) _
  unfold liG2 liColA
  rw [Function.update_of_ne (liIdx_ne_spin rUB _),
    liG1_off rUB rScrUb h β _ (fun k _ ↦ (liIdx_ne_S rUB rScrUb h hDisj _ k).symm)]

theorem liRails (β : BitAssignment N) (hβ : liQ rScrUb β) :
    Rails (liRes (liLegPl rUB rScrUb h hDisj) (liG3 rUB rScrUb h β))
      (liRowClass (addrNum (liRowA (liLegIdx rUB)) β))
      (liColClass (addrNum (liColA (liLegIdx rUB)) β)) := by
  refine ⟨?_, ?_, ?_, fun r hr ↦ ?_, fun c hc ↦ ?_⟩
  · unfold liRowClass
    split_ifs <;> omega
  · unfold liColClass
    omega
  · unfold liRes
    rw [liPl_T]
    unfold liG3
    rw [liCol_off rUB rScrUb h _ _ (fun k hk ↦ liS_ne rScrUb h (k + 593) 712 (by omega)
      (by omega) (by omega))]
    exact liG2_S rUB rScrUb h hDisj β hβ 712 (by omega) (by omega)
  · have hr' := liRowBank_rail_lt r hr
    unfold liRes
    rw [liPl_slot rUB rScrUb h hDisj _ (by omega)]
    unfold liG3
    rw [liCol_off rUB rScrUb h _ _ (fun k hk ↦ liS_ne rScrUb h (k + 593) _ (by omega)
      (by omega) (by omega))]
    unfold liG2
    rw [Function.update_of_ne (liS_ne_spin rUB rScrUb h hDisj _)]
    unfold liG1
    rw [liRow_out_rail _ _ (liLegRow_placed rUB rScrUb h hDisj) β r hr]
    exact ite_eq_flip
  · have hc' := liColBank_rail_lt c hc
    unfold liRes
    rw [liPl_slot rUB rScrUb h hDisj _ (by omega)]
    unfold liG3
    rw [liCol_out_rail _ _ (liLegCol_placed rUB rScrUb h hDisj) _ c hc,
      liG2_addr rUB rScrUb h hDisj β]
    exact ite_eq_flip

theorem liPays_hi (x : Fin 14 → ZMod 2) (γ : BitAssignment N) (j : Fin 9) :
    addPaysA (liLegPl rUB rScrUb h hDisj) x (List.finRange 14) γ (liHi rUB j) =
      γ (liHi rUB j) :=
  addPaysA_off _ x _ (fun k ↦ liPay_ne_hi rUB rScrUb h hDisj k j) _ γ

include hDisj in
theorem liSpinRow (β : BitAssignment N) :
    liG1 rUB rScrUb h β (liLegS rScrUb h (liRowBank.rail 285)) =
      if liInnerSpinCancel ((basisBits 9).symm fun i ↦ β (liHi rUB i)) then 1 else 0 := by
  unfold liG1
  rw [liRow_out_rail _ _ (liLegRow_placed rUB rScrUb h hDisj) β 285 (by norm_num), liAddrRow]
  exact liSpinBit _

/-- The middle of the forward leg on the clean context, behind the inverse half word. -/
theorem liFwd_main {Var : Type} [Fintype Var] [DecidableEq Var] (v : Var) :
    SubspaceStepU (Var := Var)
      ((liFc rUB).eval.1 * ClassBank.ctxOp (liQ rScrUb) (fun _ ↦ 1) (fun β ↦ β))
      ((liFc rUB).eval.1 * ClassBank.ctxOp (liQ rScrUb) (fun _ ↦ 1) (liGf rUB rScrUb h hDisj))
      (.seq (liLegRowEnc rUB rScrUb h) (.seq (liLegSpin rUB rScrUb h hDisj)
        (.seq (liLegLoad v rUB rScrUb h hDisj) (liLegRowDec v rUB rScrUb h)))) := by
  have hb : ∀ k, liLegS rScrUb h k ≠ liLegSpinW rUB := liS_ne_spin rUB rScrUb h hDisj
  have hRA : ∀ i, liRowA (liLegIdx rUB) i ≠ liLegSpinW rUB := fun i ↦ by
    unfold liRowA
    exact liIdx_ne_spin rUB _
  have hCA : ∀ i, liColA (liLegIdx rUB) i ≠ liLegSpinW rUB := fun i ↦ by
    unfold liColA
    exact liIdx_ne_spin rUB _
  have hP := liLegRow_placed rUB rScrUb h hDisj
  have hPc := liLegCol_placed rUB rScrUb h hDisj
  have hEE : ((QRegister.singleton (liLegSpinW rUB)).embedUnitary ctrlHHalf.eval).1 *
      ((QRegister.singleton (liLegSpinW rUB)).embedUnitary ctrlHHalf.eval⁻¹).1 = 1 := by
    have := congrArg Subtype.val
      (liEmbU_mul_inv (QRegister.singleton (liLegSpinW rUB)) ctrlHHalf.eval)
    simpa only [Submonoid.coe_mul, Submonoid.coe_one] using this
  have hPlSupp : ((ldPlanes v (List.finRange 14)).onRegister
      (liLegPl rUB rScrUb h hDisj)).support ⊆ liAvoid (liLegSpinW rUB) := fun x hx ↦ by
    obtain ⟨i, rfl⟩ := (QRegister.mem_image _ _).1 (ldPlanesA_support _ v _ hx)
    exact liAvoid_mem.2 (liPl_ne_spin rUB rScrUb h hDisj i)
  refine SubspaceStepU.seq (R₁ := (liFc rUB).eval.1 *
      ClassBank.ctxOp (liQ rScrUb) (fun _ ↦ 1) (liG1 rUB rScrUb h)) ?_
    (SubspaceStepU.seq (R₁ := (liFc rUB).eval.1 *
      ClassBank.ctxOp (liQ rScrUb) (fun _ ↦ 1) (liG2 rUB rScrUb h)) ?_
    (SubspaceStepU.seq (R₁ := (liFc rUB).eval.1 *
      ClassBank.ctxOp (liQ rScrUb) (fun _ ↦ 1) (liG5 rUB rScrUb h hDisj)) ?_ ?_))
  · -- row bank
    exact liStep_mul_left _ (liDisj_avoid _ (liSupp_encDyn_aux (Var := Var)
        (S := liLegS rScrUb h) (b := liLegSpinW rUB) (hS := hb) (B := liRowBank)
        (A' := liRowA (liLegIdx rUB)) (hA' := hRA)) _)
      (ClassBank.encDyn_ctx liRowBank _ _ liRowBank_ok hP (liQ rScrUb) (fun β ↦ β) (fun _ ↦ 1)
        (fun β hβ ↦ liClean_row rScrUb h β hβ))
  · -- spin cancel
    refine SubspaceStepU.of_circuit _ ?_
    rw [liSpin_eval, liFc_eval]
    simp only [Submonoid.coe_mul, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc ((QRegister.singleton (liLegSpinW rUB)).embedUnitary ctrlHHalf.eval).1,
      hEE, Matrix.one_mul]
    rw [ClassBank.ctx_mul _ _ (liG1 rUB rScrUb h) (liG2 rUB rScrUb h) _
      (fun β _ ↦ ket_CNOT' _ _ _ _)]
  · -- load: column bank, planes, column erase
    refine SubspaceStepU.seq (R₁ := (liFc rUB).eval.1 *
        ClassBank.ctxOp (liQ rScrUb) (fun _ ↦ 1) (liG3 rUB rScrUb h)) ?_
      (SubspaceStepU.seq (R₁ := (liFc rUB).eval.1 *
        ClassBank.ctxOp (liQ rScrUb) (fun _ ↦ 1) (liG4 rUB rScrUb h hDisj)) ?_ ?_)
    · exact liStep_mul_left _ (liDisj_avoid _ (liSupp_encDyn_aux (Var := Var)
          (S := liColS (liLegS rScrUb h)) (b := liLegSpinW rUB) (hS := fun k ↦ hb _)
          (B := liColBank) (A' := liColA (liLegIdx rUB)) (hA' := hCA)) _)
        (ClassBank.encDyn_ctx liColBank _ _ liColBank_ok hPc (liQ rScrUb) (liG2 rUB rScrUb h)
          (fun _ ↦ 1) (fun β hβ ↦ liClean_col rUB rScrUb h hDisj β hβ))
    · exact liStep_mul_left _ (liDisj_avoid _ hPlSupp _)
        (ldPlanesA_step (liLegPl rUB rScrUb h hDisj) v (liQ rScrUb) (fun _ ↦ 1)
          (fun β ↦ liRowClass (addrNum (liRowA (liLegIdx rUB)) β))
          (fun β ↦ liColClass (addrNum (liColA (liLegIdx rUB)) β)) (List.finRange 14)
          (liG3 rUB rScrUb h) (fun β hβ ↦ liRails rUB rScrUb h hDisj β hβ))
    · refine liStep_mul_left _ (liDisj_avoid _ (liSupp_decDyn_aux (Var := Var)
          (S := liColS (liLegS rScrUb h)) (b := liLegSpinW rUB) (hS := fun k ↦ hb _) (v := v)
          (B := liColBank) (A' := liColA (liLegIdx rUB)) (hA' := hCA)) _)
        (SubspaceStepU.congr ?_ rfl (ClassBank.decDyn_ctx v liColBank _ _ liColBank_ok hPc
          (liQ rScrUb) (liG5 rUB rScrUb h hDisj) (fun _ ↦ 1) (fun β hβ ↦ ?_)))
      · unfold ClassBank.ctxOp
        refine ketMapOp_congr fun β _ ↦ ?_
        unfold liG5 liG4 liG3
        rw [addPaysA_out _ liColBank (liColA (liLegIdx rUB)) (liColS (liLegS rScrUb h))
          (fun k j _ ↦ liS_ne_pay rUB rScrUb h hDisj k _)
          (fun k i ↦ liIdx_ne_pay rUB rScrUb h hDisj _ k)]
      · unfold ClassBank.clean
        intro k hk
        unfold liG5
        rw [addPaysA_off _ _ (liColS (liLegS rScrUb h) k)
          (fun j ↦ (liS_ne_pay rUB rScrUb h hDisj j _).symm)]
        exact liClean_col rUB rScrUb h hDisj β hβ k hk
  · -- row erase
    refine liStep_mul_left _ (liDisj_avoid _ (liSupp_decDyn_aux (Var := Var)
        (S := liLegS rScrUb h) (b := liLegSpinW rUB) (hS := hb) (v := v) (B := liRowBank)
        (A' := liRowA (liLegIdx rUB)) (hA' := hRA)) _)
      (SubspaceStepU.congr ?_ rfl (ClassBank.decDyn_ctx v liRowBank _ _ liRowBank_ok hP
        (liQ rScrUb) (liGf rUB rScrUb h hDisj) (fun _ ↦ 1) (fun β hβ ↦ ?_)))
    · unfold ClassBank.ctxOp
      refine ketMapOp_congr fun β _ ↦ ?_
      unfold liGf liG5 liG2
      rw [addPaysA_out _ liRowBank (liRowA (liLegIdx rUB)) (liLegS rScrUb h)
          (fun k j _ ↦ liS_ne_pay rUB rScrUb h hDisj k j)
          (fun k i ↦ liIdx_ne_pay rUB rScrUb h hDisj _ k),
        ClassBank.out_update liRowBank (liRowA (liLegIdx rUB)) (liLegS rScrUb h) β _ _
          (fun k _ ↦ hb k) hRA]
      unfold liG1
      rw [ClassBank.out_off liRowBank (liRowA (liLegIdx rUB)) (liLegS rScrUb h) β _
        (fun k _ ↦ hb k)]
    · unfold ClassBank.clean
      intro k _
      unfold liGf
      rw [addPaysA_off _ _ (liLegS rScrUb h k) (fun j ↦ (liS_ne_pay rUB rScrUb h hDisj j k).symm),
        Function.update_of_ne (hb k)]
      exact liQ_S rScrUb h β hβ k

/-- The clean step of `liSpinCancelUBMux * liIdealLoadMux` by the forward middle. -/
theorem liFwd_step {Var : Type} [Fintype Var] [DecidableEq Var] (v : Var) :
    SubspaceStepU (Var := Var) (rScrUb.basisOutcomeProjector 0)
      ((rUB.embedUnitary (liSpinCancelUBMux wOuter 18 * liIdealLoadMux wOuter)).1 *
        rScrUb.basisOutcomeProjector 0)
      (.seq (liLegRowEnc rUB rScrUb h) (.seq (liLegSpin rUB rScrUb h hDisj)
        (.seq (liLegLoad v rUB rScrUb h hDisj) (liLegRowDec v rUB rScrUb h)))) := by
  have hm := liStep_mul_right
    ((QRegister.singleton (liLegSpinW rUB)).embedUnitary ctrlHHalf.eval).1
    (liFwd_main rUB rScrUb h hDisj (Var := Var) v)
  rw [liFc_eval] at hm
  have hP0 : rScrUb.basisOutcomeProjector 0 =
      ClassBank.ctxOp (liQ rScrUb) (fun _ ↦ 1) (fun β ↦ β) := P0_eq_ketMap rScrUb
  have hdS : rScrUb.DisjointWires (QRegister.singleton (liLegSpinW rUB)) :=
    QRegister.disjoint_iff.mpr fun i j e ↦ by
      rw [QRegister.singleton_apply, liSpinW_eq] at e
      exact QRegister.disjoint_iff.1 hDisj _ _ e.symm
  have hcomm : rScrUb.basisOutcomeProjector 0 *
      ((QRegister.singleton (liLegSpinW rUB)).embedUnitary ctrlHHalf.eval).1 =
      ((QRegister.singleton (liLegSpinW rUB)).embedUnitary ctrlHHalf.eval).1 *
        rScrUb.basisOutcomeProjector 0 :=
    QubitisedWalk.basisOutcomeProjector_comm_embedMatrix rScrUb _ hdS 0 ctrlHHalf.eval.1
  have hEinvE : ((QRegister.singleton (liLegSpinW rUB)).embedUnitary ctrlHHalf.eval⁻¹).1 *
      ((QRegister.singleton (liLegSpinW rUB)).embedUnitary ctrlHHalf.eval).1 = 1 := by
    have := congrArg Subtype.val
      (liEmbU_inv_mul (QRegister.singleton (liLegSpinW rUB)) ctrlHHalf.eval)
    simpa only [Submonoid.coe_mul, Submonoid.coe_one] using this
  have hI : ∀ β, liQ rScrUb β →
      (rUB.embedUnitary (liIdealLoadMux wOuter)).1 *ᵥ XMeasCircuit.ket ((fun β ↦ β) β) =
        XMeasCircuit.ket ((fun β ↦ addPaysA (liLegPl rUB rScrUb h hDisj) (liWord rUB β)
          (List.finRange 14) β) β) :=
    fun β _ ↦ liIdeal_ket rUB rScrUb h hDisj β
  have hX : ∀ β, liQ rScrUb β →
      (rUB.embedUnitary (liSpinXMux wOuter)).1 *ᵥ
        XMeasCircuit.ket ((fun β ↦ addPaysA (liLegPl rUB rScrUb h hDisj) (liWord rUB β)
          (List.finRange 14) β) β) = XMeasCircuit.ket (liGf rUB rScrUb h hDisj β) := by
    intro β _
    rw [liSpinX_ket]
    simp only [liPays_hi]
    unfold liGf
    rw [addPaysA_update _ _ _ _ (fun k ↦ liPl_ne_spin rUB rScrUb h hDisj _),
      addPaysA_off _ _ _ (fun k ↦ liPl_ne_spin rUB rScrUb h hDisj _),
      liSpinRow rUB rScrUb h hDisj β]
  refine SubspaceStepU.congr ?_ ?_ hm
  · rw [← hP0, Matrix.mul_assoc, hcomm, ← Matrix.mul_assoc, hEinvE, Matrix.one_mul]
  · rw [QRegister.embedUnitary_mul, liSpin_conj]
    simp only [mul_assoc]
    rw [← liIdeal_comm rUB ctrlHHalf.eval]
    simp only [Submonoid.coe_mul, Matrix.mul_assoc]
    rw [← hcomm, hP0, ← Matrix.mul_assoc (rUB.embedUnitary (liIdealLoadMux wOuter)).1,
      ← Matrix.mul_assoc (rUB.embedUnitary (liSpinXMux wOuter)).1,
      ClassBank.ctx_mul _ _ _ _ _ hI, ClassBank.ctx_mul _ _ _ _ _ hX]

theorem liFwd_toff {Var : Type} [Fintype Var] [DecidableEq Var] (v : Var) :
    (DynamicCircuit.seq (liLegRowEnc (Var := Var) rUB rScrUb h)
      (.seq (liLegSpin rUB rScrUb h hDisj)
        (.seq (liLegLoad v rUB rScrUb h hDisj) (liLegRowDec v rUB rScrUb h)))).count .TOFF = 0 := by
  simp only [DynamicCircuit.count, (liLegRowEnc_count (Var := Var) rUB rScrUb h hDisj).2,
    (liLegSpin_count (Var := Var) rUB rScrUb h hDisj).2, (liLegLoad_count v rUB rScrUb h hDisj).2,
    (liLegRowDec_count v rUB rScrUb h hDisj).2]

theorem liFwd_storeFree {Var : Type} [Fintype Var] [DecidableEq Var] (v : Var) :
    StoreFree v (DynamicCircuit.seq (liLegRowEnc (Var := Var) rUB rScrUb h)
      (.seq (liLegSpin rUB rScrUb h hDisj)
        (.seq (liLegLoad v rUB rScrUb h hDisj) (liLegRowDec v rUB rScrUb h)))) :=
  StoreFree.seq (StoreFree.encDyn v liRowBank _ _)
    (StoreFree.seq (StoreFree.circuit v _)
      (StoreFree.seq
        (StoreFree.seq (StoreFree.encDyn v liColBank _ _)
          (StoreFree.seq (ldPlanesA_storeFree _ v _) (StoreFree.decDyn v liColBank _ _)))
        (StoreFree.decDyn v liRowBank _ _)))

end

theorem liInnerFwd_wp {Var : Type} [Fintype Var] [DecidableEq Var]
    {N wOuter sUb : ℕ}
    (rUB : QRegister (nUB wOuter 18) N) (rScrUb : QRegister sUb N)
    (kInner : ℕ) (hk : 768 ≤ kInner) (hUb : kInner ≤ sUb)
    (hDisj : rUB.DisjointWires rScrUb) (v : Var) :
    SelectSwapQROM.CleanRealizesSet v rScrUb.image (rUB.embedUnitary (asymMidMux wOuter 18 liMainInner))
      (liInnerFwd rUB rScrUb kInner hk
        hUb hDisj v) :=
  liInnerFwd_wp_of_middle rUB rScrUb kInner hk hUb hDisj v
    (cleanRealizes_of_step v rUB rScrUb hDisj _ _
      (liFwd_toff rUB rScrUb (le_trans hk hUb) hDisj v)
      (liFwd_storeFree rUB rScrUb (le_trans hk hUb) hDisj v)
      (liFwd_step rUB rScrUb (le_trans hk hUb) hDisj v))

end QC14.RouteA.Prep.Inner
