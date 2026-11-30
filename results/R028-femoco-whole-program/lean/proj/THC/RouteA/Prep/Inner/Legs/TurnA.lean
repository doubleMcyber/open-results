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

public import THC.RouteA.Prep.Inner.Legs.BwdMid
public import THC.RouteA.Prep.Inner.Sign
public import THC.RouteA.Prep.Inner.Alias.Sign

/-!
# Li inner PREP, phase 5: turnaround steps on the row-bank context

The sign grid on the live row bank multiplies the context by the phase of `dNegUB` at the
address (`liSign_phase`). With general-phase row compute and erase, the forward route, spin
and load legs, this gives every step of the turnaround except the three mid-wire legs.
-/

@[expose] public section

namespace QC14.RouteA.Prep.Inner
open QuantumComputationSpecs QuantumComputationSpecs.Algorithms
  QuantumComputationSpecs.Algorithms.P450GroundEnergy
  QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution
open QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution.SelectSwapQROM hiding czCircuit
open QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution.CoherentAlias (ctrlHHalf)
open QC14.RouteA.Select.Prefix (ketMapOp SubspaceStepU ketMapOp_congr mul_ketMapOp)
open QC14.RouteA.Select (mMidUB nUB rMidUB asymMidMux liSpinCancelUBMux)
open Operator Matrix QProg
open scoped Matrix ComplexOrder MatrixOrder Circuit.Notation

local instance (priority := 1000000) instNeZeroTwoPowP14U6E3TA (k : ℕ) : NeZero (2 ^ k) :=
  ⟨(Nat.two_pow_pos k).ne'⟩

/-! ## The sign grid phase -/

/-- On the bank output the sign grid phase is the `D` phase of the address. -/
theorem liSign_phase {N s : ℕ} (rIdx : QRegister 15 N) (rScr : QRegister s N) (hs : 712 ≤ s)
    (hdisj : rIdx.DisjointWires rScr) (β : BitAssignment N) :
    XMeasCircuit.bitSign (gridF liLegSignP (liRowRail (liSlot rScr (by omega)))
        (liColRail (liSlot rScr (by omega))) 285 58
        (liColBank.out (liColA rIdx) (liColS (liSlot rScr (by omega)))
          (liRowBank.out (liRowA rIdx) (liSlot rScr (by omega)) β))) =
      if ((basisBits 15).symm fun i ↦ β (rIdx i)).val < 32768 ∧
          liInnerPhaseTable liInnerDBit ((basisBits 15).symm fun i ↦ β (rIdx i)).val
        then (-1 : ℂ) else 1 := by
  have hs0 : 0 < s := by omega
  have hPR := liRow_placed rIdx rScr hs hdisj
  have hPC := liCol_placed rIdx rScr hs hdisj
  have hRn := liRowBank_shape.2.2.1
  have hCn := liColBank_shape.2.2.1
  set S := liSlot rScr hs0 with hS
  set γ := liRowBank.out (liRowA rIdx) S β with hγ
  have hcolA : addrNum (liColA rIdx) γ = addrNum (liColA rIdx) β := by
    unfold addrNum
    exact ClassBank.topVal_congr _ (fun i ↦ ClassBank.out_off _ _ _ _ _
      (fun k _ ↦ (QRegister.disjoint_iff.1 hdisj _ _).symm)) _
  have hab : ∀ r < 285, ∀ c < 58, liRowRail S r ≠ liColRail S c := fun r hr c hc ↦ by
    have h1 := liRowBank_rail_lt r (by omega)
    have h2 := liColBank_rail_lt c (by omega)
    exact liSlot_ne rScr hs0 (by omega) (by omega) (by omega)
  have ha : ∀ r < 285, liColBank.out (liColA rIdx) (liColS S) γ (liRowRail S r) =
      if r = liRowClass (addrNum (liRowA rIdx) β) then 1 else 0 := fun r hr ↦ by
    have h1 := liRowBank_rail_lt r (by omega)
    refine (ClassBank.out_off liColBank (liColA rIdx) (liColS S) γ _ (fun k hk ↦ by
      rw [hCn] at hk
      exact liSlot_ne rScr hs0 (by omega) (by omega) (by omega))).trans ?_
    rw [hγ, liRowRail, liRow_out_rail _ _ hPR β r (by omega)]
    by_cases h : r = liRowClass (addrNum (liRowA rIdx) β)
    · rw [if_pos h.symm, if_pos h]
    · rw [if_neg (Ne.symm h), if_neg h]
  have hb : ∀ c < 58, liColBank.out (liColA rIdx) (liColS S) γ (liColRail S c) =
      if c = liColClass (addrNum (liColA rIdx) β) then 1 else 0 := fun c hc ↦ by
    rw [liColRail, liCol_out_rail _ _ hPC γ c (by omega), hcolA]
    by_cases h : c = liColClass (addrNum (liColA rIdx) β)
    · rw [if_pos h.symm, if_pos h]
    · rw [if_neg (Ne.symm h), if_neg h]
  rw [gridF_oneHot _ _ _ 285 58 _ _ _ hab ha hb, liRowA_addrNum, liColA_addrNum]
  generalize hJ : ((basisBits 15).symm fun i ↦ β (rIdx i)) = J
  have hj : J.val < 32768 := J.isLt
  have h1 : liRowClass (J.val / 64 % 512) < 285 ↔ J.val / 64 % 512 < 285 := by
    unfold liRowClass; split_ifs <;> omega
  have h2 : liColClass (J.val % 64) < 58 ↔ J.val % 64 < 58 := by
    unfold liColClass; omega
  by_cases hin : J.val / 64 % 512 < 285 ∧ J.val % 64 < 58
  · have hr : liRowClass (J.val / 64 % 512) = J.val / 64 % 512 := by
      unfold liRowClass; rw [if_pos hin.1]
    have hc : liColClass (J.val % 64) = J.val % 64 := by
      unfold liColClass; omega
    have e : liLegSignP (J.val / 64 % 512) (J.val % 64) =
        liInnerPhaseTable liInnerDBit J.val := by
      unfold liLegSignP liInnerPhaseTable
      exact congrArg₂ liInnerDBit (Fin.ext (Nat.mod_eq_of_lt (Nat.mod_lt _ (by norm_num))))
        (Fin.ext (Nat.mod_eq_of_lt (Nat.mod_lt _ (by norm_num))))
    rw [hr, hc, e]
    cases liInnerPhaseTable liInnerDBit J.val <;> simp [hin, hj]
  · have hfalse : liInnerPhaseTable liInnerDBit J.val = false := by
      unfold liInnerPhaseTable
      rcases not_and_or.1 hin with h | h
      · exact liInnerDBit_fragment_zero _ _ (by show 285 ≤ J.val / 64 % 512; omega)
      · exact liInnerDBit_column_zero _ _ (by show 58 ≤ J.val % 64; omega)
    rw [if_neg (fun h ↦ hin ⟨h1.1 h.1, h2.1 h.2.1⟩), hfalse]
    simp

/-! ## The `D` phase on the context -/

section
variable {N wOuter sUb : ℕ} (rUB : QRegister (nUB wOuter 18) N) (rScrUb : QRegister sUb N)
  (h : 768 ≤ sUb) (hDisj : rUB.DisjointWires rScrUb)

/-- The `D` phase of an assignment, read on the flat address. -/
noncomputable def liDph (γ : BitAssignment N) : ℂ :=
  if ((basisBits 15).symm fun i ↦ γ (liLegIdx rUB i)).val < 32768 ∧
      liInnerPhaseTable liInnerDBit ((basisBits 15).symm fun i ↦ γ (liLegIdx rUB i)).val
    then -1 else 1

theorem liBXo_val (j : Fin (6 + 9)) :
    (liBXo15UB wOuter 18 j).val = if j.val < 6 then 162 + wOuter + j.val else 146 + j.val := by
  induction j using Fin.addCases with
  | left i =>
    have hi : i.val < 6 := i.isLt
    unfold liBXo15UB
    rw [QRegister.concat_apply_left, Fin.val_castAdd, if_pos hi]
    show 2 * 76 + (9 + wOuter + 1) + (0 + i.val) = 162 + wOuter + i.val
    omega
  | right i =>
    have hi : i.val < 9 := i.isLt
    unfold liBXo15UB
    rw [QRegister.concat_apply_right, Fin.val_natAdd, if_neg (show ¬ (6 + i.val < 6) by omega)]
    show 2 * 76 + (0 + i.val) = 146 + (6 + i.val)
    omega

theorem liBXo_idx : rUB.compose (liBXo15UB wOuter 18) = liLegIdx rUB :=
  liReg_ext fun i ↦ by
    rw [QRegister.compose_apply, liIdx_apply]
    exact liU_eq rUB (liBXo_val i)

theorem liD_val :
    (rUB.embedUnitary (dNegUB wOuter 18 liInnerDBit)).1 =
      ((liLegIdx rUB).embedUnitary (diagPhaseUnitary 15 32768
        (liInnerPhaseTable liInnerDBit))).1 := by
  unfold dNegUB liInnerPhaseUnit
  rw [← QRegister.embedUnitary_compose, liBXo_idx]

theorem liD_ctx (Q : BitAssignment N → Prop) (φ : BitAssignment N → ℂ)
    (G : BitAssignment N → BitAssignment N) :
    (rUB.embedUnitary (dNegUB wOuter 18 liInnerDBit)).1 * ClassBank.ctxOp Q φ G =
      ClassBank.ctxOp Q (fun β ↦ liDph rUB (G β) * φ β) G := by
  rw [liD_val]
  unfold ClassBank.ctxOp
  rw [mul_ketMapOp]
  refine ketMapOp_congr fun β _ ↦ ?_
  have e := embed_diagPhaseUnitary_mulVec_ket (L := 32768) (liLegIdx rUB)
    (liInnerPhaseTable liInnerDBit) (G β)
  dsimp only at e
  rw [Matrix.mulVec_smul, e, smul_smul, mul_comm]
  rfl

theorem liD_comm_Fc :
    (rUB.embedUnitary (dNegUB wOuter 18 liInnerDBit)).1 * (liFc rUB).eval.1 =
      (liFc rUB).eval.1 * (rUB.embedUnitary (dNegUB wOuter 18 liInnerDBit)).1 := by
  have hd : (liLegIdx rUB).DisjointWires (QRegister.singleton (liLegSpinW rUB)) :=
    QRegister.disjoint_iff.mpr fun i j e ↦ by
      rw [QRegister.singleton_apply] at e
      exact liIdx_ne_spin rUB i e
  rw [liD_val, liFc_eval, QRegister.embedUnitary_val, QRegister.embedUnitary_val]
  exact QRegister.embedMatrix_comm_of_disjoint _ _ hd _ _

theorem liDph_sq (γ : BitAssignment N) : liDph rUB γ * liDph rUB γ = 1 := by
  unfold liDph
  split_ifs <;> norm_num

include hDisj in
theorem liSign_G (β : BitAssignment N) :
    XMeasCircuit.bitSign (gridF liLegSignP (liRowRail (liLegS rScrUb h))
        (liColRail (liLegS rScrUb h)) 285 58
        (liColBank.out (liColA (liLegIdx rUB)) (liColS (liLegS rScrUb h))
          (liG1 rUB rScrUb h β))) = liDph rUB β :=
  liSign_phase (liLegIdx rUB) (liLegScr rScrUb h) (by omega)
    (liLegIdx_scr_disj rUB rScrUb h hDisj) β

end

/-! ## Steps -/

section
variable {Var : Type} [Fintype Var] [DecidableEq Var]
  {N wOuter sUb : ℕ} (rUB : QRegister (nUB wOuter 18) N) (rScrUb : QRegister sUb N)
  (h : 768 ≤ sUb) (hDisj : rUB.DisjointWires rScrUb)

include hDisj in
/-- Row compute with any phase. -/
theorem liEnc_gen (v : Var) (φ : BitAssignment N → ℂ) (g : BitAssignment N → BitAssignment N)
    (hg : ∀ β, liQS rUB rScrUb β → ∀ w ∈ rScrUb.image, g β w = 0) :
    StepV v
      ((liFc rUB).eval.1 * ClassBank.ctxOp (liQS rUB rScrUb) φ g)
      ((liFc rUB).eval.1 * ClassBank.ctxOp (liQS rUB rScrUb) φ fun β ↦ liG1 rUB rScrUb h (g β))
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
        (liQS rUB rScrUb) g φ (fun β hβ ↦ by
          unfold ClassBank.clean
          intro k _
          exact hg β hβ _ (liS_mem rScrUb h k))))

include hDisj in
/-- Row erase with any phase. -/
theorem liDec_gen (v : Var) (φ : BitAssignment N → ℂ) (g : BitAssignment N → BitAssignment N)
    (hg : ∀ β, liQS rUB rScrUb β → ∀ w ∈ rScrUb.image, g β w = 0) :
    StepV v
      ((liFc rUB).eval.1 * ClassBank.ctxOp (liQS rUB rScrUb) φ fun β ↦ liG1 rUB rScrUb h (g β))
      ((liFc rUB).eval.1 * ClassBank.ctxOp (liQS rUB rScrUb) φ g)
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
        (liQS rUB rScrUb) g φ (fun β hβ ↦ by
          unfold ClassBank.clean
          intro k _
          exact hg β hβ _ (liS_mem rScrUb h k))))

include hDisj in
/-- The sign grid with the phase rewritten. -/
theorem liSign_phaseStep (v : Var) (φ ψ : BitAssignment N → ℂ)
    (g : BitAssignment N → BitAssignment N) (hg : ∀ β, liQS rUB rScrUb β → liQ rScrUb (g β))
    (hψ : ∀ β, XMeasCircuit.bitSign
          (gridF liLegSignP (liRowRail (liLegS rScrUb h)) (liColRail (liLegS rScrUb h)) 285 58
          (liColBank.out (liColA (liLegIdx rUB)) (liColS (liLegS rScrUb h))
            (liG1 rUB rScrUb h (g β)))) * φ β = ψ β) :
    StepV v
      ((liFc rUB).eval.1 * ClassBank.ctxOp (liQS rUB rScrUb) φ fun β ↦ liG1 rUB rScrUb h (g β))
      ((liFc rUB).eval.1 * ClassBank.ctxOp (liQS rUB rScrUb) ψ fun β ↦ liG1 rUB rScrUb h (g β))
      (liLegSign v rUB rScrUb h) := by
  have e := liGrid_stepV rUB rScrUb h hDisj v liLegSignP (liQS rUB rScrUb) φ g hg
  have hf : (fun β ↦ XMeasCircuit.bitSign
          (gridF liLegSignP (liRowRail (liLegS rScrUb h)) (liColRail (liLegS rScrUb h)) 285 58
          (liColBank.out (liColA (liLegIdx rUB)) (liColS (liLegS rScrUb h))
            (liG1 rUB rScrUb h (g β)))) * φ β) = ψ := funext hψ
  rw [hf] at e
  exact e

include hDisj in
/-- The sign grid removes the `D` phase. -/
theorem liSign_off (v : Var) :
    StepV v
      ((liFc rUB).eval.1 * ClassBank.ctxOp (liQS rUB rScrUb)
        (fun β ↦ liDph rUB (liG0 rUB rScrUb h hDisj β) * 1)
        fun β ↦ liG1 rUB rScrUb h (liG0 rUB rScrUb h hDisj β))
      ((liFc rUB).eval.1 * ClassBank.ctxOp (liQS rUB rScrUb) (fun _ ↦ 1)
        fun β ↦ liG1 rUB rScrUb h (liG0 rUB rScrUb h hDisj β))
      (liLegSign v rUB rScrUb h) :=
  liSign_phaseStep rUB rScrUb h hDisj v _ _ (liG0 rUB rScrUb h hDisj)
    (fun β hβ w hw ↦ liG0_scr rUB rScrUb h hDisj β hβ w hw) fun β ↦ by
      rw [liSign_G rUB rScrUb h hDisj, mul_one, liDph_sq]

include hDisj in
/-- The sign grid puts the `D` phase on. -/
theorem liSign_on (v : Var) :
    StepV v
      ((liFc rUB).eval.1 * ClassBank.ctxOp (liQS rUB rScrUb) (fun _ ↦ 1)
        fun β ↦ liG1 rUB rScrUb h (liG0 rUB rScrUb h hDisj β))
      ((liFc rUB).eval.1 * ClassBank.ctxOp (liQS rUB rScrUb)
        (fun β ↦ liDph rUB (liG0 rUB rScrUb h hDisj β) * 1)
        fun β ↦ liG1 rUB rScrUb h (liG0 rUB rScrUb h hDisj β))
      (liLegSign v rUB rScrUb h) :=
  liSign_phaseStep rUB rScrUb h hDisj v _ _ (liG0 rUB rScrUb h hDisj)
    (fun β hβ w hw ↦ liG0_scr rUB rScrUb h hDisj β hβ w hw) fun β ↦ by
      rw [liSign_G rUB rScrUb h hDisj]

/-- The spin CNOT applies the spin flip. -/
theorem liSpin_fwd (v : Var) :
    StepV v
      ((liFc rUB).eval.1 * ClassBank.ctxOp (liQS rUB rScrUb) (fun _ ↦ 1)
        fun β ↦ liG1 rUB rScrUb h (liGs rUB rScrUb h hDisj β))
      ((liFc rUB).eval.1 * ClassBank.ctxOp (liQS rUB rScrUb) (fun _ ↦ 1)
        fun β ↦ liG1 rUB rScrUb h (liG0 rUB rScrUb h hDisj β))
      (liLegSpin rUB rScrUb h hDisj) := by
  have hEE : ((QRegister.singleton (liLegSpinW rUB)).embedUnitary ctrlHHalf.eval).1 *
      ((QRegister.singleton (liLegSpinW rUB)).embedUnitary ctrlHHalf.eval⁻¹).1 = 1 := by
    have := congrArg Subtype.val
      (liEmbU_mul_inv (QRegister.singleton (liLegSpinW rUB)) ctrlHHalf.eval)
    simpa only [Submonoid.coe_mul, Submonoid.coe_one] using this
  have hfwd : ∀ β, Function.update (liG1 rUB rScrUb h (liGs rUB rScrUb h hDisj β))
      (liLegSpinW rUB)
      (liG1 rUB rScrUb h (liGs rUB rScrUb h hDisj β) (liLegSpinW rUB) +
        liG1 rUB rScrUb h (liGs rUB rScrUb h hDisj β) (liLegS rScrUb h (liRowBank.rail 285))) =
      liG1 rUB rScrUb h (liG0 rUB rScrUb h hDisj β) := fun β ↦ by
    have hoff : liG1 rUB rScrUb h (liGs rUB rScrUb h hDisj β) (liLegSpinW rUB) =
        liGs rUB rScrUb h hDisj β (liLegSpinW rUB) :=
      liG1_off rUB rScrUb h _ _ (fun k _ ↦ liS_ne_spin rUB rScrUb h hDisj k)
    rw [liG1_G0, hoff, liSpinRow rUB rScrUb h hDisj]
  refine StepV.of_stepU (StoreFree.circuit v _) (SubspaceStepU.of_circuit _ ?_)
  rw [liSpin_eval, liFc_eval]
  simp only [Submonoid.coe_mul, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc ((QRegister.singleton (liLegSpinW rUB)).embedUnitary ctrlHHalf.eval).1,
    hEE, Matrix.one_mul]
  rw [ClassBank.ctx_mul (liQS rUB rScrUb) (fun _ ↦ 1)
    (fun β ↦ liG1 rUB rScrUb h (liGs rUB rScrUb h hDisj β))
    (fun β ↦ liG1 rUB rScrUb h (liG0 rUB rScrUb h hDisj β)) _
    (fun β _ ↦ (ket_CNOT' (liLegS rScrUb h (liRowBank.rail 285)) (liLegSpinW rUB)
      (liLegSpin_ne rUB rScrUb h hDisj) _).trans
      (congrArg XMeasCircuit.ket (hfwd β)))]

/-- The forward route applies the swap. -/
theorem liRoute_fwd (v : Var) :
    StepV v
      ((liFc rUB).eval.1 * ClassBank.ctxOp (liQS rUB rScrUb) (fun _ ↦ 1)
        fun β ↦ liG1 rUB rScrUb h (liGi rUB rScrUb h hDisj β))
      ((liFc rUB).eval.1 * ClassBank.ctxOp (liQS rUB rScrUb) (fun _ ↦ 1)
        fun β ↦ liG1 rUB rScrUb h (liGs rUB rScrUb h hDisj β))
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
      ClassBank.ctx_mul _ _ _ (fun β ↦ liG1 rUB rScrUb h (liGs rUB rScrUb h hDisj β)) _ ?_]
    intro β _
    rw [liSw_ket]
    unfold liG1
    rw [liSwN_row rUB rScrUb h hDisj]
    rfl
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
      omega), liAux_apply,
      liGi_off rUB rScrUb h hDisj β _
        (fun k ↦ by rw [liP14_apply]; exact liUB_ne_scr rUB rScrUb hDisj _ _)]
    exact hβ _ (Finset.mem_union_left _ ((QRegister.mem_image _ _).2 ⟨_, rfl⟩))

end

/-! ## The load on the unspun row-bank context -/

section
variable {N wOuter sUb : ℕ} (rUB : QRegister (nUB wOuter 18) N) (rScrUb : QRegister sUb N)
  (h : 768 ≤ sUb) (hDisj : rUB.DisjointWires rScrUb)

/-- After the column bank on the row-bank context. -/
def liH3 (β : BitAssignment N) : BitAssignment N :=
  liColBank.out (liColA (liLegIdx rUB)) (liColS (liLegS rScrUb h)) (liG1 rUB rScrUb h β)

/-- After the load planes. -/
def liH4 (β : BitAssignment N) : BitAssignment N :=
  addPaysA (liLegPl rUB rScrUb h hDisj) (liWord rUB β) (List.finRange 14) (liH3 rUB rScrUb h β)

theorem liG1_S (β : BitAssignment N) (hβ : liQ rScrUb β) (k : ℕ) (hk : 593 ≤ k)
    (hk' : k < 768) : liG1 rUB rScrUb h β (liLegS rScrUb h k) = 0 := by
  rw [liG1_off rUB rScrUb h β _ (fun j hj ↦ liS_ne rScrUb h j k (by omega) hk' (by omega))]
  exact liQ_S rScrUb h β hβ k

theorem liClean_col1 (β : BitAssignment N) (hβ : liQ rScrUb β) :
    liColBank.clean (liColS (liLegS rScrUb h)) (liG1 rUB rScrUb h β) := by
  unfold ClassBank.clean
  intro k hk
  rw [liColBank_shape.2.2.1] at hk
  exact liG1_S rUB rScrUb h β hβ (k + 593) (by omega) (by omega)

include hDisj in
theorem liG1_addr (β : BitAssignment N) :
    addrNum (liColA (liLegIdx rUB)) (liG1 rUB rScrUb h β) = addrNum (liColA (liLegIdx rUB)) β := by
  unfold addrNum
  refine ClassBank.topVal_congr _ (fun i ↦ ?_) _
  unfold liColA
  rw [liG1_off rUB rScrUb h β _ (fun k _ ↦ (liIdx_ne_S rUB rScrUb h hDisj _ k).symm)]

theorem liRails1 (β : BitAssignment N) (hβ : liQ rScrUb β) :
    Rails (liRes (liLegPl rUB rScrUb h hDisj) (liH3 rUB rScrUb h β))
      (liRowClass (addrNum (liRowA (liLegIdx rUB)) β))
      (liColClass (addrNum (liColA (liLegIdx rUB)) β)) := by
  refine ⟨?_, ?_, ?_, fun r hr ↦ ?_, fun c hc ↦ ?_⟩
  · unfold liRowClass
    split_ifs <;> omega
  · unfold liColClass
    omega
  · unfold liRes
    rw [liPl_T]
    unfold liH3
    rw [liCol_off rUB rScrUb h _ _ (fun k hk ↦ liS_ne rScrUb h (k + 593) 712 (by omega)
      (by omega) (by omega))]
    exact liG1_S rUB rScrUb h β hβ 712 (by omega) (by omega)
  · have hr' := liRowBank_rail_lt r hr
    unfold liRes
    rw [liPl_slot rUB rScrUb h hDisj _ (by omega)]
    unfold liH3
    rw [liCol_off rUB rScrUb h _ _ (fun k hk ↦ liS_ne rScrUb h (k + 593) _ (by omega)
      (by omega) (by omega))]
    unfold liG1
    rw [liRow_out_rail _ _ (liLegRow_placed rUB rScrUb h hDisj) β r hr]
    exact ite_eq_flip
  · have hc' := liColBank_rail_lt c hc
    unfold liRes
    rw [liPl_slot rUB rScrUb h hDisj _ (by omega)]
    unfold liH3
    rw [liCol_out_rail _ _ (liLegCol_placed rUB rScrUb h hDisj) _ c hc,
      liG1_addr rUB rScrUb h hDisj β]
    exact ite_eq_flip

end

section
variable {Var : Type} [Fintype Var] [DecidableEq Var]
  {N wOuter sUb : ℕ} (rUB : QRegister (nUB wOuter 18) N) (rScrUb : QRegister sUb N)
  (h : 768 ≤ sUb) (hDisj : rUB.DisjointWires rScrUb)

/-- The load inside the live row bank, from the unloaded to the loaded context. -/
theorem liLoad_stepV (v : Var) :
    StepV v
      ((liFc rUB).eval.1 * ClassBank.ctxOp (liQS rUB rScrUb) (fun _ ↦ 1)
        fun β ↦ liG1 rUB rScrUb h β)
      ((liFc rUB).eval.1 * ClassBank.ctxOp (liQS rUB rScrUb) (fun _ ↦ 1)
        fun β ↦ liG1 rUB rScrUb h (liGi rUB rScrUb h hDisj β))
      (liLegLoad v rUB rScrUb h hDisj) := by
  have hb : ∀ k, liLegS rScrUb h k ≠ liLegSpinW rUB := liS_ne_spin rUB rScrUb h hDisj
  have hCA : ∀ i, liColA (liLegIdx rUB) i ≠ liLegSpinW rUB := fun i ↦ by
    unfold liColA
    exact liIdx_ne_spin rUB _
  have hPc := liLegCol_placed rUB rScrUb h hDisj
  have hPlSupp : ((ldPlanes v (List.finRange 14)).onRegister
      (liLegPl rUB rScrUb h hDisj)).support ⊆ liAvoid (liLegSpinW rUB) := fun x hx ↦ by
    obtain ⟨i, rfl⟩ := (QRegister.mem_image _ _).1 (ldPlanesA_support _ v _ hx)
    exact liAvoid_mem.2 (liPl_ne_spin rUB rScrUb h hDisj i)
  refine StepV.of_stepU (StoreFree.seq (StoreFree.encDyn v liColBank _ _)
    (StoreFree.seq (ldPlanesA_storeFree _ v _) (StoreFree.decDyn v liColBank _ _))) ?_
  refine SubspaceStepU.seq (R₁ := (liFc rUB).eval.1 *
      ClassBank.ctxOp (liQS rUB rScrUb) (fun _ ↦ 1) (liH3 rUB rScrUb h)) ?_
    (SubspaceStepU.seq (R₁ := (liFc rUB).eval.1 *
      ClassBank.ctxOp (liQS rUB rScrUb) (fun _ ↦ 1) (liH4 rUB rScrUb h hDisj)) ?_ ?_)
  · exact liStep_mul_left _ (liDisj_avoid _ (liSupp_encDyn_aux (Var := Var)
        (S := liColS (liLegS rScrUb h)) (b := liLegSpinW rUB) (hS := fun k ↦ hb _)
        (B := liColBank) (A' := liColA (liLegIdx rUB)) (hA' := hCA)) _)
      (ClassBank.encDyn_ctx liColBank _ _ liColBank_ok hPc (liQS rUB rScrUb)
        (liG1 rUB rScrUb h) (fun _ ↦ 1)
        (fun β hβ ↦ liClean_col1 rUB rScrUb h β (liQS_Q rUB rScrUb β hβ)))
  · exact liStep_mul_left _ (liDisj_avoid _ hPlSupp _)
      (ldPlanesA_step (liLegPl rUB rScrUb h hDisj) v (liQS rUB rScrUb) (fun _ ↦ 1)
        (fun β ↦ liRowClass (addrNum (liRowA (liLegIdx rUB)) β))
        (fun β ↦ liColClass (addrNum (liColA (liLegIdx rUB)) β)) (List.finRange 14)
        (liH3 rUB rScrUb h)
        (fun β hβ ↦ liRails1 rUB rScrUb h hDisj β (liQS_Q rUB rScrUb β hβ)))
  · refine liStep_mul_left _ (liDisj_avoid _ (liSupp_decDyn_aux (Var := Var)
        (S := liColS (liLegS rScrUb h)) (b := liLegSpinW rUB) (hS := fun k ↦ hb _) (v := v)
        (B := liColBank) (A' := liColA (liLegIdx rUB)) (hA' := hCA)) _)
      (SubspaceStepU.congr ?_ rfl (ClassBank.decDyn_ctx v liColBank _ _ liColBank_ok hPc
        (liQS rUB rScrUb) (fun β ↦ liG1 rUB rScrUb h (liGi rUB rScrUb h hDisj β)) (fun _ ↦ 1)
        (fun β hβ ↦ ?_)))
    · unfold ClassBank.ctxOp
      refine ketMapOp_congr fun β _ ↦ ?_
      unfold liH4 liH3
      rw [liRow_Gi rUB rScrUb h hDisj β,
        addPaysA_out _ liColBank (liColA (liLegIdx rUB)) (liColS (liLegS rScrUb h))
          (fun k j _ ↦ liS_ne_pay rUB rScrUb h hDisj k _)
          (fun k i ↦ liIdx_ne_pay rUB rScrUb h hDisj _ k)]
    · unfold ClassBank.clean
      intro k hk
      rw [liColBank_shape.2.2.1] at hk
      show liG1 rUB rScrUb h (liGi rUB rScrUb h hDisj β) (liLegS rScrUb h (k + 593)) = 0
      rw [liG1_off rUB rScrUb h _ _ (fun j hj ↦ liS_ne rScrUb h j (k + 593) (by omega)
          (by omega) (by omega)),
        liGi_off rUB rScrUb h hDisj β _ (fun j ↦ by
          rw [liP14_apply, liS_apply]; exact liUB_ne_scr rUB rScrUb hDisj _ _)]
      exact liQ_S rScrUb h β (liQS_Q rUB rScrUb β hβ) _

end

end QC14.RouteA.Prep.Inner
