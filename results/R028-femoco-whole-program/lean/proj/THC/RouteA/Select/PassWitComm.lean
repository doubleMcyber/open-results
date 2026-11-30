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

Modified 2026 (QC14 route A): one-body mid-core commutation of the select witness (U7 phase H).
-/
module

public import THC.RouteA.Select.PassWitSel
public import THC.RouteA.Select.PassComm

/-!
# `PassWitComm`: the select witness commutes with the one-body mid-core

The witness is a mux over the `17` control wires `152..168`.  The `x_o` projector reads wires
`152..160`, inside the control.  On a one-body row the router oracle ignores `b`, so the branch
only reads the `11` wires `(x_o, σ_out, σ_in)`, which are disjoint from the mid-core wires
`162..167`.  This mirrors `liPassCat_oneBodyMidCoreComm` in `PassComm`.
-/

@[expose] public section

namespace QC14.RouteA.Select.Pass

open QuantumComputationSpecs QuantumComputationSpecs.Algorithms
  QuantumComputationSpecs.Algorithms.P450GroundEnergy
  QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution
open QuantumComputation.Specs QuantumComputation.Specs.P450
open QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution.BlockEncodingCore
open QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution.CircuitModular
open QC14.RouteA.Select.Prefix QC14.RouteA.Select.Router
open QC14.RouteA.Select.CircuitModular.UnsignedGivens
open Operator Matrix
open scoped Matrix

/-! ## Wire values -/

theorem liXoCat_val (j : Fin 9) : (rXoPolyInCatLowBit 0 0 11 j).val = 152 + j.val := by
  have e : (rXoPolyInCatLowBit 0 0 11 j).val = 0 + (2 * 76 + (0 + j.val)) := rfl
  rw [e]
  omega

theorem liMidCoreCat_val (j : Fin (6 + 0)) : (rMidCoreInCatLowBit 0 0 11 j).val = 162 + j.val := by
  have e : (rMidCoreInCatLowBit 0 0 11 j).val = 0 + (2 * 76 + mOutUB 0 + (0 + j.val)) := rfl
  have hm : mOutUB 0 = 10 := rfl
  rw [e, hm]
  omega

/-- The `11` control positions `(x_o, σ_out, σ_in)` inside the `17`-wire control. -/
def liSub11 : QRegister 11 17 :=
  ⟨⟨fun i ↦ ⟨if i.val < 10 then i.val else 16, by split_ifs <;> omega⟩, fun i j h ↦ by
    have h1 := congrArg Fin.val h
    dsimp only at h1
    apply Fin.ext
    have := i.isLt
    have := j.isLt
    split_ifs at h1 <;> omega⟩⟩

theorem liSub11_val (i : Fin 11) : (liSub11 i).val = if i.val < 10 then i.val else 16 := rfl

theorem liXoCat_eq : rXoPolyInCatLowBit 0 0 11 = liSelCtrl.compose (QRegister.block 0 9 (by omega)) :=
  CoherentAlias.qreg_ext fun j ↦ by
    rw [liXoCat_val, QRegister.compose_apply, liSelCtrl_val, QRegister.block_apply_val]
    omega

/-! ## Disjointness -/

theorem liXoCat_disj_tgt : (rXoPolyInCatLowBit 0 0 11).DisjointWires liSelTgt := by
  rw [QRegister.disjoint_iff]
  intro i j h
  have hv := congrArg Fin.val h
  rw [liXoCat_val, liSelTgt_val] at hv
  have := i.isLt
  have := j.isLt
  split_ifs at hv <;> omega

theorem liXoCat_disj_midCore :
    (rXoPolyInCatLowBit 0 0 11).DisjointWires (rMidCoreInCatLowBit 0 0 11) := by
  rw [QRegister.disjoint_iff]
  intro i j h
  have hv := congrArg Fin.val h
  rw [liXoCat_val, liMidCoreCat_val] at hv
  have := i.isLt
  have := j.isLt
  omega

theorem liSel11_disj_tgt : (liSelCtrl.compose liSub11).DisjointWires liSelTgt :=
  QRegister.disjoint_iff.mpr fun _ j ↦ QRegister.disjoint_iff.mp liSelCtrl_disj _ j

theorem liSel11_disj_midCore :
    (liSelCtrl.compose liSub11).DisjointWires (rMidCoreInCatLowBit 0 0 11) := by
  rw [QRegister.disjoint_iff]
  intro i j h
  have hv := congrArg Fin.val h
  rw [QRegister.compose_apply, liSelCtrl_val, liSub11_val, liMidCoreCat_val] at hv
  have := i.isLt
  have := j.isLt
  split_ifs at hv <;> omega

theorem liSelTgt_disj_midCore : liSelTgt.DisjointWires (rMidCoreInCatLowBit 0 0 11) := by
  rw [QRegister.disjoint_iff]
  intro i j h
  have hv := congrArg Fin.val h
  rw [liSelTgt_val, liMidCoreCat_val] at hv
  have := i.isLt
  have := j.isLt
  split_ifs at hv <;> omega

/-! ## The branch ignores `b` on one-body rows -/

/-- The `17`-bit control value with the `11` bits of `c` and `b = 0`. -/
def liExt (c : Fin (2 ^ 11)) : Fin (2 ^ 17) :=
  (basisBits 17).symm fun j ↦
    if h : j.val < 10 then basisBits 11 c ⟨j.val, by omega⟩
    else if j.val < 16 then 0 else basisBits 11 c ⟨10, by omega⟩

theorem liExt_sub11_bit (d : Fin (2 ^ 17)) (j : Fin 17) (hj : ¬ (10 ≤ j.val ∧ j.val < 16)) :
    basisBits 17 (liExt (liSub11.extractIndex d)) j = basisBits 17 d j := by
  unfold liExt
  rw [Equiv.apply_symm_apply]
  by_cases h1 : j.val < 10
  · rw [dif_pos h1, QRegister.basisBits_extractIndex]
    refine congrArg (basisBits 17 d) (Fin.ext ?_)
    rw [liSub11_val]
    exact if_pos h1
  · have h2 : ¬ j.val < 16 := fun h ↦ hj ⟨by omega, h⟩
    rw [dif_neg h1, if_neg h2, QRegister.basisBits_extractIndex]
    refine congrArg (basisBits 17 d) (Fin.ext ?_)
    rw [liSub11_val]
    show (if (10 : ℕ) < 10 then 10 else 16) = j.val
    rw [if_neg (by omega)]
    have := j.isLt
    omega

theorem liExt_extract (d : Fin (2 ^ 17)) {k : ℕ} (r : QRegister k 17)
    (hr : ∀ i, ¬ (10 ≤ (r i).val ∧ (r i).val < 16)) :
    r.extractIndex (liExt (liSub11.extractIndex d)) = r.extractIndex d :=
  passWit_extract_congr r fun i ↦ liExt_sub11_bit d (r i) (hr i)

theorem liRouterOracle_b_indep (x : Fin (2 ^ 9)) (b b' : Fin (2 ^ 6)) (so si : ZMod 2)
    (pass : Bool) (hx : ¬ x.val < 285) :
    liRouterOracle x b so si pass = liRouterOracle x b' so si pass := by
  have hg : liOracleGroup x b = liOracleGroup x b' := by
    unfold liOracleGroup
    rw [dif_neg (fun (h : x.val < 285 ∧ b.val < 58) ↦ hx h.1),
      dif_neg (fun (h : x.val < 285 ∧ b'.val < 58) ↦ hx h.1)]
  have hs : liOracleSub x b = liOracleSub x b' := by
    unfold liOracleSub
    rw [if_neg hx, if_neg hx]
  have hh : liOracleHigh x b = liOracleHigh x b' := by
    unfold liOracleHigh
    rw [if_neg hx, if_neg hx]
  have ht : liBit (x.val < 285 ∧ b.val < 57) = liBit (x.val < 285 ∧ b'.val < 57) := by
    unfold liBit
    rw [if_neg (fun h ↦ hx h.1), if_neg (fun h ↦ hx h.1)]
  unfold liRouterOracle
  rw [hg, hs, hh, ht]

theorem liSelG_b_indep (oddPass : Bool) (Wp' Wn' : Fin (2 ^ 474) → Unitary (2 ^ (76 + 11)))
    (d : Fin (2 ^ 17)) (hx : ¬ ((QRegister.block 0 9 (by omega)).extractIndex d).val < 285) :
    liSelG oddPass (fun c ↦ Wp' (liSmallIdx c)) (fun c ↦ Wn' (liSmallIdx c)) d =
      liSelG oddPass (fun c ↦ Wp' (liSmallIdx c)) (fun c ↦ Wn' (liSmallIdx c))
        (liExt (liSub11.extractIndex d)) := by
  set d' := liExt (liSub11.extractIndex d) with hd'
  have eX : (QRegister.block 0 9 (by omega) : QRegister 9 17).extractIndex d' =
      (QRegister.block 0 9 (by omega)).extractIndex d :=
    liExt_extract d _ fun i ↦ by rw [QRegister.block_apply_val]; have := i.isLt; omega
  have eSo : basisBits 17 d' ((QRegister.block 9 1 (by omega) : QRegister 1 17) 0) =
      basisBits 17 d ((QRegister.block 9 1 (by omega) : QRegister 1 17) 0) :=
    liExt_sub11_bit d _ (by rw [QRegister.block_apply_val]; decide)
  have eSi : basisBits 17 d' ((QRegister.block 16 1 (by omega) : QRegister 1 17) 0) =
      basisBits 17 d ((QRegister.block 16 1 (by omega) : QRegister 1 17) 0) :=
    liExt_sub11_bit d _ (by rw [QRegister.block_apply_val]; decide)
  obtain ⟨g1, s1, p1, t1, o1, a1, h1, n1⟩ :=
    liRouterAssign_oracle liPassRouter oddPass (liCtrlAssign d) (liCtrlAssign_clean d)
  obtain ⟨g2, s2, p2, t2, o2, a2, h2, n2⟩ :=
    liRouterAssign_oracle liPassRouter oddPass (liCtrlAssign d') (liCtrlAssign_clean d')
  rw [liCtrlAssign_inX, liCtrlAssign_inB, liCtrlAssign_so, liCtrlAssign_si] at g1 s1 p1 t1 o1 a1 h1 n1
  rw [liCtrlAssign_inX, liCtrlAssign_inB, liCtrlAssign_so, liCtrlAssign_si, eX, eSo, eSi,
    liRouterOracle_b_indep _ ((QRegister.block 10 6 (by omega)).extractIndex d')
      ((QRegister.block 10 6 (by omega)).extractIndex d) _ _ oddPass hx] at g2 s2 p2 t2 o2 a2 h2 n2
  unfold liSelG liRIdx
  exact liFMid_namedEq Wp' Wn' ⟨fun g ↦ (g1 g).trans (g2 g).symm, s1.trans s2.symm,
    p1.trans p2.symm, t1.trans t2.symm, o1.trans o2.symm, a1.trans a2.symm, h1.trans h2.symm,
    n1.trans n2.symm⟩

/-! ## The frozen commutation conjunct -/

theorem liSelWit_projComm (oddPass : Bool) (Wp Wn : Fin (2 ^ liRouterWidth) → Unitary (2 ^ (76 + 11)))
    (x : Fin (2 ^ 9)) :
    (rXoPolyInCatLowBit 0 0 11).basisOutcomeProjector x * (liSelWit oddPass Wp Wn).1 =
      (liSelWit oddPass Wp Wn).1 * (rXoPolyInCatLowBit 0 0 11).basisOutcomeProjector x := by
  have hc : ∀ B, (rXoPolyInCatLowBit 0 0 11).basisOutcomeProjector x * liSelTgt.embedMatrix B =
      liSelTgt.embedMatrix B * (rXoPolyInCatLowBit 0 0 11).basisOutcomeProjector x := fun B ↦
    (rXoPolyInCatLowBit 0 0 11).embedMatrix_comm_of_disjoint liSelTgt liXoCat_disj_tgt
      (compProj x) B
  unfold liSelWit
  dsimp only [muxUnitary]
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [← mul_assoc, passDiag_proj_comm (rXoPolyInCatLowBit 0 0 11) liSelCtrl x c]
  simp only [mul_assoc, hc]

theorem liSelWit_midCoreComm (oddPass : Bool) (Wp' Wn' : Fin (2 ^ 474) → Unitary (2 ^ (76 + 11)))
    (x : Fin (2 ^ 9)) (V : Unitary (2 ^ (6 + 0))) (hx : (liXoEquiv x).val < 76) :
    ((rXoPolyInCatLowBit 0 0 11).basisOutcomeProjector x *
        (liSelWit oddPass (fun c ↦ Wp' (liSmallIdx c)) (fun c ↦ Wn' (liSmallIdx c))).1) *
      (rMidCoreInCatLowBit 0 0 11).embedMatrix V.1 =
    (rMidCoreInCatLowBit 0 0 11).embedMatrix V.1 *
      ((rXoPolyInCatLowBit 0 0 11).basisOutcomeProjector x *
        (liSelWit oddPass (fun c ↦ Wp' (liSmallIdx c)) (fun c ↦ Wn' (liSmallIdx c))).1) := by
  have h285 : ¬ x.val < 285 := by
    intro hlt
    rw [QC14.RouteA.Select.liXoEquiv_val, if_pos hlt] at hx
    omega
  let G11 : Fin (2 ^ 11) → Unitary (2 ^ (2 * 76 + 11)) := fun c ↦
    liSelG oddPass (fun c ↦ Wp' (liSmallIdx c)) (fun c ↦ Wn' (liSmallIdx c)) (liExt c)
  have hS : (rXoPolyInCatLowBit 0 0 11).basisOutcomeProjector x *
        (liSelWit oddPass (fun c ↦ Wp' (liSmallIdx c)) (fun c ↦ Wn' (liSmallIdx c))).1 =
      (rXoPolyInCatLowBit 0 0 11).basisOutcomeProjector x *
        (muxUnitary (liSelCtrl.compose liSub11) liSelTgt liSel11_disj_tgt G11).1 := by
    rw [passMux_pullback_ctrl liSelCtrl liSelTgt liSelCtrl_disj liSub11 G11, liXoCat_eq]
    unfold liSelWit
    exact passProj_mul_mux_congr liSelCtrl liSelTgt liSelCtrl_disj
      (QRegister.block 0 9 (by omega)) x _ _ fun d hd ↦
        liSelG_b_indep oddPass Wp' Wn' d (by rw [hd]; exact h285)
  have hE : (muxUnitary (liSelCtrl.compose liSub11) liSelTgt liSel11_disj_tgt G11).1 *
        (rMidCoreInCatLowBit 0 0 11).embedMatrix V.1 =
      (rMidCoreInCatLowBit 0 0 11).embedMatrix V.1 *
        (muxUnitary (liSelCtrl.compose liSub11) liSelTgt liSel11_disj_tgt G11).1 :=
    passMux_comm_embedMatrix_of_disjoint _ _ _ _ liSel11_disj_midCore liSelTgt_disj_midCore _ V.1
  have hX : (rXoPolyInCatLowBit 0 0 11).basisOutcomeProjector x *
        (rMidCoreInCatLowBit 0 0 11).embedMatrix V.1 =
      (rMidCoreInCatLowBit 0 0 11).embedMatrix V.1 *
        (rXoPolyInCatLowBit 0 0 11).basisOutcomeProjector x :=
    (rXoPolyInCatLowBit 0 0 11).embedMatrix_comm_of_disjoint _ liXoCat_disj_midCore
      (compProj x) V.1
  rw [hS]
  simp only [mul_assoc, hE]
  simp only [← mul_assoc, hX]

/-- The one-body mid-core commutation conjunct for the select witness. -/
theorem liSelWit_hComm (oddPass : Bool) (Wp' Wn' : Fin (2 ^ 474) → Unitary (2 ^ (76 + 11))) :
    @LiOneBodyMidCoreComm 0 0 11
      (liSelWit oddPass (fun c ↦ Wp' (liSmallIdx c)) (fun c ↦ Wn' (liSmallIdx c))) :=
  ⟨fun x ↦ liSelWit_projComm oddPass _ _ x, fun x V hx ↦ liSelWit_midCoreComm oddPass Wp' Wn' x V hx⟩

end QC14.RouteA.Select.Pass

end
