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

Modified 2026 (QC14 route A): the select witness of the Li pass and its router congruences (U7 phase H).
-/
module

public import THC.RouteA.Select.PassWitOps
public import THC.RouteA.Select.PassWitPlane
public import THC.RouteA.Select.PassWitLift

/-!
# `PassWitDefs`: the select witness of one Li pass

The witness is a mux on the `180`-wire select space: control = the `17` select-control wires
`152..168` (`(xo, so, b, si)`), target = system (`0..151`) then catalyst (`169..179`).  Its branch
at control `c` is the middle branch `liFMid` at the router index computed by the router from the
assignment that holds `c` on wires `152..168` and `0` elsewhere.
-/

@[expose] public section

namespace QC14.RouteA.Select.Pass

open QuantumComputationSpecs QuantumComputationSpecs.Algorithms
  QuantumComputationSpecs.Algorithms.P450GroundEnergy
  QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution
open QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution.BlockEncodingCore
open QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution.CircuitModular
open QuantumComputation.Specs
open QC14.RouteA.Select.Prefix QC14.RouteA.Select.Router
open QC14.RouteA.Select.CircuitModular.UnsignedGivens
open Operator Matrix
open scoped Matrix

/-! ## Registers of the select space -/

/-- The `17` select-control wires `(xo, so, b, si)` of the `180`-wire select space. -/
def liSelCtrl : QRegister 17 (nUB 0 0 + 11) :=
  (locLeft (nUB 0 0) 11).compose ((rAllUB 0 0).compose (liCtrlInAnc 0 0))

/-- System then catalyst inside the `180`-wire select space. -/
def liSelTgt : QRegister (2 * 76 + 11) (nUB 0 0 + 11) := muxLiftReg (nUB 0 0) 11 (rSysUB 0 0)

theorem liSelCtrl_val (j : Fin 17) : (liSelCtrl j).val = 152 + j.val := by
  have h := liCtrlInAnc_val (w_go := 0) (w_gi := 0) j
  have hm : mOutUB 0 = 10 := rfl
  rw [hm] at h
  have hj := j.isLt
  have e : (liSelCtrl j).val = 0 + (2 * 76 + (liCtrlInAnc 0 0 j).val) := rfl
  rw [e]
  split_ifs at h <;> omega

theorem liSelTgt_val (w : Fin (2 * 76 + 11)) :
    (liSelTgt w).val = if w.val < 152 then w.val else w.val + 17 := by
  refine Fin.addCases (motive := fun w ↦
      (liSelTgt w).val = if w.val < 152 then w.val else w.val + 17) (fun a ↦ ?_) (fun a ↦ ?_) w
  · have e : (liSelTgt (Fin.castAdd 11 a)).val = 0 + (0 + a.val) := by
      unfold liSelTgt muxLiftReg
      rw [QRegister.concat_apply_left]
      rfl
    rw [e, Fin.coe_castAdd]
    have := a.isLt
    rw [if_pos (by omega)]
    omega
  · have e : (liSelTgt (Fin.natAdd (2 * 76) a)).val = nUB 0 0 + a.val := by
      unfold liSelTgt muxLiftReg
      rw [QRegister.concat_apply_right]
      rfl
    have hn : nUB 0 0 = 169 := rfl
    rw [e, Fin.coe_natAdd, hn]
    rw [if_neg (by omega)]
    omega

theorem liSelCtrl_disj : liSelCtrl.DisjointWires liSelTgt := by
  rw [QRegister.disjoint_iff]
  intro i j h
  have h1 := congrArg Fin.val h
  rw [liSelCtrl_val, liSelTgt_val] at h1
  have := i.isLt
  have := j.isLt
  split_ifs at h1 <;> omega

/-- The control wires in the full circuit. -/
noncomputable abbrev liMainCtrl : QRegister 17 liPassN := liPassMain.compose liSelCtrl

theorem liMainCtrl_val (j : Fin 17) : (liMainCtrl j).val = 152 + j.val := by
  rw [QRegister.compose_apply, liPassMain_val, liSelCtrl_val]

theorem liPassMain_tgt : liPassMain.compose liSelTgt = liPassSysCat := by
  refine QRegister.ext (Function.Embedding.ext fun i ↦ Fin.ext ?_)
  change (liPassMain (liSelTgt i)).val = (liPassSysCat i).val
  rw [liPassMain_val, liSelTgt_val, liPassSysCat_val]

theorem liMainCtrl_disj_tgt : liMainCtrl.DisjointWires (liPassMain.compose liSelTgt) := by
  rw [QRegister.disjoint_iff]
  intro i j h
  have h1 := congrArg Fin.val h
  rw [QRegister.compose_apply, QRegister.compose_apply, liPassMain_val, liPassMain_val,
    liSelCtrl_val, liSelTgt_val] at h1
  have := i.isLt
  have := j.isLt
  split_ifs at h1 <;> omega

theorem liMainCtrl_disj_sysCat : liMainCtrl.DisjointWires liPassSysCat :=
  liPassMain_tgt ▸ liMainCtrl_disj_tgt

/-! ## The router index of a control value -/

/-- The assignment holding the control value `c` on wires `152..168` and `0` elsewhere. -/
def liCtrlAssign (c : Fin (2 ^ 17)) : BitAssignment liPassN := fun w ↦
  if h : 152 ≤ w.val ∧ w.val < 169 then basisBits 17 c ⟨w.val - 152, by omega⟩ else 0

/-- Router index computed from the control value `c`. -/
noncomputable def liRIdx (oddPass : Bool) (c : Fin (2 ^ 17)) : Fin (2 ^ liRouterWidth) :=
  localIdx liPassRouter (liRouterAssign liPassRouter oddPass (liCtrlAssign c))

/-- Branch of the select witness at control value `c`. -/
noncomputable def liSelG (oddPass : Bool) (Wp Wn : Fin (2 ^ liRouterWidth) → Unitary (2 ^ (76 + 11)))
    (c : Fin (2 ^ 17)) : Unitary (2 ^ (2 * 76 + 11)) :=
  liFMid Wp Wn (liRIdx oddPass c)

/-- The select witness. -/
noncomputable def liSelWit (oddPass : Bool) (Wp Wn : Fin (2 ^ liRouterWidth) → Unitary (2 ^ (76 + 11))) :
    Unitary (2 ^ (nUB 0 0 + 11)) :=
  muxUnitary liSelCtrl liSelTgt liSelCtrl_disj (liSelG oddPass Wp Wn)

/-! ## Router facts -/

theorem liRouterWire_lt17 (k : Fin liRouterWidth) (hk : k.val < 17) :
    152 ≤ (liPassRouter k).val ∧ (liPassRouter k).val < 169 := by
  rw [liPassRouter_val]
  unfold liRouterWireNat
  split_ifs <;> omega

theorem liRouterWire_ge17 (k : Fin liRouterWidth) (hk : 17 ≤ k.val) :
    180 ≤ (liPassRouter k).val := by
  rw [liPassRouter_val]
  unfold liRouterWireNat
  split_ifs <;> omega

theorem liCtrlAssign_clean (c : Fin (2 ^ 17)) : liRouterClean liPassRouter (liCtrlAssign c) := by
  intro k hk
  have h := liRouterWire_ge17 k hk
  unfold liCtrlAssign
  rw [dif_neg (by omega)]

/-- The control assignment of the control value read off `γ` agrees with `γ` on the router
inputs. -/
theorem liCtrlAssign_localIdx (γ : BitAssignment liPassN) (k : Fin liRouterWidth) (hk : k.val < 17) :
    liCtrlAssign (localIdx liMainCtrl γ) (liPassRouter k) = γ (liPassRouter k) := by
  have h := liRouterWire_lt17 k hk
  unfold liCtrlAssign
  rw [dif_pos h, passWit_localIdx_bit]
  refine congrArg γ (Fin.ext ?_)
  rw [liMainCtrl_val]
  dsimp only
  omega

theorem liRouter_inputs_congr {W : ℕ} (R : QRegister liRouterWidth W) {β β' : BitAssignment W}
    (h : ∀ k : Fin liRouterWidth, k.val < 17 → β (R k) = β' (R k)) :
    liInX R β = liInX R β' ∧ liInB R β = liInB R β' ∧ β (R liSigOutW) = β' (R liSigOutW) ∧
      β (R liSigInW) = β' (R liSigInW) := by
  refine ⟨?_, ?_, h _ (by decide), h _ (by decide)⟩
  · unfold liInX
    congr 1
    funext i
    exact h _ (by have := i.isLt; show i.val < 17; omega)
  · unfold liInB
    congr 1
    funext i
    exact h _ (by have := i.isLt; show 9 + i.val < 17; omega)

/-- Agreement on the named router outputs. -/
def LiNamedEq (γ γ' : BitAssignment liPassN) : Prop :=
  (∀ g, γ (liPassRouter (liGroupW g)) = γ' (liPassRouter (liGroupW g))) ∧
    γ (liPassRouter liSubW) = γ' (liPassRouter liSubW) ∧
    γ (liPassRouter liSpinW) = γ' (liPassRouter liSpinW) ∧
    γ (liPassRouter liTTbW) = γ' (liPassRouter liTTbW) ∧
    γ (liPassRouter liTObW) = γ' (liPassRouter liTObW) ∧
    γ (liPassRouter liActiveW) = γ' (liPassRouter liActiveW) ∧
    γ (liPassRouter liHighW) = γ' (liPassRouter liHighW) ∧
    γ (liPassRouter liNonnegW) = γ' (liPassRouter liNonnegW)

theorem liRouterAssign_namedEq (oddPass : Bool) {β β' : BitAssignment liPassN}
    (hβ : liRouterClean liPassRouter β) (hβ' : liRouterClean liPassRouter β')
    (h : ∀ k : Fin liRouterWidth, k.val < 17 → β (liPassRouter k) = β' (liPassRouter k)) :
    LiNamedEq (liRouterAssign liPassRouter oddPass β) (liRouterAssign liPassRouter oddPass β') := by
  obtain ⟨hx, hb, hso, hsi⟩ := liRouter_inputs_congr liPassRouter h
  obtain ⟨g1, s1, p1, t1, o1, a1, h1, n1⟩ := liRouterAssign_oracle liPassRouter oddPass β hβ
  obtain ⟨g2, s2, p2, t2, o2, a2, h2, n2⟩ := liRouterAssign_oracle liPassRouter oddPass β' hβ'
  rw [hx, hb, hso, hsi] at g1 s1 p1 t1 o1 a1 h1 n1
  exact ⟨fun g ↦ (g1 g).trans (g2 g).symm, s1.trans s2.symm, p1.trans p2.symm, t1.trans t2.symm,
    o1.trans o2.symm, a1.trans a2.symm, h1.trans h2.symm, n1.trans n2.symm⟩

/-! ## Congruence of the middle branch -/

theorem passWit_extract_congr {n k : ℕ} (r : QRegister k n) {c c' : Fin (2 ^ n)}
    (h : ∀ i, basisBits n c (r i) = basisBits n c' (r i)) : r.extractIndex c = r.extractIndex c' :=
  (basisBits k).injective (funext fun i ↦ by
    rw [r.basisBits_extractIndex, r.basisBits_extractIndex, h])

theorem liFMid_congr (Wp Wn : Fin (2 ^ liRouterWidth) → Unitary (2 ^ (76 + 11)))
    {c c' : Fin (2 ^ liRouterWidth)} (hp : Wp c = Wp c') (hn : Wn c = Wn c')
    (hs : basisBits liRouterWidth c liSpinW = basisBits liRouterWidth c' liSpinW)
    (htb : basisBits liRouterWidth c liTTbW = basisBits liRouterWidth c' liTTbW)
    (hob : basisBits liRouterWidth c liTObW = basisBits liRouterWidth c' liTObW)
    (hnn : basisBits liRouterWidth c liNonnegW = basisBits liRouterWidth c' liNonnegW)
    (hhi : basisBits liRouterWidth c liHighW = basisBits liRouterWidth c' liHighW)
    (hac : basisBits liRouterWidth c liActiveW = basisBits liRouterWidth c' liActiveW) :
    liFMid Wp Wn c = liFMid Wp Wn c' := by
  have e : (QRegister.singleton liSpinW).extractIndex c =
      (QRegister.singleton liSpinW).extractIndex c' :=
    passWit_extract_congr _ fun _ ↦ hs
  unfold liFMid liFCs liFZ liFCZ liFCzH liFCzM liFPlane
  rw [e, hp, hn, htb, hob, hnn, hhi, hac]

theorem liSmallIdx_congr {γ γ' : BitAssignment liPassN} (h : LiNamedEq γ γ') :
    liSmallIdx (localIdx liPassRouter γ) = liSmallIdx (localIdx liPassRouter γ') := by
  unfold liSmallIdx
  refine congrArg (basisBits 474).symm (funext fun i ↦ ?_)
  rw [passWit_localIdx_bit, passWit_localIdx_bit]
  by_cases hi : i.val < 473
  · have e : liSmallSel i = liGroupW ⟨i.val + 1, by omega⟩ := by
      apply Fin.ext
      rw [liSmallSel_val, if_pos hi]
      show 1117 + i.val = 1116 + (i.val + 1)
      omega
    rw [e]
    exact h.1 _
  · have e : liSmallSel i = liSubW := by
      apply Fin.ext
      rw [liSmallSel_val, if_neg hi]
      rfl
    rw [e]
    exact h.2.1

/-- The middle branch depends only on the named router outputs. -/
theorem liFMid_namedEq (Wp' Wn' : Fin (2 ^ 474) → Unitary (2 ^ (76 + 11)))
    {γ γ' : BitAssignment liPassN} (h : LiNamedEq γ γ') :
    liFMid (fun c ↦ Wp' (liSmallIdx c)) (fun c ↦ Wn' (liSmallIdx c)) (localIdx liPassRouter γ) =
      liFMid (fun c ↦ Wp' (liSmallIdx c)) (fun c ↦ Wn' (liSmallIdx c))
        (localIdx liPassRouter γ') := by
  have hs := liSmallIdx_congr h
  obtain ⟨_, _, hsp, htb, hob, hac, hhi, hnn⟩ := h
  refine liFMid_congr _ _ (by exact congrArg Wp' hs) (by exact congrArg Wn' hs) ?_ ?_ ?_ ?_ ?_ ?_ <;>
    rw [passWit_localIdx_bit, passWit_localIdx_bit] <;> assumption

end QC14.RouteA.Select.Pass

end
