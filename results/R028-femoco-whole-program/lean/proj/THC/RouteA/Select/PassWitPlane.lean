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

Modified 2026 (QC14 route A): plane witnesses on the 474-wire group/sub control (U7 phase H).
-/
module

public import THC.RouteA.Select.PassCleanCore

/-!
# `PassWitPlane`: plane witnesses read only the group and sub router wires

The plane legs only read the router through `rCtrl.compose selHot'` and `rCtrl subIdx`.  The same
circuits are therefore the planes over the `474`-wire register `liSmallReg` (router groups
`1..473`, then the sub wire).  The ladder lemmas at that register give witnesses `W'` on a
`474`-bit control; `W' ∘ liSmallIdx` realizes the plane leg on the full router.
-/

@[expose] public section

namespace QC14.RouteA.Select.Pass

open QuantumComputationSpecs QuantumComputationSpecs.Algorithms
  QuantumComputationSpecs.Algorithms.P450GroundEnergy
  QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution
open QuantumComputation.Specs
open QC14.RouteA.Select.Prefix QC14.RouteA.Select.Router
open QC14.RouteA.Select.CircuitModular QC14.RouteA.Select.PhaseB154Pi145Select
open QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution.CircuitModular (prodState phaseGradientFineLow)
open Operator Matrix QProg HermitianMat
open scoped Matrix ComplexOrder MatrixOrder

/-! ## Generic plane congruence -/

section Congr

variable {Var : Type} {n : ℕ}

theorem passWit_affKick_congr {d G' : ℕ} (v : Var) (hdB : d < 11)
    (row : Fin (G' + 1) → Bool → ℕ) (a sub sub' wv : Wire n) (R R' : QRegister G' n)
    (rCat : QRegister 11 n) (rASh : QRegister (11 - d) n) (rC : QRegister 11 n) (wp : Wire n)
    (hd : CompactGidneyDisjoint rCat rASh rC wp)
    (hdk : CompactAffineKickDisjoint a sub wv R rCat rASh rC wp)
    (hdk' : CompactAffineKickDisjoint a sub' wv R' rCat rASh rC wp)
    (h1 : sub = sub') (h2 : R = R') :
    compactAffineLac2KickDyn v hdB 12 11 row a sub wv R rCat rASh rC wp hd hdk =
      compactAffineLac2KickDyn v hdB 12 11 row a sub' wv R' rCat rASh rC wp hd hdk' := by
  subst h1 h2
  rfl

variable {N k k' G' d m : ℕ} (v : Var) (hd : d ≤ 10) (p : ℕ) (hp : p + 1 < N)
  (row : Fin (G' + 1) → Bool → ℕ) (rSpin : QRegister N n)
  (rCtrl : QRegister k n) (hsc : rSpin.DisjointWires rCtrl) (selHot' : QRegister G' k)
  (subIdx : Fin k) (rCtrl' : QRegister k' n) (hsc' : rSpin.DisjointWires rCtrl')
  (selHot'' : QRegister G' k') (subIdx' : Fin k') (rCat : QRegister 11 n) (rWork : QRegister m n)
  (hm : 23 - d ≤ m) (hac : (rSpin.concat rCtrl hsc).DisjointWires rCat)
  (hdisj : ((rSpin.concat rCtrl hsc).concat rCat hac).DisjointWires rWork)
  (hac' : (rSpin.concat rCtrl' hsc').DisjointWires rCat)
  (hdisj' : ((rSpin.concat rCtrl' hsc').concat rCat hac').DisjointWires rWork)

theorem passWit_kick_congr (h1 : rCtrl.compose selHot' = rCtrl'.compose selHot'')
    (h2 : rCtrl subIdx = rCtrl' subIdx') :
    compactLac2PlaneKickDyn v hd p hp row rSpin rCtrl hsc selHot' subIdx rCat rWork hm hac
        hdisj =
      compactLac2PlaneKickDyn v hd p hp row rSpin rCtrl' hsc' selHot'' subIdx' rCat rWork hm
        hac' hdisj' := by
  unfold compactLac2PlaneKickDyn
  exact passWit_affKick_congr v _ row _ _ _ _ _ _ rCat _ _ _ _ _ _ h2 h1

end Congr

section Chains

variable {Var : Type} {n K k k' G' m : ℕ} (v : Var)
  (row : Fin K → Fin (G' + 1) → Bool → ℕ) (rSpin : QRegister (K + 1) n)
  (rCtrl : QRegister k n) (hsc : rSpin.DisjointWires rCtrl) (selHot' : QRegister G' k)
  (subIdx : Fin k) (rCtrl' : QRegister k' n) (hsc' : rSpin.DisjointWires rCtrl')
  (selHot'' : QRegister G' k') (subIdx' : Fin k') (rCat : QRegister 11 n) (rWork : QRegister m n)
  (hm : 23 ≤ m) (hac : (rSpin.concat rCtrl hsc).DisjointWires rCat)
  (hdisj : ((rSpin.concat rCtrl hsc).concat rCat hac).DisjointWires rWork)
  (hac' : (rSpin.concat rCtrl' hsc').DisjointWires rCat)
  (hdisj' : ((rSpin.concat rCtrl' hsc').concat rCat hac').DisjointWires rWork)

theorem passWit_planesPos_congr (h1 : rCtrl.compose selHot' = rCtrl'.compose selHot'')
    (h2 : rCtrl subIdx = rCtrl' subIdx') :
    Plane.planesPosDyn v row rSpin rCtrl hsc selHot' subIdx rCat rWork hm hac hdisj =
      Plane.planesPosDyn v row rSpin rCtrl' hsc' selHot'' subIdx' rCat rWork hm hac' hdisj' := by
  unfold Plane.planesPosDyn Plane.planePosDyn compactLac2PlanePosDyn
  congr 1
  funext i
  rw [passWit_kick_congr v (Nat.zero_le 10) _ _ (row i.rev) rSpin rCtrl hsc selHot' subIdx
    rCtrl' hsc' selHot'' subIdx' rCat rWork hm hac hdisj hac' hdisj' h1 h2]

theorem passWit_planesNeg_congr (h1 : rCtrl.compose selHot' = rCtrl'.compose selHot'')
    (h2 : rCtrl subIdx = rCtrl' subIdx') :
    Plane.planesNegDyn v row rSpin rCtrl hsc selHot' subIdx rCat rWork hm hac hdisj =
      Plane.planesNegDyn v row rSpin rCtrl' hsc' selHot'' subIdx' rCat rWork hm hac' hdisj' := by
  unfold Plane.planesNegDyn Plane.planeNegDyn compactLac2PlaneNegDyn
  congr 1
  funext i
  rw [passWit_kick_congr v (Nat.zero_le 10) _ _ (row i) rSpin rCtrl hsc selHot' subIdx
    rCtrl' hsc' selHot'' subIdx' rCat rWork hm hac hdisj hac' hdisj' h1 h2]

end Chains

/-! ## Register-range helpers -/

theorem passWit_disj_mono {n k k' ℓ : ℕ} {r : QRegister k n} {r' : QRegister k' n}
    {t : QRegister ℓ n} (hsub : ∀ a, ∃ b, r a = r' b) (h : r'.DisjointWires t) :
    r.DisjointWires t := by
  rw [QRegister.disjoint_iff]
  intro i j hij
  obtain ⟨b, hb⟩ := hsub i
  exact h.ne b j (hb ▸ hij)

theorem passWit_concat_sub {n k k' m m' : ℕ} {r : QRegister k n} {r' : QRegister k' n}
    {s : QRegister m n} {s' : QRegister m' n} (h : r.DisjointWires s) (h' : r'.DisjointWires s')
    (hr : ∀ a, ∃ b, r a = r' b) (hs : ∀ a, ∃ b, s a = s' b) :
    ∀ a, ∃ b, r.concat s h a = r'.concat s' h' b := by
  intro a
  rcases concat_cases r s h a with ⟨c, hc⟩ | ⟨c, hc⟩
  · obtain ⟨b, hb⟩ := hr c
    exact ⟨Fin.castAdd m' b, by rw [hc, hb, QRegister.concat_apply_left]⟩
  · obtain ⟨b, hb⟩ := hs c
    exact ⟨Fin.natAdd k' b, by rw [hc, hb, QRegister.concat_apply_right]⟩

/-! ## The `474`-wire group/sub register -/

/-- Router indices of the small control: groups `1..473` (router `1117..1589`), then sub `1596`. -/
def liSmallSel : QRegister 474 liRouterWidth :=
  ⟨⟨fun i ↦ ⟨if i.val < 473 then 1117 + i.val else 1596, by
      have := i.isLt; dsimp only [liRouterWidth]; split <;> omega⟩,
    fun i j h ↦ by
      have hi := i.isLt
      have hj := j.isLt
      have h1 := congrArg Fin.val h
      dsimp only at h1
      apply Fin.ext
      split_ifs at h1 <;> omega⟩⟩

theorem liSmallSel_val (i : Fin 474) :
    (liSmallSel i).val = if i.val < 473 then 1117 + i.val else 1596 := rfl

noncomputable def liSmallReg : QRegister 474 liPassN := liPassRouter.compose liSmallSel

theorem liSmallReg_apply (i : Fin 474) : liSmallReg i = liPassRouter (liSmallSel i) := rfl

def liSmallHot : QRegister 473 474 := QRegister.block 0 473 (by omega)

def liSmallSub : Fin 474 := ⟨473, by omega⟩

theorem liSmallReg_compose_hot : liSmallReg.compose liSmallHot = liPassRouter.compose liPassSelHot := by
  apply QRegister.ext
  apply Function.Embedding.ext
  intro i
  change liPassRouter (liSmallSel (liSmallHot i)) = liPassRouter (liPassSelHot i)
  congr 1
  apply Fin.ext
  rw [liSmallSel_val]
  have hi := i.isLt
  have h0 : (liSmallHot i).val = i.val := by simp [liSmallHot]
  have h1 : (liPassSelHot i).val = 1117 + i.val := by simp [liPassSelHot]
  split_ifs with h
  · rw [h0, h1]
  · exfalso; omega

theorem liSmallReg_sub : liSmallReg liSmallSub = liPassRouter liSubW := by
  change liPassRouter (liSmallSel liSmallSub) = liPassRouter liSubW
  congr 1

theorem liSmall_hsc : liPassSpin.DisjointWires liSmallReg := liPass_hsc.compose_right liSmallSel

theorem liSmall_sub_router (a : Fin 474) : ∃ b, liSmallReg a = liPassRouter b := ⟨liSmallSel a, rfl⟩

theorem liSmall_hac : (liPassSpin.concat liSmallReg liSmall_hsc).DisjointWires liPassCatReg :=
  passWit_disj_mono (passWit_concat_sub liSmall_hsc liPass_hsc (fun a ↦ ⟨a, rfl⟩) liSmall_sub_router)
    liPass_hac

theorem liSmall_hdisj :
    ((liPassSpin.concat liSmallReg liSmall_hsc).concat liPassCatReg liSmall_hac).DisjointWires
      liPassWork :=
  passWit_disj_mono (passWit_concat_sub liSmall_hac liPass_hac
    (passWit_concat_sub liSmall_hsc liPass_hsc (fun a ↦ ⟨a, rfl⟩) liSmall_sub_router)
    (fun a ↦ ⟨a, rfl⟩)) liPass_hdisj

theorem liPassPlanesPos_eq_small : liPassPlanesPos =
    Plane.planesPosDyn () Reflect.liPlaneRow liPassSpin liSmallReg liSmall_hsc liSmallHot
      liSmallSub liPassCatReg liPassWork le_rfl liSmall_hac liSmall_hdisj :=
  passWit_planesPos_congr () Reflect.liPlaneRow liPassSpin liPassRouter liPass_hsc liPassSelHot
    liSubW liSmallReg liSmall_hsc liSmallHot liSmallSub liPassCatReg liPassWork le_rfl liPass_hac
    liPass_hdisj liSmall_hac liSmall_hdisj liSmallReg_compose_hot.symm liSmallReg_sub.symm

theorem liPassPlanesNeg_eq_small : liPassPlanesNeg =
    Plane.planesNegDyn () Reflect.liPlaneRow liPassSpin liSmallReg liSmall_hsc liSmallHot
      liSmallSub liPassCatReg liPassWork le_rfl liSmall_hac liSmall_hdisj :=
  passWit_planesNeg_congr () Reflect.liPlaneRow liPassSpin liPassRouter liPass_hsc liPassSelHot
    liSubW liSmallReg liSmall_hsc liSmallHot liSmallSub liPassCatReg liPassWork le_rfl liPass_hac
    liPass_hdisj liSmall_hac liSmall_hdisj liSmallReg_compose_hot.symm liSmallReg_sub.symm

/-! ## Transfer to the full router -/

/-- Small control index of a router basis index. -/
noncomputable def liSmallIdx (c : Fin (2 ^ liRouterWidth)) : Fin (2 ^ 474) :=
  (basisBits 474).symm (fun i ↦ basisBits liRouterWidth c (liSmallSel i))

theorem liSmallIdx_localIdx (β : BitAssignment liPassN) :
    liSmallIdx (UnsignedGivens.localIdx liPassRouter β) = UnsignedGivens.localIdx liSmallReg β := by
  unfold liSmallIdx UnsignedGivens.localIdx
  simp only [Equiv.apply_symm_apply]
  rfl

noncomputable abbrev liSmallPlaneReg : QRegister (76 + 11 + 474) liPassN :=
  (liPassSpin.concat liPassCatReg (OneHotMux.disj_sys_cat_of liSmall_hsc liSmall_hac)).concat
    liSmallReg (OneHotMux.disj_sysCat_ctrl_of liSmall_hsc liSmall_hac)

theorem liPassPlaneReg_embed_small (W : Fin (2 ^ 474) → Unitary (2 ^ (76 + 11))) :
    liPassPlaneReg.embedUnitary (UnsignedGivens.muxCtrlUnitary fun c ↦ W (liSmallIdx c)) =
      liSmallPlaneReg.embedUnitary (UnsignedGivens.muxCtrlUnitary W) := by
  apply Subtype.ext
  apply UnsignedGivens.matrix_ext_ket
  intro β
  rw [UnsignedGivens.embedUnitary_muxCtrlUnitary_mulVec_ket,
    UnsignedGivens.embedUnitary_muxCtrlUnitary_mulVec_ket, liSmallIdx_localIdx]

theorem passWit_realizes_congr {Var : Type} [Fintype Var] [DecidableEq Var] {n k k' m : ℕ}
    [NeZero (2 ^ n)] {rAct : QRegister k n} {rAct' : QRegister k' n} {rWork : QRegister m n}
    {u : Unitary (2 ^ k)} {u' : Unitary (2 ^ k')} {d : DynamicCircuit Var n}
    (he : rAct.embedUnitary u = rAct'.embedUnitary u')
    (h : DynamicCircuit.RealizesEmbeddedUnitaryWithCleanWorkspace rAct' rWork u' d) :
    DynamicCircuit.RealizesEmbeddedUnitaryWithCleanWorkspace rAct rWork u d := by
  intro M
  obtain ⟨M', h1, h2⟩ := h M
  exact ⟨M', h1, by rw [he]; exact h2⟩

/-- Plane witnesses on the small control, with their catalytic ladder action. -/
theorem liPassWitPlanes : ∃ Wp Wn : Fin (2 ^ 474) → Unitary (2 ^ (76 + 11)),
    DynamicCircuit.RealizesEmbeddedUnitaryWithCleanWorkspace liPassPlaneReg liPassWork
      (UnsignedGivens.muxCtrlUnitary fun c ↦ Wp (liSmallIdx c)) liPassPlanesPos ∧
    DynamicCircuit.RealizesEmbeddedUnitaryWithCleanWorkspace liPassPlaneReg liPassWork
      (UnsignedGivens.muxCtrlUnitary fun c ↦ Wn (liSmallIdx c)) liPassPlanesNeg ∧
    (∀ (c : Fin (2 ^ 474)) (ψ : Fin (2 ^ 76) → ℂ),
      (Wp c).1 *ᵥ prodState ψ (phaseGradientFineLow 11 3) =
        prodState ((Reflect.posLadder
          (Reflect.planeAngle Reflect.liPlaneRow liSmallHot liSmallSub 0 c)
          (Reflect.planeAngle Reflect.liPlaneRow liSmallHot liSmallSub 1 c)).1 *ᵥ ψ)
          (phaseGradientFineLow 11 3)) ∧
    (∀ (c : Fin (2 ^ 474)) (ψ : Fin (2 ^ 76) → ℂ),
      (Wn c).1 *ᵥ prodState ψ (phaseGradientFineLow 11 3) =
        prodState ((Reflect.negLadder
          (Reflect.planeAngle Reflect.liPlaneRow liSmallHot liSmallSub 0 c)
          (Reflect.planeAngle Reflect.liPlaneRow liSmallHot liSmallSub 1 c)).1 *ᵥ ψ)
          (phaseGradientFineLow 11 3)) := by
  obtain ⟨Wp, hp, hpF⟩ := Reflect.ctrlMuxCatalytic_planesPosDyn_ladder () Reflect.liPlaneRow
    liPassSpin liSmallReg liSmall_hsc liSmallHot liSmallSub liPassCatReg liPassWork le_rfl
    liSmall_hac liSmall_hdisj
  obtain ⟨Wn, hn, hnF⟩ := Reflect.ctrlMuxCatalytic_planesNegDyn_ladder () Reflect.liPlaneRow
    liPassSpin liSmallReg liSmall_hsc liSmallHot liSmallSub liPassCatReg liPassWork le_rfl
    liSmall_hac liSmall_hdisj
  refine ⟨Wp, Wn, ?_, ?_, hpF, hnF⟩
  · rw [liPassPlanesPos_eq_small]
    exact passWit_realizes_congr (liPassPlaneReg_embed_small Wp) hp
  · rw [liPassPlanesNeg_eq_small]
    exact passWit_realizes_congr (liPassPlaneReg_embed_small Wn) hn

end QC14.RouteA.Select.Pass
