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


Modified 2026 (QC14 route A): the pass middle gates as router muxes on system plus catalyst (U7 phase H).
-/
module

public import THC.RouteA.Select.PassWitMux

/-!
# `PassWitOps`: every gate of the pass middle is a router-controlled mux

Target register `liPassSysCat` = system (`152` wires) followed by the catalyst (`11` wires);
control register `liPassRouter`.  The product of the middle is one such mux.
-/

@[expose] public section

namespace QC14.RouteA.Select.Pass

open QuantumComputationSpecs QuantumComputationSpecs.Algorithms
  QuantumComputationSpecs.Algorithms.P450GroundEnergy
  QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution
open QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution.BlockEncodingCore
open QuantumComputation.Specs
open QC14.RouteA.Select.Prefix QC14.RouteA.Select.Router
open QC14.RouteA.Select.CircuitModular.UnsignedGivens
open Operator Matrix
open scoped Matrix

theorem liPass_hSysCat : liPassSys.DisjointWires liPassCatReg := by
  rw [QRegister.disjoint_iff]
  intro i j h
  have h1 := congrArg Fin.val h
  rw [liPassSys_val, liPassCatReg_val] at h1
  have := i.isLt
  omega

/-- System then catalyst, `163` wires. -/
noncomputable abbrev liPassSysCat : QRegister (2 * 76 + 11) liPassN :=
  liPassSys.concat liPassCatReg liPass_hSysCat

theorem liPassSysCat_val (w : Fin (2 * 76 + 11)) :
    (liPassSysCat w).val = if w.val < 152 then w.val else w.val + 17 := by
  refine Fin.addCases (motive := fun w ↦
      (liPassSysCat w).val = if w.val < 152 then w.val else w.val + 17) (fun a ↦ ?_) (fun a ↦ ?_) w
  · rw [QRegister.concat_apply_left, liPassSys_val, Fin.coe_castAdd]
    have := a.isLt
    rw [if_pos (by omega)]
  · rw [QRegister.concat_apply_right, liPassCatReg_val, Fin.coe_natAdd]
    rw [if_neg (by omega)]
    omega

theorem liPass_hRSys : liPassRouter.DisjointWires liPassSys := by
  rw [QRegister.disjoint_iff]
  intro i j h
  have h1 := congrArg Fin.val h
  rw [liPassRouter_val, liPassSys_val] at h1
  have := j.isLt
  have hi := i.isLt
  dsimp only [liRouterWidth] at hi
  unfold liRouterWireNat at h1
  split_ifs at h1 <;> omega

theorem liPass_hRT : liPassRouter.DisjointWires liPassSysCat := by
  rw [QRegister.disjoint_iff]
  intro i j h
  have h1 := congrArg Fin.val h
  rw [liPassRouter_val, liPassSysCat_val] at h1
  have := j.isLt
  have hi := i.isLt
  dsimp only [liRouterWidth] at hi
  unfold liRouterWireNat at h1
  split_ifs at h1 <;> omega

/-- The system inside `liPassSysCat`. -/
def liSysLoc : QRegister (2 * 76) (2 * 76 + 11) :=
  ⟨⟨fun i ↦ ⟨i.val, by omega⟩, fun i j h ↦ by
    have h1 := congrArg Fin.val h
    dsimp only at h1
    exact Fin.ext h1⟩⟩

/-- Spin block `0` and the catalyst inside `liPassSysCat`. -/
def liSpinCatLoc : QRegister (76 + 11) (2 * 76 + 11) :=
  ⟨⟨fun i ↦ ⟨if i.val < 76 then i.val else i.val + 76, by split_ifs <;> omega⟩, fun i j h ↦ by
    have h1 := congrArg Fin.val h
    dsimp only at h1
    apply Fin.ext
    split_ifs at h1 <;> omega⟩⟩

theorem liSysLoc_val (i : Fin (2 * 76)) : (liSysLoc i).val = i.val := rfl

theorem liSpinCatLoc_val (i : Fin (76 + 11)) :
    (liSpinCatLoc i).val = if i.val < 76 then i.val else i.val + 76 := rfl

theorem liPassSysCat_compose_sys : liPassSysCat.compose liSysLoc = liPassSys := by
  refine QRegister.ext (Function.Embedding.ext fun i ↦ Fin.ext ?_)
  change (liPassSysCat (liSysLoc i)).val = (liPassSys i).val
  rw [liPassSysCat_val, liSysLoc_val, liPassSys_val]
  have := i.isLt
  rw [if_pos (by omega)]

theorem liPassSpinCat_val (i : Fin (76 + 11)) :
    ((liPassSpin.concat liPassCatReg
      (QC14.RouteA.Select.CircuitModular.OneHotMux.disj_sys_cat_of liPass_hsc liPass_hac)) i).val =
      if i.val < 76 then i.val else i.val + 93 := by
  refine Fin.addCases (motive := fun i ↦ ((liPassSpin.concat liPassCatReg
      (QC14.RouteA.Select.CircuitModular.OneHotMux.disj_sys_cat_of liPass_hsc liPass_hac)) i).val =
      if i.val < 76 then i.val else i.val + 93) (fun a ↦ ?_) (fun a ↦ ?_) i
  · rw [QRegister.concat_apply_left, liPassSpin_val, Fin.coe_castAdd]
    have := a.isLt
    rw [if_pos (by omega)]
  · rw [QRegister.concat_apply_right, liPassCatReg_val, Fin.coe_natAdd]
    rw [if_neg (by omega)]
    omega

theorem liPassSysCat_compose_spinCat : liPassSysCat.compose liSpinCatLoc =
    liPassSpin.concat liPassCatReg
      (QC14.RouteA.Select.CircuitModular.OneHotMux.disj_sys_cat_of liPass_hsc liPass_hac) := by
  refine QRegister.ext (Function.Embedding.ext fun i ↦ Fin.ext ?_)
  change (liPassSysCat (liSpinCatLoc i)).val = _
  rw [liPassSysCat_val, liSpinCatLoc_val, liPassSpinCat_val]
  have := i.isLt
  split_ifs <;> omega

theorem liPassSysCat_spin (j : ℕ) (hj : j < 76) :
    liPassSysCat ⟨j, by omega⟩ = liPassSpin ⟨j, hj⟩ := by
  apply Fin.ext
  rw [liPassSysCat_val, liPassSpin_val]
  exact if_pos (by dsimp only; omega)

/-! ## The gates -/

/-- Bell cswap branch: swap the two spin blocks when the router spin bit is `1`. -/
noncomputable def liFCs (c : Fin (2 ^ liRouterWidth)) : Unitary (2 ^ (2 * 76 + 11)) :=
  liSysLoc.embedUnitary (if (QRegister.singleton liSpinW).extractIndex c = 0 then 1 else
    Operator.permutationUnitary (spinSwapEquiv 76))

theorem liPassCs_eq_mux : liPassCs = (muxUnitary liPassRouter liPassSysCat liPass_hRT liFCs).1 := by
  have e1 : QRegister.singleton (liPassRouter liSpinW) =
      liPassRouter.compose (QRegister.singleton liSpinW) :=
    QRegister.ext (Function.Embedding.ext fun _ ↦ rfl)
  have h2 : liPassRouter.DisjointWires (liPassSysCat.compose liSysLoc) :=
    liPassSysCat_compose_sys ▸ liPass_hRSys
  unfold liPassCs cswap76Unitary
  rw [passWit_mux_ctrl_congr e1 liPassSys liPass_hSig1Sys (e1 ▸ liPass_hSig1Sys),
    passMux_pullback_ctrl liPassRouter liPassSys liPass_hRSys (QRegister.singleton liSpinW),
    passWit_mux_reg_congr liPassRouter liPassSysCat_compose_sys.symm liPass_hRSys h2,
    passWit_mux_tgt liPassRouter liPassSysCat liSysLoc h2 liPass_hRT]
  rfl

noncomputable def liFZ (c : Fin (2 ^ liRouterWidth)) : Unitary (2 ^ (2 * 76 + 11)) :=
  passWitSignU fun _ ↦ basisBits liRouterWidth c liTTbW

noncomputable def liFCZ (c : Fin (2 ^ liRouterWidth)) : Unitary (2 ^ (2 * 76 + 11)) :=
  passWitSignU fun _ ↦ basisBits liRouterWidth c liTObW * basisBits liRouterWidth c liNonnegW

noncomputable def liFCzH (c : Fin (2 ^ liRouterWidth)) : Unitary (2 ^ (2 * 76 + 11)) :=
  passWitSignU fun t ↦ basisBits liRouterWidth c liHighW *
    (basisBits (2 * 76 + 11) t ⟨74, by norm_num⟩ + basisBits (2 * 76 + 11) t ⟨75, by norm_num⟩)

noncomputable def liFCzM (c : Fin (2 ^ liRouterWidth)) : Unitary (2 ^ (2 * 76 + 11)) :=
  passWitSignU fun t ↦ basisBits liRouterWidth c liActiveW * basisBits (2 * 76 + 11) t ⟨0, by norm_num⟩

noncomputable def liFPlane (W : Fin (2 ^ liRouterWidth) → Unitary (2 ^ (76 + 11)))
    (c : Fin (2 ^ liRouterWidth)) : Unitary (2 ^ (2 * 76 + 11)) :=
  liSpinCatLoc.embedUnitary (W c)

theorem liPassZOp_eq_mux : liPassZOp = (muxUnitary liPassRouter liPassSysCat liPass_hRT liFZ).1 :=
  passWit_mux_of_ket _ _ _ _ _ fun β ↦ by
    rw [evolve_Z_ket]
    simp only [liFZ, passWit_embed_sign_ket, passWit_localIdx_bit]

theorem liPassCZOp_eq_mux : liPassCZOp = (muxUnitary liPassRouter liPassSysCat liPass_hRT liFCZ).1 :=
  passWit_mux_of_ket _ _ _ _ _ fun β ↦ by
    rw [evolve_czCircuit_ket]
    simp only [liFCZ, passWit_embed_sign_ket, passWit_localIdx_bit]

theorem liPassCzH_eq_mux :
    liPassCzH.eval.1 = (muxUnitary liPassRouter liPassSysCat liPass_hRT liFCzH).1 :=
  passWit_mux_of_ket _ _ _ _ _ fun β ↦ by
    rw [Reflect.evolve_czHigh_ket]
    simp only [liFCzH, passWit_embed_sign_ket, passWit_localIdx_bit,
      liPassSysCat_spin 74 (by norm_num), liPassSysCat_spin 75 (by norm_num)]
    rfl

theorem liPassCzM_eq_mux :
    liPassCzM.eval.1 = (muxUnitary liPassRouter liPassSysCat liPass_hRT liFCzM).1 :=
  passWit_mux_of_ket _ _ _ _ _ fun β ↦ by
    rw [Reflect.evolve_czMid_ket]
    simp only [liFCzM, passWit_embed_sign_ket, passWit_localIdx_bit,
      liPassSysCat_spin 0 (by norm_num)]
    rfl

theorem liPassPlaneOp_eq_mux (W : Fin (2 ^ liRouterWidth) → Unitary (2 ^ (76 + 11))) :
    liPassPlaneOp W = (muxUnitary liPassRouter liPassSysCat liPass_hRT (liFPlane W)).1 :=
  passWit_mux_of_ket _ _ _ _ _ fun β ↦ by
    unfold liPassPlaneOp liPassPlaneReg
    rw [embedUnitary_muxCtrlUnitary_mulVec_ket, liFPlane, QRegister.embedUnitary_val,
      QRegister.embedUnitary_val, ← QRegister.embedMatrix_compose, liPassSysCat_compose_spinCat]

theorem passWit_mux_mul_val {n kC kT : ℕ} (rC : QRegister kC n) (rT : QRegister kT n)
    (h : rC.DisjointWires rT) (F G : Fin (2 ^ kC) → Unitary (2 ^ kT)) :
    (muxUnitary rC rT h F).1 * (muxUnitary rC rT h G).1 =
      (muxUnitary rC rT h (fun c ↦ F c * G c)).1 :=
  congrArg Subtype.val (passWit_mux_mul rC rT h F G)

/-- The router-controlled branch of the whole middle. -/
noncomputable def liFMid (Wp Wn : Fin (2 ^ liRouterWidth) → Unitary (2 ^ (76 + 11)))
    (c : Fin (2 ^ liRouterWidth)) : Unitary (2 ^ (2 * 76 + 11)) :=
  liFCs c * (liFCZ c * (liFZ c * ((((liFCzH c * liFPlane Wn c) * liFCzM c) * liFPlane Wp c) *
    liFCzH c * liFCs c)))

theorem liPassMid_eq_mux (Wp Wn : Fin (2 ^ liRouterWidth) → Unitary (2 ^ (76 + 11))) :
    liPassCs * (liPassCZOp * (liPassZOp * (liPassCoreOp Wp Wn * liPassCs))) =
      (muxUnitary liPassRouter liPassSysCat liPass_hRT (liFMid Wp Wn)).1 := by
  unfold liPassCoreOp
  rw [liPassCs_eq_mux, liPassCZOp_eq_mux, liPassZOp_eq_mux, liPassCzH_eq_mux, liPassCzM_eq_mux,
    liPassPlaneOp_eq_mux, liPassPlaneOp_eq_mux]
  simp only [passWit_mux_mul_val]
  rfl

end QC14.RouteA.Select.Pass
