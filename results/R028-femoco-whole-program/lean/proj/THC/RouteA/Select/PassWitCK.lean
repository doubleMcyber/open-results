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

Modified 2026 (QC14 route A): the router/middle exchange of the Li pass for the select witness (U7 phase H).
-/
module

public import THC.RouteA.Select.PassWitDefs

/-!
# `PassWitCK`: the middle after the router equals the router after the select witness

On a basis state `γ` with clean scratch, the router writes its outputs (`liPassK`), the middle
reads them as a router-controlled mux, and the select witness reads the same outputs from the
control value of `γ`.
-/

@[expose] public section

namespace QC14.RouteA.Select.Pass

open QuantumComputationSpecs QuantumComputationSpecs.Algorithms
  QuantumComputationSpecs.Algorithms.P450GroundEnergy
  QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution
open QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution.BlockEncodingCore
open QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution.SelectSwapQROM (zeroProjOn)
open QuantumComputation.Specs
open QC14.RouteA.Select.Prefix QC14.RouteA.Select.Router
open QC14.RouteA.Select.CircuitModular.UnsignedGivens
open Operator Matrix
open scoped Matrix

theorem liPassK_mulVec_ket (oddPass : Bool) (β : BitAssignment liPassN)
    (hβ : liRouterClean liPassRouter β) :
    liPassK oddPass *ᵥ XMeasCircuit.ket β =
      XMeasCircuit.ket (liRouterAssign liPassRouter oddPass β) := by
  classical
  unfold liPassK
  rw [ketMapOp_mulVec_ket, if_pos hβ]

theorem liPassSysCat_not_router (i : Fin (2 * 76 + 11)) :
    liPassSysCat i ∉ Set.range liPassRouter.wires := by
  rintro ⟨k, hk⟩
  exact QRegister.disjoint_iff.mp liPass_hRT k i hk

theorem liSelWit_embed_val (oddPass : Bool)
    (Wp Wn : Fin (2 ^ liRouterWidth) → Unitary (2 ^ (76 + 11))) :
    (liPassMain.embedUnitary (liSelWit oddPass Wp Wn)).1 =
      (muxUnitary liMainCtrl liPassSysCat liMainCtrl_disj_sysCat (liSelG oddPass Wp Wn)).1 := by
  unfold liSelWit
  rw [passWit_embed_mux liPassMain liSelCtrl liSelTgt liSelCtrl_disj liMainCtrl_disj_tgt,
    passWit_mux_reg_congr liMainCtrl liPassMain_tgt liMainCtrl_disj_tgt liMainCtrl_disj_sysCat]

/-- The exchange `hCK` for the select witness. -/
theorem liSelWit_hCK (oddPass : Bool) (Wp' Wn' : Fin (2 ^ 474) → Unitary (2 ^ (76 + 11))) :
    liPassCs * (liPassCZOp * (liPassZOp * (liPassCoreOp (fun c ↦ Wp' (liSmallIdx c))
        (fun c ↦ Wn' (liSmallIdx c)) * (liPassCs * (liPassK oddPass * liPassP))))) =
      liPassK oddPass * ((liPassMain.embedUnitary (liSelWit oddPass (fun c ↦ Wp' (liSmallIdx c))
        (fun c ↦ Wn' (liSmallIdx c)))).1 * liPassP) := by
  have e1 : (liPassCs * (liPassCZOp * (liPassZOp * (liPassCoreOp (fun c ↦ Wp' (liSmallIdx c))
        (fun c ↦ Wn' (liSmallIdx c)) * liPassCs)))) * (liPassK oddPass * liPassP) =
      liPassCs * (liPassCZOp * (liPassZOp * (liPassCoreOp (fun c ↦ Wp' (liSmallIdx c))
        (fun c ↦ Wn' (liSmallIdx c)) * (liPassCs * (liPassK oddPass * liPassP))))) := by
    rw [Matrix.mul_assoc liPassCs, Matrix.mul_assoc liPassCZOp, Matrix.mul_assoc liPassZOp,
      Matrix.mul_assoc (liPassCoreOp _ _)]
  rw [← e1, liPassMid_eq_mux, liSelWit_embed_val]
  refine passCK_of_ket fun γ hγ ↦ ?_
  have hR := liPass_scratch_routerClean γ hγ
  rw [liPassK_mulVec_ket oddPass γ hR]
  change (muxUnitary liPassRouter liPassSysCat liPass_hRT _).1 *ᵥ
      ket (liRouterAssign liPassRouter oddPass γ) =
    liPassK oddPass *ᵥ ((muxUnitary liMainCtrl liPassSysCat liMainCtrl_disj_sysCat _).1 *ᵥ ket γ)
  rw [passWit_mux_ket, passWit_mux_ket, Matrix.mulVec_mulVec,
    liPassK_embed_comm oddPass liPassSysCat liPassSysCat_not_router, ← Matrix.mulVec_mulVec]
  change _ = _ *ᵥ (liPassK oddPass *ᵥ XMeasCircuit.ket γ)
  rw [liPassK_mulVec_ket oddPass γ hR]
  have hN : LiNamedEq (liRouterAssign liPassRouter oddPass γ)
      (liRouterAssign liPassRouter oddPass (liCtrlAssign (localIdx liMainCtrl γ))) :=
    liRouterAssign_namedEq oddPass hR (liCtrlAssign_clean _)
      fun k hk ↦ (liCtrlAssign_localIdx γ k hk).symm
  have hG : liFMid (fun c ↦ Wp' (liSmallIdx c)) (fun c ↦ Wn' (liSmallIdx c))
        (localIdx liPassRouter (liRouterAssign liPassRouter oddPass γ)) =
      liSelG oddPass (fun c ↦ Wp' (liSmallIdx c)) (fun c ↦ Wn' (liSmallIdx c))
        (localIdx liMainCtrl γ) :=
    liFMid_namedEq Wp' Wn' hN
  exact congrArg (fun A : Unitary (2 ^ (2 * 76 + 11)) ↦
    liPassSysCat.embedMatrix A.1 *ᵥ ket (liRouterAssign liPassRouter oddPass γ)) hG

end QC14.RouteA.Select.Pass

end
