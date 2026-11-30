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

Modified 2026 (QC14 route A): new core-step and assembly lemmas for the Li select pass (U7 phase H).
-/
module

public import THC.RouteA.Select.PassCleanBell
public import THC.RouteA.Select.PassComm

/-!
# `PassCleanCore`: signed core, sign gates and the pass assembly (QC14 route A, U7 H)

The signed core, the `Z` sign and the `CZ` sign are subspace steps on the free clean projector.
With the Bell step and the router steps, `liCanonicalSelectPass` clean-realizes every main
unitary `U` that satisfies the single operator identity `C K P = K U P`
(`liCanonicalSelectPass_cleanRealizesSet_of`).
-/

@[expose] public section

namespace QC14.RouteA.Select.Pass

open QuantumComputationSpecs QuantumComputationSpecs.Algorithms
  QuantumComputationSpecs.Algorithms.P450GroundEnergy
  QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution
open QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution.SelectSwapQROM
  (zeroProjOn zeroProjOn_conjTranspose zeroProjOn_mul_self restrictZeroSet)
open QuantumComputation.Specs
open QC14.RouteA.Select.Prefix QC14.RouteA.Select.Router
open Operator Matrix QProg HermitianMat
open scoped Matrix ComplexOrder MatrixOrder

/-- Free clean projector of the pass middle. -/
noncomputable abbrev liPassPF : Operator (2 ^ liPassN) := zeroProjOn liPassFreeScratch

/-- Clean scratch projector of the pass. -/
noncomputable abbrev liPassP : Operator (2 ^ liPassN) := zeroProjOn liPassScratch.image

theorem liPassPF_idem : liPassPF * liPassPF = liPassPF := zeroProjOn_mul_self _

/-! ## Sign gates -/

theorem liPassZ_comm (q : Wire liPassN) :
    (Circuit.Z q).eval.1 * liPassPF = liPassPF * (Circuit.Z q).eval.1 :=
  passDiag_comm_zeroProjOn (fun γ ↦ XMeasCircuit.bitSign (γ q)) (XMeasCircuit.ket_Z q) _

theorem liPassCZ_comm (c t : Wire liPassN) (h : c ≠ t) :
    (QC14.RouteA.Select.CircuitModular.UnsignedGivens.czCircuit c t h).eval.1 * liPassPF =
      liPassPF * (QC14.RouteA.Select.CircuitModular.UnsignedGivens.czCircuit c t h).eval.1 :=
  passDiag_comm_zeroProjOn (fun γ ↦ (-1 : ℂ) ^ (γ c * γ t).val)
    (QC14.RouteA.Select.CircuitModular.UnsignedGivens.evolve_czCircuit_ket c t h) _

theorem liPassCircuit_step (c : Circuit liPassN) :
    SubspaceStepU (Var := Unit) liPassPF (c.eval.1 * liPassPF) (.circuit c) :=
  SubspaceStepU.of_circuit c rfl

/-! ## Signed core -/

/-- The plane register `(spin ⊕ catalyst) ⊕ router`. -/
noncomputable abbrev liPassPlaneReg : QRegister (76 + 11 + liRouterWidth) liPassN :=
  (liPassSpin.concat liPassCatReg
      (QC14.RouteA.Select.CircuitModular.OneHotMux.disj_sys_cat_of liPass_hsc liPass_hac)).concat
    liPassRouter
    (QC14.RouteA.Select.CircuitModular.OneHotMux.disj_sysCat_ctrl_of liPass_hsc liPass_hac)

noncomputable abbrev liPassPlanesPos : DynamicCircuit Unit liPassN :=
  Plane.planesPosDyn () Reflect.liPlaneRow liPassSpin liPassRouter liPass_hsc liPassSelHot liSubW
    liPassCatReg liPassWork le_rfl liPass_hac liPass_hdisj

noncomputable abbrev liPassPlanesNeg : DynamicCircuit Unit liPassN :=
  Plane.planesNegDyn () Reflect.liPlaneRow liPassSpin liPassRouter liPass_hsc liPassSelHot liSubW
    liPassCatReg liPassWork le_rfl liPass_hac liPass_hdisj

noncomputable abbrev liPassCzH : Circuit liPassN :=
  Reflect.czHigh (liPassRouter liHighW) (liPassSpin 74) (liPassSpin 75) liPass_h74 liPass_h75

noncomputable abbrev liPassCzM : Circuit liPassN :=
  Reflect.czMid (liPassRouter liActiveW) (liPassSpin 0) liPass_h0

theorem liPassCore_eq : liPassCore =
    .seq (.circuit liPassCzH) (.seq liPassPlanesPos (.seq (.circuit liPassCzM)
      (.seq liPassPlanesNeg (.circuit liPassCzH)))) := rfl

theorem liPassPlaneReg_disj_free : Disjoint liPassPlaneReg.image liPassFreeScratch := by
  rw [QRegister.image_concat, QRegister.image_concat, Finset.disjoint_union_left,
    Finset.disjoint_union_left]
  refine ⟨⟨liPass_disjoint_free _ fun i ↦ Or.inl ?_, liPass_disjoint_free _ fun i ↦ Or.inl ?_⟩,
    liPass_disjoint_free _ fun i ↦ Or.inr ⟨i, rfl⟩⟩
  · rw [liPassSpin_val]; have := i.isLt; omega
  · rw [liPassCatReg_val]; have := i.isLt; omega

theorem liPassWork_free : liPassWork.image ⊆ liPassFreeScratch := by
  intro w hw
  obtain ⟨i, rfl⟩ := (QRegister.mem_image _ _).mp hw
  exact liPass_mem_free (by rw [liPassWork_val]; omega)

theorem liPassCzH_comm : liPassCzH.eval.1 * liPassPF = liPassPF * liPassCzH.eval.1 :=
  passDiag_comm_zeroProjOn _ (Reflect.evolve_czHigh_ket _ _ _ liPass_h74 liPass_h75) _

theorem liPassCzM_comm : liPassCzM.eval.1 * liPassPF = liPassPF * liPassCzM.eval.1 :=
  passDiag_comm_zeroProjOn _ (Reflect.evolve_czMid_ket _ _ liPass_h0) _

/-- Embedded plane unitary. -/
noncomputable abbrev liPassPlaneOp (W : Fin (2 ^ liRouterWidth) → Unitary (2 ^ (76 + 11))) :
    Operator (2 ^ liPassN) :=
  (liPassPlaneReg.embedUnitary (QC14.RouteA.Select.CircuitModular.UnsignedGivens.muxCtrlUnitary W)).1

theorem liPassPlaneOp_comm (W : Fin (2 ^ liRouterWidth) → Unitary (2 ^ (76 + 11))) :
    liPassPlaneOp W * liPassPF = liPassPF * liPassPlaneOp W := by
  unfold liPassPlaneOp
  rw [QRegister.embedUnitary_val]
  exact passEmbed_comm_zeroProjOn _ _ liPassPlaneReg_disj_free _

theorem liPassPlanes_step {d : DynamicCircuit Unit liPassN}
    {W : Fin (2 ^ liRouterWidth) → Unitary (2 ^ (76 + 11))}
    (h : DynamicCircuit.RealizesEmbeddedUnitaryWithCleanWorkspace liPassPlaneReg liPassWork
      (QC14.RouteA.Select.CircuitModular.UnsignedGivens.muxCtrlUnitary W) d) :
    SubspaceStepU liPassPF (liPassPlaneOp W * liPassPF) d :=
  subspaceStepU_restrict (subspaceStepU_of_cleanWorkspace h)
    (zeroProjOn_mul_of_subset liPassWork_free)

/-- Control operator of the signed core. -/
noncomputable abbrev liPassCoreOp (Wp Wn : Fin (2 ^ liRouterWidth) → Unitary (2 ^ (76 + 11))) :
    Operator (2 ^ liPassN) :=
  (((liPassCzH.eval.1 * liPassPlaneOp Wn) * liPassCzM.eval.1) * liPassPlaneOp Wp) *
    liPassCzH.eval.1

theorem liPassCoreOp_comm (Wp Wn : Fin (2 ^ liRouterWidth) → Unitary (2 ^ (76 + 11))) :
    liPassCoreOp Wp Wn * liPassPF = liPassPF * liPassCoreOp Wp Wn :=
  passComm_mul liPassCzH_comm (passComm_mul (liPassPlaneOp_comm Wp)
    (passComm_mul liPassCzM_comm (passComm_mul (liPassPlaneOp_comm Wn) liPassCzH_comm)))

/-- The signed core is a subspace step on the free clean projector, given clean-workspace
realizations of both plane legs. -/
theorem liPassCore_step_of (Wp Wn : Fin (2 ^ liRouterWidth) → Unitary (2 ^ (76 + 11)))
    (hp : DynamicCircuit.RealizesEmbeddedUnitaryWithCleanWorkspace liPassPlaneReg liPassWork
      (QC14.RouteA.Select.CircuitModular.UnsignedGivens.muxCtrlUnitary Wp) liPassPlanesPos)
    (hn : DynamicCircuit.RealizesEmbeddedUnitaryWithCleanWorkspace liPassPlaneReg liPassWork
      (QC14.RouteA.Select.CircuitModular.UnsignedGivens.muxCtrlUnitary Wn) liPassPlanesNeg) :
    SubspaceStepU liPassPF (liPassCoreOp Wp Wn * liPassPF) liPassCore := by
  rw [liPassCore_eq]
  have s45 := passStep_seq (liPassPlanes_step hn) (liPassCircuit_step liPassCzH)
    (liPassPlaneOp_comm Wn) liPassPF_idem
  have s345 := passStep_seq (liPassCircuit_step liPassCzM) s45 liPassCzM_comm liPassPF_idem
  have s2345 := passStep_seq (liPassPlanes_step hp) s345 (liPassPlaneOp_comm Wp) liPassPF_idem
  exact passStep_seq (liPassCircuit_step liPassCzH) s2345 liPassCzH_comm liPassPF_idem

/-- Both plane legs have clean-workspace realizations (from the accepted ladder lemmas). -/
theorem liPassPlanes_exists :
    ∃ Wp Wn : Fin (2 ^ liRouterWidth) → Unitary (2 ^ (76 + 11)),
      DynamicCircuit.RealizesEmbeddedUnitaryWithCleanWorkspace liPassPlaneReg liPassWork
        (QC14.RouteA.Select.CircuitModular.UnsignedGivens.muxCtrlUnitary Wp) liPassPlanesPos ∧
      DynamicCircuit.RealizesEmbeddedUnitaryWithCleanWorkspace liPassPlaneReg liPassWork
        (QC14.RouteA.Select.CircuitModular.UnsignedGivens.muxCtrlUnitary Wn) liPassPlanesNeg := by
  obtain ⟨Wp, hp, -⟩ := Reflect.ctrlMuxCatalytic_planesPosDyn_ladder () Reflect.liPlaneRow
    liPassSpin liPassRouter liPass_hsc liPassSelHot liSubW liPassCatReg liPassWork le_rfl
    liPass_hac liPass_hdisj
  obtain ⟨Wn, hn, -⟩ := Reflect.ctrlMuxCatalytic_planesNegDyn_ladder () Reflect.liPlaneRow
    liPassSpin liPassRouter liPass_hsc liPassSelHot liSubW liPassCatReg liPassWork le_rfl
    liPass_hac liPass_hdisj
  exact ⟨Wp, Wn, hp, hn⟩

/-! ## Assembly -/

noncomputable abbrev liPassZOp : Operator (2 ^ liPassN) := (Circuit.Z (liPassRouter liTTbW)).eval.1

noncomputable abbrev liPassCZOp : Operator (2 ^ liPassN) :=
  (QC14.RouteA.Select.CircuitModular.UnsignedGivens.czCircuit (liPassRouter liTObW) (liPassRouter liNonnegW) liPass_hObNn).eval.1

/-- First `CleanRealizesSet` conjunct of the pass, reduced to the operator identity `hCK`:
the middle's control applied after the router compute equals the compute after `U`, on the
clean scratch subspace. -/
theorem liCanonicalSelectPass_cleanRealizesSet_of (oddPass : Bool)
    (Wp Wn : Fin (2 ^ liRouterWidth) → Unitary (2 ^ (76 + 11)))
    (hp : DynamicCircuit.RealizesEmbeddedUnitaryWithCleanWorkspace liPassPlaneReg liPassWork
      (QC14.RouteA.Select.CircuitModular.UnsignedGivens.muxCtrlUnitary Wp) liPassPlanesPos)
    (hn : DynamicCircuit.RealizesEmbeddedUnitaryWithCleanWorkspace liPassPlaneReg liPassWork
      (QC14.RouteA.Select.CircuitModular.UnsignedGivens.muxCtrlUnitary Wn) liPassPlanesNeg)
    (U : Unitary (2 ^ (nUB 0 0 + 11)))
    (hCK : liPassCs * (liPassCZOp * (liPassZOp * (liPassCoreOp Wp Wn *
        (liPassCs * (liPassK oddPass * liPassP))))) =
      liPassK oddPass * ((liPassMain.embedUnitary U).1 * liPassP)) :
    SelectSwapQROM.CleanRealizesSet () liPassScratch.image (liPassMain.embedUnitary U)
      (liCanonicalSelectPass oddPass) := by
  have hUc : (liPassMain.embedUnitary U).1 * liPassP = liPassP * (liPassMain.embedUnitary U).1 := by
    rw [QRegister.embedUnitary_val]
    exact passEmbed_comm_zeroProjOn _ _ liPass_main_scratch_disj _
  have hUP : ketPredProj (liRouterClean liPassRouter) * ((liPassMain.embedUnitary U).1 * liPassP) =
      (liPassMain.embedUnitary U).1 * liPassP := by
    rw [hUc, ← Matrix.mul_assoc, liPass_hRP]
  have hC : SubspaceStepU (ketPredProj (liRouterClean liPassRouter)) (liPassK oddPass)
      (liRouterComputeDyn () liPassRouter oddPass) := liRouterCompute_step () liPassRouter oddPass
  have hE : SubspaceStepU (liPassK oddPass) (ketPredProj (liRouterClean liPassRouter))
      (liRouterEraseDyn () liPassRouter oddPass) := liRouterErase_step () liPassRouter oddPass
  have hchain := subspaceStepU_pass_chain hC hE liPassCswap_step_free
    (liPassCore_step_of Wp Wn hp hn) (liPassCircuit_step (Circuit.Z (liPassRouter liTTbW)))
    (liPassCircuit_step (QC14.RouteA.Select.CircuitModular.UnsignedGivens.czCircuit
      (liPassRouter liTObW) (liPassRouter liNonnegW) liPass_hObNn))
    liPassCswap_step_free liPassCs_comm_free (liPassCoreOp_comm Wp Wn)
    (liPassZ_comm (liPassRouter liTTbW))
    (liPassCZ_comm (liPassRouter liTObW) (liPassRouter liNonnegW) liPass_hObNn)
    liPass_hRP (liPass_hKP oddPass) hCK hUP
  exact cleanRealizesSet_of_subspaceStepU liPass_main_scratch_disj
    (count_liCanonicalSelectPass_toff oddPass) hchain

/-- Existential form: plane realizations from the ladder lemmas; every `U` satisfying the
operator identity is clean-realized by the pass. -/
theorem liCanonicalSelectPass_cleanRealizesSet_exists (oddPass : Bool) :
    ∃ Wp Wn : Fin (2 ^ liRouterWidth) → Unitary (2 ^ (76 + 11)),
      ∀ U : Unitary (2 ^ (nUB 0 0 + 11)),
        liPassCs * (liPassCZOp * (liPassZOp * (liPassCoreOp Wp Wn *
          (liPassCs * (liPassK oddPass * liPassP))))) =
          liPassK oddPass * ((liPassMain.embedUnitary U).1 * liPassP) →
        SelectSwapQROM.CleanRealizesSet () liPassScratch.image (liPassMain.embedUnitary U)
          (liCanonicalSelectPass oddPass) := by
  obtain ⟨Wp, Wn, hp, hn⟩ := liPassPlanes_exists
  exact ⟨Wp, Wn, fun U hCK ↦
    liCanonicalSelectPass_cleanRealizesSet_of oddPass Wp Wn hp hn U hCK⟩

/-- Ket form of the operator identity `C K P_S = K U P_S`: it suffices to check it on every
basis state that is clean on `S`. -/
theorem passCK_of_ket {N : ℕ} {S : Finset (Wire N)} {C K U : Operator (2 ^ N)}
    (h : ∀ γ : BitAssignment N, (∀ w ∈ S, γ w = 0) →
      C *ᵥ (K *ᵥ XMeasCircuit.ket γ) = K *ᵥ (U *ᵥ XMeasCircuit.ket γ)) :
    C * (K * zeroProjOn S) = K * (U * zeroProjOn S) := by
  rw [zeroProjOn_eq_ketPredProj]
  refine XMeasCircuit.matrix_ext_ket fun γ ↦ ?_
  simp only [← Matrix.mulVec_mulVec, ketPredProj_mulVec_ket]
  by_cases hγ : ∀ w ∈ S, γ w = 0
  · rw [if_pos hγ]
    exact h γ hγ
  · rw [if_neg hγ]
    simp only [Matrix.mulVec_zero]

/-! ## Selection conjuncts -/

/-- The inverse catalyst conjunct follows from the forward one. -/
theorem liSelCatEqOuterInner_inv {wO wI : ℕ} {sel : Unitary (2 ^ (nUB wO wI + 11))}
    {uP : Unitary (2 ^ nUB wO wI)} (h : LiSelCatEqOuterInner wO wI sel uP) :
    LiSelCatEqOuterInner wO wI sel⁻¹ uP⁻¹ := by
  intro u
  have e := h (uP⁻¹.1 *ᵥ u)
  have hu : uP.1 *ᵥ (uP⁻¹.1 *ᵥ u) = u := by
    rw [Matrix.mulVec_mulVec]
    change (uP * uP⁻¹).1 *ᵥ u = u
    rw [mul_inv_cancel]
    exact Matrix.one_mulVec u
  rw [hu] at e
  rw [← e, Matrix.mulVec_mulVec]
  change (sel⁻¹ * sel).1 *ᵥ _ = _
  rw [inv_mul_cancel]
  exact Matrix.one_mulVec _

/-- Conditional form of the frozen U7 H statement: a main unitary `U` meeting the operator
identity `hCK`, the forward catalyst conjunct and the commutation conjunct is a witness. -/
theorem cleanRealizesSet_liCanonicalSelectPass_of (oddPass : Bool)
    (Wp Wn : Fin (2 ^ liRouterWidth) → Unitary (2 ^ (76 + 11)))
    (hp : DynamicCircuit.RealizesEmbeddedUnitaryWithCleanWorkspace liPassPlaneReg liPassWork
      (QC14.RouteA.Select.CircuitModular.UnsignedGivens.muxCtrlUnitary Wp) liPassPlanesPos)
    (hn : DynamicCircuit.RealizesEmbeddedUnitaryWithCleanWorkspace liPassPlaneReg liPassWork
      (QC14.RouteA.Select.CircuitModular.UnsignedGivens.muxCtrlUnitary Wn) liPassPlanesNeg)
    (U : Unitary (2 ^ (nUB 0 0 + 11)))
    (hCK : liPassCs * (liPassCZOp * (liPassZOp * (liPassCoreOp Wp Wn *
        (liPassCs * (liPassK oddPass * liPassP))))) =
      liPassK oddPass * ((liPassMain.embedUnitary U).1 * liPassP))
    (hSel : LiSelCatEqOuterInner 0 0 U (liPassPure oddPass 0 0))
    (hComm : LiOneBodyMidCoreComm U) :
    ∃ selectCat : Unitary (2 ^ (nUB 0 0 + 11)),
      SelectSwapQROM.CleanRealizesSet () liPassScratch.image (liPassMain.embedUnitary selectCat)
        (liCanonicalSelectPass oddPass) ∧
      LiSelCatEqOuterInner 0 0 selectCat (liPassPure oddPass 0 0) ∧
      LiSelCatEqOuterInner 0 0 selectCat⁻¹ (liPassPure oddPass 0 0)⁻¹ ∧
      LiOneBodyMidCoreComm selectCat :=
  ⟨U, liCanonicalSelectPass_cleanRealizesSet_of oddPass Wp Wn hp hn U hCK, hSel,
    liSelCatEqOuterInner_inv hSel, hComm⟩

end QC14.RouteA.Select.Pass
