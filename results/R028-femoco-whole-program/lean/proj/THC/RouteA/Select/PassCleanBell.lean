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

Modified 2026 (QC14 route A): new Bell-step lemmas for the Li select pass (U7 phase H).
-/
module

public import THC.RouteA.Select.PassCleanMid

/-!
# `PassCleanBell`: the pass `CSWAP_76` as a subspace step (QC14 route A, U7 H)
-/

@[expose] public section

namespace QC14.RouteA.Select.Pass

open QuantumComputationSpecs QuantumComputationSpecs.Algorithms
  QuantumComputationSpecs.Algorithms.P450GroundEnergy
  QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution
open QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution.SelectSwapQROM
  (zeroProjOn zeroProjOn_conjTranspose zeroProjOn_mul_self zeroProjOn_mul_union restrictZeroSet
    restrictZeroSet_coe basisOutcomeProjector_zero_eq_zeroProjOn)
open QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution.BlockEncodingCore
  (muxUnitary muxUnitary_mulVec_of_proj)
open QuantumComputation.Specs
open QC14.RouteA.Select.Prefix QC14.RouteA.Select.Router
open Operator Matrix QProg HermitianMat
open scoped Matrix ComplexOrder MatrixOrder

/-! ## Generic `CSWAP_76` facts -/

/-- A `CSWAP_76` whose control wire is `0` in the basis state `γ` fixes that basis state. -/
theorem passCswap76_mulVec_ket_of_zero {N : ℕ} (wSig : Wire N) (rSys : QRegister (2 * 76) N)
    (h : (QRegister.singleton wSig).DisjointWires rSys) (γ : BitAssignment N) (hz : γ wSig = 0) :
    (cswap76Unitary wSig rSys h).1 *ᵥ XMeasCircuit.ket γ = XMeasCircuit.ket γ := by
  have h0 : (QRegister.singleton wSig).extractIndex ((basisBits N).symm γ) = 0 := by
    apply Fin.ext
    rw [GivensOps.extractIndex_singleton_val, Equiv.apply_symm_apply, hz]
    rfl
  unfold cswap76Unitary
  rw [passMux_mulVec_ket, h0, if_pos rfl]
  change rSys.embedMatrix 1 *ᵥ _ = _
  rw [QRegister.embedMatrix_one, Matrix.one_mulVec]

/-- A `CSWAP_76` whose control wire lies in `S` is the identity on the range of `P_S`. -/
theorem passCswap76_mul_zeroProjOn_of_mem {N : ℕ} (wSig : Wire N) (rSys : QRegister (2 * 76) N)
    (h : (QRegister.singleton wSig).DisjointWires rSys) (S : Finset (Wire N)) (hS : wSig ∈ S) :
    (cswap76Unitary wSig rSys h).1 * zeroProjOn S = zeroProjOn S := by
  rw [zeroProjOn_eq_ketPredProj]
  refine XMeasCircuit.matrix_ext_ket fun γ ↦ ?_
  rw [← Matrix.mulVec_mulVec, ketPredProj_mulVec_ket]
  by_cases hγ : ∀ w ∈ S, γ w = 0
  · rw [if_pos hγ]
    exact passCswap76_mulVec_ket_of_zero wSig rSys h γ (hγ wSig hS)
  · rw [if_neg hγ]
    exact Matrix.mulVec_zero _

/-- A `CSWAP_76` on wires outside `S` commutes with `P_S`. -/
theorem passCswap76_comm_zeroProjOn {N : ℕ} (wSig : Wire N) (rSys : QRegister (2 * 76) N)
    (h : (QRegister.singleton wSig).DisjointWires rSys) (S : Finset (Wire N)) (hSig : wSig ∉ S)
    (hSys : Disjoint rSys.image S) :
    (cswap76Unitary wSig rSys h).1 * zeroProjOn S = zeroProjOn S * (cswap76Unitary wSig rSys h).1 := by
  rw [← cswap76Unitary_eq_embed_cswapBlockCircuit, QRegister.embedUnitary_val]
  refine passEmbed_comm_zeroProjOn _ _ ?_ _
  rw [QRegister.image_concat, Finset.disjoint_union_left, QRegister.image_singleton,
    Finset.disjoint_singleton_left]
  exact ⟨hSig, hSys⟩

theorem passPreservesVInv_identity {N : ℕ} [NeZero (2 ^ N)] :
    PreservesVInv () (DynamicCircuit.identity (Var := Unit) (n := N)) := by
  intro Θ hΘ σ val
  rw [DynamicCircuit.compile_identity, wp_skip]
  exact hΘ σ val

theorem passRestrict_mat {Var : Type} [Fintype Var] {N : ℕ} (Θ : QCAssertion Var (2 ^ N))
    (S : Finset (Wire N)) (σ : Store Var) :
    (restrictZeroSet Θ S σ).1.1 = zeroProjOn S * (Θ σ).1.1 * zeroProjOn S := by
  change (restrictZeroSet Θ S σ).1.mat = _
  simp only [restrictZeroSet_coe, conj_apply_mat]
  change zeroProjOn S * (Θ σ).1.1 * (zeroProjOn S)ᴴ = _
  rw [zeroProjOn_conjTranspose]

theorem passQAssign_mat {d : ℕ} (U : Unitary d) (M : Observable (Fin d)) :
    (qcQAssignObsMap U M).1.1 = U.1ᴴ * M.1.1 * U.1 := by
  simp [qcQAssignObsMap, Matrix.star_eq_conjTranspose]

/-- Generic Bell `CSWAP_76` step: exit with the signal `wSig1`, empty middle, entry with a
signal `wSig2` that is clean on `S`. On `P_S` the circuit acts as the exit `CSWAP_76`. -/
theorem passCswap_step {N : ℕ} [NeZero (2 ^ N)] (wSig1 wSig2 : Wire N)
    (rSys : QRegister (2 * 76) N) (wDst wTmp : Wire N) (S : Finset (Wire N))
    (hwDst : wDst ∈ S) (hwTmp : wTmp ∈ S) (hwSig2 : wSig2 ∈ S) (hSig1NotS : wSig1 ∉ S)
    (hSysDisjS : Disjoint rSys.image S)
    (hSysDst : rSys.DisjointWires (QRegister.singleton wDst))
    (hSysTmp : rSys.DisjointWires (QRegister.singleton wTmp))
    (hDstTmp : wDst ≠ wTmp) (hSig1Dst : wSig1 ≠ wDst) (hSig1Tmp : wSig1 ≠ wTmp)
    (hSig1Sys : (QRegister.singleton wSig1).DisjointWires rSys)
    (hSig2Sys : (QRegister.singleton wSig2).DisjointWires rSys) (hSig2Dst : wSig2 ≠ wDst) :
    SubspaceStepU (zeroProjOn S) ((cswap76Unitary wSig1 rSys hSig1Sys).1 * zeroProjOn S)
      (.seq (dBellExit76Dyn () wSig1 rSys wDst wTmp)
        (.seq .identity (dBellEntry76Dyn () wSig2 rSys wDst))) := by
  intro M
  have hE : ∀ σ' val', wp (dBellEntry76Dyn () wSig2 rSys wDst).compile
      (fun _ ↦ M) (Function.update σ' () val') =
      wp (dBellEntry76Dyn () wSig2 rSys wDst).compile (fun _ ↦ M) σ' :=
    wp_dBellEntry76Dyn_update_self () wSig2 rSys wDst hSig2Dst _
  have hX := (cleanRealizesSet_dBellExit76Dyn () wSig1 rSys wDst wTmp hSysDst hSysTmp hDstTmp
    hSig1Dst hSig1Tmp).2.1 _ hE
  have hinv : ∀ σ val, wp (DynamicCircuit.seq (dBellExit76Dyn () wSig1 rSys wDst wTmp)
      (.seq .identity (dBellEntry76Dyn () wSig2 rSys wDst))).compile (fun _ ↦ M)
        (Function.update σ () val) =
      wp (DynamicCircuit.seq (dBellExit76Dyn () wSig1 rSys wDst wTmp)
      (.seq .identity (dBellEntry76Dyn () wSig2 rSys wDst))).compile (fun _ ↦ M) σ := by
    intro σ val
    rw [DynamicCircuit.compile_seq, DynamicCircuit.compile_seq, wp_qSeq, wp_qSeq,
      DynamicCircuit.compile_identity, wp_skip]
    exact hX σ val
  have hconst := passClean_unit_eq_const _ hinv (fun _ ↦ 0)
  refine ⟨_, hconst, ?_⟩
  have hS := restrictZeroSet_wp_bellSandwich76_eq_wp_qAssign () wSig1 wSig2 rSys wDst wTmp S
    hwDst hwTmp hSig1NotS hSysDisjS hDstTmp hSig1Sys hSig2Sys hSig2Dst .identity
    (by rw [DynamicCircuit.support_identity]; exact Finset.disjoint_empty_left _)
    passPreservesVInv_identity (fun _ ↦ M) (fun _ _ ↦ rfl)
  rw [hconst] at hS
  have e := congrArg (fun A ↦ (A (fun _ ↦ 0)).1.1) hS
  simp only [passRestrict_mat, DynamicCircuit.compile_identity, wp_skip, qcWpQAssign,
    passQAssign_mat] at e
  have hPh : (zeroProjOn S)ᴴ = zeroProjOn S := zeroProjOn_conjTranspose S
  have hc1 := passCswap76_comm_zeroProjOn wSig1 rSys hSig1Sys S hSig1NotS hSysDisjS
  have h2 := passCswap76_mul_zeroProjOn_of_mem wSig2 rSys hSig2Sys S hwSig2
  set P := zeroProjOn S
  set cs1 := (cswap76Unitary wSig1 rSys hSig1Sys).1
  set cs2 := (cswap76Unitary wSig2 rSys hSig2Sys).1
  have hX2 : cs2 * (cs1 * P) = cs1 * P := by
    rw [hc1, ← Matrix.mul_assoc, h2]
  rw [hPh, ← hX2]
  refine e.trans ?_
  simp only [Matrix.conjTranspose_mul, hPh, Matrix.mul_assoc]

/-! ## The pass instance -/

/-- The pass `CSWAP_76` is a subspace step on the clean Bell projector with control
`CSWAP_76` on the router spin wire. -/
theorem liPassCswap_step :
    SubspaceStepU (zeroProjOn liPassBellSet) (liPassCs * zeroProjOn liPassBellSet) liPassCswap := by
  have hBF := liPassBellSet_free
  have hDst : liPassBellDst ∈ liPassBellSet := by
    unfold liPassBellSet; exact Finset.mem_insert_self _ _
  have hTmp : liPassBellTmp ∈ liPassBellSet := by
    unfold liPassBellSet; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have hZero : liPassZeroCtrl ∈ liPassBellSet := by
    unfold liPassBellSet
    exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  unfold liPassCswap liPassCs
  exact passCswap_step (liPassRouter liSpinW) liPassZeroCtrl liPassSys liPassBellDst liPassBellTmp
    liPassBellSet hDst hTmp hZero (fun h ↦ liPass_free_not_router (hBF h) liSpinW rfl)
    (liPassSys_disj_free.mono_right hBF) liPass_hSysDst liPass_hSysTmp liPass_hDstTmp
    liPass_hSigDst liPass_hSigTmp liPass_hSig1Sys liPass_hSig2Sys liPass_hZeroDst

/-- The pass `CSWAP_76` as a step on the free clean projector. -/
theorem liPassCswap_step_free :
    SubspaceStepU (zeroProjOn liPassFreeScratch) (liPassCs * zeroProjOn liPassFreeScratch)
      liPassCswap :=
  subspaceStepU_restrict liPassCswap_step (zeroProjOn_mul_of_subset liPassBellSet_free)

end QC14.RouteA.Select.Pass
