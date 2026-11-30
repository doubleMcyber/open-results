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

Modified 2026 (QC14 route A): generic clean-composition helpers for the Li walk
step, adapted from DeepMind lean-discoveries a88de8f, BellPersistCore.lean
(`restrictZeroSet_eq_of_subset`, `restrictZeroSet_qcWpQAssign_comm`, `CleanUnloadsWp.extend`,
`outerSandwich_cleanRealizesSet`) and BellAsymCore.lean (`cleanRealizesSet_fiveStepCSwap_asym`,
`pull_fwd_dneg`, `pull_bwd_dneg`). The P450 discoveries modules are not imported here, so
the helpers are restated here on `Prep.LiPreservesWires` and `Prep.Inner.CleanTurnaroundWp` /
`Prep.Inner.CleanUnloadsWp`.
-/
module

public import THC.RouteA.Top.Walk

/-!
# Clean composition helpers for the Li walk step

* `wsFiveStep`: `P_1 ; (selF ; (pTurn ; selB)) ; P_4` realizes `u_in2 * R * u_in1` on a clean set.
* `wsSandwich`: `(pOutFwd ; pCore) ; pOutBwd` realizes `W⁻¹ * U_core * W` on the clean set
  extended by the out zero prefix.
-/

@[expose] public section

namespace QC14.RouteA.Top.WalkStep
open QuantumComputationSpecs QuantumComputationSpecs.Algorithms
  QuantumComputationSpecs.Algorithms.P450GroundEnergy
  QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution
open QuantumComputation.Specs QuantumComputation.Specs.P450
open Operator QProg Matrix

/-! ## Restricted assertions -/

theorem wsRZ_eq_of_subset {Var : Type} [Fintype Var] {N : ℕ} [NeZero (2 ^ N)]
    {Ψ₁ Ψ₂ : QCAssertion Var (2 ^ N)} {S₀ S : Finset (Wire N)} (hsub : S₀ ⊆ S)
    (heq : SelectSwapQROM.restrictZeroSet Ψ₁ S₀ = SelectSwapQROM.restrictZeroSet Ψ₂ S₀) :
    SelectSwapQROM.restrictZeroSet Ψ₁ S = SelectSwapQROM.restrictZeroSet Ψ₂ S := by
  have hun : S₀ ∪ S = S := Finset.union_eq_right.mpr hsub
  rw [← hun, ← SelectSwapQROM.restrictZeroSet_union, heq, SelectSwapQROM.restrictZeroSet_union]

theorem wsRZ_qAssign_comm {Var : Type} [Fintype Var] {N : ℕ} [NeZero (2 ^ N)]
    {S : Finset (Wire N)} {U : Unitary (2 ^ N)}
    (hc : U.1 * SelectSwapQROM.zeroProjOn S = SelectSwapQROM.zeroProjOn S * U.1)
    (Φ : QCAssertion Var (2 ^ N)) :
    SelectSwapQROM.restrictZeroSet (qcWpQAssign U Φ) S =
      qcWpQAssign U (SelectSwapQROM.restrictZeroSet Φ S) := by
  have hadj : SelectSwapQROM.zeroProjOn S * U.1ᴴ = U.1ᴴ * SelectSwapQROM.zeroProjOn S := by
    simpa only [conjTranspose_mul, SelectSwapQROM.zeroProjOn_conjTranspose] using
      congrArg conjTranspose hc
  funext σ; apply Subtype.ext
  simp only [SelectSwapQROM.restrictZeroSet_coe, qcWpQAssign, qcQAssignObsMap,
    Observable.conj_coe, Unitary.coe_star, Matrix.star_eq_conjTranspose, HermitianMat.conj_conj, hadj]

/-! ## Wire preservation -/

theorem wsPres_mono {N : ℕ} {A : Operator (2 ^ N)} {S T : Finset (Wire N)}
    (h : Prep.LiPreservesWires A T) (hST : S ⊆ T) : Prep.LiPreservesWires A S :=
  fun i j ⟨w, hw, hij⟩ ↦ h i j ⟨w, hST hw, hij⟩

theorem wsPres_congr {N : ℕ} {A : Operator (2 ^ N)} {S T : Finset (Wire N)}
    (hST : S = T) (h : Prep.LiPreservesWires A T) : Prep.LiPreservesWires A S := hST ▸ h

theorem wsPres_comm {N : ℕ} {A : Operator (2 ^ N)} {S T : Finset (Wire N)}
    (hA : Prep.LiPreservesWires A T) (hST : S ⊆ T) :
    A * SelectSwapQROM.zeroProjOn S = SelectSwapQROM.zeroProjOn S * A := by
  ext i j
  simp only [SelectSwapQROM.zeroProjOn, Matrix.mul_diagonal, Matrix.diagonal_mul]
  by_cases hi : ∀ w ∈ S, basisBits N i w = 0 <;> by_cases hj : ∀ w ∈ S, basisBits N j w = 0
  · rw [if_pos hi, if_pos hj, mul_one, one_mul]
  · rw [if_pos hi, if_neg hj, mul_zero, one_mul]
    push_neg at hj
    obtain ⟨w, hw, hjw⟩ := hj
    exact (hA i j ⟨w, hST hw, by rw [hi w hw]; exact fun h ↦ hjw h.symm⟩).symm
  · rw [if_neg hi, if_pos hj, mul_one, zero_mul]
    push_neg at hi
    obtain ⟨w, hw, hiw⟩ := hi
    exact hA i j ⟨w, hST hw, by rw [hj w hw]; exact hiw⟩
  · rw [if_neg hi, if_neg hj, mul_zero, zero_mul]

theorem wsPres_diag {N : ℕ} (d : Fin (2 ^ N) → ℂ) (T : Finset (Wire N)) :
    Prep.LiPreservesWires (Matrix.diagonal d) T := by
  intro i j ⟨w, _, hij⟩
  have hne : i ≠ j := by rintro rfl; exact hij rfl
  exact Matrix.diagonal_apply_ne d hne

theorem wsPres_one {N : ℕ} (T : Finset (Wire N)) :
    Prep.LiPreservesWires (1 : Operator (2 ^ N)) T := by
  rw [← Matrix.diagonal_one]; exact wsPres_diag _ T

theorem wsPres_sub {N : ℕ} {A B : Operator (2 ^ N)} {T : Finset (Wire N)}
    (hA : Prep.LiPreservesWires A T) (hB : Prep.LiPreservesWires B T) :
    Prep.LiPreservesWires (A - B) T := by
  intro i j h; rw [Matrix.sub_apply, hA i j h, hB i j h, sub_zero]

theorem wsPres_smul {N : ℕ} {A : Operator (2 ^ N)} {T : Finset (Wire N)} (c : ℂ)
    (hA : Prep.LiPreservesWires A T) : Prep.LiPreservesWires (c • A) T := by
  intro i j h; rw [Matrix.smul_apply, hA i j h, smul_zero]

theorem wsPres_zeroProj {N : ℕ} (S T : Finset (Wire N)) :
    Prep.LiPreservesWires (SelectSwapQROM.zeroProjOn S) T :=
  wsPres_diag _ T

/-- The mid reflection on any subregister preserves every wire (it is diagonal). -/
theorem wsPres_embed_reflMid {N k w : ℕ} (r : QRegister k N) (s : QRegister w k)
    (T : Finset (Wire N)) :
    Prep.LiPreservesWires (r.embedUnitary (QubitisedWalk.reflMidUnitary s)).1 T := by
  change Prep.LiPreservesWires (r.embedMatrix (1 - (2 : ℂ) • s.basisOutcomeProjector 0)) T
  rw [QubitisedWalk.embedMatrix_sub_local, QRegister.embedMatrix_one, QRegister.embedMatrix_smul,
    ← CleanDyn.compose_basisOutcomeProjector, SelectSwapQROM.basisOutcomeProjector_zero_eq_zeroProjOn]
  exact wsPres_sub (wsPres_one T) (wsPres_smul _ (wsPres_zeroProj _ T))

/-! ## Unload contracts -/

theorem wsUnloads_extend {Var : Type} [Fintype Var] [DecidableEq Var] {N : ℕ} [NeZero (2 ^ N)]
    {v : Var} {S₀ S : Finset (Wire N)} {W : Unitary (2 ^ N)} {P : DynamicCircuit Var N}
    (h : Prep.Inner.CleanUnloadsWp v S₀ W P) (hSub : S₀ ⊆ S) :
    Prep.Inner.CleanUnloadsWp v S W P :=
  ⟨h.1, h.2.1, fun Θ hΘ ↦ wsRZ_eq_of_subset hSub (h.2.2 Θ hΘ)⟩

theorem wsUnloads_of_set {Var : Type} [Fintype Var] [DecidableEq Var] {N : ℕ} [NeZero (2 ^ N)]
    {v : Var} {S M : Finset (Wire N)} {W : Unitary (2 ^ N)} {P : DynamicCircuit Var N}
    (h : SelectSwapQROM.CleanUnloadsSet v S M W 1 P) : Prep.Inner.CleanUnloadsWp v S W P := by
  refine ⟨h.1, h.2.1, fun Θ hΘ ↦ ?_⟩
  rw [h.2.2.1 Θ hΘ, Prep.qcWpQAssign_one']

theorem wsTurn_congr {Var : Type} [Fintype Var] [DecidableEq Var] {N : ℕ} [NeZero (2 ^ N)]
    {v : Var} {S₁ S₂ : Finset (Wire N)} {A₁ A₂ B₁ B₂ : Unitary (2 ^ N)}
    {P : DynamicCircuit Var N} (hS : S₁ = S₂) (hA : A₁ = A₂) (hB : B₁ = B₂)
    (h : Prep.Inner.CleanTurnaroundWp v S₂ A₂ B₂ P) :
    Prep.Inner.CleanTurnaroundWp v S₁ A₁ B₁ P := by
  subst hS hA hB; exact h

theorem wsUnloads_congr {Var : Type} [Fintype Var] [DecidableEq Var] {N : ℕ} [NeZero (2 ^ N)]
    {v : Var} {S₁ S₂ : Finset (Wire N)} {W₁ W₂ : Unitary (2 ^ N)}
    {P : DynamicCircuit Var N} (hS : S₁ = S₂) (hW : W₁ = W₂)
    (h : Prep.Inner.CleanUnloadsWp v S₂ W₂ P) : Prep.Inner.CleanUnloadsWp v S₁ W₁ P := by
  subst hS hW; exact h

theorem wsSet_congr {Var : Type} [Fintype Var] [DecidableEq Var] {N : ℕ} [NeZero (2 ^ N)]
    {v : Var} {S₁ S₂ : Finset (Wire N)} {U₁ U₂ : Unitary (2 ^ N)}
    {P : DynamicCircuit Var N} (hS : S₁ = S₂) (hU : U₁ = U₂)
    (h : SelectSwapQROM.CleanRealizesSet v S₂ U₂ P) : SelectSwapQROM.CleanRealizesSet v S₁ U₁ P := by
  subst hS hU; exact h

/-! ## From a clean register to a clean set -/

/-- `CleanRealizesSet` on the image of a register from the `wp` clause and a commutation. -/
theorem wsMkSet {Var : Type} [Fintype Var] [DecidableEq Var] {N k : ℕ} [NeZero (2 ^ N)]
    {v : Var} (rZ : QRegister k N) {U : Unitary (2 ^ N)} {P : DynamicCircuit Var N}
    (hToff : P.count PrimitiveGate.TOFF = 0)
    (hUpd : ∀ Θ : QCAssertion Var (2 ^ N), (∀ σ val, Θ (Function.update σ v val) = Θ σ) →
      ∀ σ val, (wp P.compile Θ) (Function.update σ v val) = (wp P.compile Θ) σ)
    (hClean : ∀ Θ : QCAssertion Var (2 ^ N), (∀ σ val, Θ (Function.update σ v val) = Θ σ) →
      SelectSwapQROM.restrictZeroSet (wp P.compile Θ) rZ.image =
        SelectSwapQROM.restrictZeroSet (qcWpQAssign U Θ) rZ.image)
    (hc : U.1 * SelectSwapQROM.zeroProjOn rZ.image = SelectSwapQROM.zeroProjOn rZ.image * U.1) :
    SelectSwapQROM.CleanRealizesSet v rZ.image U P := by
  have hCR : XMeasCircuit.CleanRealizes v (QRegister.whole N) rZ U P := by
    refine XMeasCircuit.CleanRealizes.mkOfWpClean hToff hUpd (fun Θ hΘ ↦ ?_) ?_
    · rw [SelectSwapQROM.restrictAssertionToZeroAncilla_eq_restrictZeroSet,
        SelectSwapQROM.restrictAssertionToZeroAncilla_eq_restrictZeroSet,
        QRegister.whole_embedUnitary]
      exact hClean Θ hΘ
    · rw [QRegister.whole_embedUnitary, SelectSwapQROM.basisOutcomeProjector_zero_eq_zeroProjOn,
        ← Matrix.mul_assoc, ← hc, Matrix.mul_assoc, SelectSwapQROM.zeroProjOn_mul_self]
  have h := (SelectSwapQROM.cleanRealizes_iff_set v _ _ _ _).mp hCR
  rwa [QRegister.whole_embedUnitary] at h

/-! ## The five-step core -/

/-- Port of P450 `cleanRealizesSet_fiveStepCSwap_asym` on a clean set `S ⊇ S₀`. -/
theorem wsFiveStep {Var : Type} [Fintype Var] [DecidableEq Var] {N k : ℕ} [NeZero (2 ^ N)]
    {v : Var} (rC : QRegister k N) {S₀ : Finset (Wire N)} (hSub : S₀ ⊆ rC.image)
    (W_M1_pre W_M1_post W_M2_pre W_M2_post U_s1 U_s2 V1 V2 R : Unitary (2 ^ N))
    {P_1 selF P_turn selB P_4 : DynamicCircuit Var N}
    (h1 : SelectSwapQROM.CleanRealizesSet v S₀ W_M1_pre P_1)
    (hs1 : SelectSwapQROM.CleanRealizesSet v S₀ U_s1 selF)
    (hTurn : Prep.Inner.CleanTurnaroundWp v rC.image W_M1_post (W_M2_pre * R) P_turn)
    (hs2 : SelectSwapQROM.CleanRealizesSet v S₀ U_s2 selB)
    (h4 : Prep.Inner.CleanUnloadsWp v rC.image W_M2_post P_4)
    (hW2_sel : W_M2_pre.1 * SelectSwapQROM.zeroProjOn S₀ =
      SelectSwapQROM.zeroProjOn S₀ * W_M2_pre.1)
    (hPull1 : U_s1 * W_M1_pre = W_M1_post * V1)
    (hPull2 : U_s2 * W_M2_pre = W_M2_post * V2)
    (hPres1 : Prep.LiPreservesWires V1.1 rC.image)
    (hPresR : Prep.LiPreservesWires R.1 rC.image)
    (hPres2 : Prep.LiPreservesWires V2.1 rC.image) :
    SelectSwapQROM.CleanRealizesSet v rC.image (V2 * R * V1)
      (.seq P_1 (.seq (.seq selF (.seq P_turn selB)) P_4)) := by
  have hcV1 := wsPres_comm hPres1 Finset.Subset.rfl
  have hcRN := wsPres_comm hPresR Finset.Subset.rfl
  have hcV2 := wsPres_comm hPres2 Finset.Subset.rfl
  have hcInner : (V2 * R * V1).1 * SelectSwapQROM.zeroProjOn rC.image =
      SelectSwapQROM.zeroProjOn rC.image * (V2 * R * V1).1 :=
    Prep.unitary_mul_comm_zeroProjOn (Prep.unitary_mul_comm_zeroProjOn hcV2 hcRN) hcV1
  refine wsMkSet rC (by simp [DynamicCircuit.count, h1.1, hs1.1, hTurn.1, hs2.1, h4.1])
    (fun Θ hΘ σ val ↦ h1.2.1 _ (hs1.2.1 _ (hTurn.2.1 _ (hs2.2.1 _ (h4.2.1 Θ hΘ)))) σ val)
    (fun Θ hΘ ↦ ?_) hcInner
  let Ψ5 := wp P_4.compile Θ
  have hΨ5 := h4.2.1 Θ hΘ
  let B_c := wp selB.compile Ψ5
  have hBcV := hs2.2.1 Ψ5 hΨ5
  have hAssoc : wp (DynamicCircuit.seq P_1 (.seq (.seq selF (.seq P_turn selB)) P_4)).compile Θ
      = wp (DynamicCircuit.seq P_1 selF).compile (wp P_turn.compile B_c) := rfl
  have hStep4 : SelectSwapQROM.restrictZeroSet (qcWpQAssign W_M2_pre B_c) rC.image =
      SelectSwapQROM.restrictZeroSet (qcWpQAssign (U_s2 * W_M2_pre) Ψ5) rC.image :=
    wsRZ_eq_of_subset hSub (by
      rw [wsRZ_qAssign_comm hW2_sel, hs2.2.2.1 Ψ5 hΨ5, ← wsRZ_qAssign_comm hW2_sel,
        qc_wp_qAssign_comp])
  rw [hAssoc, wsRZ_eq_of_subset hSub ((h1.seq hs1).2.2.1 _ (hTurn.2.1 B_c hBcV)),
    hPull1, ← qc_wp_qAssign_comp, wsRZ_qAssign_comm hcV1, hTurn.2.2 B_c hBcV,
    ← qc_wp_qAssign_comp, wsRZ_qAssign_comm hcRN, hStep4, hPull2,
    ← qc_wp_qAssign_comp, wsRZ_qAssign_comm hcV2, h4.2.2 Θ hΘ,
    ← wsRZ_qAssign_comm hcV2, ← wsRZ_qAssign_comm hcRN,
    ← wsRZ_qAssign_comm hcV1, qc_wp_qAssign_comp, qc_wp_qAssign_comp, ← mul_assoc]

/-! ## The outer sandwich -/

/-- Port of P450 `outerSandwich_cleanRealizesSet` on generic registers. -/
theorem wsSandwich {Var : Type} [Fintype Var] [DecidableEq Var] {N k sScr : ℕ} [NeZero (2 ^ N)]
    {v : Var} (rScr : QRegister sScr N) (S_ext S_oz : Finset (Wire N)) (rZ : QRegister k N)
    (hZ : rZ.image = S_ext ∪ S_oz) (hScrExt : rScr.image ⊆ S_ext)
    (W U_core : Unitary (2 ^ N)) (hcW : W.1 * SelectSwapQROM.zeroProjOn S_ext =
      SelectSwapQROM.zeroProjOn S_ext * W.1)
    {pOutFwd pCore pOutBwd : DynamicCircuit Var N}
    (hFwd : SelectSwapQROM.CleanRealizesSet v rScr.image W pOutFwd)
    (hBwd : Prep.Inner.CleanUnloadsWp v (rScr.image ∪ S_oz) W pOutBwd)
    (hCore : SelectSwapQROM.CleanRealizesSet v S_ext U_core pCore)
    (hTargetPres : Prep.LiPreservesWires (W⁻¹ * U_core * W).1 (S_ext ∪ S_oz)) :
    SelectSwapQROM.CleanRealizesSet v (S_ext ∪ S_oz) (W⁻¹ * U_core * W)
      (.seq (.seq pOutFwd pCore) pOutBwd) := by
  have hcTarget := wsPres_comm (wsPres_congr hZ hTargetPres) Finset.Subset.rfl
  have hSubAll : rScr.image ∪ S_oz ⊆ rZ.image := by
    rw [hZ]; exact Finset.union_subset_union hScrExt Finset.Subset.rfl
  have hBwdAll := wsUnloads_extend hBwd hSubAll
  rw [← hZ]
  refine wsMkSet rZ (by simp [DynamicCircuit.count, hFwd.1, hCore.1, hBwd.1])
    (fun Θ hΘ σ val ↦ hFwd.2.1 _ (hCore.2.1 _ (hBwd.2.1 Θ hΘ)) σ val)
    (fun Θ hΘ ↦ ?_) hcTarget
  let Ψ2 := wp pOutBwd.compile Θ; have hΨ2 := hBwd.2.1 Θ hΘ
  let Ψ1 := wp pCore.compile Ψ2; have hΨ1 := hCore.2.1 Ψ2 hΨ2
  have hStep12 : SelectSwapQROM.restrictZeroSet
      (wp (DynamicCircuit.seq pOutFwd pCore).compile Ψ2) S_ext =
      SelectSwapQROM.restrictZeroSet (qcWpQAssign (U_core * W) Ψ2) S_ext := by
    change SelectSwapQROM.restrictZeroSet (wp pOutFwd.compile Ψ1) S_ext = _
    rw [wsRZ_eq_of_subset hScrExt (hFwd.2.2.1 Ψ1 hΨ1),
      wsRZ_qAssign_comm hcW, hCore.2.2.1 Ψ2 hΨ2,
      ← wsRZ_qAssign_comm hcW, qc_wp_qAssign_comp]
  have hGrp : U_core * W = W * (W⁻¹ * U_core * W) := by
    simp only [← mul_assoc, mul_inv_cancel, one_mul]
  have hSubExt : S_ext ⊆ rZ.image := by rw [hZ]; exact Finset.subset_union_left
  change SelectSwapQROM.restrictZeroSet (wp (DynamicCircuit.seq pOutFwd pCore).compile Ψ2)
    rZ.image = _
  rw [wsRZ_eq_of_subset hSubExt hStep12, hGrp, ← qc_wp_qAssign_comp,
    wsRZ_qAssign_comm hcTarget, hBwdAll.2.2 Θ hΘ, ← wsRZ_qAssign_comm hcTarget]

end QC14.RouteA.Top.WalkStep
