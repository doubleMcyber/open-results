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

Modified 2026 (QC14 route A): adapted from DeepMind lean-discoveries a88de8f, Outer8Pi145Prep.lean, for the Li instance.
-/
module

public import THC.RouteA.Engine.SelectSwapQROM
public import THC.RouteA.Engine.XMeasCircuit
public import THC.RouteA.Engine.GroupUnary
public import THC.RouteA.Engine.AliasBase
public import THC.RouteA.Engine.CleanDyn

/-!
# Li outer PREPARE, phase C: unary trees (QC14 route A, unit U5)

Section 1 of DeepMind `Outer8Pi145Prep.lean` (`TransRealizes`, `BijectiveBitMap`, the deterministic
W expansion `dWExpandDet1`), copied verbatim except `TransRealizes.computeDyn`,
`TransRealizes.uncomputeDyn` and `BijectiveTransRealizes.ofRevComputeBij`, which need
`Lac2Folded184Select` (not imported here). New: truncated unary trees `wTreeDyn` as lists of W levels,
with exact T count, bijective realization and the right-child relation used by the measured inverse.
-/

@[expose] public section

namespace QC14.RouteA.Prep.Route
open QuantumComputationSpecs QuantumComputationSpecs.Algorithms
  QuantumComputationSpecs.Algorithms.P450GroundEnergy
  QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution
open QuantumComputation.Specs QuantumComputation.Specs.P450
open Operator QProg Matrix Circuit HermitianMat Real
open Solution.CoherentAlias
open scoped Matrix BigOperators ComplexOrder MatrixOrder Matrix.Norms.L2Operator Circuit.Notation

set_option exponentiation.threshold 512

local instance (priority := 1000000) instNeZeroTwoPowRouteUnary (k : ℕ) : NeZero (2 ^ k) :=
  ⟨(Nat.two_pow_pos k).ne'⟩

theorem zmod2_add_self (x : ZMod 2) : x + x = 0 :=
  CharTwo.add_self_eq_zero x

theorem qreg_block_apply {n : ℕ} (off w : ℕ) (h : off + w ≤ n) (i : Fin w) :
    QRegister.block off w h i = ⟨off + i.val, by omega⟩ :=
  Fin.ext rfl

theorem predProj_mulVec_ket {N : ℕ} (S : BitAssignment N → Bool) (β : BitAssignment N) :
    (GroupUnary.predProj S).mulVec (SelectSwapQROM.ket β) =
      if S β then SelectSwapQROM.ket β else 0 := by
  dsimp [GroupUnary.predProj, SelectSwapQROM.ket, basisState]
  rw [Matrix.diagonal_mulVec_single, SelectSwapQROM.basisBits_symm]
  split_ifs <;> simp

theorem basisOutcomeProjector_zero_eq_predProj {k N : ℕ} (r : QRegister k N) :
    r.basisOutcomeProjector 0 =
      GroupUnary.predProj (fun β ↦ decide (∀ i : Fin k, β (r i) = 0)) := by
  rw [Solution.XMeasCircuit.basisOutcomeProjector_zero_eq_cleanFinsetProj]
  ext i j
  simp only [Solution.XMeasCircuit.cleanFinsetProj, GroupUnary.predProj, Matrix.diagonal_apply,
    QRegister.mem_image, forall_exists_index, forall_apply_eq_imp_iff]
  by_cases hij : i = j <;> simp [hij]

theorem restrictAssertionToZeroAncilla_eq_restrictPred {Var : Type} [Fintype Var]
    {k N : ℕ} (r : QRegister k N) (Θ : QCAssertion Var (2 ^ N)) :
    restrictAssertionToZeroAncilla Θ r =
      GroupUnary.restrictPred (fun β ↦ decide (∀ i : Fin k, β (r i) = 0)) Θ := by
  funext σ; apply Subtype.ext
  simp [basisOutcomeProjector_zero_eq_predProj]

theorem restrictPred_restrictPred {Var : Type} [Fintype Var] {N : ℕ}
    (S₁ S₂ : BitAssignment N → Bool) (Θ : QCAssertion Var (2 ^ N)) :
    GroupUnary.restrictPred S₁ (GroupUnary.restrictPred S₂ Θ) =
      GroupUnary.restrictPred (fun β ↦ S₁ β && S₂ β) Θ := by
  funext σ; apply Subtype.ext
  simp [conj_conj, GroupUnary.predProj_mul]

theorem ketPerm_mul_predProj {N : ℕ} (V : Unitary (2 ^ N))
    (f : BitAssignment N → BitAssignment N)
    (hV : ∀ β, V.1.mulVec (SelectSwapQROM.ket β) = SelectSwapQROM.ket (f β))
    (S₁ S₂ : BitAssignment N → Bool) (hS : ∀ β, S₁ β = S₂ (f β)) :
    V.1 * GroupUnary.predProj S₁ = GroupUnary.predProj S₂ * V.1 := by
  apply SelectSwapQROM.matrix_ext_ket; intro β
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, predProj_mulVec_ket, hV,
    predProj_mulVec_ket, ← hS β]
  by_cases hs : S₁ β = true
  · rw [ite_eq_left hs, ite_eq_left hs, hV]
  · rw [ite_eq_right hs, ite_eq_right hs, Matrix.mulVec_zero]

/-- Subspace-restricted `0-TOFF` unitary transition contract from `S_pre` to `S_post`. -/
structure TransRealizes {Var : Type} [Fintype Var] [DecidableEq Var] {N : ℕ}
    (v : Var) (S_pre S_post : BitAssignment N → Bool) (U : Unitary (2 ^ N))
    (P : DynamicCircuit Var N) : Prop where
  toff_zero : P.count .TOFF = 0
  map_proj : U.1 * GroupUnary.predProj S_pre = GroupUnary.predProj S_post * U.1
  update_self : ∀ Θ : QCAssertion Var (2 ^ N),
    (∀ σ val, Θ (Function.update σ v val) = Θ σ) →
    ∀ σ val, wp P.compile Θ (Function.update σ v val) = wp P.compile Θ σ
  wp_eq : ∀ Θ : QCAssertion Var (2 ^ N),
    (∀ σ val, Θ (Function.update σ v val) = Θ σ) →
    GroupUnary.restrictPred S_pre (wp P.compile Θ) =
      GroupUnary.restrictPred S_pre (qcWpQAssign U Θ)

theorem TransRealizes.map_proj_adj {Var : Type} [Fintype Var] [DecidableEq Var] {N : ℕ}
    {v : Var} {S_pre S_post : BitAssignment N → Bool} {U : Unitary (2 ^ N)}
    {P : DynamicCircuit Var N} (h : TransRealizes v S_pre S_post U P) :
    GroupUnary.predProj S_pre * U.1ᴴ = U.1ᴴ * GroupUnary.predProj S_post := by
  have h' := congrArg conjTranspose h.map_proj
  simpa [conjTranspose_mul, GroupUnary.predProj_conjTranspose] using h'

theorem TransRealizes.clean_post {Var : Type} [Fintype Var] [DecidableEq Var] {N : ℕ}
    {v : Var} {S_pre S_post : BitAssignment N → Bool} {U : Unitary (2 ^ N)}
    {P : DynamicCircuit Var N} (h : TransRealizes v S_pre S_post U P)
    (Θ : QCAssertion Var (2 ^ N)) :
    GroupUnary.restrictPred S_pre (wp P.compile (GroupUnary.restrictPred S_post Θ)) =
      GroupUnary.restrictPred S_pre (wp P.compile Θ) := by
  apply GroupUnary.wp_restrictPred_of_wp_compl_eq_zero P S_pre S_post _ Θ
  intro σ
  have hwp := congrFun
    (h.wp_eq (GroupUnary.constPredObs (fun β ↦ !S_post β)) (fun _ _ ↦ rfl)) σ
  rw [congrArg Subtype.val hwp]
  simp only [GroupUnary.restrictPred_coe, qcWpQAssign, qcQAssignObsMap, Observable.conj_coe,
    Unitary.coe_star, Matrix.star_eq_conjTranspose, GroupUnary.constPredObs, conj_conj]
  have hdisj : GroupUnary.predProj S_post * GroupUnary.predProj (fun β ↦ !S_post β) = 0 := by
    rw [GroupUnary.predProj_mul]; ext i j
    simp only [GroupUnary.predProj, Matrix.diagonal_apply, Matrix.zero_apply]
    by_cases hij : i = j
    · subst hij; by_cases hS : S_post (basisBits N i) = true <;> simp [hS]
    · simp [hij]
  have hmat0 : GroupUnary.predProj S_pre * (U.1ᴴ *
      GroupUnary.predProj (fun β ↦ !S_post β)) = 0 := by
    rw [← Matrix.mul_assoc, h.map_proj_adj, Matrix.mul_assoc, hdisj, Matrix.mul_zero]
  rw [hmat0]
  apply HermitianMat.ext; simp

theorem TransRealizes.identity {Var : Type} [Fintype Var] [DecidableEq Var] {N : ℕ}
    (v : Var) (S : BitAssignment N → Bool) :
    TransRealizes v S S 1 (.identity : DynamicCircuit Var N) where
  toff_zero := rfl
  map_proj := by simp
  update_self Θ hΘ σ val := hΘ σ val
  wp_eq Θ _ := by funext σ; apply Subtype.ext; simp [qcWpQAssign, qcQAssignObsMap]

theorem TransRealizes.congr_pred {Var : Type} [Fintype Var] [DecidableEq Var] {N : ℕ}
    {v : Var} {S₁ S₁' S₂ S₂' : BitAssignment N → Bool} {U : Unitary (2 ^ N)}
    {P : DynamicCircuit Var N} (h₁ : S₁ = S₁') (h₂ : S₂ = S₂')
    (h : TransRealizes v S₁ S₂ U P) : TransRealizes v S₁' S₂' U P := by
  subst h₁ h₂; exact h

theorem TransRealizes.congr_unitary {Var : Type} [Fintype Var] [DecidableEq Var] {N : ℕ}
    {v : Var} {S_pre S_post : BitAssignment N → Bool} {U₁ U₂ : Unitary (2 ^ N)}
    {P : DynamicCircuit Var N}
    (hmap₂ : U₂.1 * GroupUnary.predProj S_pre = GroupUnary.predProj S_post * U₂.1)
    (heq : U₁.1 * GroupUnary.predProj S_pre = U₂.1 * GroupUnary.predProj S_pre)
    (h : TransRealizes v S_pre S_post U₁ P) :
    TransRealizes v S_pre S_post U₂ P where
  toff_zero := h.toff_zero
  map_proj := hmap₂
  update_self := h.update_self
  wp_eq Θ hΘ := by
    rw [h.wp_eq Θ hΘ]
    have hadj : GroupUnary.predProj S_pre * U₁.1ᴴ = GroupUnary.predProj S_pre * U₂.1ᴴ := by
      have h' := congrArg conjTranspose heq
      simpa [conjTranspose_mul, GroupUnary.predProj_conjTranspose] using h'
    funext σ; apply Subtype.ext
    simp only [GroupUnary.restrictPred_coe, qcWpQAssign, qcQAssignObsMap, Observable.conj_coe,
      Unitary.coe_star, Matrix.star_eq_conjTranspose, conj_conj]
    exact congrArg (fun X ↦ (Θ σ).1.conj X) hadj

theorem TransRealizes.seq {Var : Type} [Fintype Var] [DecidableEq Var] {N : ℕ}
    {v : Var} {S₁ S₂ S₃ : BitAssignment N → Bool} {U₁ U₂ : Unitary (2 ^ N)}
    {P₁ P₂ : DynamicCircuit Var N}
    (h₁ : TransRealizes v S₁ S₂ U₁ P₁) (h₂ : TransRealizes v S₂ S₃ U₂ P₂) :
    TransRealizes v S₁ S₃ (U₂ * U₁) (P₁.seq P₂) where
  toff_zero := by simp [h₁.toff_zero, h₂.toff_zero]
  map_proj := by
    change U₂.1 * U₁.1 * GroupUnary.predProj S₁ = GroupUnary.predProj S₃ * (U₂.1 * U₁.1)
    rw [Matrix.mul_assoc, h₁.map_proj, ← Matrix.mul_assoc, h₂.map_proj, Matrix.mul_assoc]
  update_self Θ hΘ σ val := h₁.update_self (wp P₂.compile Θ) (h₂.update_self Θ hΘ) σ val
  wp_eq Θ hΘ := by
    change GroupUnary.restrictPred S₁ (wp P₁.compile (wp P₂.compile Θ)) = _
    rw [← h₁.clean_post, h₂.wp_eq Θ hΘ, h₁.clean_post,
      h₁.wp_eq (qcWpQAssign U₂ Θ) (fun σ val ↦ by simp [qcWpQAssign, hΘ σ val]), qc_wp_qAssign_comp]

theorem TransRealizes.of_circuit {Var : Type} [Fintype Var] [DecidableEq Var] {N : ℕ}
    (v : Var) {S_pre S_post : BitAssignment N → Bool} (c : Circuit N)
    (htoff : c.count .TOFF = 0)
    (hmap : c.eval.1 * GroupUnary.predProj S_pre = GroupUnary.predProj S_post * c.eval.1) :
    TransRealizes v S_pre S_post c.eval (.circuit c) where
  toff_zero := htoff
  map_proj := hmap
  update_self Θ hΘ σ val := by simp [qcWpQAssign, hΘ σ val]
  wp_eq _ _ := by simp only [DynamicCircuit.compile_circuit, DynamicCircuit.qc_wp_circuit_compile]

theorem toCircuit_eval_mul_predProj {N : ℕ} (p : GroupUnary.RevCompute N)
    (S : BitAssignment N → Bool) :
    p.toCircuit.eval.1 * GroupUnary.predProj S =
      GroupUnary.predProj (fun γ ↦ S (p.invBits γ)) * p.toCircuit.eval.1 := by
  apply SelectSwapQROM.matrix_ext_ket; intro β
  have hket : SelectSwapQROM.ket = GroupUnary.ket (N := N) := rfl
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, predProj_mulVec_ket, hket,
    p.toCircuit_mulVec_ket, ← hket, predProj_mulVec_ket, p.invBits_fwdBits]
  by_cases hS : S β = true <;> simp [hS, p.toCircuit_mulVec_ket]

theorem toCircuit_eval_inv_mul_predProj {N : ℕ} (p : GroupUnary.RevCompute N)
    (S : BitAssignment N → Bool) :
    (p.toCircuit.eval⁻¹).1 * GroupUnary.predProj (fun γ ↦ S (p.invBits γ)) =
      GroupUnary.predProj S * (p.toCircuit.eval⁻¹).1 := by
  have h1 : (p.toCircuit.eval⁻¹).1 * p.toCircuit.eval.1 = 1 :=
    congrArg Subtype.val (inv_mul_cancel p.toCircuit.eval)
  have h2 : p.toCircuit.eval.1 * (p.toCircuit.eval⁻¹).1 = 1 :=
    congrArg Subtype.val (mul_inv_cancel p.toCircuit.eval)
  calc (p.toCircuit.eval⁻¹).1 * GroupUnary.predProj (fun γ ↦ S (p.invBits γ))
      = (p.toCircuit.eval⁻¹).1 *
          (GroupUnary.predProj (fun γ ↦ S (p.invBits γ)) * p.toCircuit.eval.1) *
          (p.toCircuit.eval⁻¹).1 := by
        rw [Matrix.mul_assoc _ _ (p.toCircuit.eval⁻¹).1,
          Matrix.mul_assoc (GroupUnary.predProj _), h2, Matrix.mul_one]
    _ = ((p.toCircuit.eval⁻¹).1 * p.toCircuit.eval.1) *
          (GroupUnary.predProj S * (p.toCircuit.eval⁻¹).1) := by
        rw [← toCircuit_eval_mul_predProj]
        simp only [Matrix.mul_assoc]
    _ = GroupUnary.predProj S * (p.toCircuit.eval⁻¹).1 := by rw [h1, Matrix.one_mul]

theorem revCompute_eval_inv_mulVec_ket {N : ℕ} (p : GroupUnary.RevCompute N)
    (ξ : BitAssignment N) :
    (p.toCircuit.eval⁻¹).1.mulVec (GroupUnary.ket ξ) =
      GroupUnary.ket (p.invBits ξ) := by
  have hinv : (p.toCircuit.eval⁻¹).1 * p.toCircuit.eval.1 = 1 :=
    congrArg Subtype.val (inv_mul_cancel p.toCircuit.eval)
  have h1 : (p.toCircuit.eval⁻¹).1.mulVec
      (p.toCircuit.eval.1.mulVec (GroupUnary.ket (p.invBits ξ))) =
      GroupUnary.ket (p.invBits ξ) := by
    rw [Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec]
  rwa [p.toCircuit_mulVec_ket, p.fwdBits_invBits] at h1

theorem inv_eq_self_of_mul_self {d : ℕ} (U : Unitary d) (h : U * U = 1) : U⁻¹ = U :=
  (eq_inv_of_mul_eq_one_left h).symm

theorem conjTranspose_eq_self_of_mul_self {d : ℕ} (U : Unitary d) (h : U * U = 1) :
    U.1ᴴ = U.1 := by
  have h1 : U.1ᴴ * (U.1 * U.1) = U.1ᴴ := by
    have hv : U.1 * U.1 = 1 := congrArg Subtype.val h
    rw [hv, Matrix.mul_one]
  have h2 : U.1ᴴ * U.1 = 1 := by simpa [Matrix.star_eq_conjTranspose] using (SetLike.coe_mem U).1
  rw [← Matrix.mul_assoc, h2, Matrix.one_mul] at h1
  exact h1.symm

theorem revCompute_mul_self_of_fwdBits_invol {N : ℕ} (p : GroupUnary.RevCompute N)
    (h : ∀ β, p.fwdBits (p.fwdBits β) = β) :
    p.toCircuit.eval * p.toCircuit.eval = 1 := by
  apply Subtype.ext; apply SelectSwapQROM.matrix_ext_ket; intro β
  have hket : SelectSwapQROM.ket = GroupUnary.ket (N := N) := rfl
  change (p.toCircuit.eval.1 * p.toCircuit.eval.1).mulVec _ = (1 : Operator _).mulVec _
  rw [hket, ← Matrix.mulVec_mulVec, p.toCircuit_mulVec_ket, p.toCircuit_mulVec_ket, h,
    Matrix.one_mulVec]

theorem cleanRealizes_of_transRealizes {Var : Type} [Fintype Var] [DecidableEq Var]
    {N k s : ℕ} {v : Var} (rAct : QRegister k N) (rScr : QRegister s N)
    (hdisj : rAct.DisjointWires rScr) {U : Unitary (2 ^ k)} {P : DynamicCircuit Var N}
    (h : TransRealizes v
      (fun β ↦ decide (∀ j : Fin s, β (rScr j) = 0))
      (fun β ↦ decide (∀ j : Fin s, β (rScr j) = 0))
      (rAct.embedUnitary U) P) :
    Solution.CleanDyn.CleanRealizes v rAct rScr U P :=
  Solution.CleanDyn.CleanRealizes.mk_of_disjoint v rAct rScr hdisj U P h.toff_zero h.update_self
    fun Θ hΘ ↦ by
      rw [restrictAssertionToZeroAncilla_eq_restrictPred,
        restrictAssertionToZeroAncilla_eq_restrictPred]
      exact h.wp_eq Θ hΘ

/-- Bijective bit-assignment transformation on `N` wires with explicit forward and inverse maps. -/
structure BijectiveBitMap (N : ℕ) where
  fwd : BitAssignment N → BitAssignment N
  inv : BitAssignment N → BitAssignment N
  inv_fwd : Function.LeftInverse inv fwd
  fwd_inv : Function.RightInverse inv fwd

/-- Sequential composition `m1` followed by `m2` of bijective bit-assignment maps. -/
def BijectiveBitMap.compBitMap {N : ℕ} (m1 m2 : BijectiveBitMap N) :
    BijectiveBitMap N where
  fwd β := m2.fwd (m1.fwd β)
  inv β := m1.inv (m2.inv β)
  inv_fwd β := by dsimp only; rw [m2.inv_fwd (m1.fwd β), m1.inv_fwd β]
  fwd_inv β := by dsimp only; rw [m1.fwd_inv (m2.inv β), m2.fwd_inv β]

/-- Bijective bit-assignment map built from an involutive bit map `f`. -/
def BijectiveBitMap.ofInvolutive {N : ℕ} (f : BitAssignment N → BitAssignment N)
    (hf : Function.Involutive f) : BijectiveBitMap N where
  fwd := f
  inv := f
  inv_fwd := hf
  fwd_inv := hf

/-- Bijective bit-assignment map induced by a reversible `RevCompute` program `p`. -/
def BijectiveBitMap.ofRevCompute {N : ℕ} (p : GroupUnary.RevCompute N) :
    BijectiveBitMap N where
  fwd := p.fwdBits
  inv := p.invBits
  inv_fwd := p.invBits_fwdBits
  fwd_inv := p.fwdBits_invBits

/-- Basis-index permutation on `Fin (2 ^ N)` induced by `m`. -/
noncomputable def BijectiveBitMap.toPerm {N : ℕ} (m : BijectiveBitMap N) :
    Equiv.Perm (Fin (2 ^ N)) :=
  (basisBits N).trans
    ((Equiv.mk m.fwd m.inv m.inv_fwd m.fwd_inv).trans (basisBits N).symm)

/-- Permutation unitary on `2 ^ N` basis states induced by `m`. -/
noncomputable def BijectiveBitMap.toUnitary {N : ℕ} (m : BijectiveBitMap N) :
    Unitary (2 ^ N) :=
  Operator.permutationUnitary m.toPerm

theorem BijectiveBitMap.toPerm_symm_apply {N : ℕ} (m : BijectiveBitMap N)
    (β : BitAssignment N) :
    m.toPerm ((basisBits N).symm β) = (basisBits N).symm (m.fwd β) := by
  simp [BijectiveBitMap.toPerm]

theorem BijectiveBitMap.toUnitary_mulVec_ket {N : ℕ} (m : BijectiveBitMap N)
    (β : BitAssignment N) :
    m.toUnitary.1.mulVec (SelectSwapQROM.ket β) = SelectSwapQROM.ket (m.fwd β) := by
  change (Operator.permutationUnitary m.toPerm).1 *ᵥ Pi.single ((basisBits N).symm β) 1 =
    Pi.single ((basisBits N).symm (m.fwd β)) 1
  rw [Operator.permutationUnitary_mulVec_single, m.toPerm_symm_apply]

theorem BijectiveBitMap.toUnitary_seq {N : ℕ} (m1 m2 : BijectiveBitMap N) :
    m2.toUnitary * m1.toUnitary = (m1.compBitMap m2).toUnitary := by
  apply Subtype.ext; apply SelectSwapQROM.matrix_ext_ket; intro β
  change (m2.toUnitary.1 * m1.toUnitary.1).mulVec _ = (m1.compBitMap m2).toUnitary.1.mulVec _
  rw [← Matrix.mulVec_mulVec, m1.toUnitary_mulVec_ket, m2.toUnitary_mulVec_ket,
    (m1.compBitMap m2).toUnitary_mulVec_ket]
  rfl

theorem BijectiveBitMap.toUnitary_mul_predProj {N : ℕ} (m : BijectiveBitMap N)
    (S : BitAssignment N → Bool) :
    m.toUnitary.1 * GroupUnary.predProj S =
      GroupUnary.predProj (fun γ ↦ S (m.inv γ)) * m.toUnitary.1 :=
  ketPerm_mul_predProj m.toUnitary m.fwd m.toUnitary_mulVec_ket S (fun γ ↦ S (m.inv γ))
    fun β ↦ by rw [m.inv_fwd]

theorem BijectiveBitMap.toUnitary_ofRevCompute {N : ℕ} (p : GroupUnary.RevCompute N) :
    (BijectiveBitMap.ofRevCompute p).toUnitary = p.toCircuit.eval := by
  apply Subtype.ext; apply SelectSwapQROM.matrix_ext_ket; intro β
  rw [(BijectiveBitMap.ofRevCompute p).toUnitary_mulVec_ket,
    show SelectSwapQROM.ket β = GroupUnary.ket β from rfl, p.toCircuit_mulVec_ket]
  rfl

/-- Subspace `TransRealizes` specialization to the permutation unitary of `m`. -/
def BijectiveTransRealizes {Var : Type} [Fintype Var] [DecidableEq Var] {N : ℕ}
    (v : Var) (S : BitAssignment N → Bool) (m : BijectiveBitMap N)
    (P : DynamicCircuit Var N) : Prop :=
  TransRealizes v S (fun γ ↦ S (m.inv γ)) m.toUnitary P

theorem BijectiveTransRealizes.congr_fwd {Var : Type} [Fintype Var] [DecidableEq Var]
    {N : ℕ} {v : Var} {S : BitAssignment N → Bool} {m1 m2 : BijectiveBitMap N}
    {P : DynamicCircuit Var N}
    (hfwd : ∀ β, S β = true → m1.fwd β = m2.fwd β)
    (h : BijectiveTransRealizes v S m1 P) :
    BijectiveTransRealizes v S m2 P := by
  unfold BijectiveTransRealizes at *
  have hpost : (fun γ ↦ S (m1.inv γ)) = (fun γ ↦ S (m2.inv γ)) := by
    funext γ; rw [Bool.eq_iff_iff]; constructor
    · intro h1
      have heq := hfwd (m1.inv γ) h1; rw [m1.fwd_inv] at heq
      have hinv := congrArg m2.inv heq; rw [m2.inv_fwd] at hinv; rwa [← hinv] at h1
    · intro h2
      have heq := (hfwd (m2.inv γ) h2).symm; rw [m2.fwd_inv] at heq
      have hinv := congrArg m1.inv heq; rw [m1.inv_fwd] at hinv; rwa [← hinv] at h2
  have hmat : m1.toUnitary.1 * GroupUnary.predProj S =
      m2.toUnitary.1 * GroupUnary.predProj S := by
    apply SelectSwapQROM.matrix_ext_ket; intro β
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, predProj_mulVec_ket]
    by_cases hS : S β = true
    · simp only [hS, ↓reduceIte, m1.toUnitary_mulVec_ket, m2.toUnitary_mulVec_ket, hfwd β hS]
    · simp [hS]
  exact (h.congr_pred rfl hpost).congr_unitary (m2.toUnitary_mul_predProj S) hmat

theorem BijectiveTransRealizes.seqBijTrans {Var : Type} [Fintype Var] [DecidableEq Var]
    {N : ℕ} {v : Var} {S : BitAssignment N → Bool} {m1 m2 : BijectiveBitMap N}
    {P1 P2 : DynamicCircuit Var N}
    (h1 : BijectiveTransRealizes v S m1 P1)
    (h2 : BijectiveTransRealizes v (fun γ ↦ S (m1.inv γ)) m2 P2) :
    BijectiveTransRealizes v S (m1.compBitMap m2) (.seq P1 P2) := by
  unfold BijectiveTransRealizes at *
  have hSeq := h1.seq h2
  rwa [BijectiveBitMap.toUnitary_seq m1 m2] at hSeq

theorem BijectiveTransRealizes.to_transRealizes_revCompute
    {Var : Type} [Fintype Var] [DecidableEq Var] {N : ℕ}
    {v : Var} {S : BitAssignment N → Bool} {m : BijectiveBitMap N}
    {P : DynamicCircuit Var N} (p : GroupUnary.RevCompute N)
    (h : BijectiveTransRealizes v S m P)
    (hfwd : ∀ β, S β = true → m.fwd β = p.fwdBits β) :
    TransRealizes v S (fun γ ↦ S (p.invBits γ)) p.toCircuit.eval P := by
  have h' : BijectiveTransRealizes v S (BijectiveBitMap.ofRevCompute p) P := h.congr_fwd hfwd
  unfold BijectiveTransRealizes at h'
  rwa [BijectiveBitMap.toUnitary_ofRevCompute] at h'

/-- Run `cPre`, measure wire `q` into `v`, and conditionally run `cFixTrue` when `σ v ≠ 0`. -/
def measureZ1AndBranch {Var : Type} {n : ℕ} (v : Var) (q : Wire n)
    (cPre cFixTrue : Circuit n) : DynamicCircuit Var n :=
  .seq (.circuit cPre)
    (.seq (.measure v (QRegister.singleton q))
      (qcQIf (fun σ ↦ σ v) (.circuit cFixTrue) .identity))

theorem star_sqrtHalf_eq : star SelectSwapQROM.sqrtHalf = SelectSwapQROM.sqrtHalf := by
  unfold SelectSwapQROM.sqrtHalf
  exact Complex.conj_ofReal _

theorem conj_sqrtHalf_add_self {d : ℕ} (A : HermitianMat (Fin d) ℂ)
    (M : Matrix (Fin d) (Fin d) ℂ) :
    A.conj (SelectSwapQROM.sqrtHalf • M)ᴴ + A.conj (SelectSwapQROM.sqrtHalf • M)ᴴ =
      A.conj Mᴴ := by
  ext1
  simp only [HermitianMat.mat_add, conj_apply_mat, conjTranspose_conjTranspose,
    conjTranspose_smul, star_sqrtHalf_eq, Matrix.smul_mul, Matrix.mul_smul]
  match_scalars
  linear_combination (2 : ℂ) * SelectSwapQROM.sqrtHalf_mul_sqrtHalf

theorem wp_measureZ1AndBranch_apply_assertion {Var : Type} [Finite Var] [DecidableEq Var]
    {n : ℕ} (v : Var) (q : Wire n) (cPre cFixTrue : Circuit n)
    (Θ : QCAssertion Var (2 ^ n)) (σ : Store Var) :
    let P₀ := (QRegister.singleton q).basisOutcomeProjector 0
    let P₁ := (QRegister.singleton q).basisOutcomeProjector 1
    let L₀ := P₀ * cPre.eval.1
    let L₁ := cFixTrue.eval.1 * P₁ * cPre.eval.1
    (wp (measureZ1AndBranch v q cPre cFixTrue).compile Θ σ).1 =
      (Θ (Function.update σ v 0)).1.conj L₀ᴴ +
        (Θ (Function.update σ v 1)).1.conj L₁ᴴ := by
  cases nonempty_fintype Var
  intro P₀ P₁ L₀ L₁
  have hmeas_apply :
      (wp (.qSeq (QProg.measureRegister v (QRegister.singleton q))
          (qcQIf (fun σ'' ↦ σ'' v) cFixTrue.compile .skip)) Θ σ).1 =
        (Θ (Function.update σ v 0)).1.conj P₀ᴴ +
          ((Θ (Function.update σ v 1)).1.conj cFixTrue.eval.1ᴴ).conj P₁ᴴ := by
    have hsubst0 : σ.subst v 0 = Function.update σ v 0 := by
      funext y; simp [Store.subst, Function.update]
    have hsubst1 : σ.subst v 1 = Function.update σ v 1 := by
      funext y; simp [Store.subst, Function.update]
    simp only [wp_qSeq, wp_qIf, wp_skip, qc_wp_qMeasure', QProg.measureRegister,
      qc_wp_qMeasure_apply, qc_qMeasure_obs_map_coe,
      QCAssertion.subst_apply]
    change ∑ o : Fin 2, _ = _
    rw [Fin.sum_univ_two]
    simp [qc_qMeasure_outcome_herm_eq_conj, hsubst0, hsubst1,
      qcWpQAssign, qcQAssignObsMap, Observable.conj_coe, Unitary.coe_star,
      Matrix.star_eq_conjTranspose, QRegister.computationalBasisMeasurement_apply, P₀, P₁]
  change (wp cPre.compile
      (wp (.qSeq (QProg.measureRegister v (QRegister.singleton q))
        (qcQIf (fun σ'' ↦ σ'' v) cFixTrue.compile .skip)) Θ) σ).1 = _
  rw [DynamicCircuit.qc_wp_circuit_compile]
  simp only [qcWpQAssign, qcQAssignObsMap, Observable.conj_coe, Unitary.coe_star,
    Matrix.star_eq_conjTranspose]
  rw [hmeas_apply, map_add, conj_conj, conj_conj, conj_conj]
  dsimp only [L₀, L₁]
  simp only [Matrix.mul_assoc, conjTranspose_mul]

theorem BijectiveTransRealizes.of_measureZ1AndBranch
    {Var : Type} [Fintype Var] [DecidableEq Var] {n : ℕ}
    (v : Var) (q : Wire n) (cPre cFixTrue : Circuit n)
    (htoffPre : cPre.count .TOFF = 0) (htoffFix : cFixTrue.count .TOFF = 0)
    (S : BitAssignment n → Bool) (m : BijectiveBitMap n)
    (hL0 : ∀ β : BitAssignment n, S β = true →
      ((QRegister.singleton q).basisOutcomeProjector 0 * cPre.eval.1).mulVec
        (SelectSwapQROM.ket β) = SelectSwapQROM.sqrtHalf • SelectSwapQROM.ket (m.fwd β))
    (hL1 : ∀ β : BitAssignment n, S β = true →
      (cFixTrue.eval.1 * (QRegister.singleton q).basisOutcomeProjector 1 *
        cPre.eval.1).mulVec (SelectSwapQROM.ket β) =
          SelectSwapQROM.sqrtHalf • SelectSwapQROM.ket (m.fwd β)) :
    BijectiveTransRealizes v S m (measureZ1AndBranch v q cPre cFixTrue) where
  toff_zero := by
    simp [measureZ1AndBranch, DynamicCircuit.count, DynamicCircuit.identity, htoffPre, htoffFix]
  map_proj := m.toUnitary_mul_predProj S
  update_self Θ _ σ val := by
    apply Subtype.ext
    rw [wp_measureZ1AndBranch_apply_assertion, wp_measureZ1AndBranch_apply_assertion,
      Function.update_idem, Function.update_idem]
  wp_eq Θ hΘ := by
    let P₀ := (QRegister.singleton q).basisOutcomeProjector 0
    let P₁ := (QRegister.singleton q).basisOutcomeProjector 1
    let L₀ := P₀ * cPre.eval.1
    let L₁ := cFixTrue.eval.1 * P₁ * cPre.eval.1
    have hMat0 : L₀ * GroupUnary.predProj S =
        SelectSwapQROM.sqrtHalf • (m.toUnitary.1 * GroupUnary.predProj S) := by
      apply SelectSwapQROM.matrix_ext_ket; intro β
      rw [Matrix.smul_mulVec, ← Matrix.mulVec_mulVec (SelectSwapQROM.ket β) L₀,
        ← Matrix.mulVec_mulVec (SelectSwapQROM.ket β) m.toUnitary.1, predProj_mulVec_ket]
      by_cases hS : S β = true
      · rw [ite_eq_left hS, hL0 β hS, m.toUnitary_mulVec_ket]
      · rw [ite_eq_right hS, Matrix.mulVec_zero, Matrix.mulVec_zero, smul_zero]
    have hMat1 : L₁ * GroupUnary.predProj S =
        SelectSwapQROM.sqrtHalf • (m.toUnitary.1 * GroupUnary.predProj S) := by
      apply SelectSwapQROM.matrix_ext_ket; intro β
      rw [Matrix.smul_mulVec, ← Matrix.mulVec_mulVec (SelectSwapQROM.ket β) L₁,
        ← Matrix.mulVec_mulVec (SelectSwapQROM.ket β) m.toUnitary.1, predProj_mulVec_ket]
      by_cases hS : S β = true
      · rw [ite_eq_left hS, hL1 β hS, m.toUnitary_mulVec_ket]
      · rw [ite_eq_right hS, Matrix.mulVec_zero, Matrix.mulVec_zero, smul_zero]
    have hAdj0 : GroupUnary.predProj S * (P₀ * cPre.eval.1)ᴴ =
        (SelectSwapQROM.sqrtHalf • (m.toUnitary.1 * GroupUnary.predProj S))ᴴ := by
      have h := congrArg conjTranspose hMat0
      rwa [conjTranspose_mul, GroupUnary.predProj_conjTranspose] at h
    have hAdj1 : GroupUnary.predProj S * (cFixTrue.eval.1 * P₁ * cPre.eval.1)ᴴ =
        (SelectSwapQROM.sqrtHalf • (m.toUnitary.1 * GroupUnary.predProj S))ᴴ := by
      have h := congrArg conjTranspose hMat1
      rwa [conjTranspose_mul, GroupUnary.predProj_conjTranspose] at h
    have hAdjU : GroupUnary.predProj S * m.toUnitary.1ᴴ =
        (m.toUnitary.1 * GroupUnary.predProj S)ᴴ := by
      rw [conjTranspose_mul, GroupUnary.predProj_conjTranspose]
    funext σ; apply Subtype.ext
    simp only [GroupUnary.restrictPred_coe, wp_measureZ1AndBranch_apply_assertion,
      hΘ σ 0, hΘ σ 1, map_add, conj_conj,
      qcWpQAssign, qcQAssignObsMap, Observable.conj_coe, Unitary.coe_star,
      Matrix.star_eq_conjTranspose, hAdjU]
    rw [hAdj0, hAdj1]
    exact conj_sqrtHalf_add_self (Θ σ).1 (m.toUnitary.1 * GroupUnary.predProj S)

/-- `2-T` W-state pair splitter `ctrlH (a, b) ;; CNOT b a`. -/
def wSplitPair {n : ℕ} (a b : Wire n) (hab : a ≠ b) : Circuit n :=
  CoherentAlias.ctrlH.onRegister (QRegister.pair a b hab) ;;ᶜ Circuit.CNOT b a hab.symm

@[simp]
theorem wSplitPair_count_toff {n : ℕ} (a b : Wire n) (hab : a ≠ b) :
    (wSplitPair a b hab).count .TOFF = 0 := by
  simp [wSplitPair]

@[simp]
theorem wSplitPair_count_t {n : ℕ} (a b : Wire n) (hab : a ≠ b) :
    (wSplitPair a b hab).count .T = 2 := by
  simp [wSplitPair]

theorem ket_ctrlH_pair {n : ℕ} (a b : Wire n) (hab : a ≠ b)
    (β : BitAssignment n) :
    (CoherentAlias.ctrlH.onRegister (QRegister.pair a b hab)).eval.1.mulVec
      (SelectSwapQROM.ket β) =
      if β a = 1 then (Circuit.H b).eval.1.mulVec (SelectSwapQROM.ket β)
      else SelectSwapQROM.ket β := by
  have hev : (CoherentAlias.ctrlH.onRegister (QRegister.pair a b hab)).eval.1 =
      (QRegister.pair a b hab).embedMatrix
        (CoherentAlias.predCtrlMatrix (fun c : Fin (2 ^ 1) ↦ c.val == 1) Qubit.H.1) := by
    rw [Circuit.eval_onRegister, CoherentAlias.eval_ctrlH]; rfl
  have hp : ∀ x : ZMod 2,
      (((basisBits 1).symm (fun _ ↦ x) : Fin (2 ^ 1)).val == 1) = decide (x = 1) := by decide
  have hket : SelectSwapQROM.ket = CoherentAlias.ket (n := n) := rfl
  rw [hev]
  change ((QRegister.pair a b hab).embedMatrix _ *ᵥ CoherentAlias.ket β) = _
  rw [CoherentAlias.ket_embed_predCtrlMatrix (m := 1) (n := n) (QRegister.pair a b hab)
    (fun c : Fin (2 ^ 1) ↦ c.val == 1) Qubit.H.1 β]
  have hc0 : (fun i : Fin 1 ↦
      β (((QRegister.pair a b hab).compose (QRegister.block 0 1 (by omega))) i)) =
      fun _ ↦ β a := by
    funext i; fin_cases i; rfl
  have hl : (QRegister.pair a b hab) (Fin.last 1) = b := rfl
  rw [hc0, hp (β a), hl, ← hket]
  by_cases h1 : β a = 1
  · simp [h1]; rfl
  · simp [h1]

theorem ket_wSplitPair_zero_zero {n : ℕ} (a b : Wire n) (hab : a ≠ b)
    (β : BitAssignment n) (ha : β a = 0) (hb : β b = 0) :
    (wSplitPair a b hab).eval.1.mulVec (SelectSwapQROM.ket β) = SelectSwapQROM.ket β := by
  rw [wSplitPair, SelectSwapQROM.eval_seq_mulVec, ket_ctrlH_pair a b hab β, ha,
    ite_eq_right zero_ne_one, SelectSwapQROM.ket_CNOT, hb, add_zero, Function.update_eq_self]

theorem ket_wSplitPair_one_zero {n : ℕ} (a b : Wire n) (hab : a ≠ b)
    (β : BitAssignment n) (ha : β a = 1) (hb : β b = 0) :
    (wSplitPair a b hab).eval.1.mulVec (SelectSwapQROM.ket β) =
      SelectSwapQROM.sqrtHalf • SelectSwapQROM.ket β +
        SelectSwapQROM.sqrtHalf •
          SelectSwapQROM.ket (Function.update (Function.update β a 0) b 1) := by
  have hupd0 : Function.update β b 0 = β := by
    rw [← hb]; exact Function.update_eq_self b β
  rw [wSplitPair, SelectSwapQROM.eval_seq_mulVec, ket_ctrlH_pair a b hab β, ha,
    ite_eq_left rfl, SelectSwapQROM.ket_H, hb]
  simp only [SelectSwapQROM.bitSign, ↓reduceIte, one_smul, hupd0,
    Matrix.mulVec_add, Matrix.mulVec_smul, smul_add]
  have hc0 : (Circuit.CNOT b a hab.symm).eval.1.mulVec (SelectSwapQROM.ket β) =
      SelectSwapQROM.ket β := by
    rw [SelectSwapQROM.ket_CNOT, hb, add_zero, Function.update_eq_self]
  have hc1 : (Circuit.CNOT b a hab.symm).eval.1.mulVec
      (SelectSwapQROM.ket (Function.update β b 1)) =
      SelectSwapQROM.ket (Function.update (Function.update β a 0) b 1) := by
    rw [SelectSwapQROM.ket_CNOT, Function.update_of_ne hab, Function.update_self, ha,
      SelectSwapQROM.one_add_one_zmod2, Function.update_comm hab.symm 1 0 β]
  rw [hc0, hc1]

/-- `3`-CNOT (`0 T`, `0 TOFF`) swap gate between wires `a` and `b`. -/
def swap3Circ {n : ℕ} (a b : Wire n) (hab : a ≠ b) : Circuit n :=
  Circuit.CNOT a b hab ;;ᶜ Circuit.CNOT b a hab.symm ;;ᶜ Circuit.CNOT a b hab

@[simp]
theorem swap3Circ_count_toff {n : ℕ} (a b : Wire n) (hab : a ≠ b) :
    (swap3Circ a b hab).count .TOFF = 0 := by simp [swap3Circ]

@[simp]
theorem swap3Circ_count_t {n : ℕ} (a b : Wire n) (hab : a ≠ b) :
    (swap3Circ a b hab).count .T = 0 := by simp [swap3Circ]

theorem ket_swap3Circ {n : ℕ} (a b : Wire n) (hab : a ≠ b) (β : BitAssignment n) :
    (swap3Circ a b hab).eval.1.mulVec (SelectSwapQROM.ket β) =
      SelectSwapQROM.ket (Function.update (Function.update β a (β b)) b (β a)) := by
  rw [swap3Circ, SelectSwapQROM.eval_seq_mulVec, SelectSwapQROM.eval_seq_mulVec,
    SelectSwapQROM.ket_CNOT, SelectSwapQROM.ket_CNOT, SelectSwapQROM.ket_CNOT]
  congr 1; funext u
  by_cases hua : u = a
  · subst hua
    simp only [Function.update_of_ne hab, Function.update_of_ne hab.symm, Function.update_self]
    rcases SelectSwapQROM.bit_cases (β u) with h1 | h1 <;>
      rcases SelectSwapQROM.bit_cases (β b) with h2 | h2 <;> simp_all
  · by_cases hub : u = b
    · subst hub
      simp only [Function.update_self, Function.update_of_ne hab, Function.update_of_ne hab.symm]
      rcases SelectSwapQROM.bit_cases (β a) with h1 | h1 <;>
        rcases SelectSwapQROM.bit_cases (β u) with h2 | h2 <;> simp_all
    · simp [Function.update_of_ne hua, Function.update_of_ne hub]

/-- Sequential composition of `R` circuits indexed by `Fin R`. -/
def wSeqFin {n : ℕ} : (R : ℕ) → (Fin R → Circuit n) → Circuit n
  | 0, _ => .identity
  | R + 1, cs => cs 0 ;;ᶜ wSeqFin R (fun i ↦ cs i.succ)

theorem wSeqFin_count_eq_zero {n a : ℕ} (g : PrimitiveGate a) :
    ∀ (R : ℕ) (cs : Fin R → Circuit n),
      (∀ i, (cs i).count g = 0) → (wSeqFin R cs).count g = 0
  | 0, _, _ => rfl
  | R + 1, cs, h0 => by
      simp [wSeqFin, h0 0, wSeqFin_count_eq_zero g R (fun i ↦ cs i.succ) (fun i ↦ h0 i.succ)]

theorem wSeqFin_count_const {n a : ℕ} (g : PrimitiveGate a) (c : ℕ) :
    ∀ (R : ℕ) (cs : Fin R → Circuit n),
      (∀ i, (cs i).count g = c) → (wSeqFin R cs).count g = c * R
  | 0, _, _ => by simp [wSeqFin]
  | R + 1, cs, hc => by
      simp only [wSeqFin, Circuit.count_seq, hc 0,
        wSeqFin_count_const g c R (fun i ↦ cs i.succ) (fun i ↦ hc i.succ)]
      ring

theorem ket_wSplitSeq_all_zero {n : ℕ} :
    ∀ (R : ℕ) (a b : Fin R → Wire n) (hab : ∀ i, a i ≠ b i) (β : BitAssignment n),
      (∀ i, β (a i) = 0) → (∀ i, β (b i) = 0) →
      (wSeqFin R (fun i ↦ wSplitPair (a i) (b i) (hab i))).eval.1.mulVec
        (SelectSwapQROM.ket β) = SelectSwapQROM.ket β
  | 0, _, _, _, β, _, _ => Matrix.one_mulVec (SelectSwapQROM.ket β)
  | R + 1, a, b, hab, β, ha, hb => by
      rw [wSeqFin, SelectSwapQROM.eval_seq_mulVec,
        ket_wSplitPair_zero_zero (a 0) (b 0) (hab 0) β (ha 0) (hb 0)]
      exact ket_wSplitSeq_all_zero R (fun i ↦ a i.succ) (fun i ↦ b i.succ)
        (fun i ↦ hab i.succ) β (fun i ↦ ha i.succ) (fun i ↦ hb i.succ)

theorem ket_wSplitSeq_oneHot {n : ℕ} :
    ∀ (R : ℕ) (a b : Fin R → Wire n)
      (_ha_inj : Function.Injective a) (_hb_inj : Function.Injective b)
      (hab_ne : ∀ i j, a i ≠ b j)
      (β : BitAssignment n) (iStar : Fin R),
      (∀ i, β (b i) = 0) →
      β (a iStar) = 1 →
      (∀ i, i ≠ iStar → β (a i) = 0) →
      (wSeqFin R (fun i ↦ wSplitPair (a i) (b i) (hab_ne i i))).eval.1.mulVec
        (SelectSwapQROM.ket β) =
        SelectSwapQROM.sqrtHalf • SelectSwapQROM.ket β +
          SelectSwapQROM.sqrtHalf •
            SelectSwapQROM.ket (Function.update (Function.update β (a iStar) 0) (b iStar) 1)
  | 0, _, _, _, _, _, _, iStar, _, _, _ => Fin.elim0 iStar
  | R + 1, a, b, ha_inj, hb_inj, hab_ne, β, iStar, hb0, ha1, ha0 => by
      rw [wSeqFin, SelectSwapQROM.eval_seq_mulVec]
      cases iStar using Fin.cases with
      | zero =>
          rw [ket_wSplitPair_one_zero (a 0) (b 0) (hab_ne 0 0) β ha1 (hb0 0),
            Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
          have hz_stay := ket_wSplitSeq_all_zero R (fun i ↦ a i.succ) (fun i ↦ b i.succ)
            (fun i ↦ hab_ne i.succ i.succ) β
            (fun i ↦ ha0 i.succ (Fin.succ_ne_zero i)) (fun i ↦ hb0 i.succ)
          let βm := Function.update (Function.update β (a 0) 0) (b 0) 1
          have hz_move := ket_wSplitSeq_all_zero R (fun i ↦ a i.succ) (fun i ↦ b i.succ)
            (fun i ↦ hab_ne i.succ i.succ) βm
            (fun i ↦ by
              dsimp only [βm]
              rw [Function.update_of_ne (hab_ne i.succ 0),
                Function.update_of_ne (ha_inj.ne (Fin.succ_ne_zero i))]
              exact ha0 i.succ (Fin.succ_ne_zero i))
            (fun i ↦ by
              dsimp only [βm]
              rw [Function.update_of_ne (hb_inj.ne (Fin.succ_ne_zero i)),
                Function.update_of_ne (hab_ne 0 i.succ).symm]
              exact hb0 i.succ)
          rw [hz_stay, hz_move]
      | succ k =>
          rw [ket_wSplitPair_zero_zero (a 0) (b 0) (hab_ne 0 0) β
            (ha0 0 (Fin.succ_ne_zero k).symm) (hb0 0)]
          exact ket_wSplitSeq_oneHot R (fun i ↦ a i.succ) (fun i ↦ b i.succ)
            (ha_inj.comp (Fin.succ_injective R)) (hb_inj.comp (Fin.succ_injective R))
            (fun i j ↦ hab_ne i.succ j.succ) β k
            (fun i ↦ hb0 i.succ) ha1
            (fun i hik ↦ ha0 i.succ (fun he ↦ hik (Fin.succ_inj.mp he)))

theorem ket_cnotToTargetSeq {n : ℕ} :
    ∀ (R : ℕ) (src : Fin R → Wire n) (tgt : Wire n) (hne : ∀ i, src i ≠ tgt)
      (β : BitAssignment n),
      (wSeqFin R (fun i ↦ Circuit.CNOT (src i) tgt (hne i))).eval.1.mulVec
        (SelectSwapQROM.ket β) =
        SelectSwapQROM.ket (Function.update β tgt (β tgt + ∑ i : Fin R, β (src i)))
  | 0, _, _, _, β => by
      simp only [wSeqFin, Finset.univ_eq_empty, Finset.sum_empty, add_zero, Function.update_eq_self]
      exact Matrix.one_mulVec (SelectSwapQROM.ket β)
  | R + 1, src, tgt, hne, β => by
      rw [wSeqFin, SelectSwapQROM.eval_seq_mulVec, SelectSwapQROM.ket_CNOT]
      let β₁ := Function.update β tgt (β tgt + β (src 0))
      rw [ket_cnotToTargetSeq R (fun i ↦ src i.succ) tgt (fun i ↦ hne i.succ) β₁]
      congr 1
      have hsum : (∑ i : Fin R, β₁ (src i.succ)) = ∑ i : Fin R, β (src i.succ) :=
        Finset.sum_congr rfl fun i _ ↦ Function.update_of_ne (hne i.succ) _ _
      dsimp only [β₁]
      rw [Function.update_self, hsum, Function.update_idem, add_assoc, Fin.sum_univ_succ]

theorem ket_swap3Seq_all_zero {n : ℕ} :
    ∀ (R : ℕ) (a b : Fin R → Wire n) (hab : ∀ i, a i ≠ b i) (β : BitAssignment n),
      (∀ i, β (a i) = 0) → (∀ i, β (b i) = 0) →
      (wSeqFin R (fun i ↦ swap3Circ (a i) (b i) (hab i))).eval.1.mulVec
        (SelectSwapQROM.ket β) = SelectSwapQROM.ket β
  | 0, _, _, _, β, _, _ => Matrix.one_mulVec (SelectSwapQROM.ket β)
  | R + 1, a, b, hab, β, ha, hb => by
      rw [wSeqFin, SelectSwapQROM.eval_seq_mulVec, ket_swap3Circ, ha 0, hb 0]
      have hself : Function.update (Function.update β (a 0) 0) (b 0) 0 = β := by
        funext u
        by_cases h1 : u = b 0
        · subst h1; simp [hb 0]
        · by_cases h2 : u = a 0
          · subst h2; simp [Function.update_of_ne h1, ha 0]
          · simp [Function.update_of_ne h1, Function.update_of_ne h2]
      rw [hself]
      exact ket_swap3Seq_all_zero R (fun i ↦ a i.succ) (fun i ↦ b i.succ)
        (fun i ↦ hab i.succ) β (fun i ↦ ha i.succ) (fun i ↦ hb i.succ)

theorem ket_swap3Seq_single {n : ℕ} :
    ∀ (R : ℕ) (a b : Fin R → Wire n)
      (_ha_inj : Function.Injective a) (_hb_inj : Function.Injective b)
      (hab_ne : ∀ i j, a i ≠ b j)
      (β : BitAssignment n) (iStar : Fin R),
      (∀ i, i ≠ iStar → β (a i) = 0) →
      (∀ i, i ≠ iStar → β (b i) = 0) →
      (wSeqFin R (fun i ↦ swap3Circ (a i) (b i) (hab_ne i i))).eval.1.mulVec
        (SelectSwapQROM.ket β) =
        SelectSwapQROM.ket
          (Function.update (Function.update β (a iStar) (β (b iStar))) (b iStar) (β (a iStar)))
  | 0, _, _, _, _, _, _, iStar, _, _ => Fin.elim0 iStar
  | R + 1, a, b, ha_inj, hb_inj, hab_ne, β, iStar, ha0, hb0 => by
      rw [wSeqFin, SelectSwapQROM.eval_seq_mulVec]
      cases iStar using Fin.cases with
      | zero =>
          rw [ket_swap3Circ]
          let β' := Function.update (Function.update β (a 0) (β (b 0))) (b 0) (β (a 0))
          exact ket_swap3Seq_all_zero R (fun i ↦ a i.succ) (fun i ↦ b i.succ)
            (fun i ↦ hab_ne i.succ i.succ) β'
            (fun i ↦ by
              dsimp only [β']
              rw [Function.update_of_ne (hab_ne i.succ 0),
                Function.update_of_ne (ha_inj.ne (Fin.succ_ne_zero i))]
              exact ha0 i.succ (Fin.succ_ne_zero i))
            (fun i ↦ by
              dsimp only [β']
              rw [Function.update_of_ne (hb_inj.ne (Fin.succ_ne_zero i)),
                Function.update_of_ne (hab_ne 0 i.succ).symm]
              exact hb0 i.succ (Fin.succ_ne_zero i))
      | succ k =>
          rw [ket_swap3Circ, ha0 0 (Fin.succ_ne_zero k).symm, hb0 0 (Fin.succ_ne_zero k).symm]
          have hself : Function.update (Function.update β (a 0) 0) (b 0) 0 = β := by
            funext u
            by_cases h1 : u = b 0
            · subst h1; simp [hb0 0 (Fin.succ_ne_zero k).symm]
            · by_cases h2 : u = a 0
              · subst h2; simp [Function.update_of_ne h1, ha0 0 (Fin.succ_ne_zero k).symm]
              · simp [Function.update_of_ne h1, Function.update_of_ne h2]
          rw [hself]
          exact ket_swap3Seq_single R (fun i ↦ a i.succ) (fun i ↦ b i.succ)
            (ha_inj.comp (Fin.succ_injective R)) (hb_inj.comp (Fin.succ_injective R))
            (fun i j ↦ hab_ne i.succ j.succ) β k
            (fun i hik ↦ ha0 i.succ (fun he ↦ hik (Fin.succ_inj.mp he)))
            (fun i hik ↦ hb0 i.succ (fun he ↦ hik (Fin.succ_inj.mp he)))

/-- Pairwise disjointness of `ctrl`, `w0`, and `w1`. -/
structure WPairDisj {n : ℕ} (R : ℕ) (ctrl : Wire n) (w0 w1 : Fin R → Wire n) : Prop where
  /-- Injectivity of `w0`. -/
  w0_inj : Function.Injective w0
  /-- Injectivity of `w1`. -/
  w1_inj : Function.Injective w1
  /-- Disjointness between `w0` and `w1`. -/
  w01_ne : ∀ i j, w0 i ≠ w1 j
  /-- Disjointness between `ctrl` and `w0`. -/
  ctrl_w0 : ∀ i, ctrl ≠ w0 i
  /-- Disjointness between `ctrl` and `w1`. -/
  ctrl_w1 : ∀ i, ctrl ≠ w1 i

/-- Pairwise disjointness of `ctrl`, `w0`, `w1`, and `qEnc`. -/
structure WSplitValid {n : ℕ} (R : ℕ) (ctrl : Wire n) (w0 w1 : Fin R → Wire n)
    (qEnc : Wire n) : Prop extends WPairDisj R ctrl w0 w1 where
  /-- Disjointness between `qEnc` and `ctrl`. -/
  q_ctrl : qEnc ≠ ctrl
  /-- Disjointness between `qEnc` and `w0`. -/
  q_w0 : ∀ i, qEnc ≠ w0 i
  /-- Disjointness between `qEnc` and `w1`. -/
  q_w1 : ∀ i, qEnc ≠ w1 i

/-- Classical controlled-swap bit map on `R` wire pairs `(w0 i, w1 i)` controlled by `ctrl`. -/
noncomputable def cswapRangeBits {n : ℕ} (R : ℕ) (ctrl : Wire n) (w0 w1 : Fin R → Wire n)
    (γ : BitAssignment n) : BitAssignment n :=
  if γ ctrl = 1 then
    fun w ↦
      if h0 : ∃ i : Fin R, w = w0 i then γ (w1 h0.choose)
      else if h1 : ∃ i : Fin R, w = w1 i then γ (w0 h1.choose)
      else γ w
  else γ

theorem cswapRangeBits_w0 {n R : ℕ} {ctrl : Wire n} {w0 w1 : Fin R → Wire n}
    (hd : WPairDisj R ctrl w0 w1) (γ : BitAssignment n) (i : Fin R) :
    cswapRangeBits R ctrl w0 w1 γ (w0 i) = if γ ctrl = 1 then γ (w1 i) else γ (w0 i) := by
  dsimp only [cswapRangeBits]
  by_cases hc : γ ctrl = 1
  · rw [ite_eq_left hc, ite_eq_left hc]
    have h0 : ∃ k : Fin R, w0 i = w0 k := ⟨i, rfl⟩
    rw [dite_eq_left h0]
    exact congrArg (fun k ↦ γ (w1 k)) (hd.w0_inj h0.choose_spec).symm
  · rw [ite_eq_right hc, ite_eq_right hc]

theorem cswapRangeBits_w1 {n R : ℕ} {ctrl : Wire n} {w0 w1 : Fin R → Wire n}
    (hd : WPairDisj R ctrl w0 w1) (γ : BitAssignment n) (i : Fin R) :
    cswapRangeBits R ctrl w0 w1 γ (w1 i) = if γ ctrl = 1 then γ (w0 i) else γ (w1 i) := by
  dsimp only [cswapRangeBits]
  by_cases hc : γ ctrl = 1
  · rw [ite_eq_left hc, ite_eq_left hc]
    have hn0 : ¬ ∃ k : Fin R, w1 i = w0 k := fun ⟨k, hk⟩ ↦ hd.w01_ne k i hk.symm
    have h1 : ∃ k : Fin R, w1 i = w1 k := ⟨i, rfl⟩
    rw [dite_eq_right hn0, dite_eq_left h1]
    exact congrArg (fun k ↦ γ (w0 k)) (hd.w1_inj h1.choose_spec).symm
  · rw [ite_eq_right hc, ite_eq_right hc]

theorem cswapRangeBits_other {n R : ℕ} {ctrl : Wire n} {w0 w1 : Fin R → Wire n}
    (γ : BitAssignment n) {w : Wire n}
    (hw0 : ∀ i, w ≠ w0 i) (hw1 : ∀ i, w ≠ w1 i) :
    cswapRangeBits R ctrl w0 w1 γ w = γ w := by
  dsimp only [cswapRangeBits]
  by_cases hc : γ ctrl = 1
  · rw [ite_eq_left hc, dite_eq_right (fun ⟨i, hi⟩ ↦ hw0 i hi),
      dite_eq_right (fun ⟨i, hi⟩ ↦ hw1 i hi)]
  · rw [ite_eq_right hc]

theorem cswapRangeBits_involutive {n R : ℕ} {ctrl : Wire n} {w0 w1 : Fin R → Wire n}
    (hd : WPairDisj R ctrl w0 w1) :
    Function.Involutive (cswapRangeBits R ctrl w0 w1) := by
  intro γ
  let γ' := cswapRangeBits R ctrl w0 w1 γ
  have hctrl : γ' ctrl = γ ctrl := cswapRangeBits_other γ hd.ctrl_w0 hd.ctrl_w1
  funext w
  by_cases h0 : ∃ i : Fin R, w = w0 i
  · obtain ⟨i, rfl⟩ := h0
    change cswapRangeBits R ctrl w0 w1 γ' (w0 i) = γ (w0 i)
    rw [cswapRangeBits_w0 hd γ' i, hctrl]
    dsimp only [γ']
    rw [cswapRangeBits_w0 hd γ i, cswapRangeBits_w1 hd γ i]
    split_ifs <;> rfl
  · by_cases h1 : ∃ i : Fin R, w = w1 i
    · obtain ⟨i, rfl⟩ := h1
      change cswapRangeBits R ctrl w0 w1 γ' (w1 i) = γ (w1 i)
      rw [cswapRangeBits_w1 hd γ' i, hctrl]
      dsimp only [γ']
      rw [cswapRangeBits_w0 hd γ i, cswapRangeBits_w1 hd γ i]
      split_ifs <;> rfl
    · have hw0 : ∀ i, w ≠ w0 i := fun i he ↦ h0 ⟨i, he⟩
      have hw1 : ∀ i, w ≠ w1 i := fun i he ↦ h1 ⟨i, he⟩
      exact (cswapRangeBits_other γ' hw0 hw1).trans (cswapRangeBits_other γ hw0 hw1)

/-- Precondition for deterministic W-state range expansion `dWExpandDet1`. -/
def InvWSplitDet {n : ℕ} (R : ℕ) (w0 w1 : Fin R → Wire n) (qEnc : Wire n)
    (γ : BitAssignment n) : Prop :=
  γ qEnc = 0 ∧ (∀ i : Fin R, γ (w1 i) = 0) ∧
    ∃ iStar : Fin R, γ (w0 iStar) = 1 ∧ ∀ i : Fin R, i ≠ iStar → γ (w0 i) = 0

/-- `2 * R`-`T` (`0 TOFF`) deterministic W-state controlled range swap on `R` wire pairs. -/
def dWExpandDet1 {Var : Type} {n : ℕ} (v : Var) (R : ℕ) (ctrl : Wire n)
    (w0 w1 : Fin R → Wire n) (qEnc : Wire n)
    (hv : WSplitValid R ctrl w0 w1 qEnc) : DynamicCircuit Var n :=
  let cPre : Circuit n :=
    wSeqFin R (fun i ↦ wSplitPair (w0 i) (w1 i) (hv.w01_ne i i)) ;;ᶜ
      wSeqFin R (fun i ↦ Circuit.CNOT (w1 i) qEnc (hv.q_w1 i).symm) ;;ᶜ
      Circuit.CNOT ctrl qEnc hv.q_ctrl.symm
  let cFixTrue : Circuit n :=
    Circuit.X qEnc ;;ᶜ
      wSeqFin R (fun i ↦ swap3Circ (w0 i) (w1 i) (hv.w01_ne i i))
  measureZ1AndBranch v qEnc cPre cFixTrue

@[simp]
theorem dWExpandDet1_count_toff {Var : Type} {n : ℕ} (v : Var) (R : ℕ) (ctrl : Wire n)
    (w0 w1 : Fin R → Wire n) (qEnc : Wire n)
    (hv : WSplitValid R ctrl w0 w1 qEnc) :
    (dWExpandDet1 v R ctrl w0 w1 qEnc hv).count .TOFF = 0 := by
  dsimp only [dWExpandDet1, measureZ1AndBranch, DynamicCircuit.count, DynamicCircuit.identity]
  have h1 := wSeqFin_count_eq_zero .TOFF R
    (fun i ↦ wSplitPair (w0 i) (w1 i) (hv.w01_ne i i))
    (fun i ↦ wSplitPair_count_toff (w0 i) (w1 i) _)
  have h2 := wSeqFin_count_eq_zero .TOFF R
    (fun i ↦ Circuit.CNOT (w1 i) qEnc (hv.q_w1 i).symm) (fun _ ↦ rfl)
  have h3 := wSeqFin_count_eq_zero .TOFF R
    (fun i ↦ swap3Circ (w0 i) (w1 i) (hv.w01_ne i i))
    (fun i ↦ swap3Circ_count_toff (w0 i) (w1 i) _)
  simp [Circuit.count_seq, h1, h2, h3]

@[simp]
theorem dWExpandDet1_count_t {Var : Type} {n : ℕ} (v : Var) (R : ℕ) (ctrl : Wire n)
    (w0 w1 : Fin R → Wire n) (qEnc : Wire n)
    (hv : WSplitValid R ctrl w0 w1 qEnc) :
    (dWExpandDet1 v R ctrl w0 w1 qEnc hv).count .T = 2 * R := by
  dsimp only [dWExpandDet1, measureZ1AndBranch, DynamicCircuit.count, DynamicCircuit.identity]
  have h1 := wSeqFin_count_const .T 2 R
    (fun i ↦ wSplitPair (w0 i) (w1 i) (hv.w01_ne i i))
    (fun i ↦ wSplitPair_count_t (w0 i) (w1 i) _)
  have h2 := wSeqFin_count_eq_zero .T R
    (fun i ↦ Circuit.CNOT (w1 i) qEnc (hv.q_w1 i).symm) (fun _ ↦ rfl)
  have h3 := wSeqFin_count_eq_zero .T R
    (fun i ↦ swap3Circ (w0 i) (w1 i) (hv.w01_ne i i))
    (fun i ↦ swap3Circ_count_t (w0 i) (w1 i) _)
  simp [Circuit.count_seq, h1, h2, h3]

theorem dWExpandDet1_bijectiveTransRealizes {Var : Type} [Fintype Var] [DecidableEq Var]
    {n : ℕ} (v : Var) (R : ℕ) (ctrl : Wire n) (w0 w1 : Fin R → Wire n) (qEnc : Wire n)
    (hv : WSplitValid R ctrl w0 w1 qEnc)
    (S : BitAssignment n → Bool)
    (hInv : ∀ β : BitAssignment n, S β = true → InvWSplitDet R w0 w1 qEnc β) :
    BijectiveTransRealizes v S
      (BijectiveBitMap.ofInvolutive (cswapRangeBits R ctrl w0 w1)
        (cswapRangeBits_involutive hv.toWPairDisj))
      (dWExpandDet1 v R ctrl w0 w1 qEnc hv) := by
  let cPre : Circuit n :=
    wSeqFin R (fun i ↦ wSplitPair (w0 i) (w1 i) (hv.w01_ne i i)) ;;ᶜ
      wSeqFin R (fun i ↦ Circuit.CNOT (w1 i) qEnc (hv.q_w1 i).symm) ;;ᶜ
      Circuit.CNOT ctrl qEnc hv.q_ctrl.symm
  let cFixTrue : Circuit n :=
    Circuit.X qEnc ;;ᶜ
      wSeqFin R (fun i ↦ swap3Circ (w0 i) (w1 i) (hv.w01_ne i i))
  have htoffPre : cPre.count .TOFF = 0 := by
    have h1 := wSeqFin_count_eq_zero .TOFF R
      (fun i ↦ wSplitPair (w0 i) (w1 i) (hv.w01_ne i i))
      (fun i ↦ wSplitPair_count_toff (w0 i) (w1 i) _)
    have h2 := wSeqFin_count_eq_zero .TOFF R
      (fun i ↦ Circuit.CNOT (w1 i) qEnc (hv.q_w1 i).symm) (fun _ ↦ rfl)
    simp [cPre, Circuit.count_seq, h1, h2]
  have htoffFix : cFixTrue.count .TOFF = 0 := by
    have h3 := wSeqFin_count_eq_zero .TOFF R
      (fun i ↦ swap3Circ (w0 i) (w1 i) (hv.w01_ne i i))
      (fun i ↦ swap3Circ_count_toff (w0 i) (w1 i) _)
    simp [cFixTrue, Circuit.count_seq, h3]
  have hBranch (β : BitAssignment n) (hS : S β = true) :
      ((QRegister.singleton qEnc).basisOutcomeProjector 0 * cPre.eval.1).mulVec
          (SelectSwapQROM.ket β) =
        SelectSwapQROM.sqrtHalf • SelectSwapQROM.ket (cswapRangeBits R ctrl w0 w1 β) ∧
      (cFixTrue.eval.1 * (QRegister.singleton qEnc).basisOutcomeProjector 1 *
        cPre.eval.1).mulVec (SelectSwapQROM.ket β) =
        SelectSwapQROM.sqrtHalf • SelectSwapQROM.ket (cswapRangeBits R ctrl w0 w1 β) := by
    obtain ⟨hq0, hw1_0, iStar, hw0_1, hw0_0⟩ := hInv β hS
    let βm := Function.update (Function.update β (w0 iStar) 0) (w1 iStar) 1
    have hcPre : cPre.eval.1.mulVec (SelectSwapQROM.ket β) =
        SelectSwapQROM.sqrtHalf • SelectSwapQROM.ket (Function.update β qEnc (β ctrl)) +
          SelectSwapQROM.sqrtHalf •
            SelectSwapQROM.ket (Function.update βm qEnc (1 + β ctrl)) := by
      dsimp only [cPre]
      rw [SelectSwapQROM.eval_seq_mulVec, SelectSwapQROM.eval_seq_mulVec,
        ket_wSplitSeq_oneHot R w0 w1 hv.w0_inj hv.w1_inj hv.w01_ne β iStar hw1_0 hw0_1 hw0_0,
        Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
        ket_cnotToTargetSeq R w1 qEnc _ β,
        ket_cnotToTargetSeq R w1 qEnc _ βm,
        Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
        SelectSwapQROM.ket_CNOT, SelectSwapQROM.ket_CNOT]
      have hsum_stay : (∑ i : Fin R, β (w1 i)) = 0 :=
        Finset.sum_eq_zero fun i _ ↦ hw1_0 i
      have hsum_move : (∑ i : Fin R, βm (w1 i)) = 1 := by
        rw [Finset.sum_eq_single iStar]
        · dsimp only [βm]; exact Function.update_self _ _ _
        · intro i _ hne
          dsimp only [βm]
          rw [Function.update_of_ne (hv.w1_inj.ne hne),
            Function.update_of_ne (hv.w01_ne iStar i).symm]
          exact hw1_0 i
        · intro habs; exact absurd (Finset.mem_univ iStar) habs
      have hq_βm : βm qEnc = 0 := by
        dsimp only [βm]
        rw [Function.update_of_ne (hv.q_w1 iStar), Function.update_of_ne (hv.q_w0 iStar)]
        exact hq0
      have hc_βm : βm ctrl = β ctrl := by
        dsimp only [βm]
        rw [Function.update_of_ne (hv.ctrl_w1 iStar), Function.update_of_ne (hv.ctrl_w0 iStar)]
      rw [hq0, hsum_stay, add_zero, hq_βm, hsum_move, zero_add,
        Function.update_self, Function.update_of_ne hv.q_ctrl.symm,
        Function.update_idem, zero_add,
        Function.update_self, Function.update_of_ne hv.q_ctrl.symm,
        hc_βm, Function.update_idem]
    have hTarget : SelectSwapQROM.ket (cswapRangeBits R ctrl w0 w1 β) =
        if β ctrl = 0 then SelectSwapQROM.ket β else SelectSwapQROM.ket βm := by
      rcases SelectSwapQROM.bit_cases (β ctrl) with hc0 | hc1
      · simp only [hc0, ↓reduceIte]
        congr 1; funext u; dsimp only [cswapRangeBits]; simp [hc0]
      · simp only [hc1, one_ne_zero, ↓reduceIte]
        congr 1; funext u
        by_cases hw_a : ∃ i : Fin R, u = w0 i
        · obtain ⟨i, rfl⟩ := hw_a
          rw [cswapRangeBits_w0 hv.toWPairDisj _ i, hc1, ite_eq_left rfl, hw1_0 i]
          dsimp only [βm]; rw [Function.update_of_ne (hv.w01_ne i iStar)]
          by_cases hi : i = iStar
          · subst hi; rw [Function.update_self]
          · rw [Function.update_of_ne (hv.w0_inj.ne hi), hw0_0 i hi]
        · by_cases hw_b : ∃ i : Fin R, u = w1 i
          · obtain ⟨i, rfl⟩ := hw_b
            rw [cswapRangeBits_w1 hv.toWPairDisj _ i, hc1, ite_eq_left rfl]
            dsimp only [βm]
            by_cases hi : i = iStar
            · subst hi; rw [Function.update_self]; exact hw0_1
            · rw [Function.update_of_ne (hv.w1_inj.ne hi),
                Function.update_of_ne (hv.w01_ne iStar i).symm, hw0_0 i hi, hw1_0 i]
          · rw [cswapRangeBits_other _ (fun i he ↦ hw_a ⟨i, he⟩) (fun i he ↦ hw_b ⟨i, he⟩)]
            dsimp only [βm]
            rw [Function.update_of_ne (fun he ↦ hw_b ⟨iStar, he⟩),
              Function.update_of_ne (fun he ↦ hw_a ⟨iStar, he⟩)]
    have hq_βm : βm qEnc = 0 := by
      dsimp only [βm]
      rw [Function.update_of_ne (hv.q_w1 iStar), Function.update_of_ne (hv.q_w0 iStar)]
      exact hq0
    have hSwap_β : (wSeqFin R (fun i ↦ swap3Circ (w0 i) (w1 i)
        (hv.w01_ne i i))).eval.1.mulVec (SelectSwapQROM.ket β) = SelectSwapQROM.ket βm := by
      rw [ket_swap3Seq_single R w0 w1 hv.w0_inj hv.w1_inj hv.w01_ne
        β iStar hw0_0 (fun i _ ↦ hw1_0 i)]
      dsimp only [βm]; rw [hw1_0 iStar, hw0_1]
    have hSwap_βm : (wSeqFin R (fun i ↦ swap3Circ (w0 i) (w1 i)
        (hv.w01_ne i i))).eval.1.mulVec (SelectSwapQROM.ket βm) = SelectSwapQROM.ket β := by
      rw [ket_swap3Seq_single R w0 w1 hv.w0_inj hv.w1_inj hv.w01_ne βm iStar
        (fun i hi ↦ by
          dsimp only [βm]
          rw [Function.update_of_ne (hv.w01_ne i iStar),
            Function.update_of_ne (hv.w0_inj.ne hi)]
          exact hw0_0 i hi)
        (fun i hi ↦ by
          dsimp only [βm]
          rw [Function.update_of_ne (hv.w1_inj.ne hi),
            Function.update_of_ne (hv.w01_ne iStar i).symm]
          exact hw1_0 i)]
      congr 1; funext u; dsimp only [βm]
      by_cases hua : u = w0 iStar
      · subst hua
        rw [Function.update_of_ne (hv.w01_ne iStar iStar),
          Function.update_self, Function.update_self, hw0_1]
      · by_cases hub : u = w1 iStar
        · subst hub
          rw [Function.update_self, Function.update_of_ne (hv.w01_ne iStar iStar),
            Function.update_self, hw1_0 iStar]
        · simp [Function.update_of_ne hua, Function.update_of_ne hub]
    have h11 : (1 : ZMod 2) + 1 = 0 := rfl
    have h1ne0 : (1 : ZMod 2) ≠ 0 := one_ne_zero
    have h0ne1 : (0 : ZMod 2) ≠ 1 := zero_ne_one
    constructor
    · rw [← Matrix.mulVec_mulVec, hcPre, hTarget, Matrix.mulVec_add,
        Matrix.mulVec_smul, Matrix.mulVec_smul,
        SelectSwapQROM.singleton_projector_zero_mulVec_ket,
        SelectSwapQROM.singleton_projector_zero_mulVec_ket]
      rcases SelectSwapQROM.bit_cases (β ctrl) with hc0 | hc1
      · simp only [hc0, add_zero, Function.update_self, h1ne0, ↓reduceIte, smul_zero, add_zero]
        rw [← hq0, Function.update_eq_self]
      · simp only [hc1, h11, Function.update_self, h1ne0, ↓reduceIte, smul_zero, zero_add]
        rw [← hq_βm, Function.update_eq_self]
    · rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hcPre, hTarget,
        Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
        SelectSwapQROM.singleton_projector_one_mulVec_ket,
        SelectSwapQROM.singleton_projector_one_mulVec_ket]
      rcases SelectSwapQROM.bit_cases (β ctrl) with hc0 | hc1
      · simp only [hc0, add_zero, Function.update_self, h0ne1, ↓reduceIte,
          smul_zero, zero_add, cFixTrue, Matrix.mulVec_smul, SelectSwapQROM.eval_seq_mulVec,
          SelectSwapQROM.ket_X, Function.update_idem, h11]
        rw [← hq_βm, Function.update_eq_self, hSwap_βm]
      · simp only [hc1, h11, Function.update_self, h0ne1, h1ne0, ↓reduceIte,
          smul_zero, add_zero, cFixTrue, Matrix.mulVec_smul, SelectSwapQROM.eval_seq_mulVec,
          SelectSwapQROM.ket_X, Function.update_idem]
        rw [← hq0, Function.update_eq_self, hSwap_β]
  exact BijectiveTransRealizes.of_measureZ1AndBranch v qEnc cPre cFixTrue htoffPre htoffFix S
    (BijectiveBitMap.ofInvolutive (cswapRangeBits R ctrl w0 w1)
      (cswapRangeBits_involutive hv.toWPairDisj))
    (fun β hS ↦ (hBranch β hS).1) (fun β hS ↦ (hBranch β hS).2)

/-! ## Truncated unary trees (new) -/

/-- One level of a truncated unary tree: `R` disjoint W pairs split under one address control.
Inactive prefixes are represented by a dummy `w0` wire chosen by the caller. -/
structure WLevel (n : ℕ) where
  R : ℕ
  ctrl : Wire n
  w0 : Fin R → Wire n
  w1 : Fin R → Wire n
  qEnc : Wire n
  valid : WSplitValid R ctrl w0 w1 qEnc

/-- A truncated unary tree: the levels run in list order, each a `dWExpandDet1`. -/
def wTreeDyn {Var : Type} {n : ℕ} (v : Var) : List (WLevel n) → DynamicCircuit Var n
  | [] => .identity
  | L :: Ls => .seq (dWExpandDet1 v L.R L.ctrl L.w0 L.w1 L.qEnc L.valid) (wTreeDyn v Ls)

/-- The basis-state map of a truncated unary tree: the composite of its controlled range swaps. -/
noncomputable def wTreeMap {n : ℕ} : List (WLevel n) → BijectiveBitMap n
  | [] => BijectiveBitMap.ofInvolutive id (fun _ ↦ rfl)
  | L :: Ls => (BijectiveBitMap.ofInvolutive (cswapRangeBits L.R L.ctrl L.w0 L.w1)
      (cswapRangeBits_involutive L.valid.toWPairDisj)).compBitMap (wTreeMap Ls)

/-- Level-by-level precondition: every state reaching a level is one-hot on its `w0` wires with
clean `w1` and parity wires. -/
def WTreePre {n : ℕ} : List (WLevel n) → (BitAssignment n → Bool) → Prop
  | [], _ => True
  | L :: Ls, S => (∀ β, S β = true → InvWSplitDet L.R L.w0 L.w1 L.qEnc β) ∧
      WTreePre Ls (fun γ ↦ S (cswapRangeBits L.R L.ctrl L.w0 L.w1 γ))

theorem wTreeDyn_count_t {Var : Type} {n : ℕ} (v : Var) (Ls : List (WLevel n)) :
    (wTreeDyn v Ls).count .T = 2 * (Ls.map WLevel.R).sum := by
  induction Ls with
  | nil => rfl
  | cons L Ls ih =>
    simp only [wTreeDyn, DynamicCircuit.count, dWExpandDet1_count_t, ih, List.map_cons,
      List.sum_cons, mul_add]

theorem wTreeDyn_count_toff {Var : Type} {n : ℕ} (v : Var) (Ls : List (WLevel n)) :
    (wTreeDyn v Ls).count .TOFF = 0 := by
  induction Ls with
  | nil => rfl
  | cons L Ls ih =>
    simp only [wTreeDyn, DynamicCircuit.count, dWExpandDet1_count_toff, ih]

theorem wTreeMap_nil_toUnitary {n : ℕ} : (wTreeMap ([] : List (WLevel n))).toUnitary = 1 := by
  apply Subtype.ext; apply SelectSwapQROM.matrix_ext_ket; intro β
  rw [BijectiveBitMap.toUnitary_mulVec_ket, Submonoid.coe_one, Matrix.one_mulVec]
  rfl

theorem wTreeDyn_bijectiveTransRealizes {Var : Type} [Fintype Var] [DecidableEq Var] {n : ℕ}
    (v : Var) (Ls : List (WLevel n)) (S : BitAssignment n → Bool) (hPre : WTreePre Ls S) :
    BijectiveTransRealizes v S (wTreeMap Ls) (wTreeDyn v Ls) := by
  induction Ls generalizing S with
  | nil =>
    unfold BijectiveTransRealizes
    rw [wTreeMap_nil_toUnitary]
    exact TransRealizes.identity v S
  | cons L Ls ih =>
    exact BijectiveTransRealizes.seqBijTrans
      (dWExpandDet1_bijectiveTransRealizes v L.R L.ctrl L.w0 L.w1 L.qEnc L.valid S hPre.1)
      (ih _ hPre.2)

/-- After one W level, each right child equals the address control times its parent, where the
parent is the XOR of the two children. This is the relation the measured inverse erases. -/
theorem cswapRangeBits_rightChild {n R : ℕ} {ctrl : Wire n} {w0 w1 : Fin R → Wire n}
    {qEnc : Wire n} (hd : WPairDisj R ctrl w0 w1) (β : BitAssignment n)
    (hpre : InvWSplitDet R w0 w1 qEnc β) (i : Fin R) :
    cswapRangeBits R ctrl w0 w1 β (w1 i) =
      cswapRangeBits R ctrl w0 w1 β ctrl *
        (cswapRangeBits R ctrl w0 w1 β (w0 i) + cswapRangeBits R ctrl w0 w1 β (w1 i)) := by
  obtain ⟨_, hw1, _⟩ := hpre
  have hc : cswapRangeBits R ctrl w0 w1 β ctrl = β ctrl :=
    cswapRangeBits_other β (fun i ↦ hd.ctrl_w0 i) (fun i ↦ hd.ctrl_w1 i)
  rw [hc, cswapRangeBits_w0 hd, cswapRangeBits_w1 hd, hw1 i]
  rcases (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) (β ctrl) with h | h
  · simp [h]
  · simp [h]

end QC14.RouteA.Prep.Route
