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

Modified 2026 (QC14 route A, U8c): new file.
-/
module

public import THC.RouteA.Engine.XMeasCircuit
public import THC.RouteA.Engine.QubitisedWalk

/-!
# Transposition-pair permutation registers

`tfReg N a b c d` is the register `Fin N ↪ Fin N` of the involution swapping `a ↔ b` and
`c ↔ d`. For an involutive register `σ` (`σ.compose σ = whole N`) this file proves that
`σ.embedMatrix A` is `A` reindexed by `σ.extractIndex`, how it acts on vectors, that reindexing
preserves the `L²` norm, how it moves clean-zero projectors and reflections, that it fixes
`r.tensorState ψ |0⟩` when it fixes `r` pointwise, and how it moves basis-outcome probabilities.
-/

@[expose] public section

namespace QC14.RouteA.Top.Perm
open QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution
open QuantumComputation.Specs
open Operator Matrix
open scoped Matrix

/-- Two disjoint transpositions `a ↔ b`, `c ↔ d` on `ℕ`. -/
def tf (a b c d x : ℕ) : ℕ :=
  if x = a then b else if x = b then a else if x = c then d else if x = d then c else x

theorem tf_lt {N a b c d x : ℕ} (hab : a < b) (hbc : b < c) (hcd : c < d) (hd : d < N)
    (hx : x < N) : tf a b c d x < N := by
  unfold tf; split_ifs <;> omega

theorem tf_tf {a b c d : ℕ} (hab : a < b) (hbc : b < c) (hcd : c < d) (x : ℕ) :
    tf a b c d (tf a b c d x) = x := by
  unfold tf; split_ifs <;> omega

/-- The permutation register of the transposition pair `a ↔ b`, `c ↔ d` on `Fin N`. -/
def tfReg (N a b c d : ℕ) (hab : a < b) (hbc : b < c) (hcd : c < d) (hd : d < N) :
    QRegister N N :=
  ⟨(Function.Involutive.toPerm
    (fun x : Fin N ↦ (⟨tf a b c d x.val, tf_lt hab hbc hcd hd x.isLt⟩ : Fin N))
    (fun x ↦ Fin.ext (tf_tf hab hbc hcd x.val))).toEmbedding⟩

@[simp]
theorem tfReg_apply_val {N a b c d : ℕ} (hab : a < b) (hbc : b < c) (hcd : c < d) (hd : d < N)
    (i : Fin N) : (tfReg N a b c d hab hbc hcd hd i).val = tf a b c d i.val := rfl

theorem qreg_ext_val {k n : ℕ} {r r' : QRegister k n} (h : ∀ i, (r i).val = (r' i).val) :
    r = r' :=
  QRegister.ext (Function.Embedding.ext fun i ↦ Fin.ext (h i))

theorem tfReg_compose_self {N a b c d : ℕ} (hab : a < b) (hbc : b < c) (hcd : c < d)
    (hd : d < N) :
    (tfReg N a b c d hab hbc hcd hd).compose (tfReg N a b c d hab hbc hcd hd) =
      QRegister.whole N := by
  apply qreg_ext_val
  intro i
  rw [QRegister.compose_apply, QRegister.whole_apply, tfReg_apply_val, tfReg_apply_val,
    tf_tf hab hbc hcd]

/-! ## Involutive registers -/

theorem invol_apply {N : ℕ} (σ : QRegister N N) (hσ : σ.compose σ = QRegister.whole N)
    (i : Fin N) : σ (σ i) = i := by
  rw [← QRegister.compose_apply, hσ, QRegister.whole_apply]

theorem invol_extractIndex {N : ℕ} (σ : QRegister N N) (hσ : σ.compose σ = QRegister.whole N)
    (j : Fin (2 ^ N)) : σ.extractIndex (σ.extractIndex j) = j := by
  rw [← QRegister.extractIndex_compose, hσ, QRegister.whole_extractIndex]

theorem comp_invol {N : ℕ} {α : Type*} (σ : QRegister N N)
    (hσ : σ.compose σ = QRegister.whole N) (y : Fin (2 ^ N) → α) :
    (y ∘ σ.extractIndex) ∘ σ.extractIndex = y := by
  funext i
  simp only [Function.comp_apply, invol_extractIndex σ hσ]

/-- The basis-index permutation of an involutive register. -/
noncomputable def invEquiv {N : ℕ} (σ : QRegister N N)
    (hσ : σ.compose σ = QRegister.whole N) : Fin (2 ^ N) ≃ Fin (2 ^ N) :=
  Function.Involutive.toPerm σ.extractIndex (invol_extractIndex σ hσ)

theorem embedMatrix_eq_submatrix {N : ℕ} (σ : QRegister N N)
    (hσ : σ.compose σ = QRegister.whole N) (A : Operator (2 ^ N)) :
    σ.embedMatrix A = A.submatrix σ.extractIndex σ.extractIndex := by
  ext i j
  rw [QRegister.embedMatrix_apply, Matrix.submatrix_apply]
  have henv : (σ.basisSplitEquiv i).2 = (σ.basisSplitEquiv j).2 := by
    funext q
    exact (q.2 ⟨σ q.1, invol_apply σ hσ q.1⟩).elim
  rw [if_pos henv, mul_one]

theorem embedMatrix_mulVec {N : ℕ} (σ : QRegister N N)
    (hσ : σ.compose σ = QRegister.whole N) (A : Operator (2 ^ N)) (v : Fin (2 ^ N) → ℂ) :
    σ.embedMatrix A *ᵥ v = (A *ᵥ (v ∘ σ.extractIndex)) ∘ σ.extractIndex := by
  rw [embedMatrix_eq_submatrix σ hσ,
    show A.submatrix σ.extractIndex σ.extractIndex =
      A.submatrix σ.extractIndex (invEquiv σ hσ) from rfl,
    Matrix.submatrix_mulVec_equiv]
  rfl

theorem mulVec_comp {N : ℕ} (σ : QRegister N N) (hσ : σ.compose σ = QRegister.whole N)
    (A : Operator (2 ^ N)) (x : Fin (2 ^ N) → ℂ) :
    A *ᵥ (x ∘ σ.extractIndex) = (σ.embedMatrix A *ᵥ x) ∘ σ.extractIndex := by
  rw [embedMatrix_mulVec σ hσ, comp_invol σ hσ]

theorem embedUnitary_mulVec {N : ℕ} (σ : QRegister N N) (hσ : σ.compose σ = QRegister.whole N)
    (U : Unitary (2 ^ N)) (x : Fin (2 ^ N) → ℂ) :
    (σ.embedUnitary U).1 *ᵥ x = (U.1 *ᵥ (x ∘ σ.extractIndex)) ∘ σ.extractIndex := by
  rw [QRegister.embedUnitary_val, embedMatrix_mulVec σ hσ]

theorem embedUnitary_mulVec_comp {N : ℕ} (σ : QRegister N N)
    (hσ : σ.compose σ = QRegister.whole N) (U : Unitary (2 ^ N)) (x : Fin (2 ^ N) → ℂ) :
    ((σ.embedUnitary U).1 *ᵥ x) ∘ σ.extractIndex = U.1 *ᵥ (x ∘ σ.extractIndex) := by
  rw [embedUnitary_mulVec σ hσ, comp_invol σ hσ]

theorem embedUnitary_invol {N : ℕ} (σ : QRegister N N) (hσ : σ.compose σ = QRegister.whole N)
    (U : Unitary (2 ^ N)) : σ.embedUnitary (σ.embedUnitary U) = U := by
  rw [← QRegister.embedUnitary_compose, hσ, QRegister.whole_embedUnitary]

theorem comp_sub_comp {α β : Type*} (a b : α → ℂ) (e : β → α) :
    a ∘ e - b ∘ e = (a - b) ∘ e := rfl

theorem norm_toLp_comp {N : ℕ} (σ : QRegister N N) (hσ : σ.compose σ = QRegister.whole N)
    (v : Fin (2 ^ N) → ℂ) :
    ‖WithLp.toLp 2 (v ∘ σ.extractIndex)‖ = ‖WithLp.toLp 2 v‖ := by
  have h : ‖WithLp.toLp 2 (v ∘ σ.extractIndex)‖ ^ 2 = ‖WithLp.toLp 2 v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    exact Equiv.sum_comp (invEquiv σ hσ) (fun i ↦ ‖v i‖ ^ 2)
  have h2 := congrArg Real.sqrt h
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at h2

/-! ## Images, projectors and reflections -/

theorem image_compose_eq {N k : ℕ} (σ : QRegister N N) (r r' : QRegister k N)
    (h : ∀ i, ∃ j, σ (r i) = r' j) : (σ.compose r).image = r'.image := by
  apply Finset.eq_of_subset_of_card_le
  · intro w hw
    rw [QRegister.mem_image] at hw ⊢
    obtain ⟨i, rfl⟩ := hw
    obtain ⟨j, hj⟩ := h i
    exact ⟨j, hj.symm⟩
  · simp only [QRegister.image, Finset.card_map, Finset.card_univ, Fintype.card_fin, le_refl]

theorem embedMatrix_proj0 {N k k' : ℕ} (σ : QRegister N N) (r : QRegister k N)
    (r' : QRegister k' N) (h : (σ.compose r).image = r'.image) :
    σ.embedMatrix (r.basisOutcomeProjector 0) = r'.basisOutcomeProjector 0 := by
  rw [← CleanDyn.compose_basisOutcomeProjector,
    XMeasCircuit.basisOutcomeProjector_zero_eq_cleanFinsetProj,
    XMeasCircuit.basisOutcomeProjector_zero_eq_cleanFinsetProj, h]

theorem embedUnitary_reflIn {N k k' : ℕ} (σ : QRegister N N) (r : QRegister k N)
    (r' : QRegister k' N) (h : (σ.compose r).image = r'.image) :
    σ.embedUnitary (QubitisedWalk.reflInUnitary r) = QubitisedWalk.reflInUnitary r' := by
  apply Subtype.ext
  change σ.embedMatrix ((2 : ℂ) • r.basisOutcomeProjector 0 - 1) =
    (2 : ℂ) • r'.basisOutcomeProjector 0 - 1
  rw [QubitisedWalk.embedMatrix_sub_local, QRegister.embedMatrix_smul, QRegister.embedMatrix_one,
    embedMatrix_proj0 σ r r' h]

theorem embedUnitary_reflMid {N k k' : ℕ} (σ : QRegister N N) (r : QRegister k N)
    (r' : QRegister k' N) (h : (σ.compose r).image = r'.image) :
    σ.embedUnitary (QubitisedWalk.reflMidUnitary r) = QubitisedWalk.reflMidUnitary r' := by
  apply Subtype.ext
  change σ.embedMatrix (1 - (2 : ℂ) • r.basisOutcomeProjector 0) =
    1 - (2 : ℂ) • r'.basisOutcomeProjector 0
  rw [QubitisedWalk.embedMatrix_sub_local, QRegister.embedMatrix_smul, QRegister.embedMatrix_one,
    embedMatrix_proj0 σ r r' h]

theorem embedUnitary_inv' {k N : ℕ} (r : QRegister k N) (U : Unitary (2 ^ k)) :
    r.embedUnitary U⁻¹ = (r.embedUnitary U)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, ← QRegister.embedUnitary_mul, inv_mul_cancel,
    QRegister.embedUnitary_one]

theorem embedUnitary_pow' {k N : ℕ} (r : QRegister k N) (U : Unitary (2 ^ k)) (m : ℕ) :
    r.embedUnitary (U ^ m) = r.embedUnitary U ^ m := by
  induction m with
  | zero => rw [pow_zero, pow_zero, QRegister.embedUnitary_one]
  | succ m ih => rw [pow_succ, pow_succ, QRegister.embedUnitary_mul, ih]

theorem embedUnitary_reflPulled {N k k' : ℕ} (σ : QRegister N N) (r : QRegister k N)
    (r' : QRegister k' N) (h : (σ.compose r).image = r'.image) (U : Unitary (2 ^ N)) :
    σ.embedUnitary (QubitisedWalk.reflPulledUnitary r U) =
      QubitisedWalk.reflPulledUnitary r' (σ.embedUnitary U) := by
  simp only [QubitisedWalk.reflPulledUnitary, QubitisedWalk.reflPulledPair]
  rw [QRegister.embedUnitary_mul, QRegister.embedUnitary_mul, embedUnitary_inv',
    embedUnitary_reflMid σ r r' h]

/-! ## States and outcome probabilities -/

theorem tensorState_single_comp {N k : ℕ} (σ : QRegister N N)
    (hσ : σ.compose σ = QRegister.whole N) (r : QRegister k N) (hr : σ.compose r = r)
    (ψ : Fin (2 ^ k) → ℂ) :
    r.tensorState ψ (Pi.single 0 1) ∘ σ.extractIndex = r.tensorState ψ (Pi.single 0 1) := by
  have hfix : ∀ i, σ (r i) = r i := fun i ↦ by
    show (σ.compose r) i = r i
    rw [hr]
  have hnot : ∀ q : Fin N, q ∉ Set.range r.wires → σ q ∉ Set.range r.wires := by
    rintro q hq ⟨i, hi⟩
    apply hq
    refine ⟨i, ?_⟩
    have h2 : σ (r i) = σ (σ q) := congrArg σ.wires hi
    rw [invol_apply σ hσ, hfix] at h2
    exact h2
  funext g
  simp only [Function.comp_apply, QRegister.tensorState]
  rw [← QRegister.extractIndex_compose, hr]
  have key : (r.basisSplitEquiv (σ.extractIndex g)).2 = 0 ↔ (r.basisSplitEquiv g).2 = 0 := by
    constructor
    · intro h0
      funext q
      have h1 := congrFun h0 ⟨σ q.1, hnot q.1 q.2⟩
      simp only [QRegister.basisSplitEquiv_apply_snd, QRegister.basisBits_extractIndex,
        invol_apply σ hσ, Pi.zero_apply] at h1 ⊢
      exact h1
    · intro h0
      funext q
      have h1 := congrFun h0 ⟨σ q.1, hnot q.1 q.2⟩
      simp only [QRegister.basisSplitEquiv_apply_snd, QRegister.basisBits_extractIndex,
        Pi.zero_apply] at h1 ⊢
      exact h1
  by_cases h0 : (r.basisSplitEquiv g).2 = 0
  · rw [h0, key.mpr h0]
  · rw [Pi.single_eq_of_ne h0, Pi.single_eq_of_ne (mt key.mp h0)]

theorem basisOutcomeProjector_compose_invol {N m : ℕ} (τ : QRegister m m)
    (hτ : τ.compose τ = QRegister.whole m) (r : QRegister m N) (a : Fin (2 ^ m)) :
    (r.compose τ).basisOutcomeProjector a = r.basisOutcomeProjector (τ.extractIndex a) := by
  rw [QRegister.basisOutcomeProjector_eq_diagonal, QRegister.basisOutcomeProjector_eq_diagonal]
  congr 1
  funext i
  rw [QRegister.extractIndex_compose]
  have hiff : τ.extractIndex (r.extractIndex i) = a ↔ r.extractIndex i = τ.extractIndex a := by
    constructor
    · rintro rfl
      rw [invol_extractIndex τ hτ]
    · intro h
      rw [h, invol_extractIndex τ hτ]
  by_cases h : r.extractIndex i = τ.extractIndex a
  · rw [if_pos (hiff.mpr h), if_pos h]
  · rw [if_neg (mt hiff.mp h), if_neg h]

theorem prob_comp {N m : ℕ} (σ : QRegister N N) (hσ : σ.compose σ = QRegister.whole N)
    (τ : QRegister m m) (hτ : τ.compose τ = QRegister.whole m) (r : QRegister m N)
    (hr : σ.compose r = r.compose τ) (a : Fin (2 ^ m)) (x : Fin (2 ^ N) → ℂ) :
    r.basisOutcomeProbability a (x ∘ σ.extractIndex) =
      r.basisOutcomeProbability (τ.extractIndex a) x := by
  unfold QRegister.basisOutcomeProbability
  rw [mulVec_comp σ hσ, ← CleanDyn.compose_basisOutcomeProjector, hr,
    basisOutcomeProjector_compose_invol τ hτ r a]
  exact Equiv.sum_comp (invEquiv σ hσ)
    (fun i ↦ Complex.normSq ((r.basisOutcomeProjector (τ.extractIndex a) *ᵥ x) i))

end QC14.RouteA.Top.Perm
