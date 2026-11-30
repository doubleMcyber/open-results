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

QC14 route A, unit U6 phase 5.

Modified 2026 (QC14 route A, unit U6 phase 5): `liWp_mxr1` copies the proof of the private
`SelectSwapQROM.wp_measureXReset1AndBranch_apply` (THC engine, DeepMind lean-discoveries a88de8f).
-/
module

public import THC.RouteA.Prep.Inner.Legs.Bridge
public import THC.RouteA.Prep.Inner.Legs.Contracts

/-!
# Li inner PREP, phase 5: contextual steps through measured unloads

`StepV v R₀ R₁ d`: for every `v`-invariant postcondition `Θ`, `wp d Θ` is `v`-invariant and its
compression by `R₀` equals the compression of `Θ` by `R₁`. The relation composes along `seq`,
follows from store-free subspace steps and from clean realizers, and passes through the X-basis
measure-reset-branch of the engine branchwise with the Kraus operators `liKraus`. It gives
`CleanUnloadsWp` and `CleanTurnaroundWp` from `R₀ = W * zeroProjOn S`.
-/

@[expose] public section

namespace QC14.RouteA.Prep.Inner
open QuantumComputationSpecs QuantumComputationSpecs.Algorithms
  QuantumComputationSpecs.Algorithms.P450GroundEnergy
  QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution
open QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution.SelectSwapQROM hiding czCircuit
open QC14.RouteA.Select.Prefix (ketMapOp SubspaceStepU)
open Operator Matrix QProg
open scoped Matrix ComplexOrder MatrixOrder Circuit.Notation

local instance (priority := 1000000) instNeZeroTwoPowP14U6E3W (k : ℕ) : NeZero (2 ^ k) :=
  ⟨(Nat.two_pow_pos k).ne'⟩

section
variable {Var : Type} [Fintype Var] [DecidableEq Var] {N : ℕ}

/-- Contextual step relation on `v`-invariant postconditions. -/
def StepV (v : Var) (R₀ R₁ : Operator (2 ^ N)) (d : DynamicCircuit Var N) : Prop :=
  ∀ Θ : QCAssertion Var (2 ^ N), (∀ σ val, Θ (Function.update σ v val) = Θ σ) →
    (∀ σ val, wp d.compile Θ (Function.update σ v val) = wp d.compile Θ σ) ∧
    ∀ σ, R₀ᴴ * (wp d.compile Θ σ).1.1 * R₀ = R₁ᴴ * (Θ σ).1.1 * R₁

theorem StepV.seq {v : Var} {R₀ R₁ R₂ : Operator (2 ^ N)} {d₁ d₂ : DynamicCircuit Var N}
    (h₁ : StepV v R₀ R₁ d₁) (h₂ : StepV v R₁ R₂ d₂) : StepV v R₀ R₂ (.seq d₁ d₂) :=
  fun Θ hΘ ↦ by
  obtain ⟨hi₂, he₂⟩ := h₂ Θ hΘ
  obtain ⟨hi₁, he₁⟩ := h₁ _ hi₂
  rw [DynamicCircuit.compile_seq, wp_qSeq]
  exact ⟨hi₁, fun σ ↦ (he₁ σ).trans (he₂ σ)⟩

theorem StepV.congr {v : Var} {R₀ R₀' R₁ R₁' : Operator (2 ^ N)} {d : DynamicCircuit Var N}
    (h₀ : R₀ = R₀') (h₁ : R₁ = R₁') (h : StepV v R₀ R₁ d) : StepV v R₀' R₁' d := by
  subst h₀ h₁; exact h

theorem StepV.mul_right {v : Var} {R₀ R₁ : Operator (2 ^ N)} {d : DynamicCircuit Var N}
    (V : Operator (2 ^ N)) (h : StepV v R₀ R₁ d) : StepV v (R₀ * V) (R₁ * V) d :=
  fun Θ hΘ ↦ by
  obtain ⟨hi, he⟩ := h Θ hΘ
  refine ⟨hi, fun σ ↦ ?_⟩
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul]
  calc Vᴴ * R₀ᴴ * (wp d.compile Θ σ).1.1 * (R₀ * V)
      = Vᴴ * (R₀ᴴ * (wp d.compile Θ σ).1.1 * R₀) * V := by simp only [Matrix.mul_assoc]
    _ = Vᴴ * (R₁ᴴ * (Θ σ).1.1 * R₁) * V := by rw [he σ]
    _ = Vᴴ * R₁ᴴ * (Θ σ).1.1 * (R₁ * V) := by simp only [Matrix.mul_assoc]

theorem StepV.of_stepU {v : Var} {R₀ R₁ : Operator (2 ^ N)} {d : DynamicCircuit Var N}
    (hsf : StoreFree v d) (h : SubspaceStepU R₀ R₁ d) : StepV v R₀ R₁ d := fun Θ hΘ ↦ by
  obtain ⟨F, hF⟩ := hsf
  refine ⟨fun σ val ↦ by rw [hF Θ hΘ, hF Θ hΘ, hΘ], fun σ ↦ ?_⟩
  obtain ⟨M', hw, he⟩ := h (Θ σ)
  have hM : wp d.compile Θ σ = M' := by
    have := congrFun hw σ
    rwa [hF (fun _ ↦ Θ σ) (fun _ _ ↦ rfl), ← hF Θ hΘ σ] at this
  rw [hM]
  exact he

theorem StepV.of_clean {v : Var} {S : Finset (Wire N)} {U : Unitary (2 ^ N)}
    {d : DynamicCircuit Var N} {R : Operator (2 ^ N)} (h : CleanRealizesSet v S U d)
    (hR : zeroProjOn S * R = R) : StepV v R (U.1 * R) d := fun Θ hΘ ↦ by
  refine ⟨h.2.1 Θ hΘ, fun σ ↦ ?_⟩
  have e := congrArg (fun M : QCAssertion Var (2 ^ N) ↦ (M σ).1.1) (h.2.2.1 Θ hΘ)
  have hQ : (qcWpQAssign U Θ σ).1.1 = U.1ᴴ * (Θ σ).1.1 * U.1 := by
    simp [qcWpQAssign, qcQAssignObsMap, Matrix.star_eq_conjTranspose]
  change zeroProjOn S * (wp d.compile Θ σ).1.1 * (zeroProjOn S)ᴴ =
    zeroProjOn S * (qcWpQAssign U Θ σ).1.1 * (zeroProjOn S)ᴴ at e
  rw [hQ, zeroProjOn_conjTranspose] at e
  have hRh : Rᴴ * zeroProjOn S = Rᴴ := by
    have := congrArg conjTranspose hR
    rwa [Matrix.conjTranspose_mul, zeroProjOn_conjTranspose] at this
  calc Rᴴ * (wp d.compile Θ σ).1.1 * R
      = (Rᴴ * zeroProjOn S) * (wp d.compile Θ σ).1.1 * (zeroProjOn S * R) := by rw [hRh, hR]
    _ = Rᴴ * (zeroProjOn S * (wp d.compile Θ σ).1.1 * zeroProjOn S) * R := by
        simp only [Matrix.mul_assoc]
    _ = Rᴴ * (zeroProjOn S * (U.1ᴴ * (Θ σ).1.1 * U.1) * zeroProjOn S) * R := by rw [e]
    _ = (Rᴴ * zeroProjOn S) * U.1ᴴ * (Θ σ).1.1 * (U.1 * (zeroProjOn S * R)) := by
        simp only [Matrix.mul_assoc]
    _ = (U.1 * R)ᴴ * (Θ σ).1.1 * (U.1 * R) := by
        rw [hRh, hR, Matrix.conjTranspose_mul]

/-- `CleanUnloadsWp` from a contextual step of `W * P_S` to `P_S`. -/
theorem cleanUnloadsWp_of_stepV {v : Var} {S : Finset (Wire N)} {W : Unitary (2 ^ N)}
    {P : DynamicCircuit Var N} (ht : P.count PrimitiveGate.TOFF = 0)
    (h : StepV v (W.1 * zeroProjOn S) (zeroProjOn S) P) : CleanUnloadsWp v S W P := by
  refine ⟨ht, fun Θ hΘ ↦ (h Θ hΘ).1, fun Θ hΘ ↦ ?_⟩
  funext σ
  apply Subtype.ext
  apply Subtype.ext
  have hQ : (qcWpQAssign W (wp P.compile Θ) σ).1.1 =
      W.1ᴴ * (wp P.compile Θ σ).1.1 * W.1 := by
    simp [qcWpQAssign, qcQAssignObsMap, Matrix.star_eq_conjTranspose]
  change zeroProjOn S * (qcWpQAssign W (wp P.compile Θ) σ).1.1 * (zeroProjOn S)ᴴ =
    zeroProjOn S * (Θ σ).1.1 * (zeroProjOn S)ᴴ
  have he := (h Θ hΘ).2 σ
  rw [Matrix.conjTranspose_mul, zeroProjOn_conjTranspose] at he
  rw [hQ, zeroProjOn_conjTranspose]
  rw [← he]
  simp only [Matrix.mul_assoc]

/-- `CleanTurnaroundWp` from a contextual step of `W_in * P_S` to `W_out * P_S`. -/
theorem cleanTurnaroundWp_of_stepV {v : Var} {S : Finset (Wire N)} {W_in W_out : Unitary (2 ^ N)}
    {P : DynamicCircuit Var N} (ht : P.count PrimitiveGate.TOFF = 0)
    (h : StepV v (W_in.1 * zeroProjOn S) (W_out.1 * zeroProjOn S) P) :
    CleanTurnaroundWp v S W_in W_out P := by
  refine ⟨ht, fun Θ hΘ ↦ (h Θ hΘ).1, fun Θ hΘ ↦ ?_⟩
  funext σ
  apply Subtype.ext
  apply Subtype.ext
  have hQ : (qcWpQAssign W_in (wp P.compile Θ) σ).1.1 =
      W_in.1ᴴ * (wp P.compile Θ σ).1.1 * W_in.1 := by
    simp [qcWpQAssign, qcQAssignObsMap, Matrix.star_eq_conjTranspose]
  have hQ' : (qcWpQAssign W_out Θ σ).1.1 = W_out.1ᴴ * (Θ σ).1.1 * W_out.1 := by
    simp [qcWpQAssign, qcQAssignObsMap, Matrix.star_eq_conjTranspose]
  change zeroProjOn S * (qcWpQAssign W_in (wp P.compile Θ) σ).1.1 * (zeroProjOn S)ᴴ =
    zeroProjOn S * (qcWpQAssign W_out Θ σ).1.1 * (zeroProjOn S)ᴴ
  have he := (h Θ hΘ).2 σ
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, zeroProjOn_conjTranspose] at he
  rw [hQ, hQ', zeroProjOn_conjTranspose]
  calc zeroProjOn S * (W_in.1ᴴ * (wp P.compile Θ σ).1.1 * W_in.1) * zeroProjOn S
      = zeroProjOn S * W_in.1ᴴ * (wp P.compile Θ σ).1.1 * (W_in.1 * zeroProjOn S) := by
        simp only [Matrix.mul_assoc]
    _ = zeroProjOn S * W_out.1ᴴ * (Θ σ).1.1 * (W_out.1 * zeroProjOn S) := he
    _ = zeroProjOn S * (W_out.1ᴴ * (Θ σ).1.1 * W_out.1) * zeroProjOn S := by
        simp only [Matrix.mul_assoc]

/-! ## One measured wire -/

/-- Kraus operator of outcome `0` on wire `w`. -/
noncomputable def liL0 (w : Wire N) : Operator (2 ^ N) :=
  (QRegister.singleton w).basisOutcomeProjector 0 * (Circuit.H w).eval.1

/-- Kraus operator of outcome `1` on wire `w` (with the reset `X`). -/
noncomputable def liL1 (w : Wire N) : Operator (2 ^ N) :=
  (Circuit.X w).eval.1 * (QRegister.singleton w).basisOutcomeProjector 1 * (Circuit.H w).eval.1

/-- The weakest precondition of `measureXReset1AndBranch` (copy of the engine's private
`wp_measureXReset1AndBranch_apply`). -/
theorem liWp_mxr1 (v : Var) (w : Wire N) (k₀ k₁ : DynamicCircuit Var N)
    (Θ : QCAssertion Var (2 ^ N)) (σ : Store Var) :
    (wp (measureXReset1AndBranch v w k₀ k₁).compile Θ σ).1 =
      (wp k₀.compile Θ (Function.update σ v 0)).1.conj (liL0 w)ᴴ +
        (wp k₁.compile Θ (Function.update σ v 1)).1.conj (liL1 w)ᴴ := by
  let P₀ := (QRegister.singleton w).basisOutcomeProjector 0
  let P₁ := (QRegister.singleton w).basisOutcomeProjector 1
  let U := Circuit.H w
  let Xw := Circuit.X w
  have hmeas_apply :
      (wp (.qSeq (QProg.measureRegister v (QRegister.singleton w))
          (qcQIf (fun σ'' ↦ σ'' v) (.qSeq Xw.compile k₁.compile) k₀.compile)) Θ σ).1 =
        (wp k₀.compile Θ (Function.update σ v 0)).1.conj P₀ᴴ +
          ((wp k₁.compile Θ (Function.update σ v 1)).1.conj Xw.eval.1ᴴ).conj P₁ᴴ := by
    have hsubst0 : σ.subst v 0 = Function.update σ v 0 := by
      funext y; simp [Store.subst, Function.update]
    have hsubst1 : σ.subst v 1 = Function.update σ v 1 := by
      funext y; simp [Store.subst, Function.update]
    simp only [wp_qSeq, wp_qIf, qc_wp_qMeasure', QProg.measureRegister, qc_wp_qMeasure_apply,
      qc_qMeasure_obs_map_coe,
      QCAssertion.subst_apply]
    change ∑ o : Fin 2, _ = _
    rw [Fin.sum_univ_two]
    simp [qc_qMeasure_outcome_herm_eq_conj, hsubst0, hsubst1,
      qcWpQAssign, qcQAssignObsMap, Observable.conj_coe, Unitary.coe_star,
      Matrix.star_eq_conjTranspose, QRegister.computationalBasisMeasurement_apply, P₀, P₁, Xw]
  change (wp U.compile
      (wp (.qSeq (QProg.measureRegister v (QRegister.singleton w))
        (qcQIf (fun σ'' ↦ σ'' v) (.qSeq Xw.compile k₁.compile) k₀.compile)) Θ) σ).1 = _
  rw [DynamicCircuit.qc_wp_circuit_compile]
  simp only [qcWpQAssign, qcQAssignObsMap, Observable.conj_coe, Unitary.coe_star,
    Matrix.star_eq_conjTranspose]
  rw [hmeas_apply, map_add, HermitianMat.conj_conj, HermitianMat.conj_conj, HermitianMat.conj_conj]
  dsimp only [liL0, liL1, U, Xw, P₀, P₁]
  simp only [Matrix.mul_assoc, conjTranspose_mul]

theorem liL0_ket (w : Wire N) (γ : BitAssignment N) :
    liL0 w *ᵥ ket γ = sqrtHalf • ket (Function.update γ w 0) := by
  unfold liL0
  rw [← Matrix.mulVec_mulVec, ket_H, Matrix.mulVec_smul, Matrix.mulVec_add, Matrix.mulVec_smul,
    singleton_projector_zero_mulVec_ket, singleton_projector_zero_mulVec_ket,
    Function.update_self, Function.update_self, if_pos rfl, if_neg (by decide), smul_zero,
    add_zero]

theorem liL1_ket (w : Wire N) (γ : BitAssignment N) :
    liL1 w *ᵥ ket γ = (sqrtHalf * bitSign (γ w)) • ket (Function.update γ w 0) := by
  unfold liL1
  have h01 : ((0 : ZMod 2) = 1) ↔ False := by decide
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ket_H]
  simp only [Matrix.mulVec_smul, Matrix.mulVec_add, singleton_projector_one_mulVec_ket,
    Function.update_self, h01, eq_self_iff_true, if_true, if_false, ↓reduceIte,
    Matrix.mulVec_zero, smul_zero, zero_add, ket_X, Function.update_idem, one_add_one_zmod2,
    smul_smul]

theorem StepV.mxr1 {v : Var} {w : Wire N} {k₀ k₁ : DynamicCircuit Var N}
    {R₀ R₁ : Operator (2 ^ N)} (h₀ : StepV v (liL0 w * R₀) (sqrtHalf • R₁) k₀)
    (h₁ : StepV v (liL1 w * R₀) (sqrtHalf • R₁) k₁) :
    StepV v R₀ R₁ (measureXReset1AndBranch v w k₀ k₁) := fun Θ hΘ ↦ by
  refine ⟨fun σ val ↦ ?_, fun σ ↦ ?_⟩
  · apply Subtype.ext
    rw [liWp_mxr1, liWp_mxr1, Function.update_idem, Function.update_idem]
  · have e := congrArg Subtype.val (liWp_mxr1 v w k₀ k₁ Θ σ)
    have e0 := (h₀ Θ hΘ).2 (Function.update σ v 0)
    have e1 := (h₁ Θ hΘ).2 (Function.update σ v 1)
    rw [hΘ] at e0 e1
    change (wp (measureXReset1AndBranch v w k₀ k₁).compile Θ σ).1.1 =
      (liL0 w)ᴴ * (wp k₀.compile Θ (Function.update σ v 0)).1.1 * (liL0 w)ᴴᴴ +
        (liL1 w)ᴴ * (wp k₁.compile Θ (Function.update σ v 1)).1.1 * (liL1 w)ᴴᴴ at e
    rw [e, Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_conjTranspose,
      Matrix.mul_add, Matrix.add_mul]
    rw [Matrix.conjTranspose_mul] at e0 e1
    rw [Matrix.conjTranspose_smul, star_sqrtHalf] at e0 e1
    have a0 : R₀ᴴ * ((liL0 w)ᴴ * (wp k₀.compile Θ (Function.update σ v 0)).1.1 * liL0 w) * R₀ =
        R₀ᴴ * (liL0 w)ᴴ * (wp k₀.compile Θ (Function.update σ v 0)).1.1 * (liL0 w * R₀) := by
      simp only [Matrix.mul_assoc]
    have a1 : R₀ᴴ * ((liL1 w)ᴴ * (wp k₁.compile Θ (Function.update σ v 1)).1.1 * liL1 w) * R₀ =
        R₀ᴴ * (liL1 w)ᴴ * (wp k₁.compile Θ (Function.update σ v 1)).1.1 * (liL1 w * R₀) := by
      simp only [Matrix.mul_assoc]
    rw [a0, a1, e0, e1]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, sqrtHalf_mul_sqrtHalf, ← add_smul]
    norm_num

/-! ## Several measured wires -/

/-- Kraus operator of outcome `m` of `measureXResetAndBranch` on `r`. -/
noncomputable def liKraus : (b : ℕ) → QRegister b N → Fin (2 ^ b) → Operator (2 ^ N)
  | 0, _, _ => 1
  | b + 1, r, m =>
      if hm : m.val < 2 ^ b then
        liKraus b (r.subregister (Fin.castLEEmb (Nat.le_succ b))) ⟨m.val, hm⟩ *
          liL0 (r ⟨b, Nat.lt_succ_self b⟩)
      else
        liKraus b (r.subregister (Fin.castLEEmb (Nat.le_succ b)))
            ⟨m.val - 2 ^ b, by have := m.isLt; have h2 : 2 ^ (b + 1) = 2 * 2 ^ b := pow_succ' 2 b; omega⟩ *
          liL1 (r ⟨b, Nat.lt_succ_self b⟩)

theorem liKraus_succ (b : ℕ) (r : QRegister (b + 1) N) (m : Fin (2 ^ (b + 1))) :
    liKraus (b + 1) r m =
      if hm : m.val < 2 ^ b then
        liKraus b (r.subregister (Fin.castLEEmb (Nat.le_succ b))) ⟨m.val, hm⟩ *
          liL0 (r ⟨b, Nat.lt_succ_self b⟩)
      else
        liKraus b (r.subregister (Fin.castLEEmb (Nat.le_succ b)))
            ⟨m.val - 2 ^ b, by have := m.isLt; have h2 : 2 ^ (b + 1) = 2 * 2 ^ b := pow_succ' 2 b; omega⟩ *
          liL1 (r ⟨b, Nat.lt_succ_self b⟩) := rfl

theorem StepV.mxr {v : Var} : ∀ (b : ℕ) (r : QRegister b N) (k : Fin (2 ^ b) → DynamicCircuit Var N)
    (R₀ R₁ : Operator (2 ^ N)),
    (∀ m, StepV v (liKraus b r m * R₀) (sqrtHalf ^ b • R₁) (k m)) →
      StepV v R₀ R₁ (measureXResetAndBranch v b r k)
  | 0, r, k, R₀, R₁, h => by
    have := h ⟨0, by simp⟩
    simp only [liKraus, Matrix.one_mul, pow_zero, one_smul] at this
    simp only [measureXResetAndBranch]
    exact this
  | b + 1, r, k, R₀, R₁, h => by
    simp only [measureXResetAndBranch]
    refine StepV.mxr1 (StepV.mxr b _ _ _ _ fun mLo ↦ ?_) (StepV.mxr b _ _ _ _ fun mLo ↦ ?_)
    · have := h ⟨mLo.val, by have := mLo.isLt; rw [pow_succ']; omega⟩
      rw [liKraus_succ, dif_pos mLo.isLt] at this
      refine StepV.congr (Matrix.mul_assoc _ _ _) ?_ this
      rw [pow_succ, mul_smul]
    · have := h ⟨2 ^ b + mLo.val, by have := mLo.isLt; rw [pow_succ']; omega⟩
      rw [liKraus_succ, dif_neg (by simp)] at this
      have e : (⟨2 ^ b + mLo.val - 2 ^ b, by have := mLo.isLt; omega⟩ : Fin (2 ^ b)) = mLo := Fin.ext (by simp)
      rw [e] at this
      refine StepV.congr (Matrix.mul_assoc _ _ _) ?_ this
      rw [pow_succ, mul_smul]

/-- Zero the wires of `r` (last wire first, as `measureXResetAndBranch` does). -/
def liZero : (b : ℕ) → QRegister b N → BitAssignment N → BitAssignment N
  | 0, _, γ => γ
  | b + 1, r, γ => liZero b (r.subregister (Fin.castLEEmb (Nat.le_succ b)))
      (Function.update γ (r ⟨b, Nat.lt_succ_self b⟩) 0)

/-- Outcome character of `m` on the bits of `r`. -/
def liChar (b : ℕ) (r : QRegister b N) (m : Fin (2 ^ b)) (γ : BitAssignment N) : Bool :=
  parityPhaseTable b (fun _ j ↦ decide (γ (r j) = 1)) m 0

theorem liZero_apply : ∀ (b : ℕ) (r : QRegister b N) (γ : BitAssignment N) (q : Wire N),
    liZero b r γ q = if ∃ i, r i = q then 0 else γ q
  | 0, r, γ, q => by
    simp only [liZero]
    rw [if_neg (fun ⟨i, _⟩ ↦ i.elim0)]
  | b + 1, r, γ, q => by
    simp only [liZero]
    rw [liZero_apply b]
    by_cases hq : ∃ i, r i = q
    · rw [if_pos hq]
      obtain ⟨i, rfl⟩ := hq
      by_cases hi : i.val < b
      · rw [if_pos ⟨⟨i.val, hi⟩, rfl⟩]
      · have hib : i = ⟨b, Nat.lt_succ_self b⟩ := Fin.ext (show i.val = b by have := i.isLt; omega)
        subst hib
        split_ifs
        · rfl
        · exact Function.update_self _ _ _
    · rw [if_neg hq, if_neg (fun ⟨j, hj⟩ ↦ hq ⟨_, hj⟩),
        Function.update_of_ne (fun e ↦ hq ⟨_, e.symm⟩)]

theorem liSign_xor (a p : Bool) :
    (if xor a p then (-1 : ℂ) else 1) = (if a then (-1 : ℂ) else 1) * (if p then (-1 : ℂ) else 1) := by
  cases a <;> cases p <;> norm_num

theorem liBitSign (y : ZMod 2) : bitSign y = if decide (y = 1) then (-1 : ℂ) else 1 := by
  rcases bit_cases y with h | h <;> subst h <;> simp [bitSign]

theorem liKraus_ket : ∀ (b : ℕ) (r : QRegister b N) (m : Fin (2 ^ b)) (γ : BitAssignment N),
    liKraus b r m *ᵥ ket γ =
      (sqrtHalf ^ b * (if liChar b r m γ then (-1 : ℂ) else 1)) • ket (liZero b r γ)
  | 0, r, m, γ => by
    rw [show liKraus 0 r m = 1 from rfl, Matrix.one_mulVec]
    simp [liZero, liChar, parityPhaseTable]
  | b + 1, r, m, γ => by
    have hr : ∀ j : Fin b, (r.subregister (Fin.castLEEmb (Nat.le_succ b))) j ≠
        r ⟨b, Nat.lt_succ_self b⟩ := fun j e ↦ by
      have h : j.val = b := congrArg Fin.val
        (r.wires.injective (a₁ := Fin.castLE (Nat.le_succ b) j) (a₂ := ⟨b, Nat.lt_succ_self b⟩) e)
      have := j.isLt
      omega
    have hT : ∀ y : ZMod 2, (fun (_ : ℕ) (j : Fin b) ↦ decide
        (Function.update γ (r ⟨b, Nat.lt_succ_self b⟩) y
          ((r.subregister (Fin.castLEEmb (Nat.le_succ b))) j) = 1)) =
        fun _ j ↦ decide (γ (r (Fin.castLE (Nat.le_succ b) j)) = 1) := fun y ↦ by
      funext q j
      rw [Function.update_of_ne (hr j)]
      rfl
    rw [liKraus_succ]
    by_cases hm : m.val < 2 ^ b
    · rw [dif_pos hm, ← Matrix.mulVec_mulVec, liL0_ket, Matrix.mulVec_smul, liKraus_ket b,
        smul_smul]
      unfold liChar
      rw [hT 0]
      simp only [parityPhaseTable, dif_pos hm, liZero]
      congr 1
      ring
    · rw [dif_neg hm, ← Matrix.mulVec_mulVec, liL1_ket, Matrix.mulVec_smul, liKraus_ket b,
        smul_smul]
      unfold liChar
      rw [hT 0]
      simp only [parityPhaseTable, dif_neg hm, liZero]
      congr 1
      rw [liSign_xor, liBitSign, pow_succ sqrtHalf b]
      ring

end

end QC14.RouteA.Prep.Inner
