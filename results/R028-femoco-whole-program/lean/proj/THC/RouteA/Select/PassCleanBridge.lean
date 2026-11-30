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

Modified 2026 (QC14 route A): new generic bridge lemmas for the Li select pass (U7 phase H).
-/
module

public import THC.RouteA.Select.PrefixStep

/-!
# `PassCleanBridge`: subspace steps to `CleanRealizes` (QC14 route A, U7 H)

A circuit `d` over `Var = Unit` whose subspace step maps the clean scratch projector `P` to
`U P` (with `U` the embedded active unitary) clean-realizes `U`. A compute / middle / erase
sandwich composes to such a step when the compute map `K` lands in the middle's clean
subspace, and the middle's control unitary `C` satisfies `C K P = K U P`.
-/

@[expose] public section

namespace QC14.RouteA.Select.Pass

open QuantumComputationSpecs QuantumComputationSpecs.Algorithms
  QuantumComputationSpecs.Algorithms.P450GroundEnergy
  QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution
open QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution.SelectSwapQROM
  (zeroProjOn zeroProjOn_conjTranspose zeroProjOn_mul_self restrictZeroSet restrictZeroSet_coe
    restrictAssertionToZeroAncilla_eq_restrictZeroSet basisOutcomeProjector_zero_eq_zeroProjOn)
open QC14.RouteA.Select.Prefix
open Operator Matrix QProg HermitianMat
open scoped Matrix ComplexOrder MatrixOrder

/-- Over `Var = Unit`, an assertion invariant under updates of `()` is constant. -/
theorem passClean_unit_const {d : ℕ} (Θ : QCAssertion Unit d)
    (hΘ : ∀ σ val, Θ (Function.update σ () val) = Θ σ) (σ σ' : Store Unit) : Θ σ = Θ σ' := by
  have h := hΘ σ' (σ ())
  have hσ : Function.update σ' () (σ ()) = σ := by
    funext u
    cases u
    simp
  rw [hσ] at h
  exact h

/-- Over `Var = Unit`, an invariant assertion is the constant assertion of its value at `σ₀`. -/
theorem passClean_unit_eq_const {d : ℕ} (Θ : QCAssertion Unit d)
    (hΘ : ∀ σ val, Θ (Function.update σ () val) = Θ σ) (σ₀ : Store Unit) :
    Θ = fun _ ↦ Θ σ₀ :=
  funext fun σ ↦ passClean_unit_const Θ hΘ σ σ₀

/-- Matrix identity behind the restricted `wp` equality: `Pᴴ M' P = (U P)ᴴ M (U P)` with `P`
Hermitian gives `P M' Pᴴ = P (Uᴴ M U) Pᴴ`. -/
theorem passClean_conj_eq {n : ℕ} {P U A A' : Matrix (Fin n) (Fin n) ℂ} (hP : Pᴴ = P)
    (h : Pᴴ * A' * P = (U * P)ᴴ * A * (U * P)) :
    P * A' * Pᴴ = P * (Uᴴ * A * U) * Pᴴ := by
  have h' : P * A' * P = P * Uᴴ * A * (U * P) := by
    simpa only [hP, Matrix.conjTranspose_mul, Matrix.mul_assoc] using h
  rw [hP, h']
  simp only [Matrix.mul_assoc]

/-- A subspace step from the clean scratch projector to `U` times it gives the third
`CleanRealizes` field on constant assertions. -/
theorem passClean_restrict_const {N : ℕ} {S : Finset (Wire N)} {U : Unitary (2 ^ N)}
    {d : DynamicCircuit Unit N} (hd : SubspaceStepU (zeroProjOn S) (U.1 * zeroProjOn S) d)
    (M : Observable (Fin (2 ^ N))) :
    restrictZeroSet (wp d.compile (fun _ ↦ M)) S =
      restrictZeroSet (qcWpQAssign U (fun _ ↦ M)) S := by
  obtain ⟨M', hwp, heq⟩ := hd M
  rw [hwp]
  funext σ
  apply Subtype.ext
  apply HermitianMat.ext
  have hU : (qcQAssignObsMap U M).1.1 = U.1ᴴ * M.1.1 * U.1 := by
    simp [qcQAssignObsMap, Matrix.star_eq_conjTranspose]
  simp only [restrictZeroSet_coe, conj_apply_mat, qcWpQAssign]
  change zeroProjOn S * M'.1.1 * (zeroProjOn S)ᴴ =
    zeroProjOn S * (qcQAssignObsMap U M).1.1 * (zeroProjOn S)ᴴ
  rw [hU]
  exact passClean_conj_eq (zeroProjOn_conjTranspose S) heq

/-- Register form of the bridge: a subspace step from the clean scratch projector to the
embedded active unitary times it, with disjoint active and scratch wires and no Toffoli, is a
`CleanRealizes` over `Var = Unit`. -/
theorem cleanRealizes_of_subspaceStepU {N k s : ℕ} {rAct : QRegister k N} {rScr : QRegister s N}
    {U : Unitary (2 ^ k)} {d : DynamicCircuit Unit N} (hdisj : Disjoint rAct.image rScr.image)
    (hToff : d.count PrimitiveGate.TOFF = 0)
    (hd : SubspaceStepU (zeroProjOn rScr.image) ((rAct.embedUnitary U).1 * zeroProjOn rScr.image)
      d) :
    XMeasCircuit.CleanRealizes () rAct rScr U d := by
  refine XMeasCircuit.CleanRealizes.mkOfDisjoint hdisj hToff ?_ ?_
  · intro Θ hΘ σ val
    rw [passClean_unit_eq_const Θ hΘ σ]
    obtain ⟨M', hwp, _⟩ := hd (Θ σ)
    rw [hwp]
  · intro Θ hΘ
    obtain ⟨σ₀⟩ : Nonempty (Store Unit) := ⟨fun _ ↦ 0⟩
    rw [passClean_unit_eq_const Θ hΘ σ₀, restrictAssertionToZeroAncilla_eq_restrictZeroSet,
      restrictAssertionToZeroAncilla_eq_restrictZeroSet]
    exact passClean_restrict_const hd (Θ σ₀)

/-- Set form of the bridge (`cleanRealizes_iff_set`). -/
theorem cleanRealizesSet_of_subspaceStepU {N k s : ℕ} [NeZero (2 ^ N)] {rAct : QRegister k N}
    {rScr : QRegister s N} {U : Unitary (2 ^ k)} {d : DynamicCircuit Unit N}
    (hdisj : Disjoint rAct.image rScr.image) (hToff : d.count PrimitiveGate.TOFF = 0)
    (hd : SubspaceStepU (zeroProjOn rScr.image) ((rAct.embedUnitary U).1 * zeroProjOn rScr.image)
      d) :
    SelectSwapQROM.CleanRealizesSet () rScr.image (rAct.embedUnitary U) d :=
  (SelectSwapQROM.cleanRealizes_iff_set () rAct rScr U d).mp
    (cleanRealizes_of_subspaceStepU hdisj hToff hd)

/-! ## Compute / middle / erase sandwich -/

/-- A subspace step survives restriction to the range of any further operator (copy of
`Router.liStep_mul_right`, kept here so this module imports only `PrefixStep`). -/
theorem passStep_mul_right {Var : Type} [Fintype Var] [DecidableEq Var] {n : ℕ}
    {R₀ R₁ : Operator (2 ^ n)} {d : DynamicCircuit Var n} (A : Operator (2 ^ n))
    (h : SubspaceStepU R₀ R₁ d) : SubspaceStepU (R₀ * A) (R₁ * A) d := fun M ↦ by
  obtain ⟨M', hwp, heq⟩ := h M
  refine ⟨M', hwp, ?_⟩
  have e := congrArg (fun X ↦ Aᴴ * X * A) heq
  simpa only [Matrix.conjTranspose_mul, Matrix.mul_assoc] using e

/-- Sandwich composition. `P` is the clean scratch projector, `PR` the compute's clean
projector, `K` the compute map, `P'` the middle's clean projector, `C` the middle's control
unitary and `U` the realized unitary. -/
theorem subspaceStepU_sandwich {Var : Type} [Fintype Var] [DecidableEq Var] {n : ℕ}
    {P PR K P' C U : Operator (2 ^ n)} {dC dM dE : DynamicCircuit Var n}
    (hC : SubspaceStepU PR K dC) (hM : SubspaceStepU P' (C * P') dM)
    (hE : SubspaceStepU K PR dE)
    (hRP : PR * P = P) (hKP : P' * (K * P) = K * P) (hCK : C * (K * P) = K * (U * P))
    (hUP : PR * (U * P) = U * P) :
    SubspaceStepU P (U * P) (.seq dC (.seq dM dE)) := by
  have h1 : SubspaceStepU P (K * P) dC :=
    (passStep_mul_right P hC).congr hRP rfl
  have h2 : SubspaceStepU (K * P) (K * (U * P)) dM :=
    (passStep_mul_right (K * P) hM).congr hKP
      (by rw [Matrix.mul_assoc, hKP, hCK])
  have h3 : SubspaceStepU (K * (U * P)) (U * P) dE :=
    (passStep_mul_right (U * P) hE).congr rfl hUP
  exact h1.seq (h2.seq h3)

/-- Subspace step of a circuit sequence whose two steps share the middle projector form. -/
theorem subspaceStepU_seq_ctrl {Var : Type} [Fintype Var] [DecidableEq Var] {n : ℕ}
    {P C₁ C₂ : Operator (2 ^ n)} {d₁ d₂ : DynamicCircuit Var n}
    (h₁ : SubspaceStepU P (C₁ * P) d₁) (h₂ : SubspaceStepU P (C₂ * P) d₂)
    (hpres : P * (C₁ * P) = C₁ * P) :
    SubspaceStepU P ((C₂ * C₁) * P) (.seq d₁ d₂) := by
  have h₂' : SubspaceStepU (C₁ * P) ((C₂ * C₁) * P) d₂ :=
    (passStep_mul_right (C₁ * P) h₂).congr (by rw [hpres])
      (by rw [Matrix.mul_assoc, hpres, Matrix.mul_assoc])
  exact h₁.seq h₂'

/-- A subspace step survives a finer clean projector `Q ≤ P` that the control preserves. -/
theorem subspaceStepU_restrict {Var : Type} [Fintype Var] [DecidableEq Var] {n : ℕ}
    {P Q C : Operator (2 ^ n)} {d : DynamicCircuit Var n} (h : SubspaceStepU P (C * P) d)
    (hPQ : P * Q = Q) :
    SubspaceStepU Q (C * Q) d :=
  (passStep_mul_right Q h).congr hPQ (by rw [Matrix.mul_assoc, hPQ])

end QC14.RouteA.Select.Pass
