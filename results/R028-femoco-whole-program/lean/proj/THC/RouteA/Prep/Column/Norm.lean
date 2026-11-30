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

Modified 2026 (QC14 route A): adapted from DeepMind lean-discoveries a88de8f,
Outer8TwoRotWalk.lean (norm_fullHalfSystemOp_le_one, opNorm_mul_le2,
norm_fullQuantP450HBlocked_sub_le_l1) for the Li blocked Hamiltonian of unit U5 phase F.
-/
module

public import THC.RouteA.Prep.Column.Grover
public import THC.RouteA.Select.IdealBlock

/-!
# U5 phase F: operator-norm bound of the blocked Hamiltonian difference

`liFullQuantHBlocked` is affine in the outer column-0 weights with coefficients
`(2 λ) F_oᴴ F_o`, where `F_o` is a convex combination of unitaries and so has norm at most one.
-/

@[expose] public section

namespace QC14.RouteA.Prep

open QuantumComputationSpecs QuantumComputationSpecs.Algorithms
  QuantumComputationSpecs.Algorithms.P450GroundEnergy
  QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution
open QuantumComputation.Specs QuantumComputation.Specs.P450
open QC14.RouteA.Select
open QC14.RouteA.Prep.OuterCol
open Operator Matrix QProg
open scoped Matrix ComplexOrder MatrixOrder

open scoped Matrix.Norms.L2Operator in
theorem liNorm_fullHalfSystemOp_le_one {wOuter wInner2 : ℕ}
    (prepMid : Fin (2 ^ 9) → Unitary (2 ^ mMidUB wInner2))
    (B_sel : Fin (2 ^ mOutUB wOuter) → Fin (2 ^ mMidUB wInner2) → Unitary (2 ^ (2 * 76)))
    (o' : Fin (2 ^ mOutUB wOuter)) :
    ‖fullHalfSystemOp prepMid B_sel o'‖ ≤ 1 := by
  unfold fullHalfSystemOp
  refine (norm_sum_le _ _).trans ?_
  have hle : (∑ m : Fin (2 ^ mMidUB wInner2),
        ‖(Complex.normSq ((prepMid ((rXo9Loc wOuter).extractIndex o')).1 m 0) : ℂ) •
          (B_sel o' m).1‖) ≤
      ∑ m : Fin (2 ^ mMidUB wInner2),
        Complex.normSq ((prepMid ((rXo9Loc wOuter).extractIndex o')).1 m 0) := by
    refine Finset.sum_le_sum fun m _ ↦ ?_
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (Complex.normSq_nonneg _)]
    exact mul_le_of_le_one_right (Complex.normSq_nonneg _)
      (QubitisedWalk.unitary_opNorm_le_one (B_sel o' m))
  exact hle.trans_eq (liSum_normSq_unitary_col0 _)

open scoped Matrix.Norms.L2Operator in
theorem liOpNorm_mul_le {d : ℕ} (A B : Operator d) :
    ‖A * B‖ ≤ ‖A‖ * ‖B‖ :=
  QubitisedWalk.opNorm_le_of_vecNormSq_mulVec (A * B)
    (mul_nonneg (norm_nonneg A) (norm_nonneg B)) fun v ↦ by
      rw [← Matrix.mulVec_mulVec, mul_pow, mul_assoc]
      exact (QubitisedWalk.vecNormSq_mulVec_le_opNorm_sq A (B *ᵥ v)).trans
        (mul_le_mul_of_nonneg_left (QubitisedWalk.vecNormSq_mulVec_le_opNorm_sq B v)
          (sq_nonneg ‖A‖))

open scoped Matrix.Norms.L2Operator in
theorem liNormFullQuant_sub_le_l1 {wOuter wInner2 : ℕ}
    (u₁ u₂ : Unitary (2 ^ mOutUB wOuter))
    (prepMid : Fin (2 ^ 9) → Unitary (2 ^ mMidUB wInner2))
    (B_sel : Fin (2 ^ mOutUB wOuter) → Fin (2 ^ mMidUB wInner2) → Unitary (2 ^ (2 * 76))) :
    ‖liFullQuantHBlocked u₁ prepMid B_sel - liFullQuantHBlocked u₂ prepMid B_sel‖ ≤
      2 * liLambda *
        ∑ o' : Fin (2 ^ mOutUB wOuter),
          |Complex.normSq (u₁.1 o' 0) - Complex.normSq (u₂.1 o' 0)| := by
  have hdiff : liFullQuantHBlocked u₁ prepMid B_sel - liFullQuantHBlocked u₂ prepMid B_sel =
      ((2 * liLambda : ℝ) : ℂ) • ∑ o' : Fin (2 ^ mOutUB wOuter),
        ((Complex.normSq (u₁.1 o' 0) - Complex.normSq (u₂.1 o' 0) : ℝ) : ℂ) •
          ((fullHalfSystemOp prepMid B_sel o')ᴴ * fullHalfSystemOp prepMid B_sel o') := by
    unfold liFullQuantHBlocked
    rw [add_sub_add_left_eq_sub, ← smul_sub, ← Finset.sum_sub_distrib]
    refine congrArg (((2 * liLambda : ℝ) : ℂ) • ·) (Finset.sum_congr rfl fun o' _ ↦ ?_)
    rw [Complex.ofReal_sub, sub_smul]
  have hlam : (0 : ℝ) ≤ 2 * liLambda := by linarith [liLambda_pos]
  rw [hdiff, norm_smul, Complex.norm_real, Real.norm_of_nonneg hlam]
  refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans ?_) hlam
  refine Finset.sum_le_sum fun o' _ ↦ ?_
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
  refine mul_le_of_le_one_right (abs_nonneg _) ?_
  have hM := liNorm_fullHalfSystemOp_le_one prepMid B_sel o'
  have hMh : ‖(fullHalfSystemOp prepMid B_sel o')ᴴ‖ ≤ 1 := by
    rwa [Matrix.l2_opNorm_conjTranspose]
  exact (liOpNorm_mul_le _ _).trans
    ((mul_le_mul hMh hM (norm_nonneg _) zero_le_one).trans (by norm_num))

end QC14.RouteA.Prep
