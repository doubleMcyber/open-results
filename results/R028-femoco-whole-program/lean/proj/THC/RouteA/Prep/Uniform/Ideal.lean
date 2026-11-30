/-
QC14 route A, unit U5 phase B. Copyright 2026 QC14 project.
-/
module

public import THC.RouteA.Prep.Uniform.WordArithmetic

/-!
# The ideal Li coin and the exactly flat 361-state column

With `|W₀₀|² = 128 / 361` one Grover step gives `p = 1 / 4`, so every one of the `361` good address
states has amplitude exactly `1 / 19` and the L1 defect `liGroverL1` vanishes.
-/

@[expose] public section

namespace QC14.RouteA.Prep

open QuantumComputationSpecs QuantumComputationSpecs.Algorithms
  QuantumComputationSpecs.Algorithms.P450GroundEnergy
  QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution
open QuantumComputation.Specs QuantumComputation.Specs.P450
open QC14.RouteA.Prep.OuterWeights.GroverUniform
open QC14.RouteA.Qpe.OuterWeights.GroverUniform QC14.RouteA.Qpe.OuterWeights.SineWindowPrep
open Operator Matrix
open scoped Matrix ComplexOrder MatrixOrder

/-- The ideal rotation with `|W₀₀|² = 128 / 361`, so `p = 1 / 4` and one Grover step is exact. -/
noncomputable def liIdealCoinMat : Matrix (Fin 2) (Fin 2) ℂ :=
  !![((√128 / 19 : ℝ) : ℂ), -((√233 / 19 : ℝ) : ℂ); ((√233 / 19 : ℝ) : ℂ), ((√128 / 19 : ℝ) : ℂ)]

private theorem rot_mem_unitaryGroup (a b : ℝ) (hab : a * a + b * b = 1) :
    !![(a : ℂ), -(b : ℂ); (b : ℂ), (a : ℂ)] ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  have hab2 : a ^ 2 + b ^ 2 = 1 := by rw [sq, sq]; exact hab
  rw [Matrix.mem_unitaryGroup_iff]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply, Complex.ext_iff] <;>
    linarith [hab2]

private theorem sqrt_sq_div19 (n : ℝ) (hn : 0 ≤ n) : (√n / 19) * (√n / 19) = n / 361 := by
  have h := Real.mul_self_sqrt hn
  rw [div_mul_div_comm, h]; norm_num

theorem liIdealCoinMat_mem : liIdealCoinMat ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  refine rot_mem_unitaryGroup (√128 / 19) (√233 / 19) ?_
  rw [sqrt_sq_div19 128 (by norm_num), sqrt_sq_div19 233 (by norm_num)]; norm_num

noncomputable def liIdealCoin : Unitary 2 := ⟨liIdealCoinMat, liIdealCoinMat_mem⟩

private theorem liIdealCoin_zero_zero : liIdealCoin.1 0 0 = ((√128 / 19 : ℝ) : ℂ) := by
  rfl

theorem liIdealCoin_normSq : Complex.normSq (liIdealCoin.1 0 0) = 128 / 361 := by
  rw [liIdealCoin_zero_zero, Complex.normSq_ofReal, sqrt_sq_div19 128 (by norm_num)]

/-- With the ideal coin the 1-step Grover preparation is exactly flat on the `361` good states. -/
theorem liIdealFlat (g : Fin (2 ^ 10)) (hg : g.val < 361) :
    ((OuterWeights.GroverUniform.prepGroverUnitary 0 9 361 liIdealCoin).1 *ᵥ Pi.single 0 1) g =
      1 / 19 := by
  have key := prepGroverUnitary_mulVec_zero_of_lt 0 9 361 (by norm_num) liIdealCoin g
    (by simpa using hg)
  refine key.trans ?_
  unfold prepGoodAmp
  rw [liIdealCoin_normSq, liIdealCoin_zero_zero]
  have hs : √(128 : ℝ) = 8 * √2 := by
    rw [show (128 : ℝ) = 8 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 8 ^ 2) 2,
      Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 8)]
  have h2 : √(2 : ℝ) * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have h9 : (√2 : ℝ) ^ 9 = 16 * √2 := by
    have : (√2 : ℝ) ^ 9 = (√2 * √2) ^ 4 * √2 := by ring
    rw [this, h2]; norm_num
  have hne : (√2 : ℝ) ≠ 0 := by positivity
  have hR : (3 - 4 * ((361 : ℝ) / 2 ^ 9 * (128 / 361))) * (1 / √2) ^ 9 * (√128 / 19) =
      (1 / 19 : ℝ) := by
    rw [hs, _root_.one_div_pow, h9]
    field_simp
    ring
  have hC := congrArg (fun x : ℝ ↦ (x : ℂ)) hR
  push_cast at hC ⊢
  linear_combination hC

/-- The ideal L1 defect vanishes. -/
theorem liGroverL1_ideal : liGroverL1 liIdealCoin = 0 := by
  dsimp only [liGroverL1]
  rw [liIdealCoin_normSq]
  norm_num

end QC14.RouteA.Prep
