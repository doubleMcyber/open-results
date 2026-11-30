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

Modified 2026 (QC14 route A): adapted from DeepMind lean-discoveries a88de8f, Outer8TwoRotWalk.lean, for the Li instance.
`liCheckWord` and `liCheckWord_sound` are `checkOrthGrover184L1Word` and its soundness proof with
`K = 361`, `b = 9` (`p = 361 / 512 · |W₀₀|²`) in place of `23 / 32`.
-/
module

public import THC.RouteA.Prep.Uniform.Grover

/-!
# The Li uniform word and its exact `ℤ[√2]` checker

`liUnifWord w` is the 1-step Grover preparation of the `361` address states with rotation word `w`.
`liCheckWord` certifies the T count of `w` and `liGroverL1 ≤ ε` by exact `ℤ[√2]` arithmetic.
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

noncomputable abbrev liUnifWord (rotWord : List OuterWeights.GroverUniform.Gate1) :
    Unitary (2 ^ 10) :=
  OuterWeights.GroverUniform.prepGroverUnitary 0 9 361
    (OuterWeights.GroverUniform.wordToCircuit1 rotWord).eval

def liCheckWord (tExpected epsNum epsDen : ℕ) (w : List Gate1) : Bool :=
  (wordCountT w == tExpected) &&
  decide (0 < epsDen) &&
  let M := evalWordCyc w
  let D : ℕ := 2 ^ M.k
  let qZ2 := M.a.normSqZ2
  let oneSubP := (Z2.ofNat (512 * D)).sub (qZ2.scaleNat 361)
  let oneSub4P := (Z2.ofNat (128 * D)).sub (qZ2.scaleNat 361)
  let numZ2 := oneSubP.mul (oneSub4P.mul oneSub4P)
  ((Z2.ofNat (epsNum * 4194304 * D ^ 3)).sub (numZ2.scaleNat epsDen)).geZero

noncomputable def liGroverL1 (W : Unitary 2) : ℝ :=
  let p : ℝ := (361 : ℝ) / 512 * Complex.normSq (W.1 0 0)
  2 * (1 - p) * (1 - 4 * p) ^ 2

theorem liCheckWord_sound {tExpected epsNum epsDen : ℕ} {w : List Gate1}
    (hok : liCheckWord tExpected epsNum epsDen w = true) :
    (wordToCircuit1 w).count PrimitiveGate.T = tExpected ∧
      liGroverL1 (wordToCircuit1 w).eval ≤ (epsNum : ℝ) / (epsDen : ℝ) := by
  dsimp only [liCheckWord] at hok
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, and_assoc] at hok
  rcases hok with ⟨ht, hepsD, hboundB⟩
  rw [wordCountT_eq] at ht
  refine ⟨ht, ?_⟩
  set M := evalWordCyc w
  set W := (wordToCircuit1 w).eval
  have hW0 : W.1 0 0 = (((1 / √2 : ℝ) ^ M.k : ℝ) : ℂ) * M.a.toComplex := by
    have hm := congrFun (congrFun (evalWordCyc_toMatrix w) 0) 0
    dsimp only [M, W] at hm ⊢
    rw [← hm, CycMat2.toMatrix]
    simp only [Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val_zero, smul_eq_mul]
    congr 1; push_cast; rfl
  have hs2_sq : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hpow_sq : ((1 / √2 : ℝ) ^ M.k) ^ 2 = 1 / (2 ^ M.k : ℝ) := by
    rw [← pow_mul, mul_comm M.k 2, pow_mul, div_pow, one_pow, hs2_sq, _root_.one_div_pow]
  set D : ℕ := 2 ^ M.k
  have hDR : (D : ℝ) = (2 ^ M.k : ℝ) := by simp [D]
  have hDpos : (0 : ℝ) < (D : ℝ) := by rw [hDR]; positivity
  have hDne : (D : ℝ) ≠ 0 := ne_of_gt hDpos
  have hnormW : Complex.normSq (W.1 0 0) = M.a.normSqZ2.toReal / (D : ℝ) := by
    rw [hW0, map_mul, Complex.normSq_ofReal, ← sq, hpow_sq, ← Cyc8.normSqZ2_toReal, hDR]; ring
  set qZ2 := M.a.normSqZ2
  have hq_eq : qZ2.toReal = (D : ℝ) * Complex.normSq (W.1 0 0) := by
    rw [hnormW]; field_simp [hDne]
  have hge := Z2.toReal_nonneg_of_geZero hboundB
  simp only [Z2.toReal_sub, Z2.toReal_ofNat, Z2.toReal_scaleNat, Z2.toReal_mul, hq_eq,
    Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at hge
  have hepsD_pos : (0 : ℝ) < (epsDen : ℝ) := Nat.cast_pos.mpr hepsD
  have hscale_pos : (0 : ℝ) < (epsDen : ℝ) * (4194304 * (D : ℝ) ^ 3) := by positivity
  have hmul_le : liGroverL1 W * ((epsDen : ℝ) * (4194304 * (D : ℝ) ^ 3)) ≤
      ((epsNum : ℝ) / (epsDen : ℝ)) * ((epsDen : ℝ) * (4194304 * (D : ℝ) ^ 3)) := by
    have hcel : ((epsNum : ℝ) / (epsDen : ℝ)) * ((epsDen : ℝ) * (4194304 * (D : ℝ) ^ 3)) =
        (epsNum : ℝ) * 4194304 * (D : ℝ) ^ 3 := by
      field_simp [ne_of_gt hepsD_pos]
    rw [hcel]
    dsimp only [liGroverL1] at hge ⊢
    linarith
  exact le_of_mul_le_mul_right hmul_le hscale_pos

end QC14.RouteA.Prep
