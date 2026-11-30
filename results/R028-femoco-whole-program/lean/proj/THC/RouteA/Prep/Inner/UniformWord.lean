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
Unit U6 phase 2: the 21-T rotation word of the Li inner uniform initializer and
its exact `ℤ[√2]` certificate. The checker and its soundness proof follow `liCheckWord` in
Prep/Uniform/WordArithmetic.lean with `361 / 512` replaced by `29 / 32`.
-/
module

public import THC.RouteA.Prep.Inner.UniformDefs

/-!
# Li inner PREP, phase 2: the 21-T word
-/

@[expose] public section

noncomputable section

namespace QC14.RouteA.Prep.Inner

open QuantumComputationSpecs QuantumComputationSpecs.Algorithms
  QuantumComputationSpecs.Algorithms.P450GroundEnergy
  QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution
open QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution.SelectSwapQROM hiding czCircuit
open QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution.Comparators (conjCNOTDyn conjXDyn)
open QC14.RouteA.Prep.Route
open QuantumComputation.Specs QuantumComputation.Specs.P450
open QC14.RouteA.Select (mMidUB rBLoc rGInLoc rSigInLoc)
open QC14.RouteA.Prep.OuterWeights.GroverUniform
open QC14.RouteA.Qpe.OuterWeights.GroverUniform QC14.RouteA.Qpe.OuterWeights.SineWindowPrep
open Operator Matrix
open scoped Matrix ComplexOrder MatrixOrder

/-- `|W₀₀|²` of a word read off its cyclotomic certificate. -/
theorem liInnerW00_normSq_cyc (w : List Gate1) :
    Complex.normSq ((wordToCircuit1 w).eval.1 0 0) =
      (evalWordCyc w).a.normSqZ2.toReal / ((2 ^ (evalWordCyc w).k : ℕ) : ℝ) := by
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
  have hDR : ((2 ^ M.k : ℕ) : ℝ) = (2 ^ M.k : ℝ) := by simp
  rw [hW0, map_mul, Complex.normSq_ofReal, ← sq, hpow_sq, ← Cyc8.normSqZ2_toReal, hDR]; ring

theorem liInnerCheckWord_sound {tExpected epsNum epsDen : ℕ} {w : List Gate1}
    (hok : liInnerCheckWord tExpected epsNum epsDen w = true) :
    (wordToCircuit1 w).count PrimitiveGate.T = tExpected ∧
      liInnerL1 (wordToCircuit1 w).eval ≤ (epsNum : ℝ) / (epsDen : ℝ) := by
  dsimp only [liInnerCheckWord] at hok
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, and_assoc] at hok
  rcases hok with ⟨ht, hepsD, hboundB⟩
  rw [wordCountT_eq] at ht
  refine ⟨ht, ?_⟩
  set M := evalWordCyc w
  set W := (wordToCircuit1 w).eval
  set D : ℕ := 2 ^ M.k
  have hDpos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr (Nat.two_pow_pos _)
  have hDne : (D : ℝ) ≠ 0 := ne_of_gt hDpos
  have hnormW : Complex.normSq (W.1 0 0) = M.a.normSqZ2.toReal / (D : ℝ) :=
    liInnerW00_normSq_cyc w
  set qZ2 := M.a.normSqZ2
  have hq_eq : qZ2.toReal = (D : ℝ) * Complex.normSq (W.1 0 0) := by
    rw [hnormW]; field_simp [hDne]
  have hge := Z2.toReal_nonneg_of_geZero hboundB
  simp only [Z2.toReal_sub, Z2.toReal_ofNat, Z2.toReal_scaleNat, Z2.toReal_mul, hq_eq,
    Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at hge
  have hepsD_pos : (0 : ℝ) < (epsDen : ℝ) := Nat.cast_pos.mpr hepsD
  have hscale_pos : (0 : ℝ) < (epsDen : ℝ) * (1024 * (D : ℝ) ^ 3) := by positivity
  have hmul_le : liInnerL1 W * ((epsDen : ℝ) * (1024 * (D : ℝ) ^ 3)) ≤
      ((epsNum : ℝ) / (epsDen : ℝ)) * ((epsDen : ℝ) * (1024 * (D : ℝ) ^ 3)) := by
    have hcel : ((epsNum : ℝ) / (epsDen : ℝ)) * ((epsDen : ℝ) * (1024 * (D : ℝ) ^ 3)) =
        (epsNum : ℝ) * 1024 * (D : ℝ) ^ 3 := by
      field_simp [ne_of_gt hepsD_pos]
    rw [hcel]
    dsimp only [liInnerL1] at hge ⊢
    linarith
  exact le_of_mul_le_mul_right hmul_le hscale_pos

theorem liInnerWord21_ok :
    liInnerCheckWord 21 2 (10 ^ 12) liInnerWord21 = true := by decide +kernel

theorem liInnerWord21_count : wordCountT liInnerWord21 = 21 := rfl

theorem liInnerWord21_T : (wordToCircuit1 liInnerWord21).count PrimitiveGate.T = 21 :=
  (wordCountT_eq liInnerWord21).symm.trans liInnerWord21_count

theorem liInnerWord21_cyc_k : (evalWordCyc liInnerWord21).k = 12 := by decide +kernel

theorem liInnerWord21_cyc_u : (evalWordCyc liInnerWord21).a.normSqZ2.u = ⟨false, 1714⟩ := by
  decide +kernel

theorem liInnerWord21_cyc_v : (evalWordCyc liInnerWord21).a.normSqZ2.v = ⟨true, 413⟩ := by
  decide +kernel

theorem liInnerW00_normSq :
    Complex.normSq ((wordToCircuit1 liInnerWord21).eval.1 0 0) =
      857 / 2048 - 413 * √2 / 4096 := by
  rw [liInnerW00_normSq_cyc, liInnerWord21_cyc_k, Z2.toReal, liInnerWord21_cyc_u,
    liInnerWord21_cyc_v]
  simp only [SInt.toReal, Bool.false_eq_true, ↓reduceIte]
  push_cast
  ring

theorem liInnerL1_word21 :
    liInnerL1 (wordToCircuit1 liInnerWord21).eval ≤ 2 / 10 ^ 12 := by
  have h := (liInnerCheckWord_sound liInnerWord21_ok).2
  exact_mod_cast h

end QC14.RouteA.Prep.Inner

end

end
