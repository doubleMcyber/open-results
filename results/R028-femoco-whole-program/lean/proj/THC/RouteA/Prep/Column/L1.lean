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

Modified 2026 (QC14 route A): column-0 L1 distance of unit U5 phase F (outer PREP export),
statements moved from the stage-1 file OuterFSpec.lean.
-/
module

public import THC.RouteA.Prep.Column.Ideal

/-!
# U5 phase F: column-0 L1 distance

The column-0 terms of `liPrepOutUnit` are indexed injectively by `(a, c, s)`, so the L1 distance
between implementation and ideal is a sum over terms. Summing packet and spin leaves
`Σ_a (|G(a + 512)|² + ||G(a)|² - [a < 361]/361|)` for the Grover column `G`, whose explicit
profile `liOutGroverNsq` gives `liGroverL1`.
-/

@[expose] public section

namespace QC14.RouteA.Prep

open QuantumComputationSpecs QuantumComputationSpecs.Algorithms
  QuantumComputationSpecs.Algorithms.P450GroundEnergy
  QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution
open QuantumComputation.Specs QuantumComputation.Specs.P450
open QC14.RouteA.Select
open QC14.RouteA.Prep.OuterWeights.GroverUniform
open QC14.RouteA.Qpe.OuterWeights.GroverUniform QC14.RouteA.Qpe.OuterWeights.SineWindowPrep
open QC14.RouteA.Prep.Route
open QC14.RouteA.Prep.OuterCol
open Operator Matrix QProg
open scoped Matrix ComplexOrder MatrixOrder

/-! ## Ideal Grover column and per-term distance -/

theorem liIdealNsq (W : Unitary (2 ^ 1)) (hW : Complex.normSq (W.1 0 0) = 128 / 361)
    (y : Fin (2 ^ 10)) :
    Complex.normSq ((prepGroverUnitary 0 9 361 W).1 y 0) = if y.val < 361 then 1 / 361 else 0 := by
  rw [liOutGrover_normSq, hW]
  unfold liOutGroverNsq
  split_ifs <;> norm_num

theorem liColAmp_abs (u₁ u₂ : Unitary (2 ^ 10))
    (hu : ∀ y : Fin (2 ^ 10), 512 ≤ y.val → Complex.normSq (u₂.1 y 0) = 0)
    (a : Fin (2 ^ 9)) (c : Fin (2 ^ 4)) (s : Fin (2 ^ 1)) :
    |Complex.normSq (liColAmp u₁ (a, c, s)) - Complex.normSq (liColAmp u₂ (a, c, s))| =
      (if c = 0 then Complex.normSq (u₁.1 ⟨a.val + 512, by omega⟩ 0) else 0) / 2 +
        (liCoinWeight c : ℝ) / 512 *
          |Complex.normSq (u₁.1 ⟨a.val, by omega⟩ 0) -
            Complex.normSq (u₂.1 ⟨a.val, by omega⟩ 0)| := by
  rw [liColAmp_normSq, liColAmp_normSq]
  dsimp only
  rw [hu ⟨a.val + 512, by omega⟩ (Nat.le_add_left 512 a.val)]
  by_cases hc : c = 0
  · subst hc
    have hw0 : liCoinWeight 0 = 0 := rfl
    simp only [hw0, Nat.cast_zero, mul_zero, zero_div, add_zero, sub_zero, zero_mul, ite_true]
    exact abs_of_nonneg (div_nonneg (Complex.normSq_nonneg _) (by norm_num))
  · simp only [hc, ite_false, zero_div, zero_add]
    rw [show ∀ x y w : ℝ, x * w / 512 - y * w / 512 = w / 512 * (x - y) from
      fun _ _ _ ↦ by ring, abs_mul, abs_of_nonneg (by positivity)]

theorem liSum_cs (N D : Fin (2 ^ 9) → ℝ) :
    (∑ a : Fin (2 ^ 9), ∑ c : Fin (2 ^ 4), ∑ _s : Fin (2 ^ 1),
      ((if c = 0 then N a else 0) / 2 + (liCoinWeight c : ℝ) / 512 * D a)) =
      ∑ a : Fin (2 ^ 9), (N a + D a) := by
  have hw : (∑ c : Fin (2 ^ 4), (liCoinWeight c : ℝ)) = 256 := by exact_mod_cast liCoinSum
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have h1 : ∀ c : Fin (2 ^ 4), (∑ _s : Fin (2 ^ 1),
      ((if c = 0 then N a else 0) / 2 + (liCoinWeight c : ℝ) / 512 * D a)) =
        (if c = 0 then N a else 0) + D a / 256 * liCoinWeight c := by
    intro c
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  rw [Finset.sum_congr rfl fun c _ ↦ h1 c, Finset.sum_add_distrib, Finset.sum_ite_eq',
    if_pos (Finset.mem_univ _), ← Finset.mul_sum, hw]
  ring

theorem liSum_lt361 (P Q : ℝ) :
    (∑ a : Fin (2 ^ 9), if a.val < 361 then P else Q) = 361 * P + 151 * Q := by
  have h : ∀ a : Fin (2 ^ 9), (if a.val < 361 then P else Q) =
      Q + (if a.val < 361 then P - Q else 0) := by
    intro a
    split_ifs <;> ring
  rw [Finset.sum_congr rfl fun a _ ↦ h a, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, ← Finset.sum_filter, Finset.sum_const,
    liCard_filter_val_lt (d := 2 ^ 9) (M := 361) (by norm_num), nsmul_eq_mul, nsmul_eq_mul]
  push_cast
  ring

theorem liOutNsq_split (q : ℝ) (a : Fin (2 ^ 9)) :
    liOutGroverNsq q (a.val + 512) +
        |liOutGroverNsq q a.val - (if a.val < 361 then (1 : ℝ) / 361 else 0)| =
      if a.val < 361 then
        (1 - 4 * (361 / 512 * q)) ^ 2 * (1 - q) / 512 +
          |(3 - 4 * (361 / 512 * q)) ^ 2 * q / 512 - 1 / 361|
      else
        (1 - 4 * (361 / 512 * q)) ^ 2 * (1 - q) / 512 +
          |(1 - 4 * (361 / 512 * q)) ^ 2 * q / 512 - 0| := by
  have ha : a.val < 512 := a.isLt
  have h1 : ¬ (a.val + 512 < 361) := by omega
  have h2 : ¬ (a.val + 512 < 512) := by omega
  unfold liOutGroverNsq
  by_cases h : a.val < 361
  · simp only [h, h1, h2, ite_true, ite_false]
  · simp only [h, h1, h2, ha, ite_true, ite_false]

theorem liOutL1_alg (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    361 * ((1 - 4 * (361 / 512 * q)) ^ 2 * (1 - q) / 512 +
          |(3 - 4 * (361 / 512 * q)) ^ 2 * q / 512 - 1 / 361|) +
      151 * ((1 - 4 * (361 / 512 * q)) ^ 2 * (1 - q) / 512 +
          |(1 - 4 * (361 / 512 * q)) ^ 2 * q / 512 - 0|) =
    2 * (1 - 361 / 512 * q) * (1 - 4 * (361 / 512 * q)) ^ 2 := by
  set p : ℝ := 361 / 512 * q with hpdef
  have hq : q = 512 / 361 * p := by rw [hpdef]; ring
  have hp1 : p ≤ 361 / 512 := by rw [hpdef]; linarith
  have hA : (3 - 4 * p) ^ 2 * q / 512 - 1 / 361 = -((1 - p) * (1 - 4 * p) ^ 2 / 361) := by
    rw [hq]; ring
  have hB : 0 ≤ (1 - p) * (1 - 4 * p) ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
  rw [hA, sub_zero, abs_neg, abs_of_nonneg (div_nonneg hB (by norm_num)),
    abs_of_nonneg (div_nonneg (mul_nonneg (sq_nonneg _) hq0) (by norm_num) :
      (0 : ℝ) ≤ (1 - 4 * p) ^ 2 * q / 512)]
  rw [hq]; ring

theorem liOutL1 (W : Unitary 2) :
    361 * ((1 - 4 * (361 / 512 * Complex.normSq (W.1 0 0))) ^ 2 *
            (1 - Complex.normSq (W.1 0 0)) / 512 +
          |(3 - 4 * (361 / 512 * Complex.normSq (W.1 0 0))) ^ 2 * Complex.normSq (W.1 0 0) / 512 -
            1 / 361|) +
      151 * ((1 - 4 * (361 / 512 * Complex.normSq (W.1 0 0))) ^ 2 *
            (1 - Complex.normSq (W.1 0 0)) / 512 +
          |(1 - 4 * (361 / 512 * Complex.normSq (W.1 0 0))) ^ 2 * Complex.normSq (W.1 0 0) / 512 -
            0|) =
    liGroverL1 W := by
  have h := liUnitary2_normSq_col0_sum W
  exact liOutL1_alg _ (Complex.normSq_nonneg _)
    (le_trans (le_add_of_nonneg_right (Complex.normSq_nonneg _)) h.le)

/-! ## The L1 equality -/

theorem liPrepOutWordL1 (rotWord : List Gate1) (W_id : Unitary (2 ^ 1))
    (hWid : Complex.normSq (W_id.1 0 0) = 128 / 361) :
    (∑ o' : Fin (2 ^ mOutUB 9),
      |Complex.normSq ((liPrepOutWordImpl rotWord).1 o' 0) -
        Complex.normSq ((liPrepOutWordIdeal W_id).1 o' 0)|) =
      liGroverL1 (wordToCircuit1 rotWord).eval := by
  have hu₂ := liIdealNsq W_id hWid
  have hu₂' : ∀ y : Fin (2 ^ 10), 512 ≤ y.val →
      Complex.normSq ((prepGroverUnitary 0 9 361 W_id).1 y 0) = 0 := by
    intro y hy
    rw [hu₂, if_neg (by omega)]
  have hsum := liSum_col_inj liColIdx liColIdx_injective
    (liColAmp (prepGroverUnitary 0 9 361 (wordToCircuit1 rotWord).eval))
    (liColAmp (prepGroverUnitary 0 9 361 W_id))
    (fun x y ↦ |Complex.normSq x - Complex.normSq y|) (by simp) Finset.univ
  simp only [Finset.mem_univ, ite_true] at hsum
  show (∑ o' : Fin (2 ^ mOutUB 9),
      |Complex.normSq ((liPrepOutUnit (prepGroverUnitary 0 9 361
          (wordToCircuit1 rotWord).eval)).1 o' 0) -
        Complex.normSq ((liPrepOutUnit (prepGroverUnitary 0 9 361 W_id)).1 o' 0)|) = _
  simp only [liPrepOutUnit_col]
  rw [hsum]
  simp only [Fintype.sum_prod_type, liColAmp_abs _ _ hu₂']
  simp only [liOutGrover_normSq (wordToCircuit1 rotWord).eval, hu₂]
  refine (liSum_cs _ _).trans ?_
  refine (Finset.sum_congr rfl fun a _ ↦ liOutNsq_split _ a).trans ?_
  exact (liSum_lt361 _ _).trans (liOutL1 _)

end QC14.RouteA.Prep
