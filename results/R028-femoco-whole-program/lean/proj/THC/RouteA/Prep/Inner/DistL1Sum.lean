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
Unit U6 phase 2: the column `L1` distance of the Li inner prepare. The basis map
`liIdx` is injective, so the distance is the distance of the initializer amplitudes, which reduces
to the Grover column profile on the 128 index/flag states.
-/
module

public import THC.RouteA.Prep.Inner.DistKetMid
public import THC.RouteA.Prep.Inner.DistL1Grover
public import THC.RouteA.Prep.Inner.UniformWord
public import THC.RouteA.Prep.Inner.Packet

/-!
# Li inner PREP, phase 2: column `L1`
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

/-- Sums over the image of an injective map. -/
theorem liSum_transfer {T O : Type*} [Fintype T] [Fintype O] [DecidableEq O]
    (idx : T → O) (hinj : Function.Injective idx) (F : ℂ → ℂ → ℝ) (hF : F 0 0 = 0)
    (a1 a2 : T → ℂ) :
    (∑ o : O, F (∑ t : T, if idx t = o then a1 t else 0)
      (∑ t : T, if idx t = o then a2 t else 0)) = ∑ t : T, F (a1 t) (a2 t) := by
  classical
  have key : ∀ o : O, F (∑ t, if idx t = o then a1 t else 0) (∑ t, if idx t = o then a2 t else 0)
      = ∑ t, if idx t = o then F (a1 t) (a2 t) else 0 := by
    intro o
    by_cases h : ∃ t0, idx t0 = o
    · obtain ⟨t0, rfl⟩ := h
      simp only [hinj.eq_iff, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    · push_neg at h
      simp only [h, if_false, Finset.sum_const_zero, hF]
  rw [Finset.sum_congr rfl (fun o _ ↦ key o), Finset.sum_comm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]

theorem liNormSq_sqrtHalf : Complex.normSq SelectSwapQROM.sqrtHalf = 1 / 2 := by
  unfold SelectSwapQROM.sqrtHalf
  rw [Complex.normSq_ofReal, Real.mul_self_sqrt (by norm_num)]

theorem liCoin00 : liCoinUnitary.1 0 0 = 0 := by
  have h := liCoin_col_zero_normSq 0
  have hw0 : ((liCoinWeight 0 : ℕ) : ℝ) = 0 := by simp [liCoinWeight]
  rw [hw0, zero_div] at h
  exact Complex.normSq_eq_zero.mp h

theorem liAmp_normSq (u : Unitary (2 ^ 7)) (x : Fin (2 ^ 6)) (c : Fin (2 ^ 4)) :
    Complex.normSq (liAmp u x c) =
      (Complex.normSq (u.1 (liLo x) 0) * ((liCoinWeight c : ℝ) / 256) +
        if c = 0 then Complex.normSq (u.1 (liHiCol x) 0) else 0) / 2 := by
  have hw := liCoin_col_zero_normSq c
  unfold liAmp
  by_cases hc : c = 0
  · have h0 : liCoinUnitary.1 c 0 = 0 := by rw [hc]; exact liCoin00
    have h1 : liCoinUnitary.1 c liJAux4 = 1 := by
      rw [liJAux4_eq, hc]; exact (liInnerPacket_flagOne 0).trans (if_pos rfl)
    have hw0 : ((liCoinWeight c : ℕ) : ℝ) = 0 := by rw [hc]; simp [liCoinWeight]
    rw [h0, h1, if_pos hc, hw0, mul_zero, zero_add, mul_one, Complex.normSq_mul,
      liNormSq_sqrtHalf]
    ring
  · have h1 : liCoinUnitary.1 c liJAux4 = 0 := by
      rw [liJAux4_eq]; exact (liInnerPacket_flagOne c).trans (if_neg hc)
    rw [h1, if_neg hc, mul_zero, add_zero, Complex.normSq_mul, Complex.normSq_mul, hw,
      liNormSq_sqrtHalf]
    ring

theorem liCoinSum_abs (A1 A2 B1 B2 : ℝ) :
    (∑ c : Fin (2 ^ 4),
      |(A1 * ((liCoinWeight c : ℝ) / 256) + (if c = 0 then B1 else 0)) / 2 -
        (A2 * ((liCoinWeight c : ℝ) / 256) + (if c = 0 then B2 else 0)) / 2|) =
      (|A1 - A2| + |B1 - B2|) / 2 := by
  have hterm : ∀ c : Fin (2 ^ 4),
      |(A1 * ((liCoinWeight c : ℝ) / 256) + (if c = 0 then B1 else 0)) / 2 -
        (A2 * ((liCoinWeight c : ℝ) / 256) + (if c = 0 then B2 else 0)) / 2| =
      (|A1 - A2| * ((liCoinWeight c : ℝ) / 256) + (if c = 0 then |B1 - B2| else 0)) / 2 := by
    intro c
    have hw : (0 : ℝ) ≤ (liCoinWeight c : ℝ) / 256 := by positivity
    by_cases hc : c = 0
    · have hw0 : ((liCoinWeight c : ℕ) : ℝ) = 0 := by rw [hc]; simp [liCoinWeight]
      rw [if_pos hc, if_pos hc, if_pos hc, hw0,
        show (A1 * ((0 : ℝ) / 256) + B1) / 2 - (A2 * ((0 : ℝ) / 256) + B2) / 2 = (B1 - B2) / 2 by
          ring, abs_div, abs_two]
      ring
    · rw [if_neg hc, if_neg hc, if_neg hc,
        show (A1 * ((liCoinWeight c : ℝ) / 256) + 0) / 2 - (A2 * ((liCoinWeight c : ℝ) / 256) + 0) / 2
          = (A1 - A2) * ((liCoinWeight c : ℝ) / 256) / 2 by ring,
        abs_div, abs_mul, abs_of_nonneg hw, abs_two]
      ring
  have hsum : (∑ c : Fin (2 ^ 4), (liCoinWeight c : ℝ)) = 256 := by exact_mod_cast liCoinSum
  rw [Finset.sum_congr rfl (fun c _ ↦ hterm c), ← Finset.sum_div, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.sum_div, hsum]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
  ring

@[simp] theorem liLo_val (x : Fin (2 ^ 6)) : (liLo x).val = x.val := rfl

@[simp] theorem liHi_val (x : Fin (2 ^ 6)) : (liHiCol x).val = x.val + 64 := rfl

/-- Column `L1` of two Li inner prepares is the `L1` distance of their index/flag columns. -/
theorem liColL1_general (u1 u2 : Unitary (2 ^ 7)) (rc : Fin (2 ^ 9)) :
    (∑ o : Fin (2 ^ mMidUB 18),
      |Complex.normSq ((liInnerPrepare u1 rc).1 o 0) -
        Complex.normSq ((liInnerPrepare u2 rc).1 o 0)|) =
      ∑ x : Fin (2 ^ 6),
        (|Complex.normSq (u1.1 (liLo x) 0) - Complex.normSq (u2.1 (liLo x) 0)| +
          |Complex.normSq (u1.1 (liHiCol x) 0) - Complex.normSq (u2.1 (liHiCol x) 0)|) := by
  simp only [liPrepare_col]
  refine (liSum_transfer (liIdx rc) (liIdx_injective rc)
    (fun a b ↦ |Complex.normSq a - Complex.normSq b|) (by simp)
    (fun t ↦ liAmp u1 t.1 t.2.2) (fun t ↦ liAmp u2 t.1 t.2.2)).trans ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun x _ ↦ ?_)
  rw [Fintype.sum_prod_type]
  simp only [liAmp_normSq, liCoinSum_abs, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_ofNat]
  ring

theorem liSum_fin64_split (P Q : ℝ) :
    (∑ x : Fin (2 ^ 6), if x.val < 58 then P else Q) = 58 * P + 6 * Q := by
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const]
  have h1 : (Finset.univ.filter (fun x : Fin (2 ^ 6) ↦ x.val < 58)).card = 58 := by decide
  have h2 : (Finset.univ.filter (fun x : Fin (2 ^ 6) ↦ ¬ x.val < 58)).card = 6 := by decide
  rw [h1, h2, nsmul_eq_mul, nsmul_eq_mul]
  norm_num

/-- The Grover index/flag profile against the ideal one: `L1` distance `liInnerL1`. -/
theorem liGroverProfile_L1 (W1 : Unitary 2) :
    (∑ x : Fin (2 ^ 6),
      (|liGroverNsq (Complex.normSq (W1.1 0 0)) x.val - liGroverNsq (8 / 29) x.val| +
        |liGroverNsq (Complex.normSq (W1.1 0 0)) (x.val + 64) -
          liGroverNsq (8 / 29) (x.val + 64)|)) = liInnerL1 W1 := by
  have hq0 : 0 ≤ Complex.normSq (W1.1 0 0) := Complex.normSq_nonneg _
  have hq1 : Complex.normSq (W1.1 0 0) ≤ 1 := by
    have := liUnitary2_normSq_col0_sum W1
    have := Complex.normSq_nonneg (W1.1 1 0)
    linarith
  have hx : ∀ x : Fin (2 ^ 6),
      |liGroverNsq (Complex.normSq (W1.1 0 0)) x.val - liGroverNsq (8 / 29) x.val| +
        |liGroverNsq (Complex.normSq (W1.1 0 0)) (x.val + 64) -
          liGroverNsq (8 / 29) (x.val + 64)| =
      if x.val < 58 then
        |(3 - 4 * (29 / 32 * Complex.normSq (W1.1 0 0))) ^ 2 * Complex.normSq (W1.1 0 0) / 64 -
            1 / 58| +
          |(1 - 4 * (29 / 32 * Complex.normSq (W1.1 0 0))) ^ 2 *
            (1 - Complex.normSq (W1.1 0 0)) / 64 - 0|
      else
        |(1 - 4 * (29 / 32 * Complex.normSq (W1.1 0 0))) ^ 2 * Complex.normSq (W1.1 0 0) / 64 -
            0| +
          |(1 - 4 * (29 / 32 * Complex.normSq (W1.1 0 0))) ^ 2 *
            (1 - Complex.normSq (W1.1 0 0)) / 64 - 0| := by
    intro x
    have hxl := x.isLt
    simp only [Nat.reducePow] at hxl
    rw [liGroverNsq_ideal, liGroverNsq_ideal]
    unfold liGroverNsq
    split_ifs <;> first | omega | rfl | ring_nf
  rw [Finset.sum_congr rfl (fun x _ ↦ hx x), liSum_fin64_split]
  have hL := liGroverNsq_L1 (Complex.normSq (W1.1 0 0)) hq0 hq1
  unfold liInnerL1
  try dsimp only
  linarith [hL]

theorem liColumnL1_grover (rc : Fin (2 ^ 9)) (W1 W2 : Unitary 2)
    (hW2 : Complex.normSq (W2.1 0 0) = 8 / 29) :
    (∑ o : Fin (2 ^ mMidUB 18),
      |Complex.normSq ((liInnerPrepare (prepGroverUnitary 0 6 58 W1) rc).1 o 0) -
        Complex.normSq ((liInnerPrepare (prepGroverUnitary 0 6 58 W2) rc).1 o 0)|) =
      liInnerL1 W1 := by
  rw [liColL1_general]
  simp only [liPrepGrover_normSq, hW2, liLo_val, liHi_val]
  exact liGroverProfile_L1 W1

theorem liInnerColumnL1D
    (rc : Fin (2 ^ 9)) (rotWord : List Gate1) (W_id : Unitary (2 ^ 1))
    (hWid : Complex.normSq (W_id.1 0 0) = 8 / 29) :
    (∑ o' : Fin (2 ^ mMidUB 18),
      |Complex.normSq ((liInnerWordMid rotWord rc).1 o' 0) -
        Complex.normSq ((liInnerMid W_id rc).1 o' 0)|) =
      liInnerL1 (wordToCircuit1 rotWord).eval :=
  liColumnL1_grover rc _ W_id hWid

theorem liInnerColumnL1_word21D (rc : Fin (2 ^ 9)) (W_id : Unitary (2 ^ 1))
    (hWid : Complex.normSq (W_id.1 0 0) = 8 / 29) :
    (∑ o' : Fin (2 ^ mMidUB 18),
      |Complex.normSq ((liMainInner rc).1 o' 0) -
        Complex.normSq ((liInnerMid W_id rc).1 o' 0)|) ≤ 2 / 10 ^ 12 :=
  (liInnerColumnL1D rc liInnerWord21 W_id hWid).trans_le liInnerL1_word21

end QC14.RouteA.Prep.Inner

end

end
