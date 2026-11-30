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

Modified 2026 (QC14 route A): ideal weights of unit U5 phase F (outer PREP export),
statements moved from the stage-1 file OuterFSpec.lean.
-/
module

public import THC.RouteA.Prep.Column.Col

/-!
# U5 phase F: ideal outer weights

With `|W₀₀|² = 128/361` the Grover column is `1/361` on `l < 361` and zero elsewhere, so the
column-0 term `(a, c, s)` has weight `[a < 361] / 361 · liCoinWeight c / 512`. Reindexing the
address by `liFrame` and routing by `liRoutedIdx` gives the outer weights `liOuterWeightPerm
liOrder` (`liAliasWeight`, `liCoinKeep`, `liCoinReject`).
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

/-! ## Weight of a column-0 term -/

theorem liH_normSq (s : Fin (2 ^ 1)) : Complex.normSq (Qubit.H.1 s 0) = 1 / 2 := by
  have hH := QC14.RouteA.Prep.Coin4.qubit_H_entries
  have h : Complex.normSq (((1 / √2 : ℝ) : ℂ)) = 1 / 2 := by
    rw [Complex.normSq_ofReal, ← sq, div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  have key : ∀ s : Fin (2 ^ 1), s = 0 ∨ s = 1 := by decide
  rcases key s with rfl | rfl
  · rw [hH.1, h]
  · rw [hH.2.1, h]

theorem liCoin_zero_zero : liCoinCircuit.eval.1 0 0 = 0 := by
  have h := liCoin_col_zero_normSq 0
  have h0 : liCoinWeight 0 = 0 := rfl
  rw [h0, Nat.cast_zero, zero_div] at h
  exact Complex.normSq_eq_zero.mp h

theorem liColAmp_normSq (u : Unitary (2 ^ 10)) (t : Fin (2 ^ 9) × Fin (2 ^ 4) × Fin (2 ^ 1)) :
    Complex.normSq (liColAmp u t) =
      (if t.2.1 = 0 then Complex.normSq (u.1 ⟨t.1.val + 512, by omega⟩ 0) else 0) / 2 +
        Complex.normSq (u.1 ⟨t.1.val, by omega⟩ 0) * liCoinWeight t.2.1 / 512 := by
  obtain ⟨a, c, s⟩ := t
  have e0 : (⟨a.val + 512 * (0 : Fin 2).val, by omega⟩ : Fin (2 ^ 10)) = ⟨a.val, by omega⟩ :=
    Fin.ext (by simp)
  have e1 : (⟨a.val + 512 * (1 : Fin 2).val, by omega⟩ : Fin (2 ^ 10)) =
      ⟨a.val + 512, by omega⟩ := Fin.ext (by simp)
  have c0 : (⟨(0 : Fin 2).val, by omega⟩ : Fin (2 ^ 4)) = 0 := Fin.ext rfl
  have c1 : (⟨(1 : Fin 2).val, by omega⟩ : Fin (2 ^ 4)) = 1 := Fin.ext rfl
  simp only [liColAmp, Fin.sum_univ_two, e0, e1, c0, c1, liCoin_col_one]
  by_cases hc : c = 0
  · subst hc
    have hw0 : liCoinWeight 0 = 0 := rfl
    simp only [liCoin_zero_zero, eq_self_iff_true, if_true, zero_mul, mul_zero, zero_add,
      one_mul, Complex.normSq_mul, liH_normSq, hw0, Nat.cast_zero]
    ring
  · simp only [hc, if_false, zero_mul, mul_zero, add_zero, Complex.normSq_mul, liH_normSq,
      liCoin_col_zero_normSq]
    ring

/-! ## Address frame and routing -/

theorem liColIdx_frame (x : Fin 361) (c : Fin (2 ^ 4)) (s : Fin (2 ^ 1)) :
    ((rXoLoc 9).extractIndex (liColIdx (liFrame ⟨x.val, by omega⟩, c, s))).val =
        (liRoutedIdx x c).val ∧
      (rSigOutLoc 9).extractIndex (liColIdx (liFrame ⟨x.val, by omega⟩, c, s)) = s :=
  liPostBits_extract x s c

theorem liFrame_lt (x : Fin 361) : (liFrame ⟨x.val, by omega⟩).val < 361 := by
  rw [liExtPerm512_lt _ _ x.isLt]
  exact Fin.isLt _

theorem liSum_frame (G : Fin (2 ^ 9) → ℝ) (hG : ∀ a : Fin (2 ^ 9), 361 ≤ a.val → G a = 0) :
    ∑ a, G a = ∑ x : Fin 361, G (liFrame ⟨x.val, by omega⟩) := by
  have hinj : ∀ x ∈ (Finset.univ : Finset (Fin 361)), ∀ y ∈ (Finset.univ : Finset (Fin 361)),
      liFrame ⟨x.val, by omega⟩ = liFrame ⟨y.val, by omega⟩ → x = y := by
    intro x _ y _ h
    have := congrArg Fin.val (liFrame.injective h)
    exact Fin.ext this
  rw [← Finset.sum_image hinj]
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro a _ ha
  apply hG
  by_contra hlt
  push_neg at hlt
  apply ha
  rw [Finset.mem_image]
  have hx : (liFrame.symm a).val < 361 := by
    rw [liExtPerm512_symm_lt _ _ hlt]
    exact Fin.isLt _
  refine ⟨⟨(liFrame.symm a).val, hx⟩, Finset.mem_univ _, ?_⟩
  show liFrame ⟨(liFrame.symm a).val, _⟩ = a
  rw [Fin.eta, Equiv.apply_symm_apply]

theorem liRouted_weight (xo : Fin 361) :
    (∑ x : Fin 361, ∑ c : Fin (2 ^ 4), if liRoutedIdx x c = xo then liCoinWeight c else 0) =
      liOuterWeightPerm liOrder xo := by
  have hx : ∀ x : Fin 361,
      (∑ c : Fin (2 ^ 4), if liRoutedIdx x c = xo then liCoinWeight c else 0) =
        (if x = xo then (liAliasTable x).keep else 0) +
          (if (liAliasTable x).alt = xo then 256 - (liAliasTable x).keep else 0) := by
    intro x
    have hk := liCoinKeep ⟨(liAliasTable x).keep, liAliasKeepLt x⟩
    have hr := liCoinReject ⟨(liAliasTable x).keep, liAliasKeepLt x⟩
    have hsplit : ∀ c : Fin (2 ^ 4), (if liRoutedIdx x c = xo then liCoinWeight c else 0) =
        (if x = xo then (if liSwap8 ⟨(liAliasTable x).keep, liAliasKeepLt x⟩ c = 0 then
          liCoinWeight c else 0) else 0) +
        (if (liAliasTable x).alt = xo then (if liSwap8 ⟨(liAliasTable x).keep, liAliasKeepLt x⟩ c ≠ 0
          then liCoinWeight c else 0) else 0) := by
      intro c
      have hR : liRoutedIdx x c = if liSwap8 ⟨(liAliasTable x).keep, liAliasKeepLt x⟩ c = 0
          then x else (liAliasTable x).alt := rfl
      rw [hR]
      by_cases hs : liSwap8 ⟨(liAliasTable x).keep, liAliasKeepLt x⟩ c = 0
      · have hs' : ¬ (liSwap8 ⟨(liAliasTable x).keep, liAliasKeepLt x⟩ c ≠ 0) := fun h ↦ h hs
        rw [if_pos hs, if_pos hs, if_neg hs', ite_self, add_zero]
      · have hs' : liSwap8 ⟨(liAliasTable x).keep, liAliasKeepLt x⟩ c ≠ 0 := hs
        rw [if_neg hs, if_neg hs, if_pos hs', ite_self, zero_add]
    rw [Finset.sum_congr rfl fun c _ ↦ hsplit c, Finset.sum_add_distrib]
    refine congrArg₂ (· + ·) ?_ ?_
    · by_cases h : x = xo
      · simp only [if_pos h]
        exact hk
      · simp only [if_neg h, Finset.sum_const_zero]
    · by_cases h : (liAliasTable x).alt = xo
      · simp only [if_pos h]
        exact hr
      · simp only [if_neg h, Finset.sum_const_zero]
  rw [Finset.sum_congr rfl fun x _ ↦ hx x, Finset.sum_add_distrib]
  rw [Finset.sum_ite_eq', if_pos (Finset.mem_univ xo)]
  exact liAliasWeight xo

theorem liSum_col_normSq {T O : Type*} [Fintype T] [Fintype O] [DecidableEq O]
    (κ : T → O) (hκ : Function.Injective κ) (A : T → ℂ) (S : Finset O) :
    (∑ o ∈ S, Complex.normSq (∑ t, if o = κ t then A t else 0)) =
      ∑ t, if κ t ∈ S then Complex.normSq (A t) else 0 :=
  liSum_col_inj κ hκ A A (fun x _ ↦ Complex.normSq x) (by simp) S

theorem liSum_spin (A : Prop) [Decidable A] (K : ℝ) (so : Fin 2) :
    (∑ s : Fin (2 ^ 1), if A ∧ s = so then K else 0) = if A then K else 0 := by
  by_cases hA : A
  · simp only [hA, true_and]
    rw [Finset.sum_ite_eq']
    simp
  · simp [hA]

/-! ## The ideal unit -/

theorem liPrepOutWordWeights (W_ideal : Unitary (2 ^ 1))
    (hW : Complex.normSq (W_ideal.1 0 0) = 128 / 361) :
    LiPrepOutValidForWeights (liOuterWeightPerm liOrder) (liPrepOutWordIdeal W_ideal) := by
  have hnu : ∀ y : Fin (2 ^ 10), Complex.normSq ((prepGroverUnitary 0 9 361 W_ideal).1 y 0) =
      if y.val < 361 then 1 / 361 else 0 := by
    intro y
    rw [liOutGrover_normSq, hW]
    unfold liOutGroverNsq
    split_ifs <;> norm_num
  have hamp : ∀ t, Complex.normSq (liColAmp (prepGroverUnitary 0 9 361 W_ideal) t) =
      (if t.1.val < 361 then 1 / 361 else 0) * liCoinWeight t.2.1 / 512 := by
    intro t
    rw [liColAmp_normSq, hnu, hnu]
    simp [show ¬ (t.1.val + 512 < 361) by omega]
  have hzero : ∀ t : Fin (2 ^ 9) × Fin (2 ^ 4) × Fin (2 ^ 1), ¬ (t.1.val < 361) →
      liColAmp (prepGroverUnitary 0 9 361 W_ideal) t = 0 := by
    intro t ht
    apply Complex.normSq_eq_zero.mp
    rw [hamp, if_neg ht]
    ring
  have hcol := liPrepOutUnit_col (prepGroverUnitary 0 9 361 W_ideal)
  refine ⟨fun o ho ↦ ?_, fun xo so ↦ ?_⟩
  · show (liPrepOutUnit (prepGroverUnitary 0 9 361 W_ideal)).1 o 0 = 0
    rw [hcol]
    refine Finset.sum_eq_zero fun t _ ↦ ?_
    split_ifs with h
    · by_cases ha : t.1.val < 361
      · exfalso
        obtain ⟨a, c, s⟩ := t
        have hx : (liFrame.symm a).val < 361 := by
          rw [liExtPerm512_symm_lt _ _ ha]
          exact Fin.isLt _
        have ha' : liFrame ⟨(⟨(liFrame.symm a).val, hx⟩ : Fin 361).val, by omega⟩ = a := by
          show liFrame ⟨(liFrame.symm a).val, _⟩ = a
          rw [Fin.eta, Equiv.apply_symm_apply]
        have hext := (liColIdx_frame ⟨(liFrame.symm a).val, hx⟩ c s).1
        rw [ha', ← h] at hext
        have := (liRoutedIdx ⟨(liFrame.symm a).val, hx⟩ c).isLt
        omega
      · exact hzero t ha
    · rfl
  · show (∑ o ∈ Finset.univ.filter (fun o : Fin (2 ^ mOutUB 9) ↦
        ((rXoLoc 9).extractIndex o).val = xo.val ∧ (rSigOutLoc 9).extractIndex o = so),
        Complex.normSq ((liPrepOutUnit (prepGroverUnitary 0 9 361 W_ideal)).1 o 0)) = _
    simp only [hcol]
    rw [liSum_col_normSq liColIdx liColIdx_injective]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.sum_prod_type]
    rw [liSum_frame _ (fun a ha ↦ Finset.sum_eq_zero fun c _ ↦ Finset.sum_eq_zero fun s _ ↦ by
      rw [hamp]; simp [show ¬ a.val < 361 by omega])]
    have hterm : ∀ (x : Fin 361) (c : Fin (2 ^ 4)),
        (∑ s : Fin (2 ^ 1),
          if ((rXoLoc 9).extractIndex (liColIdx (liFrame ⟨x.val, by omega⟩, c, s))).val = xo.val ∧
              (rSigOutLoc 9).extractIndex (liColIdx (liFrame ⟨x.val, by omega⟩, c, s)) = so then
            Complex.normSq (liColAmp (prepGroverUnitary 0 9 361 W_ideal)
              (liFrame ⟨x.val, by omega⟩, c, s))
          else 0) =
        if liRoutedIdx x c = xo then (liCoinWeight c : ℝ) / (2 * 92416) else 0 := by
      intro x c
      simp only [(liColIdx_frame x c _).1, (liColIdx_frame x c _).2, hamp, if_pos (liFrame_lt x),
        Fin.val_inj]
      rw [liSum_spin]
      split_ifs <;> ring
    have hR : ((liOuterWeightPerm liOrder xo : ℕ) : ℝ) =
        ∑ x : Fin 361, ∑ c : Fin (2 ^ 4),
          if liRoutedIdx x c = xo then (liCoinWeight c : ℝ) else 0 := by
      rw [← liRouted_weight xo]
      simp only [Nat.cast_sum, Nat.cast_ite, Nat.cast_zero]
    calc _ = ∑ x : Fin 361, ∑ c : Fin (2 ^ 4),
          (if liRoutedIdx x c = xo then (liCoinWeight c : ℝ) / (2 * 92416) else 0) :=
          Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun c _ ↦ hterm x c
      _ = _ := by
          rw [hR, Finset.sum_div]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun c _ ↦ ?_
          split_ifs <;> simp

theorem liIdealValid : LiPrepOutValidPerm512 liXoEquiv liPrepOutIdeal := by
  exact liPrepOutValidPerm512_of_weights _ (liPrepOutWordWeights liIdealCoin liIdealCoin_normSq)

end QC14.RouteA.Prep
