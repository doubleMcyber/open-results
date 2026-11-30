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
Unit U6 phase 2: the alias marginal (`liInnerAliasValid` with the coin weights),
the ideal and implemented quantization records `LiInnerQuant`, and the marginal `L1` bound. This
module also re-exports the other `Dist*` modules for `UniformSpec`.
-/
module

public import THC.RouteA.Prep.Inner.DistMarg
public import THC.RouteA.Prep.Inner.Alias.Index
public import THC.RouteA.Prep.Alias.Packet

/-!
# Li inner PREP, phase 2: quantization and marginal `L1`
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

theorem liRouted_coin (rc : Fin 285) (x b : Fin 58) :
    (∑ c : Fin 16, if liInnerRouted rc x c = b then liCoinWeight c else 0) =
      (if x = b then (liInnerAlias rc x).keep else 0) +
        (if (liInnerAlias rc x).alt = b then 256 - (liInnerAlias rc x).keep else 0) := by
  have hK : (∑ c : Fin 16, if liSwap8 ⟨(liInnerAlias rc x).keep, liInnerKeepLt rc x⟩ c = 0
      then liCoinWeight c else 0) = (liInnerAlias rc x).keep := liCoinKeep _
  have hS : (∑ c : Fin 16, liCoinWeight c) = 256 := liCoinSum
  have hsplit : (∑ c : Fin 16, if liSwap8 ⟨(liInnerAlias rc x).keep, liInnerKeepLt rc x⟩ c = 0
      then liCoinWeight c else 0) +
      (∑ c : Fin 16, if liSwap8 ⟨(liInnerAlias rc x).keep, liInnerKeepLt rc x⟩ c = 0
      then 0 else liCoinWeight c) = 256 := by
    rw [← Finset.sum_add_distrib]
    refine (Finset.sum_congr rfl (fun c _ ↦ ?_)).trans hS
    split_ifs <;> simp
  have hterm : ∀ c : Fin 16, (if liInnerRouted rc x c = b then liCoinWeight c else 0) =
      (if x = b then
        (if liSwap8 ⟨(liInnerAlias rc x).keep, liInnerKeepLt rc x⟩ c = 0
          then liCoinWeight c else 0) else 0) +
      (if (liInnerAlias rc x).alt = b then
        (if liSwap8 ⟨(liInnerAlias rc x).keep, liInnerKeepLt rc x⟩ c = 0
          then 0 else liCoinWeight c) else 0) := by
    intro c
    unfold liInnerRouted
    try dsimp only
    split_ifs <;> simp_all
  have pull : ∀ (p : Prop) [Decidable p] (f : Fin 16 → ℕ),
      (∑ c : Fin 16, if p then f c else 0) = if p then ∑ c : Fin 16, f c else 0 := by
    intro p _ f
    by_cases hp : p <;> simp [hp]
  rw [Finset.sum_congr rfl (fun c _ ↦ hterm c), Finset.sum_add_distrib, pull, pull]
  split_ifs <;> omega

theorem liRouted_sum (rc : Fin 285) (b : Fin 58) :
    (∑ x : Fin 58, ∑ c : Fin 16, if liInnerRouted rc x c = b then liCoinWeight c else 0) =
      (liInnerMantissaFlat rc b).natAbs := by
  obtain ⟨_, hv⟩ := liInnerAliasValid rc
  exact (Finset.sum_congr rfl (fun x _ ↦ liRouted_coin rc x b)).trans (hv b)

theorem liSum_fin64 (g : Fin (2 ^ 6) → ℝ) :
    (∑ x : Fin (2 ^ 6), g x) =
      (∑ x : Fin 58, g ⟨x.val, by omega⟩) + ∑ x : Fin 6, g ⟨58 + x.val, by omega⟩ :=
  Fin.sum_univ_add (a := 58) (b := 6) g

theorem liExact_eq (rc : Fin 285) (b : Fin 58) :
    liExactInnerProb rc b = ∑ x : Fin (2 ^ 6), ∑ c : Fin (2 ^ 4),
      if liInnerDest rc x c = b.val then
        (if x.val < 58 then (liCoinWeight c : ℝ) / 14848 else 0) else 0 := by
  have hR : (∑ x : Fin 58, ∑ c : Fin 16,
      if liInnerRouted rc x c = b then (liCoinWeight c : ℝ) else 0) =
      ((liInnerMantissaFlat rc b).natAbs : ℝ) := by
    exact_mod_cast liRouted_sum rc b
  have h2 : ∀ x : Fin 6, (∑ c : Fin (2 ^ 4),
      if liInnerDest rc (⟨58 + x.val, by omega⟩ : Fin (2 ^ 6)) c = b.val then
        (if (⟨58 + x.val, by omega⟩ : Fin (2 ^ 6)).val < 58 then (liCoinWeight c : ℝ) / 14848
          else 0) else 0) = 0 := by
    intro x
    refine Finset.sum_eq_zero (fun c _ ↦ ?_)
    have hx : ¬ ((⟨58 + x.val, by omega⟩ : Fin (2 ^ 6)).val < 58) := by
      simp only [Fin.val_mk]; omega
    rw [if_neg hx, ite_self]
  unfold liExactInnerProb
  rw [← hR, Finset.sum_div, liSum_fin64, Finset.sum_congr rfl (fun x _ ↦ h2 x),
    Finset.sum_const_zero, add_zero]
  refine Finset.sum_congr rfl (fun x _ ↦ ?_)
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl (fun c _ ↦ ?_)
  unfold liInnerDest
  simp only [Fin.val_mk, x.isLt, ↓reduceDIte, Fin.eta, Fin.val_inj, ↓reduceIte]
  split_ifs <;> simp

theorem liIdeal_marg (W : Unitary 2) (hw : Complex.normSq (W.1 0 0) = 8 / 29) (rc : Fin 285)
    (b : Fin 58) :
    (∑ x : Fin (2 ^ 6), ∑ c : Fin (2 ^ 4),
      if liInnerDest rc x c = b.val then
        Complex.normSq (liAmp (prepGroverUnitary 0 6 58 W) x c) else 0) =
      liExactInnerProb rc b / 2 := by
  rw [liExact_eq, Finset.sum_div]
  refine Finset.sum_congr rfl (fun x _ ↦ ?_)
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl (fun c _ ↦ ?_)
  rw [liAmp_normSq, liPrepGrover_normSq, liPrepGrover_normSq, hw, liGroverNsq_ideal,
    liGroverNsq_ideal, liLo_val, liHi_val]
  split_ifs <;> first | omega | ring_nf

theorem liInnerSupportedD (rc : Fin 285) (m : Fin (2 ^ mMidUB 18))
    (hm : 58 ≤ ((rBLoc 18).extractIndex m).val) :
    (liMainInner ⟨rc.val, by omega⟩).1 m 0 = 0 :=
  liPrepare_supported _ rc m hm

theorem liInnerQuantIdealD (W : Unitary 2) (hw : Complex.normSq (W.1 0 0) = 8 / 29) :
    LiInnerQuant liExactInnerProb (liInnerMid W) := by
  unfold LiInnerQuant
  exact ⟨fun rc m hm ↦ liPrepare_supported _ rc m hm,
    fun rc b si ↦ (liPrepare_marg _ rc b si).trans (liIdeal_marg W hw rc b),
    fun rc si ↦ liPrepare_sig _ rc si⟩

theorem liInnerQuantImplD : LiInnerQuant liInnerMarginal liMainInner := by
  unfold LiInnerQuant
  exact ⟨fun rc m hm ↦ liPrepare_supported _ rc m hm,
    fun rc b si ↦ liInnerMarginal_spinD rc b si,
    fun rc si ↦ liPrepare_sig _ rc si⟩

theorem liSum_b (D : ℕ) (hD : D < 58) (v : ℝ) :
    (∑ b : Fin 58, if D = b.val then v else 0) = v := by
  rw [Finset.sum_eq_single ⟨D, hD⟩]
  · simp
  · intro b _ hb
    rw [if_neg]
    intro h
    exact hb (Fin.ext h.symm)
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem liMargL1_generic (W1 : Unitary 2) (rc : Fin 285) (M : Fin 58 → ℝ)
    (hM : ∀ b, M b = 2 * ∑ x : Fin (2 ^ 6), ∑ c : Fin (2 ^ 4),
      if liInnerDest rc x c = b.val then
        Complex.normSq (liAmp (prepGroverUnitary 0 6 58 W1) x c) else 0) :
    (∑ b : Fin 58, |M b - liExactInnerProb rc b|) ≤ liInnerL1 W1 := by
  have hdiff : ∀ b : Fin 58, M b - liExactInnerProb rc b =
      ∑ x : Fin (2 ^ 6), ∑ c : Fin (2 ^ 4), if liInnerDest rc x c = b.val then
        (2 * Complex.normSq (liAmp (prepGroverUnitary 0 6 58 W1) x c) -
          (if x.val < 58 then (liCoinWeight c : ℝ) / 14848 else 0)) else 0 := by
    intro b
    rw [hM, liExact_eq, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun x _ ↦ ?_)
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun c _ ↦ ?_)
    split_ifs <;> ring
  have hb : ∀ b : Fin 58, |M b - liExactInnerProb rc b| ≤
      ∑ x : Fin (2 ^ 6), ∑ c : Fin (2 ^ 4), if liInnerDest rc x c = b.val then
        |2 * Complex.normSq (liAmp (prepGroverUnitary 0 6 58 W1) x c) -
          (if x.val < 58 then (liCoinWeight c : ℝ) / 14848 else 0)| else 0 := by
    intro b
    rw [hdiff]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun x _ ↦ ?_))
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun c _ ↦ ?_))
    split_ifs <;> simp
  refine (Finset.sum_le_sum (fun b _ ↦ hb b)).trans (le_of_eq ?_)
  rw [← liGroverProfile_L1 W1, Finset.sum_comm]
  refine Finset.sum_congr rfl (fun x _ ↦ ?_)
  rw [Finset.sum_comm]
  have hcb : ∀ c : Fin (2 ^ 4), (∑ b : Fin 58, if liInnerDest rc x c = b.val then
      |2 * Complex.normSq (liAmp (prepGroverUnitary 0 6 58 W1) x c) -
        (if x.val < 58 then (liCoinWeight c : ℝ) / 14848 else 0)| else 0) =
      |2 * Complex.normSq (liAmp (prepGroverUnitary 0 6 58 W1) x c) -
        (if x.val < 58 then (liCoinWeight c : ℝ) / 14848 else 0)| :=
    fun c ↦ liSum_b _ (liInnerDest_lt rc x c) _
  have e : ∀ c : Fin (2 ^ 4),
      |2 * Complex.normSq (liAmp (prepGroverUnitary 0 6 58 W1) x c) -
        (if x.val < 58 then (liCoinWeight c : ℝ) / 14848 else 0)| =
      2 * |(liGroverNsq (Complex.normSq (W1.1 0 0)) x.val * ((liCoinWeight c : ℝ) / 256) +
              (if c = 0 then liGroverNsq (Complex.normSq (W1.1 0 0)) (x.val + 64) else 0)) / 2 -
            (liGroverNsq (8 / 29) x.val * ((liCoinWeight c : ℝ) / 256) +
              (if c = 0 then liGroverNsq (8 / 29) (x.val + 64) else 0)) / 2| := by
    intro c
    have h1 : 2 * Complex.normSq (liAmp (prepGroverUnitary 0 6 58 W1) x c) -
        (if x.val < 58 then (liCoinWeight c : ℝ) / 14848 else 0) =
        2 * ((liGroverNsq (Complex.normSq (W1.1 0 0)) x.val * ((liCoinWeight c : ℝ) / 256) +
              (if c = 0 then liGroverNsq (Complex.normSq (W1.1 0 0)) (x.val + 64) else 0)) / 2 -
            (liGroverNsq (8 / 29) x.val * ((liCoinWeight c : ℝ) / 256) +
              (if c = 0 then liGroverNsq (8 / 29) (x.val + 64) else 0)) / 2) := by
      rw [liAmp_normSq, liPrepGrover_normSq, liPrepGrover_normSq, liLo_val, liHi_val,
        liGroverNsq_ideal x.val, liGroverNsq_ideal (x.val + 64)]
      split_ifs <;> first | omega | ring_nf
    rw [h1, abs_mul, abs_two]
  rw [Finset.sum_congr rfl (fun c _ ↦ hcb c), Finset.sum_congr rfl (fun c _ ↦ e c),
    ← Finset.mul_sum, liCoinSum_abs]
  ring

theorem liInnerMarginalL1D (rc : Fin 285) : (∑ b : Fin 58,
    |liInnerMarginal rc b - liExactInnerProb rc b|) ≤
      liInnerL1 (wordToCircuit1 liInnerWord21).eval :=
  liMargL1_generic _ rc (liInnerMarginal rc) (liMarginal_eq rc)

theorem liInnerMarginalL1_word21D (rc : Fin 285) :
    (∑ b : Fin 58, |liInnerMarginal rc b - liExactInnerProb rc b|) ≤ 2 / 10 ^ 12 :=
  (liInnerMarginalL1D rc).trans liInnerL1_word21

end QC14.RouteA.Prep.Inner

end

end
