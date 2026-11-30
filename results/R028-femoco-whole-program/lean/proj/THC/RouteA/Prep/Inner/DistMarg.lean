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
Unit U6 phase 2: support, spin halves and the `(b, spin)` marginals of any Li
inner prepare `liInnerPrepare u`, as sums over the initializer amplitudes `liAmp u x c`.
-/
module

public import THC.RouteA.Prep.Inner.DistL1Sum

/-!
# Li inner PREP, phase 2: support and marginals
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

/-- Filtered sums over the image of an injective map. -/
theorem liSum_transfer1 {T O : Type*} [Fintype T] [Fintype O] [DecidableEq O]
    (idx : T → O) (hinj : Function.Injective idx) (P : O → Prop) [DecidablePred P]
    (a : T → ℂ) :
    (∑ o ∈ Finset.univ.filter P, Complex.normSq (∑ t : T, if idx t = o then a t else 0)) =
      ∑ t : T, if P (idx t) then Complex.normSq (a t) else 0 := by
  classical
  rw [Finset.sum_filter]
  have key : ∀ o : O, (if P o then Complex.normSq (∑ t, if idx t = o then a t else 0) else 0)
      = ∑ t, if idx t = o then (if P (idx t) then Complex.normSq (a t) else 0) else 0 := by
    intro o
    by_cases h : ∃ t0, idx t0 = o
    · obtain ⟨t0, rfl⟩ := h
      simp only [hinj.eq_iff, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    · push_neg at h
      simp only [h, if_false, Finset.sum_const_zero, Complex.normSq_zero, ite_self]
  rw [Finset.sum_congr rfl (fun o _ ↦ key o), Finset.sum_comm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]

theorem liInnerDest_lt (rc : Fin 285) (j : Fin 64) (c : Fin 16) : liInnerDest rc j c < 58 := by
  unfold liInnerDest
  split_ifs
  · exact Fin.isLt _
  · omega

theorem liIdx_b (rc : Fin 285) (t : Fin (2 ^ 6) × Fin 2 × Fin (2 ^ 4)) :
    ((rBLoc 18).extractIndex (liIdx ⟨rc.val, by omega⟩ t)).val = liInnerDest rc t.1 t.2.2 := by
  obtain ⟨x, s, c⟩ := t
  try dsimp only
  unfold liInnerDest
  split_ifs with hx
  · exact (liInnerPost_extract rc ⟨x.val, hx⟩ s c).1
  · exact (liInnerPost_padded ⟨rc.val, by omega⟩ x (by omega) s c).1

theorem liIdx_sig (rc : Fin (2 ^ 9)) (t : Fin (2 ^ 6) × Fin 2 × Fin (2 ^ 4)) :
    (rSigInLoc 18).extractIndex (liIdx rc t) = t.2.1 :=
  liInnerPost_sig rc t.1 t.2.1 t.2.2

/-- Support: `b < 58` on rows `rc < 285`, for any index/flag unitary `u`. -/
theorem liPrepare_supported (u : Unitary (2 ^ 7)) (rc : Fin 285) (m : Fin (2 ^ mMidUB 18))
    (hm : 58 ≤ ((rBLoc 18).extractIndex m).val) :
    (liInnerPrepare u ⟨rc.val, by omega⟩).1 m 0 = 0 := by
  rw [liPrepare_col]
  refine Finset.sum_eq_zero (fun t _ ↦ ?_)
  rw [if_neg]
  intro h
  have hb := liIdx_b rc t
  rw [h] at hb
  have := liInnerDest_lt rc t.1 t.2.2
  omega

theorem liSum_s_and {X C : Type*} [Fintype X] [Fintype C] (A : X → C → Prop)
    [∀ x c, Decidable (A x c)] (N : X → C → ℝ) (si : Fin 2) :
    (∑ x : X, ∑ s : Fin 2, ∑ c : C, if A x c ∧ s = si then N x c else 0) =
      ∑ x : X, ∑ c : C, if A x c then N x c else 0 := by
  refine Finset.sum_congr rfl (fun x _ ↦ ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun c _ ↦ ?_)
  rw [Fin.sum_univ_two]
  fin_cases si <;> by_cases h : A x c <;> simp [h]

theorem liSum_s_const {X C : Type*} [Fintype X] [Fintype C] (N : X → C → ℝ) :
    (∑ x : X, ∑ _s : Fin 2, ∑ c : C, N x c) = 2 * ∑ x : X, ∑ c : C, N x c := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun x _ ↦ ?_)
  rw [Fin.sum_univ_two]
  ring

/-- The `(b, spin)` marginal of `liInnerPrepare u` as a sum over the initializer amplitudes. -/
theorem liPrepare_marg (u : Unitary (2 ^ 7)) (rc : Fin 285) (b : Fin 58) (si : Fin 2) :
    (∑ m ∈ Finset.univ.filter (fun m : Fin (2 ^ mMidUB 18) ↦
        ((rBLoc 18).extractIndex m).val = b.val ∧ (rSigInLoc 18).extractIndex m = si),
      Complex.normSq ((liInnerPrepare u ⟨rc.val, by omega⟩).1 m 0)) =
      ∑ x : Fin (2 ^ 6), ∑ c : Fin (2 ^ 4),
        if liInnerDest rc x c = b.val then Complex.normSq (liAmp u x c) else 0 := by
  simp only [liPrepare_col]
  refine (liSum_transfer1 (liIdx ⟨rc.val, by omega⟩) (liIdx_injective _) _
    (fun t ↦ liAmp u t.1 t.2.2)).trans ?_
  have hA : ∀ t : Fin (2 ^ 6) × Fin 2 × Fin (2 ^ 4),
      (if ((rBLoc 18).extractIndex (liIdx ⟨rc.val, by omega⟩ t)).val = b.val ∧
          (rSigInLoc 18).extractIndex (liIdx ⟨rc.val, by omega⟩ t) = si
        then Complex.normSq (liAmp u t.1 t.2.2) else 0) =
      if liInnerDest rc t.1 t.2.2 = b.val ∧ t.2.1 = si
        then Complex.normSq (liAmp u t.1 t.2.2) else 0 := by
    intro t
    rw [liIdx_b, liIdx_sig]
  rw [Finset.sum_congr rfl (fun t _ ↦ hA t), Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type]
  exact liSum_s_and (fun x c ↦ liInnerDest rc x c = b.val)
    (fun x c ↦ Complex.normSq (liAmp u x c)) si

/-- Each spin half of any Li inner prepare carries mass `1 / 2`. -/
theorem liPrepare_sig (u : Unitary (2 ^ 7)) (rc : Fin (2 ^ 9)) (si : Fin 2) :
    (∑ m ∈ Finset.univ.filter (fun m : Fin (2 ^ mMidUB 18) ↦ (rSigInLoc 18).extractIndex m = si),
      Complex.normSq ((liInnerPrepare u rc).1 m 0)) = 1 / 2 := by
  have htot := liSum_normSq_unitary_col0 (liInnerPrepare u rc)
  simp only [liPrepare_col] at htot ⊢
  have htot' := (liSum_transfer (liIdx rc) (liIdx_injective rc)
    (fun a _ ↦ Complex.normSq a) (by simp)
    (fun t ↦ liAmp u t.1 t.2.2) (fun t ↦ liAmp u t.1 t.2.2)).symm.trans htot
  refine (liSum_transfer1 (liIdx rc) (liIdx_injective rc) _
    (fun t ↦ liAmp u t.1 t.2.2)).trans ?_
  have hA : ∀ t : Fin (2 ^ 6) × Fin 2 × Fin (2 ^ 4),
      (if (rSigInLoc 18).extractIndex (liIdx rc t) = si
        then Complex.normSq (liAmp u t.1 t.2.2) else 0) =
      if True ∧ t.2.1 = si then Complex.normSq (liAmp u t.1 t.2.2) else 0 := by
    intro t
    rw [liIdx_sig]
    exact if_congr (by simp) rfl rfl
  rw [Finset.sum_congr rfl (fun t _ ↦ hA t), Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type] at htot' ⊢
  have hS := liSum_s_and (fun _ _ ↦ True) (fun x c ↦ Complex.normSq (liAmp u x c)) si
  simp only [true_and, ite_true] at hS ⊢
  rw [hS]
  rw [liSum_s_const (fun x c ↦ Complex.normSq (liAmp u x c))] at htot'
  linarith

theorem liSourceMass_eq (j : Fin 64) (q : Fin 16) :
    liInnerSourceMass j q = 2 * Complex.normSq (liAmp (liInnerUniformWord liInnerWord21) j q) := by
  unfold liInnerSourceMass
  have h : ∀ s : Fin 2, Complex.normSq ((liInnerInit11 (liInnerUniformWord liInnerWord21)).1
      ⟨j.val + 64 * q.val + 1024 * s.val, by omega⟩ 0) =
      Complex.normSq (liAmp (liInnerUniformWord liInnerWord21) j q) :=
    fun s ↦ congrArg Complex.normSq (liInit11_col _ j s q)
  rw [Finset.sum_congr rfl (fun s _ ↦ h s), Fin.sum_univ_two]
  ring

theorem liMarginal_eq (rc : Fin 285) (b : Fin 58) :
    liInnerMarginal rc b = 2 * ∑ x : Fin (2 ^ 6), ∑ c : Fin (2 ^ 4),
      if liInnerDest rc x c = b.val then
        Complex.normSq (liAmp (liInnerUniformWord liInnerWord21) x c) else 0 := by
  unfold liInnerMarginal
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun j _ ↦ ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun q _ ↦ ?_)
  rw [liSourceMass_eq]
  split_ifs <;> ring

theorem liInnerMarginal_spinD (rc : Fin 285) (b : Fin 58) (si : Fin 2) :
    (∑ m ∈ Finset.univ.filter (fun m : Fin (2 ^ mMidUB 18) ↦
        ((rBLoc 18).extractIndex m).val = b.val ∧ (rSigInLoc 18).extractIndex m = si),
      Complex.normSq ((liMainInner ⟨rc.val, by omega⟩).1 m 0)) = liInnerMarginal rc b / 2 := by
  refine (liPrepare_marg (liInnerUniformWord liInnerWord21) rc b si).trans ?_
  rw [liMarginal_eq]
  ring

end QC14.RouteA.Prep.Inner

end

end
