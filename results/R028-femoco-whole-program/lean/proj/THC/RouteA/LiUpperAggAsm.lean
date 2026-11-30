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

Modified 2026 (QC14 route A): adapted from DeepMind lean-discoveries a88de8f, SpectralUpperBound.lean, for liDfthc.
-/
module

public import THC.RouteA.LiUpperAsm
public import THC.RouteA.LiUpperDefsQ
public import THC.RouteA.LiUpperDefsT
public import THC.RouteA.LiUpperChkS

/-! Aggregation lemmas with the kernel checks as hypotheses: the Gram entry identity from the slice,
partial-sum and total checks, and `checkScalarTotals` from the two-body, coefficient and stored-data
checks. -/

@[expose] public section

namespace QC14.RouteA.LiUpper

open QuantumComputation.Specs QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution
open QC14.E8.LiSpec QC14.E8.LiData QC14.RouteA QC14.RouteA.LiDataArrays

lemma sum_range16_tree (E : ℕ → ℤ) :
    ((List.range 4).map fun j ↦ ((List.range 4).map fun i ↦ E (4 * j + i)).sum).sum =
      ((List.range 16).map E).sum := by
  simp only [show List.range 4 = [0, 1, 2, 3] from rfl,
    show List.range 16 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] from rfl,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.reduceMul, Nat.reduceAdd]
  ring

theorem gramFact_of (hC : ∀ s, s < 16 → coefOk s = true) (hG : ∀ s, s < 16 → gramSliceOk s = true)
    (hQ : ∀ j, j < 4 → gramQOk j = true) (hT : gramTotQOk = true) : GramSumFact := by
  intro p hp q hq
  have hslice : ∀ s, s < 16 → ((gramSl s).getD p []).getD q 0 =
      (List.zipWith (fun c v ↦ c * v.getD p 0 * v.getD q 0) (coeffsSl s) (midSl s)).sum := by
    intro s hs
    rw [listIntBeq_eq.mp (hC s hs)]
    exact checkGramSlice_sound (hG s hs) hp hq
  have hQe : ∀ j, j < 4 → ((gramQ j).getD p []).getD q 0 =
      ((List.range 4).map fun i ↦ ((gramSl (4 * j + i)).getD p []).getD q 0).sum := by
    intro j hj
    rw [← matIntBeq_eq.mp (hQ j hj), gramSumList_getD, List.map_map, Function.comp_def]
  rw [← matIntBeq_eq.mp hT, gramSumList_getD, List.map_map, Function.comp_def,
    List.map_congr_left (fun j hj ↦ hQe j (List.mem_range.1 hj)),
    sum_range16_tree (fun s ↦ ((gramSl s).getD p []).getD q 0)]
  exact congrArg List.sum (List.map_congr_left fun s hs ↦ hslice s (List.mem_range.1 hs))

lemma natAbs_sum_slice {cs : List ℤ} {n : ℕ} (c' : ℕ → ℤ) (hc : cs.length = n)
    (hcs : ∀ j, j < n → cs.getD j 0 = c' j) :
    (cs.map fun x ↦ Int.ofNat x.natAbs).sum = ∑ j : Fin n, Int.ofNat (c' j.val).natAbs := by
  rw [map_sum_eq_sum_fin 0 cs (fun x ↦ Int.ofNat x.natAbs),
    sum_fin_cast hc (fun j ↦ Int.ofNat (cs.getD j 0).natAbs)]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [hcs j.val j.isLt]

theorem sumAbsC_eq_sacStored (hcoef : ∀ s, s < 16 → coefOk s = true) : sumAbsC = sacStored := by
  have hst : ∀ s, s < 16 → coeffsSl s = coefSl s := fun s hs ↦ listIntBeq_eq.mp (hcoef s hs)
  have hlhs : sumAbsC = (∑ k : Fin 76, Int.ofNat (cOneInt k.val).natAbs) +
      ∑ μ : Fin 855, Int.ofNat (cLeafInt μ.val).natAbs := by
    simp only [sumAbsC, withListInt_eq, fastIntSum_eq]
    rw [allCoeffsList_eq, List.map_append, List.sum_append, List.map_map, List.map_map,
      ← sum_fin_eq_map_range_sum 76, ← sum_fin_eq_map_range_sum 855]
    try simp only [Function.comp_def]
  have hrhs : sacStored = (∑ k : Fin 76, Int.ofNat (cOneInt k.val).natAbs) +
      ∑ r : Fin 15, ∑ b : Fin 57, Int.ofNat (cLeafInt (57 * r.val + b.val)).natAbs := by
    simp only [sacStored, fastIntSum_eq]
    rw [← sum_fin_eq_map_range_sum 16 (fun s ↦ ((coefSl s).map fun x ↦ Int.ofNat x.natAbs).sum),
      Fin.sum_univ_succ]
    refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun r _ ↦ ?_)
    · rw [Fin.val_zero, ← hst 0 (by norm_num)]
      exact natAbs_sum_slice cOneInt coeffsSl_zero_length fun j hj ↦ coeffsSl_zero_getD hj
    · rw [Fin.val_succ, ← hst (r.val + 1) (by omega)]
      exact natAbs_sum_slice (fun b ↦ cLeafInt (57 * r.val + b)) (coeffsSl_succ_length r.val)
        fun j hj ↦ coeffsSl_succ_getD r.val hj
  rw [hlhs, hrhs]
  refine congrArg₂ (· + ·) rfl ?_
  rw [← leafEquiv.sum_comp, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun b _ ↦ by
    rw [leafEquiv_apply]

theorem chkScalar_of (hTB : intBeq twoBodyTotalInt 7586870031124 = true)
    (hcoef : ∀ s, s < 16 → coefOk s = true) : checkScalarTotals = true := by
  have hsac : intBeq sumAbsC 2500834705805 = true := by
    rw [sumAbsC_eq_sacStored hcoef]
    exact chkSACs
  unfold checkScalarTotals
  rw [hTB, hsac, chkSSP]
  simp only [Bool.true_and]
  exact chkLens

end QC14.RouteA.LiUpper
