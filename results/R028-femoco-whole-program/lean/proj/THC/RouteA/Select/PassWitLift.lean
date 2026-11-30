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

Modified 2026 (QC14 route A): public copy of the private muxLift prodState lemma of PlanePrelimD (U7 phase H).
-/
module

public import THC.RouteA.Select.PlanePrelimD

/-!
# `PassWitLift`: lifting a catalytic sub-unitary through `muxLiftReg`

Verbatim public copy of the private `muxLiftReg_embedUnitary_mulVec_prodState`
(`PlanePrelimD.lean`); only the name differs.
-/

@[expose] public section

namespace QC14.RouteA.Select.CircuitModular.OneHotMux
open QuantumComputation.Specs QuantumComputation.Specs.P450
open QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution
open QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution.CircuitModular
open QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution.GivensOps
open QC14.RouteA.Select.CircuitModular
open Operator QProg Matrix
open scoped Matrix ComplexOrder MatrixOrder BigOperators Circuit.Notation

theorem passWit_muxLift_mulVec_prodState {k k₁ b : ℕ}
    (sel : QRegister k₁ k)
    (wSub : Unitary (2 ^ (k₁ + b))) (U : Unitary (2 ^ k₁)) (φ_cat : Fin (2 ^ b) → ℂ)
    (hcatSub : ∀ ζ : Fin (2 ^ k₁) → ℂ, wSub.1 *ᵥ prodState ζ φ_cat = prodState (U.1 *ᵥ ζ) φ_cat)
    (ξ : Fin (2 ^ k) → ℂ) :
    ((UnsignedGivens.muxLiftReg k b sel).embedUnitary wSub).1 *ᵥ prodState ξ φ_cat =
      prodState ((sel.embedUnitary U).1 *ᵥ ξ) φ_cat := by
  let selLift : QRegister (k₁ + b) (k + b) := UnsignedGivens.muxLiftReg k b sel
  funext g
  let x := (locLeft k b).extractIndex g
  let y := (locRight k b).extractIndex g
  let slice : Fin (2 ^ k₁) → ℂ := fun u ↦ ξ (sel.replaceIndex x u)
  have hLiftL : selLift.compose (locLeft k₁ b) = (locLeft k b).compose sel := by
    ext i
    have hi : locLeft k₁ b i = Fin.castAdd b i := by
      ext; simp [locLeft, locLeftOf, QRegister.block]
    simp [selLift, UnsignedGivens.muxLiftReg, QRegister.compose, hi]
  have hLiftR : selLift.compose (locRight k₁ b) = locRight k b := by
    ext j
    have hj : locRight k₁ b j = Fin.natAdd k₁ j := by
      ext; simp [locRight, locRightOf, QRegister.block]
    simp [selLift, UnsignedGivens.muxLiftReg, QRegister.compose, hj]
  have hExtG :
      selLift.extractIndex g = (blockSplitEquiv k₁ b).symm (sel.extractIndex x, y) := by
    apply (blockSplitEquiv k₁ b).injective
    rw [(blockSplitEquiv k₁ b).apply_symm_apply]
    ext1
    · change (locLeft k₁ b).extractIndex (selLift.extractIndex g) = sel.extractIndex x
      rw [← QRegister.extractIndex_compose, hLiftL, QRegister.extractIndex_compose]
    · change (locRight k₁ b).extractIndex (selLift.extractIndex g) = y
      rw [← QRegister.extractIndex_compose, hLiftR]
  have hRepProd : ∀ p : Fin (2 ^ (k₁ + b)),
      prodState ξ φ_cat (selLift.replaceIndex g p) = prodState slice φ_cat p := by
    intro p
    have hRepL : (locLeft k b).extractIndex (selLift.replaceIndex g p) =
        sel.replaceIndex x ((locLeft k₁ b).extractIndex p) := by
      apply (basisBits k).injective
      funext w
      rw [(locLeft k b).basisBits_extractIndex]
      by_cases hw : w ∈ Set.range sel.wires
      · obtain ⟨i, rfl⟩ := hw
        have hwi : locLeft k b (sel i) = selLift (Fin.castAdd b i) := by
          simp [selLift, UnsignedGivens.muxLiftReg, QRegister.compose]
        have hcast : Fin.castAdd b i = locLeft k₁ b i := by
          ext; simp [locLeft, locLeftOf, QRegister.block]
        rw [hwi, selLift.basisBits_replaceIndex_apply, sel.basisBits_replaceIndex_apply,
          (locLeft k₁ b).basisBits_extractIndex, hcast]
      · have hwOut : locLeft k b w ∉ Set.range selLift.wires := by
          rintro ⟨idx, hidx⟩
          refine Fin.addCases (fun i hi ↦ ?_) (fun j hj ↦ ?_) idx hidx
          · simp only [selLift, UnsignedGivens.muxLiftReg, QRegister.concat_apply_left,
              QRegister.compose_apply] at hi
            exact hw ⟨i, (locLeft k b).wires.injective hi⟩
          · have hv := congrArg Fin.val hj
            have hlt : w.val < k := w.isLt
            simp [selLift, UnsignedGivens.muxLiftReg, locLeft, locLeftOf, locRight, locRightOf,
              QRegister.block] at hv
            omega
        rw [selLift.basisBits_replaceIndex_of_not_mem g p _ hwOut,
          sel.basisBits_replaceIndex_of_not_mem x _ w hw,
          ← (locLeft k b).basisBits_extractIndex]
    have hRepR : (locRight k b).extractIndex (selLift.replaceIndex g p) =
        (locRight k₁ b).extractIndex p := by
      apply (basisBits b).injective
      funext j
      have hwj : locRight k b j = selLift (Fin.natAdd k₁ j) := by
        simp [selLift, UnsignedGivens.muxLiftReg]
      have hnat : Fin.natAdd k₁ j = locRight k₁ b j := by
        ext; simp [locRight, locRightOf, QRegister.block]
      rw [(locRight k b).basisBits_extractIndex, hwj, selLift.basisBits_replaceIndex_apply,
        (locRight k₁ b).basisBits_extractIndex, hnat]
    simp only [prodState, prodStateOf, slice, hRepL, hRepR]
  change (selLift.embedMatrix wSub.1).mulVec (prodState ξ φ_cat) g =
    ((sel.embedMatrix U.1).mulVec ξ x) * φ_cat y
  rw [selLift.embedMatrix_mulVec_apply, sel.embedMatrix_mulVec_apply]
  have hSum :
      (∑ p : Fin (2 ^ (k₁ + b)),
        wSub.1 (selLift.extractIndex g) p *
          prodState ξ φ_cat (selLift.basisSplitEquiv.symm (p, (selLift.basisSplitEquiv g).2))) =
      (wSub.1 *ᵥ prodState slice φ_cat) (selLift.extractIndex g) := by
    simp only [Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    change wSub.1 (selLift.extractIndex g) p * prodState ξ φ_cat (selLift.replaceIndex g p) = _
    rw [hRepProd p]
  rw [hSum, hcatSub slice, hExtG, prodState_symm]
  congr 1

end QC14.RouteA.Select.CircuitModular.OneHotMux
