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
Unit U6 phase 2: basis-ket action of the Li inner swap.
-/
module

public import THC.RouteA.Prep.Inner.DistKetEmb

/-!
# Li inner PREP, phase 2: ket action of the swap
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
/-- The embedded swap acts on basis kets as `liSwapBits`. -/
theorem liSwapEmb_ket (β : BitAssignment (mMidUB 18)) :
    (liSwap24Loc.embedUnitary liInnerSwap).1 *ᵥ SelectSwapQROM.ket β =
      SelectSwapQROM.ket (liSwapBits β) := by
  have hU : ∀ γ : BitAssignment 24, liInnerSwap.1 *ᵥ SelectSwapQROM.ket γ =
      SelectSwapQROM.ket (liSwap24Bits γ) := fun γ ↦
    BijectiveBitMap.toUnitary_mulVec_ket
      (BijectiveBitMap.ofInvolutive liSwap24Bits liSwap24Bits_involutive) γ
  have hk := liEmb_ket_of liSwap24Loc liInnerSwap liSwap24Bits hU β
  refine hk.trans (congrArg SelectSwapQROM.ket ?_)
  funext w
  by_cases hw : w.val < 24
  · obtain ⟨i, rfl⟩ : ∃ i : Fin 24, liSwap24Loc i = w :=
      ⟨⟨w.val, hw⟩, Fin.ext (by simp [liSwap24Loc])⟩
    rw [CoherentAlias.writeReg_apply_reg, liSwapBits_apply_lt _ _ (by simp [liSwap24Loc])]
    have hfun : (fun i : Fin 24 ↦ β (liSwap24Loc i)) =
        (fun i : Fin 24 ↦ β ⟨i.val, by dsimp [mMidUB]; omega⟩) := by
      funext i
      congr 1
      exact Fin.ext (by simp [liSwap24Loc])
    try simp only [Equiv.coe_fn_mk]
    rw [hfun]
    congr 1
    exact Fin.ext (by simp [liSwap24Loc])
  · rw [CoherentAlias.writeReg_apply_of_not_mem, liSwapBits_apply_ge _ _ hw]
    rintro ⟨i, hi⟩
    have hv := congrArg Fin.val hi
    have hi24 := i.isLt
    simp only [liSwap24Loc, QRegister.block_apply_val] at hv
    omega

end QC14.RouteA.Prep.Inner

end

end
