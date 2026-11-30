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
Unit U6 phase 2: the 4-wire packet coin of the Li inner initializer, read off
the accepted U5 coin lemmas in Prep/Packet/Prefix16.lean and Prep/Alias/Packet.lean.
-/
module

public import THC.RouteA.Prep.Inner.UniformDefs

/-!
# Li inner PREP, phase 2: the packet coin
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

theorem liInnerPacket_wires (i : Fin 4) :
    (liInnerInit11Loc (liInitPacket4 i)).val = 20 + i.val := by
  revert i
  decide +kernel

theorem liInnerPacket_count : liCoinCircuit.count PrimitiveGate.T = 16 ∧
    liCoinCircuit.count PrimitiveGate.TOFF = 0 :=
  ⟨liCoin_count_t, liCoin_count_toff⟩

theorem liInnerPacket_weights (c : Fin 16) :
    Complex.normSq (liCoinUnitary.1 c 0) =
      ((![0, 1, 0, 32, 16, 64, 2, 4, 4, 4, 64, 64, 0, 0, 0, 1] : Fin 16 → ℕ) c : ℝ) / 256 := by
  show Complex.normSq (liCoinCircuit.eval.1 c 0) = _
  rw [liCoin_col_zero_normSq]
  rfl

theorem liInnerPacket_selectors : liFib = ![0, 0, 5, 5, 4, 6, 1, 2, 3, 3, 7, 7, 8, 8, 8, 8] := rfl

theorem liInnerPacket_accept_units (keep : Fin 256) :
    (∑ c : Fin 16, if liSwap8 keep c = 0 then liCoinWeight c else 0) = keep.val :=
  liCoinKeep keep

theorem liInnerPacket_accept_mass (keep : Fin 256) :
    (∑ c : Fin 16, if liSwap8 keep c = 0 then Complex.normSq (liCoinUnitary.1 c 0) else 0) =
      (keep.val : ℝ) / 256 := by
  have hw : ∀ c : Fin 16, Complex.normSq (liCoinUnitary.1 c 0) = (liCoinWeight c : ℝ) / 256 :=
    fun c ↦ liCoin_col_zero_normSq c
  simp only [hw]
  have h : ((∑ c : Fin 16, if liSwap8 keep c = 0 then liCoinWeight c else 0 : ℕ) : ℝ) =
      (keep.val : ℝ) := by
    exact_mod_cast liCoinKeep keep
  rw [← h, Nat.cast_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  split_ifs <;> simp

theorem liInnerPacket_flagOne (c : Fin 16) :
    liCoinUnitary.1 c 1 = if c = 0 then 1 else 0 :=
  liCoin_col_one c

end QC14.RouteA.Prep.Inner

end

end
