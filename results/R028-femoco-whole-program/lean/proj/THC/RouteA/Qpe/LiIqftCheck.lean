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

Modified 2026 (QC14 route A): adapted from DeepMind lean-discoveries a88de8f, DihedralWalkQPE46687.lean, for the Li instance.
-/
module

public import THC.RouteA.Qpe.LiIqftWords

/-!
# Certified 17-bit `fastIqft17Circuit` (`14,206 T`, `≤ 42 / 10 ^ 9`)

Kernel checks of the fifteen `Rz(π / 2^k)` words against the 17-bit trig chain, the circuit and
its `TOFF`, `T` and operator-norm statements.
-/

@[expose] public section

namespace QC14.RouteA
open QuantumComputationSpecs QuantumComputationSpecs.Algorithms
  QuantumComputationSpecs.Algorithms.P450GroundEnergy
  QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution
open QuantumComputation.Specs QuantumComputation.Specs.P450
open Operator QProg Matrix Real
open scoped Matrix.Norms.L2Operator
open QC14.RouteA.Qpe.DihedralWalkQPE.ApproxIqft16
open QC14.RouteA.Qpe.LiIqft

namespace LiIqftCheck

theorem fastWord3_ok : checkFastQft16Word fastRz17CountT fastRz17EpsNum 3 fastWord3 = true := by
  decide +kernel
theorem fastWord4_ok : checkFastQft16Word fastRz17CountT fastRz17EpsNum 4 fastWord4 = true := by
  decide +kernel
theorem fastWord5_ok : checkFastQft16Word fastRz17CountT fastRz17EpsNum 5 fastWord5 = true := by
  decide +kernel
theorem fastWord6_ok : checkFastQft16Word fastRz17CountT fastRz17EpsNum 6 fastWord6 = true := by
  decide +kernel
theorem fastWord7_ok : checkFastQft16Word fastRz17CountT fastRz17EpsNum 7 fastWord7 = true := by
  decide +kernel
theorem fastWord8_ok : checkFastQft16Word fastRz17CountT fastRz17EpsNum 8 fastWord8 = true := by
  decide +kernel
theorem fastWord9_ok : checkFastQft16Word fastRz17CountT fastRz17EpsNum 9 fastWord9 = true := by
  decide +kernel
theorem fastWord10_ok :
    checkFastQft16Word fastRz17CountT fastRz17EpsNum 10 fastWord10 = true := by
  decide +kernel
theorem fastWord11_ok :
    checkFastQft16Word fastRz17CountT fastRz17EpsNum 11 fastWord11 = true := by
  decide +kernel
theorem fastWord12_ok :
    checkFastQft16Word fastRz17CountT fastRz17EpsNum 12 fastWord12 = true := by
  decide +kernel
theorem fastWord13_ok :
    checkFastQft16Word fastRz17CountT fastRz17EpsNum 13 fastWord13 = true := by
  decide +kernel
theorem fastWord14_ok :
    checkFastQft16Word fastRz17CountT fastRz17EpsNum 14 fastWord14 = true := by
  decide +kernel
theorem fastWord15_ok :
    checkFastQft16Word fastRz17CountT fastRz17EpsNum 15 fastWord15 = true := by
  decide +kernel
theorem fastWord16_ok :
    checkFastQft16Word fastRz17CountT fastRz17EpsNum 16 fastWord16 = true := by
  decide +kernel
theorem fastWord17_ok :
    checkFastQft16Word fastRz17CountT fastRz17EpsNum 17 fastWord17 = true := by
  decide +kernel

attribute [local irreducible] fastWord3 fastWord4 fastWord5 fastWord6 fastWord7 fastWord8 fastWord9
attribute [local irreducible] fastWord10 fastWord11 fastWord12 fastWord13 fastWord14 fastWord15
attribute [local irreducible] fastWord16 fastWord17

/-- Word table `k ↦ fastWordK` (`k = 3 .. 17`). -/
def fastWordLi : ℕ → List Qpe.OuterWeights.SineWindowPrep.Gate1
  | 3 => fastWord3 | 4 => fastWord4 | 5 => fastWord5 | 6 => fastWord6 | 7 => fastWord7
  | 8 => fastWord8 | 9 => fastWord9 | 10 => fastWord10 | 11 => fastWord11 | 12 => fastWord12
  | 13 => fastWord13 | 14 => fastWord14 | 15 => fastWord15 | 16 => fastWord16 | 17 => fastWord17
  | _ => []

theorem fastWordLi_ok (k : ℕ) (hk3 : 3 ≤ k) (hk17 : k ≤ 17) :
    checkFastQft16Word fastRz17CountT fastRz17EpsNum k (fastWordLi k) = true := by
  interval_cases k
  · exact fastWord3_ok
  · exact fastWord4_ok
  · exact fastWord5_ok
  · exact fastWord6_ok
  · exact fastWord7_ok
  · exact fastWord8_ok
  · exact fastWord9_ok
  · exact fastWord10_ok
  · exact fastWord11_ok
  · exact fastWord12_ok
  · exact fastWord13_ok
  · exact fastWord14_ok
  · exact fastWord15_ok
  · exact fastWord16_ok
  · exact fastWord17_ok

theorem zzWeightedSum17_le : zzWeightedSum16 fastRz17EpsNum ≤ 42 * 10 ^ 15 := by
  decide +kernel

end LiIqftCheck

open LiIqftCheck

/-- Synthesized single-qubit `Rz(π / 2^k)` circuit (`k = 3 .. 17`) for `17`-qubit ZZ `QFT†`. -/
def fastRz17Circuit : ℕ → Circuit 1
  | 3 => Qpe.OuterWeights.SineWindowPrep.wordToCircuit1 fastWord3
  | 4 => Qpe.OuterWeights.SineWindowPrep.wordToCircuit1 fastWord4
  | 5 => Qpe.OuterWeights.SineWindowPrep.wordToCircuit1 fastWord5
  | 6 => Qpe.OuterWeights.SineWindowPrep.wordToCircuit1 fastWord6
  | 7 => Qpe.OuterWeights.SineWindowPrep.wordToCircuit1 fastWord7
  | 8 => Qpe.OuterWeights.SineWindowPrep.wordToCircuit1 fastWord8
  | 9 => Qpe.OuterWeights.SineWindowPrep.wordToCircuit1 fastWord9
  | 10 => Qpe.OuterWeights.SineWindowPrep.wordToCircuit1 fastWord10
  | 11 => Qpe.OuterWeights.SineWindowPrep.wordToCircuit1 fastWord11
  | 12 => Qpe.OuterWeights.SineWindowPrep.wordToCircuit1 fastWord12
  | 13 => Qpe.OuterWeights.SineWindowPrep.wordToCircuit1 fastWord13
  | 14 => Qpe.OuterWeights.SineWindowPrep.wordToCircuit1 fastWord14
  | 15 => Qpe.OuterWeights.SineWindowPrep.wordToCircuit1 fastWord15
  | 16 => Qpe.OuterWeights.SineWindowPrep.wordToCircuit1 fastWord16
  | 17 => Qpe.OuterWeights.SineWindowPrep.wordToCircuit1 fastWord17
  | _ => .identity

theorem fastRz17Circuit_eq (k : ℕ) (hk3 : 3 ≤ k) (hk17 : k ≤ 17) :
    fastRz17Circuit k = Qpe.OuterWeights.SineWindowPrep.wordToCircuit1 (fastWordLi k) := by
  interval_cases k <;> rfl

@[simp]
theorem fastRz17Circuit_count_toff (k : ℕ) :
    (fastRz17Circuit k).count PrimitiveGate.TOFF = 0 := by
  match k with
  | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 =>
      dsimp [fastRz17Circuit]; exact Qpe.OuterWeights.SineWindowPrep.count_wordToCircuit1_toff _
  | 0 | 1 | 2 => rfl
  | _ + 18 => rfl

@[simp]
theorem fastRz17Circuit_count_t (k : ℕ) :
    (fastRz17Circuit k).count PrimitiveGate.T = fastRz17CountT k := by
  rcases Nat.lt_or_ge k 3 with hk | hk3
  · interval_cases k <;> rfl
  rcases Nat.lt_or_ge 17 k with hk | hk17
  · obtain ⟨j, rfl⟩ : ∃ j, k = j + 18 := ⟨k - 18, by omega⟩
    rfl
  rw [fastRz17Circuit_eq k hk3 hk17, Qpe.OuterWeights.SineWindowPrep.count_wordToCircuit1_t]
  exact (checkFastQft16Word_sound hk3 hk17 (fastWordLi_ok k hk3 hk17)).2

/-- Ancilla-free `17`-qubit ZZ-telescoped `QFT†` (`TOFF = 0`, `T = 14,206`,
operator-norm error `≤ 42 / 10 ^ 9`). -/
def fastIqft17Circuit : Circuit 17 :=
  zzIqftFromRzCircuit 17 fastRz17Circuit

@[simp]
theorem fastIqft17Circuit_count_toff :
    fastIqft17Circuit.count PrimitiveGate.TOFF = 0 :=
  zzIqftFromRzCircuit_count_toff 17 fastRz17Circuit fastRz17Circuit_count_toff

@[simp]
theorem fastIqft17Circuit_count_t :
    fastIqft17Circuit.count PrimitiveGate.T = 14206 := by
  rw [fastIqft17Circuit, zzIqftFromRzCircuit_count_t]
  simp_rw [fastRz17Circuit_count_t]
  decide +kernel

theorem norm_fastIqft17Circuit_sub_le :
    ∃ (ζ : ℂ) (hζ : ‖ζ‖ = 1),
      ‖fastIqft17Circuit.eval.1 - (phasedIqftUnitary 17 ζ hζ).1‖ ≤ 42 / 10 ^ 9 :=
  norm_zzIqft17_sub_le_of_words fastWordLi fastRz17CountT fastRz17EpsNum fastWordLi_ok
    fastRz17Circuit fastRz17Circuit_eq zzWeightedSum17_le

end QC14.RouteA
