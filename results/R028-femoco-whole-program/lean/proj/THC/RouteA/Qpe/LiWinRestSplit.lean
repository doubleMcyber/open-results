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


Modified 2026 (QC14 route A): splitting of `checkTwoGearRest` into separate kernel declarations.
-/
module

public import THC.RouteA.Qpe.LiWinSplit

/-!
# `checkTwoGearRest` from its parts
-/

@[expose] public section

set_option exponentiation.threshold 256

namespace QC14.RouteA.Qpe.TwoGearQPEPhase5.LiSplit
open QuantumComputationSpecs QuantumComputationSpecs.Algorithms
  QuantumComputationSpecs.Algorithms.P450GroundEnergy
  QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution
open QuantumComputation.Specs QuantumComputation.Specs.P450
open Operator QProg Matrix HermitianMat Circuit Real
open QC14.RouteA.Qpe.DihedralWalkQPE QC14.RouteA.Qpe.DihedralWalkQPE.SineWindowFlexM
  QC14.RouteA.Qpe.DihedralWalkQPE.PhaseSwar
open QC14.RouteA.Qpe.OuterWeights.SineWindowPrep (SInt TrigCert scale24 iterDoubleTrig
  withForcedTrigRes withForcedNat withForcedTrigRes_eq withForcedNat_eq)
open scoped Matrix BigOperators Matrix.Norms.L2Operator

/-- Parts of the check, each a closed claim. -/
theorem rest_of_parts (d : TwoGearRegimeData)
    (rHi rLo : Bool × List AmpCert × ℕ × ℕ)
    (ampsHi ampsLo : List AmpCert) (nlHi tcHi nlLo tcLo : ℕ)
    (tHi0 : TrigCert) (hiR loR : List TrigCert)
    (errSqHi errSqLo0 errSqLo1 : ℕ)
    (hp : decide (2 ≤ d.mLow ∧ d.mLow ≤ 14 ∧ d.mHi = 17 - d.mLow ∧
      1 ≤ d.D ∧ d.D ≤ 2 ^ d.mHi ∧ d.M + 1 = d.D * 2 ^ d.mLow ∧
      2 * scale24 ≤ d.a0Nat * d.b0Nat ∧ 2 * scale24 ≤ d.a1Nat * d.b1Nat ∧
      (d.a0Nat * d.b0Nat - 2 * scale24) ^ 2 * (d.M + 1) ≤ (2 * scale24 * scale24) ^ 2 ∧
      (2 * scale24 * scale24) ^ 2 ≤ (d.a0Nat * d.b0Nat + 2 * scale24) ^ 2 * (d.M + 1) ∧
      (d.a1Nat * d.b1Nat - 2 * scale24) ^ 2 * (d.M + 1) ≤ (2 * scale24 * scale24) ^ 2 ∧
      (2 * scale24 * scale24) ^ 2 ≤ (d.a1Nat * d.b1Nat + 2 * scale24) ^ 2 * (d.M + 1) ∧
      d.D * (d.a0Nat * d.a0Nat) ≤ 2 * (scale24 * scale24) ∧
      d.D * (d.a1Nat * d.a1Nat) ≤ 2 * (scale24 * scale24) ∧
      d.hiTrees.length = d.mHi + 1 ∧ d.loTrees.length = d.mLow - 1) = true)
    (hb : checkBaseTrigNatSC (d.M + 1) d.c0Mid d.s0Mid = true)
    (hd : iterDoubleTrig d.mLow ⟨.ofNat d.c0Mid, .ofNat d.s0Mid, e0SC⟩ = (tHi0, true))
    (hg : buildOddTrigGrid d.D tHi0 = (hiR, true))
    (hl : buildOddTrigGrid (2 ^ (d.mLow - 1)) ⟨.ofNat d.c0Mid, .ofNat d.s0Mid, e0SC⟩ = (loR, true))
    (hrHi : rHi = (true, ampsHi, nlHi, tcHi)) (hrLo : rLo = (true, ampsLo, nlLo, tcLo))
    (e1 : sumHiErrSq d.D ⟨.ofNat d.a0Nat, 0⟩ ⟨.ofNat d.a1Nat, 0⟩ ampsHi hiR (2 ^ d.mHi) 0 = errSqHi)
    (e2 : sumLoErrSq 0 ⟨.ofNat d.b0Nat, 0⟩ false ampsLo loR.reverse (2 ^ (d.mLow - 1)) 0 = errSqLo0)
    (e3 : sumLoErrSq (2 ^ (d.mLow - 1)) ⟨.ofNat d.b1Nat, 0⟩ true ampsLo loR.reverse
      (2 ^ (d.mLow - 1)) 0 = errSqLo1)
    (hf : decide (errSqHi ≤ d.eHiNum * d.eHiNum ∧
      errSqLo0 ≤ d.eLo0Num * d.eLo0Num ∧
      errSqLo1 ≤ d.eLo1Num * d.eLo1Num ∧
      tcHi + tcLo = d.tWin ∧
      (nlHi + nlLo) * dRzLeafNum + d.eHiNum + 2 * (d.eLo0Num + d.eLo1Num) + 1449 ≤ 5 * 10 ^ 15)
      = true) :
    checkTwoGearRest d rHi rLo = true := by
  unfold checkTwoGearRest
  simp only [hb, hd, hg, hl, hrHi, hrLo, withForcedTrigRes_eq, withForcedNat_eq,
    withForcedList_eq, e1, e2, e3, Bool.and_true, Bool.true_and]
  simpa using And.intro hp hf

end QC14.RouteA.Qpe.TwoGearQPEPhase5.LiSplit
