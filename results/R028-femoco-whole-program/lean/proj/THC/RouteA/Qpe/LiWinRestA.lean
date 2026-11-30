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

Modified 2026 (QC14 route A): adapted from DeepMind lean-discoveries a88de8f, ThreeGearWindow47487.lean and TwoGearCheck.lean, for the Li instance.
Modified 2026 (QC14 route A): part of the split of `checkTwoGearRest` for the Li instance.
-/
module

public import THC.RouteA.Qpe.LiWinRestSplit
public import THC.RouteA.Qpe.LiWinHiChain

/-!
# Grids and parameter checks
-/

@[expose] public section

set_option exponentiation.threshold 256

namespace QC14.RouteA
open QuantumComputationSpecs QuantumComputationSpecs.Algorithms
  QuantumComputationSpecs.Algorithms.P450GroundEnergy
  QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution
open QuantumComputation.Specs QuantumComputation.Specs.P450
open QC14.RouteA.Qpe.TwoGearQPEPhase5 QC14.RouteA.Qpe.TwoGearQPEPhase5.LiSplit
open QC14.RouteA.Qpe.DihedralWalkQPE QC14.RouteA.Qpe.DihedralWalkQPE.SineWindowFlexM
  QC14.RouteA.Qpe.DihedralWalkQPE.PhaseSwar
open QC14.RouteA.Qpe.OuterWeights.SineWindowPrep (SInt TrigCert scale24 iterDoubleTrig)

namespace LiWinData

theorem liRestParams : decide (2 ≤ regData_Li_8.mLow ∧ regData_Li_8.mLow ≤ 14 ∧
      regData_Li_8.mHi = 17 - regData_Li_8.mLow ∧
      1 ≤ regData_Li_8.D ∧ regData_Li_8.D ≤ 2 ^ regData_Li_8.mHi ∧
      regData_Li_8.M + 1 = regData_Li_8.D * 2 ^ regData_Li_8.mLow ∧
      2 * scale24 ≤ regData_Li_8.a0Nat * regData_Li_8.b0Nat ∧
      2 * scale24 ≤ regData_Li_8.a1Nat * regData_Li_8.b1Nat ∧
      (regData_Li_8.a0Nat * regData_Li_8.b0Nat - 2 * scale24) ^ 2 * (regData_Li_8.M + 1) ≤
        (2 * scale24 * scale24) ^ 2 ∧
      (2 * scale24 * scale24) ^ 2 ≤
        (regData_Li_8.a0Nat * regData_Li_8.b0Nat + 2 * scale24) ^ 2 * (regData_Li_8.M + 1) ∧
      (regData_Li_8.a1Nat * regData_Li_8.b1Nat - 2 * scale24) ^ 2 * (regData_Li_8.M + 1) ≤
        (2 * scale24 * scale24) ^ 2 ∧
      (2 * scale24 * scale24) ^ 2 ≤
        (regData_Li_8.a1Nat * regData_Li_8.b1Nat + 2 * scale24) ^ 2 * (regData_Li_8.M + 1) ∧
      regData_Li_8.D * (regData_Li_8.a0Nat * regData_Li_8.a0Nat) ≤ 2 * (scale24 * scale24) ∧
      regData_Li_8.D * (regData_Li_8.a1Nat * regData_Li_8.a1Nat) ≤ 2 * (scale24 * scale24) ∧
      regData_Li_8.hiTrees.length = regData_Li_8.mHi + 1 ∧
      regData_Li_8.loTrees.length = regData_Li_8.mLow - 1) = true := by
  decide +kernel

theorem liRestBase : checkBaseTrigNatSC (regData_Li_8.M + 1) regData_Li_8.c0Mid
    regData_Li_8.s0Mid = true := by
  decide +kernel

def liT0 : TrigCert := ⟨.ofNat regData_Li_8.c0Mid, .ofNat regData_Li_8.s0Mid, e0SC⟩

def liTHi0 : TrigCert := (iterDoubleTrig regData_Li_8.mLow liT0).1

theorem liRestDbl : iterDoubleTrig regData_Li_8.mLow liT0 = (liTHi0, true) :=
  Prod.ext rfl (by decide +kernel)

def liHiR : List TrigCert := (buildOddTrigGrid regData_Li_8.D liTHi0).1

theorem liRestHiGrid : buildOddTrigGrid regData_Li_8.D liTHi0 = (liHiR, true) := by
  have h : (buildOddTrigGrid regData_Li_8.D liTHi0).2 = true := by decide +kernel
  calc buildOddTrigGrid regData_Li_8.D liTHi0
      = ((buildOddTrigGrid regData_Li_8.D liTHi0).1, (buildOddTrigGrid regData_Li_8.D liTHi0).2) := Prod.mk.eta.symm
    _ = (liHiR, true) := by simp only [liHiR, h]

def liLoR : List TrigCert := (buildOddTrigGrid (2 ^ (regData_Li_8.mLow - 1)) liT0).1

theorem liRestLoGrid : buildOddTrigGrid (2 ^ (regData_Li_8.mLow - 1)) liT0 = (liLoR, true) := by
  have h : (buildOddTrigGrid (2 ^ (regData_Li_8.mLow - 1)) liT0).2 = true := by decide +kernel
  calc buildOddTrigGrid (2 ^ (regData_Li_8.mLow - 1)) liT0
      = ((buildOddTrigGrid (2 ^ (regData_Li_8.mLow - 1)) liT0).1, (buildOddTrigGrid (2 ^ (regData_Li_8.mLow - 1)) liT0).2) := Prod.mk.eta.symm
    _ = (liLoR, true) := by simp only [liLoR, h]

end LiWinData

end QC14.RouteA
