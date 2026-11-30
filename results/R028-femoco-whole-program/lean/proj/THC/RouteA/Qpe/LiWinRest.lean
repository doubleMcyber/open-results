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

public import THC.RouteA.Qpe.LiWinRestB

/-!
# Low error sums and assembly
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

theorem liRestE2 : sumLoErrSq 0 ⟨.ofNat regData_Li_8.b0Nat, 0⟩ false ampsLoLi liLoR.reverse
    (2 ^ (regData_Li_8.mLow - 1)) 0 = 74754438080401281148 := by
  decide +kernel

theorem liRestE3 : sumLoErrSq (2 ^ (regData_Li_8.mLow - 1)) ⟨.ofNat regData_Li_8.b1Nat, 0⟩ true
    ampsLoLi liLoR.reverse (2 ^ (regData_Li_8.mLow - 1)) 0 = 50933306510176586135145 := by
  decide +kernel

theorem liRestFinal : decide (10451149589621860189156886 ≤ regData_Li_8.eHiNum * regData_Li_8.eHiNum ∧
      74754438080401281148 ≤ regData_Li_8.eLo0Num * regData_Li_8.eLo0Num ∧
      50933306510176586135145 ≤ regData_Li_8.eLo1Num * regData_Li_8.eLo1Num ∧
      123610 + 30716 = regData_Li_8.tWin ∧
      (1023 + 254) * dRzLeafNum + regData_Li_8.eHiNum +
        2 * (regData_Li_8.eLo0Num + regData_Li_8.eLo1Num) + 1449 ≤ 5 * 10 ^ 15) = true := by
  decide +kernel

theorem liRest : checkTwoGearRest regData_Li_8 (true, ampsHi10, 1023, 123610)
    (true, ampsLoLi, 254, 30716) = true :=
  rest_of_parts regData_Li_8 _ _ ampsHi10 ampsLoLi 1023 123610 254 30716 liTHi0 liHiR liLoR _ _ _
    liRestParams liRestBase liRestDbl liRestHiGrid liRestLoGrid rfl rfl liRestE1 liRestE2
    liRestE3 liRestFinal

end LiWinData

end QC14.RouteA
