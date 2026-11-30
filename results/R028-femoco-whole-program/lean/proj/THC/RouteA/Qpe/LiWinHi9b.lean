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
-/
module

public import THC.RouteA.Qpe.LiWinHi9a

/-!
# Second child and value of high tree 9
-/

@[expose] public section

namespace QC14.RouteA
open QuantumComputation.Specs QuantumComputation.Specs.P450
open QC14.RouteA.Qpe.TwoGearQPEPhase5 QC14.RouteA.Qpe.TwoGearQPEPhase5.LiSplit
open QC14.RouteA.Qpe.OuterWeights.SineWindowPrep (SInt TrigCert scale24)

namespace LiWinData
theorem liHi9b : evalWordPairTree 8 LiWindow.regTree_Li_8_2 = (true, trigsHi9b, 256, 30976) := by
  decide +kernel

theorem liZipAdd9 : zipAddTrig trigsHi9a trigsHi9b = (true, trigsHi9L) := by decide +kernel

theorem liZipSub9 : zipSubTrig trigsHi9a trigsHi9b = (true, trigsHi9R) := by decide +kernel

theorem liHiTree9_eq : regData_Li_8.hiTrees.getD 9 .skip =
    .branch LiWindow.regTree_Li_8_1 LiWindow.regTree_Li_8_2 := rfl

theorem liHiTree9 : evalWordPairTree 9 (regData_Li_8.hiTrees.getD 9 .skip) =
    (true, trigsHi9L ++ trigsHi9R, 256 + 256, 30760 + 30976) := by
  rw [liHiTree9_eq]
  exact evalWordPairTree_branch_of 8 _ _ _ _ _ _ _ _ _ _ liHi9a liHi9b liZipAdd9 liZipSub9


end LiWinData

end QC14.RouteA
