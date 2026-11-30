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

public import THC.RouteA.Qpe.LiWinTrigs

/-!
# High trees 0 to 7 of `regData_Li_8`
-/

@[expose] public section

namespace QC14.RouteA
open QuantumComputation.Specs QuantumComputation.Specs.P450
open QC14.RouteA.Qpe.TwoGearQPEPhase5 QC14.RouteA.Qpe.TwoGearQPEPhase5.LiSplit
open QC14.RouteA.Qpe.OuterWeights.SineWindowPrep (SInt TrigCert scale24)

namespace LiWinData
theorem liHiTree0 : evalWordPairTree 0 (regData_Li_8.hiTrees.getD 0 .skip) =
    (true, trigsHi0, 1, 118) := by
  decide +kernel

theorem liHiTree1 : evalWordPairTree 1 (regData_Li_8.hiTrees.getD 1 .skip) =
    (true, trigsHi1, 2, 240) := by
  decide +kernel

theorem liHiTree2 : evalWordPairTree 2 (regData_Li_8.hiTrees.getD 2 .skip) =
    (true, trigsHi2, 4, 492) := by
  decide +kernel

theorem liHiTree3 : evalWordPairTree 3 (regData_Li_8.hiTrees.getD 3 .skip) =
    (true, trigsHi3, 8, 964) := by
  decide +kernel

theorem liHiTree4 : evalWordPairTree 4 (regData_Li_8.hiTrees.getD 4 .skip) =
    (true, trigsHi4, 16, 1932) := by
  decide +kernel

theorem liHiTree5 : evalWordPairTree 5 (regData_Li_8.hiTrees.getD 5 .skip) =
    (true, trigsHi5, 32, 3878) := by
  decide +kernel

theorem liHiTree6 : evalWordPairTree 6 (regData_Li_8.hiTrees.getD 6 .skip) =
    (true, trigsHi6, 64, 7740) := by
  decide +kernel

theorem liHiTree7 : evalWordPairTree 7 (regData_Li_8.hiTrees.getD 7 .skip) =
    (true, trigsHi7, 128, 15532) := by
  decide +kernel


end LiWinData

end QC14.RouteA
