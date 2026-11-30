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

public import THC.RouteA.Qpe.LiWinLo

/-!
# High cascade chain
-/

@[expose] public section

namespace QC14.RouteA
open QuantumComputation.Specs QuantumComputation.Specs.P450
open QC14.RouteA.Qpe.TwoGearQPEPhase5 QC14.RouteA.Qpe.TwoGearQPEPhase5.LiSplit
open QC14.RouteA.Qpe.OuterWeights.SineWindowPrep (SInt TrigCert scale24)

namespace LiWinData
theorem liHiLen : regData_Li_8.hiTrees.length = 10 := by decide +kernel

theorem liEvalHi : evalMottonenAmps (regData_Li_8.mHi + 1) regData_Li_8.hiTrees =
    (true, ampsHi10, 1023, 123610) := by
  have hn := liHiLen
  show evalMottonenAux 10 (9 + 1) (regData_Li_8.hiTrees.drop 0) ampsHi0 0 0 = _
  exact (evalMottonenAux_drop_step 10 9 regData_Li_8.hiTrees 10 0 hn (by decide)
      ampsHi0 0 0 trigsHi0 1 118 liHiTree0).trans <|
    (evalMottonenAux_drop_step 10 8 regData_Li_8.hiTrees 10 1 hn (by decide)
      ampsHi1 1 118 trigsHi1 2 240 liHiTree1).trans <|
    (evalMottonenAux_drop_step 10 7 regData_Li_8.hiTrees 10 2 hn (by decide)
      ampsHi2 3 358 trigsHi2 4 492 liHiTree2).trans <|
    (evalMottonenAux_drop_step 10 6 regData_Li_8.hiTrees 10 3 hn (by decide)
      ampsHi3 7 850 trigsHi3 8 964 liHiTree3).trans <|
    (evalMottonenAux_drop_step 10 5 regData_Li_8.hiTrees 10 4 hn (by decide)
      ampsHi4 15 1814 trigsHi4 16 1932 liHiTree4).trans <|
    (evalMottonenAux_drop_step 10 4 regData_Li_8.hiTrees 10 5 hn (by decide)
      ampsHi5 31 3746 trigsHi5 32 3878 liHiTree5).trans <|
    (evalMottonenAux_drop_step 10 3 regData_Li_8.hiTrees 10 6 hn (by decide)
      ampsHi6 63 7624 trigsHi6 64 7740 liHiTree6).trans <|
    (evalMottonenAux_drop_step 10 2 regData_Li_8.hiTrees 10 7 hn (by decide)
      ampsHi7 127 15364 trigsHi7 128 15532 liHiTree7).trans <|
    (evalMottonenAux_drop_step 10 1 regData_Li_8.hiTrees 10 8 hn (by decide)
      ampsHi8 255 30896 trigsHi8 256 30978 liHiTree8).trans <|
    (evalMottonenAux_drop_step 10 0 regData_Li_8.hiTrees 10 9 hn (by decide)
      ampsHi9 511 61874 (trigsHi9L ++ trigsHi9R) 512 61736 liHiTree9).trans <|
    evalMottonenAux_drop_nil 10 regData_Li_8.hiTrees 10 hn ampsHi10 1023 123610

end LiWinData

end QC14.RouteA
