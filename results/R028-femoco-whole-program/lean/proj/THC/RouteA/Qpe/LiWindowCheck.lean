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

Modified 2026 (QC14 route A): adapted from DeepMind lean-discoveries a88de8f, ThreeGearWindow47487.lean, for the Li instance.
-/
module

public import THC.RouteA.Qpe.LiWinRest

/-!
# Kernel certificate `checkTwoGearRegime regData_Li_8 = true`

One `decide +kernel` on the whole check exceeds the 4 GB module cap, so the proof assembles the
split checks of LiWinHiA to LiWinRest through `checkTwoGearRegime_of_parts`.
-/

@[expose] public section

namespace QC14.RouteA
open QuantumComputation.Specs QuantumComputation.Specs.P450
open QC14.RouteA.Qpe.TwoGearQPEPhase5

theorem regData_Li_8_ok : checkTwoGearRegime regData_Li_8 = true :=
  LiSplit.checkTwoGearRegime_of_parts regData_Li_8 _ _ LiWinData.liEvalHi LiWinData.liEvalLo
    LiWinData.liRest

end QC14.RouteA
