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

public import THC.RouteA.Qpe.LiWinLit

/-!
# Literal amplitudes agree
-/

@[expose] public section

set_option exponentiation.threshold 256

namespace QC14.RouteA
open QC14.RouteA.Qpe.TwoGearQPEPhase5 QC14.RouteA.Qpe.TwoGearQPEPhase5.LiSplit
open QC14.RouteA.Qpe.OuterWeights.SineWindowPrep (SInt TrigCert scale24)

namespace LiWinData
theorem ampsHi10_eq_lit : ampsHi10 = ampsHi10Lit := by decide +kernel

end LiWinData

end QC14.RouteA
