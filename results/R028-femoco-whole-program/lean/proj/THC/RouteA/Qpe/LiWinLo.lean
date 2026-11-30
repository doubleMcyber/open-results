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

public import THC.RouteA.Qpe.LiWinHi9b

/-!
# Low cascade of `regData_Li_8`
-/

@[expose] public section

namespace QC14.RouteA
open QuantumComputation.Specs QuantumComputation.Specs.P450
open QC14.RouteA.Qpe.TwoGearQPEPhase5 QC14.RouteA.Qpe.TwoGearQPEPhase5.LiSplit
open QC14.RouteA.Qpe.OuterWeights.SineWindowPrep (SInt TrigCert scale24)

namespace LiWinData
theorem liEvalLo : evalMottonenAux regData_Li_8.mLow (regData_Li_8.mLow - 1) regData_Li_8.loTrees
    [⟨.ofNat scale24, 0⟩, ⟨.ofNat scale24, 0⟩] 0 0 = (true, ampsLoLi, 254, 30716) := by
  decide +kernel


end LiWinData

end QC14.RouteA
