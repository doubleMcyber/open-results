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

Modified 2026 (QC14 route A): adapted from DeepMind lean-discoveries a88de8f, SpectralUpperBound.lean, for liDfthc.
-/
module

public import THC.RouteA.LiUpperAggAsm
public import THC.RouteA.LiUpperChkC
public import THC.RouteA.LiUpperChkTB

/-! Scalar totals: `checkScalarTotals` from the two-body and coefficient checks. -/

@[expose] public section

namespace QC14.RouteA.LiUpper

open QuantumComputation.Specs QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution
open QC14.E8.LiSpec QC14.E8.LiData QC14.RouteA QC14.RouteA.LiDataArrays

theorem chkScalar : checkScalarTotals = true :=
  chkScalar_of chkTB chkCoefAll

end QC14.RouteA.LiUpper
