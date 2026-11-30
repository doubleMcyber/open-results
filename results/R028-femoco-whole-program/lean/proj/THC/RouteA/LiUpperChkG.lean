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
public import THC.RouteA.LiUpperChkQT
public import THC.RouteA.LiUpperChkQ0
public import THC.RouteA.LiUpperChkQ1
public import THC.RouteA.LiUpperChkQ2
public import THC.RouteA.LiUpperChkQ3
public import THC.RouteA.LiUpperChkG0
public import THC.RouteA.LiUpperChkG1
public import THC.RouteA.LiUpperChkG2
public import THC.RouteA.LiUpperChkG3
public import THC.RouteA.LiUpperChkG4
public import THC.RouteA.LiUpperChkG5
public import THC.RouteA.LiUpperChkG6
public import THC.RouteA.LiUpperChkG7
public import THC.RouteA.LiUpperChkG8
public import THC.RouteA.LiUpperChkG9
public import THC.RouteA.LiUpperChkG10
public import THC.RouteA.LiUpperChkG11
public import THC.RouteA.LiUpperChkG12
public import THC.RouteA.LiUpperChkG13
public import THC.RouteA.LiUpperChkG14
public import THC.RouteA.LiUpperChkG15

/-! Gram entry identity from the slice, partial-sum and total checks. -/

@[expose] public section

namespace QC14.RouteA.LiUpper

open QuantumComputation.Specs QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution
open QC14.E8.LiSpec QC14.E8.LiData QC14.RouteA QC14.RouteA.LiDataArrays

theorem chkGramAll : ∀ s, s < 16 → gramSliceOk s = true := by
  intro s hs
  interval_cases s
  exacts [chkGram0, chkGram1, chkGram2, chkGram3, chkGram4, chkGram5, chkGram6, chkGram7, chkGram8, chkGram9, chkGram10, chkGram11, chkGram12, chkGram13, chkGram14, chkGram15]

theorem chkQAll : ∀ j, j < 4 → gramQOk j = true := by
  intro j hj
  interval_cases j
  exacts [chkQ0, chkQ1, chkQ2, chkQ3]

theorem gramFact : GramSumFact :=
  gramFact_of chkCoefAll chkGramAll chkQAll chkQT

end QC14.RouteA.LiUpper
