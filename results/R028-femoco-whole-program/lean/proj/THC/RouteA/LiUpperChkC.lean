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

public import THC.RouteA.LiUpperChkC0
public import THC.RouteA.LiUpperChkC1
public import THC.RouteA.LiUpperChkC2
public import THC.RouteA.LiUpperChkC3
public import THC.RouteA.LiUpperChkC4
public import THC.RouteA.LiUpperChkC5
public import THC.RouteA.LiUpperChkC6
public import THC.RouteA.LiUpperChkC7
public import THC.RouteA.LiUpperChkC8
public import THC.RouteA.LiUpperChkC9
public import THC.RouteA.LiUpperChkC10
public import THC.RouteA.LiUpperChkC11
public import THC.RouteA.LiUpperChkC12
public import THC.RouteA.LiUpperChkC13
public import THC.RouteA.LiUpperChkC14
public import THC.RouteA.LiUpperChkC15

/-! Collects the chkCoef checks. -/

@[expose] public section

namespace QC14.RouteA.LiUpper

theorem chkCoefAll : ∀ s, s < 16 → coefOk s = true := by
  intro s hs
  interval_cases s
  exacts [chkCoef0, chkCoef1, chkCoef2, chkCoef3, chkCoef4, chkCoef5, chkCoef6, chkCoef7, chkCoef8, chkCoef9, chkCoef10, chkCoef11, chkCoef12, chkCoef13, chkCoef14, chkCoef15]

end QC14.RouteA.LiUpper
