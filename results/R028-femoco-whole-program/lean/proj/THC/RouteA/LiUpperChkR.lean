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

public import THC.RouteA.LiUpperChkR0
public import THC.RouteA.LiUpperChkR1
public import THC.RouteA.LiUpperChkR2
public import THC.RouteA.LiUpperChkR3
public import THC.RouteA.LiUpperChkR4
public import THC.RouteA.LiUpperChkR5
public import THC.RouteA.LiUpperChkR6
public import THC.RouteA.LiUpperChkR7
public import THC.RouteA.LiUpperChkR8
public import THC.RouteA.LiUpperChkR9
public import THC.RouteA.LiUpperChkR10
public import THC.RouteA.LiUpperChkR11
public import THC.RouteA.LiUpperChkR12
public import THC.RouteA.LiUpperChkR13
public import THC.RouteA.LiUpperChkR14
public import THC.RouteA.LiUpperChkR15

/-! Collects the chkRows checks. -/

@[expose] public section

namespace QC14.RouteA.LiUpper

theorem chkRowsAll : ∀ s, s < 16 → checkRows (sliceRows s) (midSl s) = true := by
  intro s hs
  interval_cases s
  exacts [chkRows0, chkRows1, chkRows2, chkRows3, chkRows4, chkRows5, chkRows6, chkRows7, chkRows8, chkRows9, chkRows10, chkRows11, chkRows12, chkRows13, chkRows14, chkRows15]

end QC14.RouteA.LiUpper
