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

public import THC.RouteA.LiUpperChkTB0
public import THC.RouteA.LiUpperChkTB1
public import THC.RouteA.LiUpperChkTB2
public import THC.RouteA.LiUpperChkTB3
public import THC.RouteA.LiUpperChkTB4
public import THC.RouteA.LiUpperChkTB5
public import THC.RouteA.LiUpperChkTB6
public import THC.RouteA.LiUpperChkTB7
public import THC.RouteA.LiUpperChkTB8
public import THC.RouteA.LiUpperChkTB9
public import THC.RouteA.LiUpperChkTB10
public import THC.RouteA.LiUpperChkTB11
public import THC.RouteA.LiUpperChkTB12
public import THC.RouteA.LiUpperChkTB13
public import THC.RouteA.LiUpperChkTB14

/-! Two-body total from the per-fragment checks. -/

@[expose] public section

namespace QC14.RouteA.LiUpper

theorem chkTB : intBeq twoBodyTotalInt 7586870031124 = true := by
  have hr : List.range 15 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14] := by decide
  rw [twoBodyTotalInt_eq_rows, hr]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, intBeq_eq.mp chkTB0, intBeq_eq.mp chkTB1, intBeq_eq.mp chkTB2, intBeq_eq.mp chkTB3, intBeq_eq.mp chkTB4, intBeq_eq.mp chkTB5, intBeq_eq.mp chkTB6, intBeq_eq.mp chkTB7, intBeq_eq.mp chkTB8, intBeq_eq.mp chkTB9, intBeq_eq.mp chkTB10, intBeq_eq.mp chkTB11, intBeq_eq.mp chkTB12, intBeq_eq.mp chkTB13, intBeq_eq.mp chkTB14]
  decide

end QC14.RouteA.LiUpper
