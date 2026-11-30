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

QC14 route A, unit U6 phase 5.
-/
module

public import THC.RouteA.Prep.Inner.Legs.Count
public import THC.RouteA.Prep.Inner.Legs.Mux
public import THC.RouteA.Prep.Inner.Legs.Ideal
public import THC.RouteA.Prep.Inner.Legs.Reduce

/-!
# Li inner PREP, phase 5: the three physical inner-PREP legs (re-export)

Definitions in `Legs/Defs.lean`; the six count theorems (`liInnerFwd_toff`, `liInnerFwd_t`,
`liInnerTurn_toff`, `liInnerTurn_t`, `liInnerBwd_toff`, `liInnerBwd_t`) in `Legs/Count.lean`. The
frozen statements are in `Spec_frozen.lean`. `liInnerFwd_wp`, `liInnerTurn_wp`
and `liInnerBwd_wp` are not proved in phase 5. `Legs/Reduce.lean` proves `liInnerFwd_wp_of_middle`:
the frozen conclusion of `liInnerFwd_wp` from the clean realization of the middle
`RowEnc; Spin; Load; RowDec` as `liSpinCancelUBMux * liIdealLoadMux`.
-/
