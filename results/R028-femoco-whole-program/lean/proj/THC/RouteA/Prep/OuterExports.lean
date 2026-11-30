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

Modified 2026 (QC14 route A): export module of unit U5 phase F (outer PREP).
-/
module

public import THC.RouteA.Prep.Column.Defs
public import THC.RouteA.Prep.Column.Bits
public import THC.RouteA.Prep.Column.Grover
public import THC.RouteA.Prep.Column.Col
public import THC.RouteA.Prep.Column.Ideal
public import THC.RouteA.Prep.Column.L1
public import THC.RouteA.Prep.Column.Norm
public import THC.RouteA.Prep.Column.Pres
public import THC.RouteA.Prep.OuterFwd
public import THC.RouteA.Prep.OuterBwd

/-!
# U5 phase F: outer PREP export

Re-exports the proved statements of unit U5 phase F (Li layout, 19 outer wires): definitions in
`Column/Defs`, basis map in `Column/Bits`, ideal weights in `Column/Ideal`, column-0 L1 in
`Column/L1`, norm bound in `Column/Norm`, conjugation preservation in `Column/Pres`, legs, counts,
clean, unload and wp contracts in `OuterFwd` and `OuterBwd`.
-/
