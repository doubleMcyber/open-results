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

public import THC.RouteA.LiUpperDefsM

/-! Kernel checks on stored data: coefficient abs-sum, witness squares, column lengths. -/

@[expose] public section

namespace QC14.RouteA.LiUpper

/-- Sum of `|c|` over the stored coefficient slices. -/
def sacStored : ℤ :=
  fastIntSum ((List.range 16).map fun s ↦ fastIntSum ((coefSl s).map fun x ↦ Int.ofNat x.natAbs))

theorem chkSACs : intBeq sacStored 2500834705805 = true := by
  decide +kernel

theorem chkSSP : intBeq sumSqPos 32408900658 = true := by
  decide +kernel

theorem chkLens : (Nat.beq lPosCols.length 2 && Nat.beq lNegCols.length 74 &&
    (lPosCols ++ lNegCols).all fun col ↦ Nat.beq col.length 76) = true := by
  decide +kernel

end QC14.RouteA.LiUpper
