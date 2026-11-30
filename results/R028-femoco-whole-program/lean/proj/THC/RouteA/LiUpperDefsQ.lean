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
public import THC.RouteA.LiUpperDataQ

/-! Partial Gram sums of four slices and their checks. -/

@[expose] public section

namespace QC14.RouteA.LiUpper

/-- Decoded partial Gram sum `Q_j` of slices `4j..4j+3`. -/
def gramQ : ℕ → List (List ℤ)
  | 0 => decodeSymGram gramQ0Raw
  | 1 => decodeSymGram gramQ1Raw
  | 2 => decodeSymGram gramQ2Raw
  | 3 => decodeSymGram gramQ3Raw
  | _ => []

/-- `Q_j` is the sum of Gram slices `4j..4j+3`. -/
def gramQOk (j : ℕ) : Bool :=
  matIntBeq (gramSumList ((List.range 4).map fun i ↦ gramSl (4 * j + i))) (gramQ j)

/-- The total Gram matrix is the sum of the four `Q_j`. -/
def gramTotQOk : Bool := matIntBeq (gramSumList ((List.range 4).map gramQ)) gramTotal

end QC14.RouteA.LiUpper
