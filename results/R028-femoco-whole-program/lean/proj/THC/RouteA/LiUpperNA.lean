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

public import THC.RouteA.LiSosTables

/-!
# The Li upper-bound constant and its non-aliasing margin (QC14 route A, unit U4)

`liUpperBound = 135` lies at least `21/2` below `liLowerBound + 2 * liLambda ≈ 145.685`.
-/

@[expose] public section

namespace QC14.RouteA

open QC14.E8.LiData

/-- Certified upper bound on every Rayleigh quotient of `thcHamiltonian liDfthc` (Hartree). -/
noncomputable abbrev liUpperBound : ℝ := 135

theorem liUpperBound_le_nonAliasing {E_gap : ℝ} (hgap : E_gap ≤ 21 / 2) :
    liUpperBound ≤ liLowerBound + 2 * liLambda - E_gap := by
  rw [liLowerBound_eq_rat]
  unfold liUpperBound liLambda lamOuter
  push_cast
  linarith

end QC14.RouteA
