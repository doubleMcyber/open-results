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

public import THC.RouteA.LiUpperNA
public import THC.RouteA.LiUpperAsm
public import THC.RouteA.LiUpperChkR
public import THC.RouteA.LiUpperChkC
public import THC.RouteA.LiUpperChkG
public import THC.RouteA.LiUpperChkW
public import THC.RouteA.LiUpperChkWit

/-!
# Certified spectral upper bound for `liDfthc` (QC14 route A, unit U4)

Port of DeepMind's `SpectralUpperBound.lean` (a88de8f) to the Li factorization.  The quadratic form of
`thcHamiltonian liDfthc` is at most `135 · ‖ψ‖²`; the certified value is `U ≈ 134.19`.
-/

@[expose] public section

namespace QC14.RouteA

open QuantumComputation.Specs QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution
open QC14.E8.LiSpec QC14.RouteA.LiUpper
open Real Operator Matrix
open scoped Matrix

theorem thcHamiltonian_liDfthc_quadForm_re_le (ψ : Fin (2 ^ (2 * 76)) → ℂ) :
    (star ψ ⬝ᵥ (thcHamiltonian liDfthc *ᵥ ψ)).re ≤
      liUpperBound * ∑ i, Complex.normSq (ψ i) :=
  liDfthc_quadForm_le_of_checks chkRowsAll gramFact chkWit chkScalar ψ

theorem thcHamiltonian_liDfthc_eigenvalue_le {E : ℝ} {ψ : Fin (2 ^ (2 * 76)) → ℂ}
    (heig : thcHamiltonian liDfthc *ᵥ ψ = (E : ℂ) • ψ) (hψ : ψ ≠ 0) :
    E ≤ liUpperBound :=
  eigenvalue_le_of_quadForm_re_le thcHamiltonian_liDfthc_quadForm_re_le heig hψ

end QC14.RouteA
