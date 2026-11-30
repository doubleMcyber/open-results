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

public import THC.RouteA.Prep.Inner.Legs.Mux

/-!
# Li inner PREP, phase 5: factoring the ideal asymmetric mux

`asymMidMux wOuter 18 liMainInner` is the spin-cancel mux times the embedded swap, the
`rXo9UB`-controlled payload load, and the embedded initializer. This is the ideal-side shape that
`liInnerFwd_wp` matches leg by leg (initializer, middle, route).
-/

@[expose] public section

namespace QC14.RouteA.Prep.Inner
open QuantumComputationSpecs QuantumComputationSpecs.Algorithms
  QuantumComputationSpecs.Algorithms.P450GroundEnergy
  QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution
open QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution.SelectSwapQROM hiding czCircuit
open QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution.BlockEncodingCore (muxUnitary)
open QC14.RouteA.Select (mMidUB nUB rMidUB rXo9UB asymMidMux liSpinCancelUBMux liFragEquiv
  disjoint_rXo9UB_rMidUB)
open Operator Matrix

/-- The `rXo9UB`-controlled payload load of the ideal mux. -/
noncomputable def liIdealLoadMux (wOuter : ℕ) : Unitary (2 ^ nUB wOuter 18) :=
  muxUnitary (rXo9UB wOuter 18) (rMidUB wOuter 18) (disjoint_rXo9UB_rMidUB wOuter 18)
    (fun rc ↦ liSourcePayload20Loc.embedUnitary
      (xorLoadUnitary 6 14 64 (liInnerRowFlat (liFragEquiv rc))))

theorem asymMidMux_liMainInner_factor (wOuter : ℕ) :
    asymMidMux wOuter 18 liMainInner =
      liSpinCancelUBMux wOuter 18 *
        ((rMidUB wOuter 18).embedUnitary (liSwap24Loc.embedUnitary liInnerSwap) *
          liIdealLoadMux wOuter *
          (rMidUB wOuter 18).embedUnitary
            (liInnerInit11Loc.embedUnitary (liInnerInit11 (liInnerUniformWord liInnerWord21)))) := by
  rw [liIdealLoadMux,
    ← liMux_const (rXo9UB wOuter 18) (rMidUB wOuter 18) (disjoint_rXo9UB_rMidUB wOuter 18)
      (liSwap24Loc.embedUnitary liInnerSwap),
    ← liMux_const (rXo9UB wOuter 18) (rMidUB wOuter 18) (disjoint_rXo9UB_rMidUB wOuter 18)
      (liInnerInit11Loc.embedUnitary (liInnerInit11 (liInnerUniformWord liInnerWord21))),
    liMux_mul, liMux_mul]
  rfl

end QC14.RouteA.Prep.Inner
