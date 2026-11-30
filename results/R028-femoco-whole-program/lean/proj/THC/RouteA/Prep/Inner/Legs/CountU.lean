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

public import THC.RouteA.Prep.Inner.Legs.CountB

/-!
# Li inner PREP, phase 5: count of the warm unload
-/

@[expose] public section

namespace QC14.RouteA.Prep.Inner
open QuantumComputationSpecs QuantumComputationSpecs.Algorithms
  QuantumComputationSpecs.Algorithms.P450GroundEnergy
  QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution
open QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution.SelectSwapQROM hiding czCircuit
open QC14.RouteA.Prep.OuterWeights.GroverUniform
open QC14.RouteA.Qpe.OuterWeights.GroverUniform
open QC14.RouteA.Select (mMidUB nUB rMidUB rXo9UB rSigInLoc)

section
variable {Var : Type} {N wOuter sUb : ℕ} (v : Var) (rUB : QRegister (nUB wOuter 18) N)
  (rScrUb : QRegister sUb N) (h : 768 ≤ sUb) (hDisj : rUB.DisjointWires rScrUb)
include hDisj

theorem liLegUnload_count :
    (liLegUnload v rUB rScrUb h).count .T = 232 ∧ (liLegUnload v rUB rScrUb h).count .TOFF = 0 := by
  rw [liLegUnload]
  exact ⟨count_measureXResetAndBranch_t_eq v 14 232 ((liLegMX rUB).compose liMid34Payload)
      (fun m ↦ liLegGrid v rUB rScrUb h (liLeafP m))
      (fun m ↦ (liLegGrid_count v rUB rScrUb h hDisj (liLeafP m)).1),
    count_measureXResetAndBranch_toff v 14 ((liLegMX rUB).compose liMid34Payload)
      (fun m ↦ liLegGrid v rUB rScrUb h (liLeafP m))
      (fun m ↦ (liLegGrid_count v rUB rScrUb h hDisj (liLeafP m)).2)⟩

end

end QC14.RouteA.Prep.Inner
