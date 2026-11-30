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

public import THC.RouteA.Prep.Inner.Legs.CountS

/-!
# Li inner PREP, phase 5: counts of the column-bank grid and the sign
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

theorem liLegGrid_count (p : ℕ → ℕ → Bool) :
    (liLegGrid v rUB rScrUb h p).count .T = 232 ∧
      (liLegGrid v rUB rScrUb h p).count .TOFF = 0 := by
  have hC := liColEnc_count (Var := Var) _ _ (liLegCol_placed rUB rScrUb h hDisj)
  have hCd := liColDec_count v (liColA (liLegIdx rUB)) (liLegS rScrUb h)
  have hG := czGridC_count p (liRowRail (liLegS rScrUb h)) (liColRail (liLegS rScrUb h)) 285 58
  simp only [liLegGrid, DynamicCircuit.count, hC.1, hC.2, hCd.1, hCd.2, hG.1, hG.2] <;> norm_num

theorem liLegSign_count :
    (liLegSign v rUB rScrUb h).count .T = 232 ∧ (liLegSign v rUB rScrUb h).count .TOFF = 0 := by
  rw [liLegSign]
  exact liLegGrid_count v rUB rScrUb h hDisj liLegSignP

end

end QC14.RouteA.Prep.Inner
