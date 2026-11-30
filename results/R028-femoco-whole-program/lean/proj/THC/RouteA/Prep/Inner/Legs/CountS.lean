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

public import THC.RouteA.Prep.Inner.Legs.CountA

/-!
# Li inner PREP, phase 5: counts of the spin cancel and the reflection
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

theorem liRefl11Loc_count {Var : Type} (v : Var) :
    (liRefl11Loc v).count .T = 36 ∧ (liRefl11Loc v).count .TOFF = 0 := by
  constructor
  · simp only [liRefl11Loc, count_conjXBlock_t, count_andSandBlock_t, DynamicCircuit.count,
      QC14.RouteA.Qpe.OuterWeights.GroverUniform.czCircuit_count_t]
  · simp only [liRefl11Loc, count_conjXBlock_toff, count_andSandBlock_toff, DynamicCircuit.count,
      QC14.RouteA.Qpe.OuterWeights.GroverUniform.czCircuit_count_toff]

section
variable {Var : Type} {N wOuter sUb : ℕ} (v : Var) (rUB : QRegister (nUB wOuter 18) N)
  (rScrUb : QRegister sUb N) (h : 768 ≤ sUb) (hDisj : rUB.DisjointWires rScrUb)
include hDisj

theorem liLegSpin_count :
    (liLegSpin (Var := Var) rUB rScrUb h hDisj).count .T = 2 ∧
      (liLegSpin (Var := Var) rUB rScrUb h hDisj).count .TOFF = 0 := by
  simp only [liLegSpin, DynamicCircuit.count, Circuit.count_onRegister,
    CoherentAlias.count_ctrlH_t, CoherentAlias.count_ctrlH_toff, and_self]

theorem liLegRefl_count :
    (liLegRefl v rUB rScrUb h).count .T = 36 ∧ (liLegRefl v rUB rScrUb h).count .TOFF = 0 := by
  refine ⟨?_, count_placeWithScratchPrefix_toff (liRefl11Loc_count v).2 _ _⟩
  rw [liLegRefl, count_placeWithScratchPrefix_t_eq (liRefl11Loc v)
    ((liLegMid rUB).compose liInnerInit11Loc) (liLegAux rScrUb h) (by omega)
    ((liLegMid_aux_disj rUB rScrUb h hDisj).compose_left _), (liRefl11Loc_count v).1]

end

end QC14.RouteA.Prep.Inner
