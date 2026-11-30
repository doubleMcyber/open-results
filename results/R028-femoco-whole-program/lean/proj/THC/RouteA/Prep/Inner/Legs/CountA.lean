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

public import THC.RouteA.Prep.Inner.Legs.Defs

/-!
# Li inner PREP, phase 5: register facts and counts of the bank, initializer and route parts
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

theorem liLegMid_aux_disj : (liLegMid rUB).DisjointWires (liLegAux rScrUb h) :=
  (hDisj.compose_left _).compose_right _

theorem liLegIdx_scr_disj : (liLegIdx rUB).DisjointWires (liLegScr rScrUb h) :=
  ((hDisj.compose_left _).compose_left _).compose_right _

theorem liLegRow_placed : liRowBank.Placed (liRowA (liLegIdx rUB)) (liLegS rScrUb h) :=
  liRow_placed (liLegIdx rUB) (liLegScr rScrUb h) (by omega) (liLegIdx_scr_disj rUB rScrUb h hDisj)

theorem liLegCol_placed :
    liColBank.Placed (liColA (liLegIdx rUB)) (liColS (liLegS rScrUb h)) :=
  liCol_placed (liLegIdx rUB) (liLegScr rScrUb h) (by omega) (liLegIdx_scr_disj rUB rScrUb h hDisj)

theorem liLegRowEnc_count :
    (liLegRowEnc (Var := Var) rUB rScrUb h).count .T = 1176 ∧
      (liLegRowEnc (Var := Var) rUB rScrUb h).count .TOFF = 0 :=
  liRowEnc_count _ _ (liLegRow_placed rUB rScrUb h hDisj)

theorem liLegRowDec_count :
    (liLegRowDec v rUB rScrUb h).count .T = 0 ∧ (liLegRowDec v rUB rScrUb h).count .TOFF = 0 :=
  liRowDec_count v _ _

theorem liLegInitFwd_count :
    (liLegInitFwd v rUB rScrUb h).count .T = 115 ∧
      (liLegInitFwd v rUB rScrUb h).count .TOFF = 0 :=
  ⟨liInnerInitFwd_count_t v _ _ (by omega) (liLegMid_aux_disj rUB rScrUb h hDisj),
    liInnerInitFwd_count_toff v _ _ _⟩

theorem liLegInitBwd_count :
    (liLegInitBwd v rUB rScrUb h).count .T = 115 ∧
      (liLegInitBwd v rUB rScrUb h).count .TOFF = 0 :=
  ⟨liInnerInitBwd_count_t v _ _ (by omega) (liLegMid_aux_disj rUB rScrUb h hDisj),
    liInnerInitBwd_count_toff v _ _ _⟩

theorem liLegRoute_count :
    (liLegRoute v rUB rScrUb h).count .T = 56 ∧ (liLegRoute v rUB rScrUb h).count .TOFF = 0 :=
  ⟨liInnerRoute_count_t v _ _ (by omega) (liLegMid_aux_disj rUB rScrUb h hDisj),
    liInnerRoute_count_toff v _ _⟩

end

end QC14.RouteA.Prep.Inner
