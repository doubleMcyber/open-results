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

public import THC.RouteA.Prep.Inner.Legs.CountL
public import THC.RouteA.Prep.Inner.Legs.CountU

/-!
# Li inner PREP, phase 5: gate counts of the three legs

Every count comes from an accepted component count lemma (see `Legs.CountA`, `Legs.CountS`,
`Legs.CountB`, `Legs.CountL`, `Legs.CountU`).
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

/-! ## The three legs -/

theorem liInnerFwd_toff {Var : Type} {N wOuter sUb : ℕ}
    (rUB : QRegister (nUB wOuter 18) N) (rScrUb : QRegister sUb N)
    (kInner : ℕ) (hk : 768 ≤ kInner) (hUb : kInner ≤ sUb)
    (hDisj : rUB.DisjointWires rScrUb) (v : Var) :
    (liInnerFwd rUB rScrUb kInner hk hUb hDisj v).count .TOFF = 0 := by
  have h : 768 ≤ sUb := le_trans hk hUb
  have h0 := liLegInitFwd_count v rUB rScrUb h hDisj
  have h1 := liLegRowEnc_count (Var := Var) rUB rScrUb h hDisj
  have h2 := liLegSpin_count (Var := Var) rUB rScrUb h hDisj
  have h3 := liLegLoad_count v rUB rScrUb h hDisj
  have h4 := liLegRowDec_count v rUB rScrUb h hDisj
  have h5 := liLegRoute_count v rUB rScrUb h hDisj
  simp only [liInnerFwd, DynamicCircuit.count, h0.2, h1.2, h2.2, h3.2, h4.2, h5.2]

theorem liInnerFwd_t {Var : Type} {N wOuter sUb : ℕ}
    (rUB : QRegister (nUB wOuter 18) N) (rScrUb : QRegister sUb N)
    (kInner : ℕ) (hk : 768 ≤ kInner) (hUb : kInner ≤ sUb)
    (hDisj : rUB.DisjointWires rScrUb) (v : Var) :
    (liInnerFwd rUB rScrUb kInner hk hUb hDisj v).count .T =
      2421 := by
  have h : 768 ≤ sUb := le_trans hk hUb
  have h0 := liLegInitFwd_count v rUB rScrUb h hDisj
  have h1 := liLegRowEnc_count (Var := Var) rUB rScrUb h hDisj
  have h2 := liLegSpin_count (Var := Var) rUB rScrUb h hDisj
  have h3 := liLegLoad_count v rUB rScrUb h hDisj
  have h4 := liLegRowDec_count v rUB rScrUb h hDisj
  have h5 := liLegRoute_count v rUB rScrUb h hDisj
  simp only [liInnerFwd, DynamicCircuit.count, h0.1, h1.1, h2.1, h3.1, h4.1, h5.1]

theorem liInnerTurn_toff {Var : Type} {N wOuter sUb : ℕ}
     (rUB : QRegister (nUB wOuter 18) N)
    (rScrUb : QRegister sUb N) (kInner : ℕ) (hk : 768 ≤ kInner)
    (hUb : kInner ≤ sUb) (hDisj : rUB.DisjointWires rScrUb) (v : Var) :
    (liInnerTurn rUB rScrUb kInner hk hUb hDisj v).count .TOFF = 0 := by
  have h : 768 ≤ sUb := le_trans hk hUb
  have h0 := liLegRowEnc_count (Var := Var) rUB rScrUb h hDisj
  have h1 := liLegSign_count v rUB rScrUb h hDisj
  have h2 := liLegSpin_count (Var := Var) rUB rScrUb h hDisj
  have h3 := liLegRoute_count v rUB rScrUb h hDisj
  have h4 := liLegUnload_count v rUB rScrUb h hDisj
  have h5 := liLegInitBwd_count v rUB rScrUb h hDisj
  have h6 := liLegRefl_count v rUB rScrUb h hDisj
  have h7 := liLegInitFwd_count v rUB rScrUb h hDisj
  have h8 := liLegLoad_count v rUB rScrUb h hDisj
  have h9 := liLegRowDec_count v rUB rScrUb h hDisj
  simp only [liInnerTurn, DynamicCircuit.count, h0.2, h1.2, h2.2, h3.2, h4.2, h5.2, h6.2, h7.2, h8.2, h9.2]

theorem liInnerTurn_t {Var : Type} {N wOuter sUb : ℕ}
     (rUB : QRegister (nUB wOuter 18) N)
    (rScrUb : QRegister sUb N) (kInner : ℕ) (hk : 768 ≤ kInner)
    (hUb : kInner ≤ sUb) (hDisj : rUB.DisjointWires rScrUb) (v : Var) :
    (liInnerTurn rUB rScrUb kInner hk hUb hDisj v).count .T =
      3326 := by
  have h : 768 ≤ sUb := le_trans hk hUb
  have h0 := liLegRowEnc_count (Var := Var) rUB rScrUb h hDisj
  have h1 := liLegSign_count v rUB rScrUb h hDisj
  have h2 := liLegSpin_count (Var := Var) rUB rScrUb h hDisj
  have h3 := liLegRoute_count v rUB rScrUb h hDisj
  have h4 := liLegUnload_count v rUB rScrUb h hDisj
  have h5 := liLegInitBwd_count v rUB rScrUb h hDisj
  have h6 := liLegRefl_count v rUB rScrUb h hDisj
  have h7 := liLegInitFwd_count v rUB rScrUb h hDisj
  have h8 := liLegLoad_count v rUB rScrUb h hDisj
  have h9 := liLegRowDec_count v rUB rScrUb h hDisj
  simp only [liInnerTurn, DynamicCircuit.count, h0.1, h1.1, h2.1, h3.1, h4.1, h5.1, h6.1, h7.1, h8.1, h9.1]

theorem liInnerBwd_toff {Var : Type} {N wOuter sUb : ℕ}
    (rUB : QRegister (nUB wOuter 18) N) (rScrUb : QRegister sUb N) (kInner : ℕ) (hk : 768 ≤ kInner)
    (hUb : kInner ≤ sUb) (hDisj : rUB.DisjointWires rScrUb) (v : Var) :
    (liInnerBwd rUB rScrUb kInner hk hUb hDisj v).count .TOFF = 0 := by
  have h : 768 ≤ sUb := le_trans hk hUb
  have h0 := liLegRowEnc_count (Var := Var) rUB rScrUb h hDisj
  have h1 := liLegSpin_count (Var := Var) rUB rScrUb h hDisj
  have h2 := liLegRoute_count v rUB rScrUb h hDisj
  have h3 := liLegUnload_count v rUB rScrUb h hDisj
  have h4 := liLegRowDec_count v rUB rScrUb h hDisj
  have h5 := liLegInitBwd_count v rUB rScrUb h hDisj
  simp only [liInnerBwd, DynamicCircuit.count, h0.2, h1.2, h2.2, h3.2, h4.2, h5.2]

theorem liInnerBwd_t {Var : Type} {N wOuter sUb : ℕ}
    (rUB : QRegister (nUB wOuter 18) N) (rScrUb : QRegister sUb N) (kInner : ℕ) (hk : 768 ≤ kInner)
    (hUb : kInner ≤ sUb) (hDisj : rUB.DisjointWires rScrUb) (v : Var) :
    (liInnerBwd rUB rScrUb kInner hk hUb hDisj v).count .T = 1581 := by
  have h : 768 ≤ sUb := le_trans hk hUb
  have h0 := liLegRowEnc_count (Var := Var) rUB rScrUb h hDisj
  have h1 := liLegSpin_count (Var := Var) rUB rScrUb h hDisj
  have h2 := liLegRoute_count v rUB rScrUb h hDisj
  have h3 := liLegUnload_count v rUB rScrUb h hDisj
  have h4 := liLegRowDec_count v rUB rScrUb h hDisj
  have h5 := liLegInitBwd_count v rUB rScrUb h hDisj
  simp only [liInnerBwd, DynamicCircuit.count, h0.1, h1.1, h2.1, h3.1, h4.1, h5.1]

end QC14.RouteA.Prep.Inner
