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

public import THC.RouteA.Prep.Inner.Legs.Parts

/-!
# Li inner PREP, phase 5: the three physical inner-PREP legs

`liInnerFwd` (2,421 `T`): initializer, row bank, spin cancel, column bank and the 14 load
planes, column erase, row erase, route. `liInnerTurn` (3,326 `T`): row bank, sign, spin cancel,
route, warm unload, initializer inverse, 11-wire reflection, initializer, load, route, spin
cancel, sign, row erase. `liInnerBwd` (1,581 `T`): row bank, spin cancel, route, warm unload,
row erase, initializer inverse. No Toffoli gates.
-/

@[expose] public section

namespace QC14.RouteA.Prep.Inner
open QuantumComputationSpecs QuantumComputationSpecs.Algorithms
  QuantumComputationSpecs.Algorithms.P450GroundEnergy
  QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution
open QC14.RouteA.Select (mMidUB nUB rMidUB asymMidMux)
open Operator Matrix QProg

/-- Forward leg: realizes `asymMidMux wOuter 18 liMainInner` with clean scratch. -/
def liInnerFwd {Var : Type} {N wOuter sUb : ℕ}
    (rUB : QRegister (nUB wOuter 18) N) (rScrUb : QRegister sUb N)
    (kInner : ℕ) (hk : 768 ≤ kInner) (hUb : kInner ≤ sUb)
    (hDisj : rUB.DisjointWires rScrUb) (v : Var) : DynamicCircuit Var N :=
  have h : 768 ≤ sUb := le_trans hk hUb
  .seq (liLegInitFwd v rUB rScrUb h)
    (.seq (liLegRowEnc rUB rScrUb h)
      (.seq (liLegSpin rUB rScrUb h hDisj)
        (.seq (liLegLoad v rUB rScrUb h hDisj)
          (.seq (liLegRowDec v rUB rScrUb h)
            (liLegRoute v rUB rScrUb h)))))

/-- Turn: `D`, measured unload of the PREP, reflection on the 11 non-payload mid wires, PREP,
`D`, all inside one live row bank. -/
def liInnerTurn {Var : Type} {N wOuter sUb : ℕ}
    (rUB : QRegister (nUB wOuter 18) N) (rScrUb : QRegister sUb N)
    (kInner : ℕ) (hk : 768 ≤ kInner) (hUb : kInner ≤ sUb)
    (hDisj : rUB.DisjointWires rScrUb) (v : Var) : DynamicCircuit Var N :=
  have h : 768 ≤ sUb := le_trans hk hUb
  .seq (liLegRowEnc rUB rScrUb h)
    (.seq (liLegSign v rUB rScrUb h)
      (.seq (liLegSpin rUB rScrUb h hDisj)
        (.seq (liLegRoute v rUB rScrUb h)
          (.seq (liLegUnload v rUB rScrUb h)
            (.seq (liLegInitBwd v rUB rScrUb h)
              (.seq (liLegRefl v rUB rScrUb h)
                (.seq (liLegInitFwd v rUB rScrUb h)
                  (.seq (liLegLoad v rUB rScrUb h hDisj)
                    (.seq (liLegRoute v rUB rScrUb h)
                      (.seq (liLegSpin rUB rScrUb h hDisj)
                        (.seq (liLegSign v rUB rScrUb h)
                          (liLegRowDec v rUB rScrUb h))))))))))))

/-- Final leg: measured unload of `asymMidMux wOuter 18 liMainInner`. -/
def liInnerBwd {Var : Type} {N wOuter sUb : ℕ}
    (rUB : QRegister (nUB wOuter 18) N) (rScrUb : QRegister sUb N)
    (kInner : ℕ) (hk : 768 ≤ kInner) (hUb : kInner ≤ sUb)
    (hDisj : rUB.DisjointWires rScrUb) (v : Var) : DynamicCircuit Var N :=
  have h : 768 ≤ sUb := le_trans hk hUb
  .seq (liLegRowEnc rUB rScrUb h)
    (.seq (liLegSpin rUB rScrUb h hDisj)
      (.seq (liLegRoute v rUB rScrUb h)
        (.seq (liLegUnload v rUB rScrUb h)
          (.seq (liLegRowDec v rUB rScrUb h)
            (liLegInitBwd v rUB rScrUb h)))))

end QC14.RouteA.Prep.Inner
