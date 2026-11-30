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

Modified 2026 (QC14 route A, unit U6 phase 5): adapted from DeepMind lean-discoveries a88de8f,
Inner18HadWSuperLegs.lean and Inner18HadWSuperLegsC.lean (leg placement), for the Li instance.
-/
module

public import THC.RouteA.Prep.Inner.Legs.Contracts
public import THC.RouteA.Prep.Inner.Plane.Spec4
public import THC.RouteA.Prep.Inner.UniformLegs
public import THC.RouteA.Prep.Inner.RouteClean
public import THC.RouteA.Prep.Inner.Alias.Sign
public import THC.RouteA.Select.IdealMux
public import THC.RouteA.Qpe.Gadgets
public import THC.RouteA.Engine.AliasBase
public import THC.RouteA.Engine.QubitisedWalk

/-!
# Li inner PREP, phase 5: placement and parts of the three legs

Ambient layout. `liLegMid` is the 25-wire mid register, `liLegMX` is mid followed by the nine
`xo` bits, `liLegIdx` is the flat address `b ++ xo` (address `b + 64 xo`), `liLegScr` is the
first 768 scratch wires (bank slots `0..711`, plane helper at slot `712`), and `liLegAux` is
scratch `713..767`, used by the initializer, the route and the reflection. `liLegPl` places the
phase-4 load layout (797 wires) on `mid ++ xo` and `liLegScr`.

Parts that run inside a live row bank: the spin cancel (controlled `H` from row rail `285`, the
one-body class, onto the spin wire), the sign grid (`liInnerDBit` on the rails), and the warm
unload (X-measure the payload, then the outcome phase from the column bank and the rails).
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
open QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution.CoherentAlias (ctrlH)
open Operator Matrix QProg

/-! ## Registers -/

theorem liLegMidXo_disj (wOuter : ℕ) :
    (rMidUB wOuter 18).DisjointWires (rXo9UB wOuter 18) :=
  QRegister.disjoint_comm.mp (QC14.RouteA.Select.disjoint_rXo9UB_rMidUB wOuter 18)

/-- Mid register of the block encoding. -/
def liLegMid {N wOuter : ℕ} (rUB : QRegister (nUB wOuter 18) N) : QRegister (mMidUB 18) N :=
  rUB.compose (rMidUB wOuter 18)

/-- Mid register followed by the nine `xo` bits. -/
def liLegMX {N wOuter : ℕ} (rUB : QRegister (nUB wOuter 18) N) :
    QRegister (mMidUB 18 + 9) N :=
  rUB.compose ((rMidUB wOuter 18).concat (rXo9UB wOuter 18) (liLegMidXo_disj wOuter))

/-- Flat address `b ++ xo`. -/
def liLegIdx {N wOuter : ℕ} (rUB : QRegister (nUB wOuter 18) N) : QRegister 15 N :=
  (liLegMX rUB).compose liMid34Addr

/-- Bank scratch: the first 768 scratch wires. -/
def liLegScr {N sUb : ℕ} (rScrUb : QRegister sUb N) (h : 768 ≤ sUb) : QRegister 768 N :=
  rScrUb.compose (QRegister.block 0 768 (by omega))

/-- Auxiliary scratch `713..767` for the initializer, the route and the reflection. -/
def liLegAux {N sUb : ℕ} (rScrUb : QRegister sUb N) (h : 768 ≤ sUb) : QRegister 55 N :=
  rScrUb.compose (QRegister.block 713 55 (by omega))

/-- Bank slot `k` (slot `k mod 768` of the bank scratch). -/
def liLegS {N sUb : ℕ} (rScrUb : QRegister sUb N) (h : 768 ≤ sUb) : ℕ → Wire N :=
  liSlot (liLegScr rScrUb h) (by omega)

theorem liLegMX_disj {N wOuter sUb : ℕ} (rUB : QRegister (nUB wOuter 18) N)
    (rScrUb : QRegister sUb N) (h : 768 ≤ sUb) (hDisj : rUB.DisjointWires rScrUb) :
    (liLegMX rUB).DisjointWires (liLegScr rScrUb h) :=
  (hDisj.compose_left _).compose_right _

/-- The phase-4 load layout (`b ++ xo`, payload, then 768 scratch) on the ambient wires. -/
def liLegPl {N wOuter sUb : ℕ} (rUB : QRegister (nUB wOuter 18) N)
    (rScrUb : QRegister sUb N) (h : 768 ≤ sUb) (hDisj : rUB.DisjointWires rScrUb) :
    QRegister 797 N :=
  ((liLegMX rUB).compose liMid34Qrom29).concat (liLegScr rScrUb h)
    ((liLegMX_disj rUB rScrUb h hDisj).compose_left _)

/-- Spin wire of the mid register. -/
def liLegSpinW {N wOuter : ℕ} (rUB : QRegister (nUB wOuter 18) N) : Wire N :=
  ((liLegMid rUB).compose (rSigInLoc 18)) 0

theorem liLegSpin_ne {N wOuter sUb : ℕ} (rUB : QRegister (nUB wOuter 18) N)
    (rScrUb : QRegister sUb N) (h : 768 ≤ sUb) (hDisj : rUB.DisjointWires rScrUb) :
    liLegS rScrUb h (liRowBank.rail 285) ≠ liLegSpinW rUB := fun he ↦
  QRegister.disjoint_iff.1 hDisj _ _ he.symm

/-! ## Parts -/

/-- Spin cancel: controlled `H` from row rail `285` onto the spin wire (2 `T`). -/
def liLegSpin {Var : Type} {N wOuter sUb : ℕ} (rUB : QRegister (nUB wOuter 18) N)
    (rScrUb : QRegister sUb N) (h : 768 ≤ sUb) (hDisj : rUB.DisjointWires rScrUb) :
    DynamicCircuit Var N :=
  .circuit (ctrlH.onRegister (QRegister.pair (liLegS rScrUb h (liRowBank.rail 285))
    (liLegSpinW rUB) (liLegSpin_ne rUB rScrUb h hDisj)))

/-- Row bank compute (1,176 `T`). -/
def liLegRowEnc {Var : Type} {N wOuter sUb : ℕ} (rUB : QRegister (nUB wOuter 18) N)
    (rScrUb : QRegister sUb N) (h : 768 ≤ sUb) : DynamicCircuit Var N :=
  liRowEnc (liRowA (liLegIdx rUB)) (liLegS rScrUb h)

/-- Row bank measured erase (0 `T`). -/
def liLegRowDec {Var : Type} {N wOuter sUb : ℕ} (v : Var) (rUB : QRegister (nUB wOuter 18) N)
    (rScrUb : QRegister sUb N) (h : 768 ≤ sUb) : DynamicCircuit Var N :=
  liRowDec v (liRowA (liLegIdx rUB)) (liLegS rScrUb h)

/-- Column bank compute, a CZ grid on the rails, column bank erase (232 `T`). -/
def liLegGrid {Var : Type} {N wOuter sUb : ℕ} (v : Var) (rUB : QRegister (nUB wOuter 18) N)
    (rScrUb : QRegister sUb N) (h : 768 ≤ sUb) (p : ℕ → ℕ → Bool) : DynamicCircuit Var N :=
  .seq (liColEnc (liColA (liLegIdx rUB)) (liLegS rScrUb h))
    (.seq (.circuit (czGridC p (liRowRail (liLegS rScrUb h)) (liColRail (liLegS rScrUb h)) 58 285))
      (liColDec v (liColA (liLegIdx rUB)) (liLegS rScrUb h)))

/-- Sign predicate on the rails: `liInnerDBit` at row class `r`, column class `c`. -/
def liLegSignP (r c : ℕ) : Bool :=
  liInnerDBit ⟨r % 2 ^ 9, Nat.mod_lt _ (Nat.two_pow_pos 9)⟩
    ⟨c % 2 ^ 6, Nat.mod_lt _ (Nat.two_pow_pos 6)⟩

/-- Inner sign `D` inside a live row bank (232 `T`). -/
def liLegSign {Var : Type} {N wOuter sUb : ℕ} (v : Var) (rUB : QRegister (nUB wOuter 18) N)
    (rScrUb : QRegister sUb N) (h : 768 ≤ sUb) : DynamicCircuit Var N :=
  liLegGrid v rUB rScrUb h liLegSignP

/-- The 14 load planes inside live row and column banks (840 `T`), with the column bank. -/
def liLegLoad {Var : Type} {N wOuter sUb : ℕ} (v : Var) (rUB : QRegister (nUB wOuter 18) N)
    (rScrUb : QRegister sUb N) (h : 768 ≤ sUb) (hDisj : rUB.DisjointWires rScrUb) :
    DynamicCircuit Var N :=
  .seq (liColEnc (liColA (liLegIdx rUB)) (liLegS rScrUb h))
    (.seq ((ldPlanes v (List.finRange 14)).onRegister (liLegPl rUB rScrUb h hDisj))
      (liColDec v (liColA (liLegIdx rUB)) (liLegS rScrUb h)))

/-- Warm unload inside a live row bank: X-measure the 14 payload wires, then the outcome phase
leaf from the column bank and the rails (232 `T`). -/
def liLegUnload {Var : Type} {N wOuter sUb : ℕ} (v : Var) (rUB : QRegister (nUB wOuter 18) N)
    (rScrUb : QRegister sUb N) (h : 768 ≤ sUb) : DynamicCircuit Var N :=
  measureXResetAndBranch v 14 ((liLegMX rUB).compose liMid34Payload) fun m ↦
    liLegGrid v rUB rScrUb h (liLeafP m)

/-- Reflection `1 - 2 |0⟩⟨0|` on 11 wires with nine temporary ANDs on wires `11..19` (36 `T`). -/
def liRefl11Loc {Var : Type} (v : Var) : DynamicCircuit Var (11 + 9) :=
  conjXBlock 0 (by omega) <| conjXBlock 1 (by omega) <| conjXBlock 2 (by omega) <|
    conjXBlock 3 (by omega) <| conjXBlock 4 (by omega) <| conjXBlock 5 (by omega) <|
    conjXBlock 6 (by omega) <| conjXBlock 7 (by omega) <| conjXBlock 8 (by omega) <|
    conjXBlock 9 (by omega) <| conjXBlock 10 (by omega) <|
    andSandBlock v 0 1 11 (by omega) (by omega) (by omega) (by omega) <|
    andSandBlock v 11 2 12 (by omega) (by omega) (by omega) (by omega) <|
    andSandBlock v 12 3 13 (by omega) (by omega) (by omega) (by omega) <|
    andSandBlock v 13 4 14 (by omega) (by omega) (by omega) (by omega) <|
    andSandBlock v 14 5 15 (by omega) (by omega) (by omega) (by omega) <|
    andSandBlock v 15 6 16 (by omega) (by omega) (by omega) (by omega) <|
    andSandBlock v 16 7 17 (by omega) (by omega) (by omega) (by omega) <|
    andSandBlock v 17 8 18 (by omega) (by omega) (by omega) (by omega) <|
    andSandBlock v 18 9 19 (by omega) (by omega) (by omega) (by omega) <|
    .circuit (czCircuit 19 10 (by decide))

/-- The 11-wire reflection on mid wires `0..5, 20..24`, scratch from `liLegAux`. -/
def liLegRefl {Var : Type} {N wOuter sUb : ℕ} (v : Var) (rUB : QRegister (nUB wOuter 18) N)
    (rScrUb : QRegister sUb N) (h : 768 ≤ sUb) : DynamicCircuit Var N :=
  placeWithScratchPrefix (liRefl11Loc v) ((liLegMid rUB).compose liInnerInit11Loc)
    (liLegAux rScrUb h)

/-- Initializer, forward (115 `T`). -/
def liLegInitFwd {Var : Type} {N wOuter sUb : ℕ} (v : Var) (rUB : QRegister (nUB wOuter 18) N)
    (rScrUb : QRegister sUb N) (h : 768 ≤ sUb) : DynamicCircuit Var N :=
  liInnerInitFwd v liInnerWord21 (liLegMid rUB) (liLegAux rScrUb h)

/-- Initializer, backward (115 `T`). -/
def liLegInitBwd {Var : Type} {N wOuter sUb : ℕ} (v : Var) (rUB : QRegister (nUB wOuter 18) N)
    (rScrUb : QRegister sUb N) (h : 768 ≤ sUb) : DynamicCircuit Var N :=
  liInnerInitBwd v liInnerWord21 (liLegMid rUB) (liLegAux rScrUb h)

/-- Route (the involutive swap, 56 `T`). -/
def liLegRoute {Var : Type} {N wOuter sUb : ℕ} (v : Var) (rUB : QRegister (nUB wOuter 18) N)
    (rScrUb : QRegister sUb N) (h : 768 ≤ sUb) : DynamicCircuit Var N :=
  liInnerRoute v (liLegMid rUB) (liLegAux rScrUb h)

end QC14.RouteA.Prep.Inner
