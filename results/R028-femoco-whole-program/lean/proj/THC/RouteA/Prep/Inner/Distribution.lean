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

Modified 2026 (QC14 route A): adapted from DeepMind lean-discoveries a88de8f, Outer8TwoRotWalk.lean, for the Li instance.
Unit U6 phase 2: the spin factorization of the Li inner prepare. The spin
`H` of the initializer sits on mid wire `24`, which no other factor touches, so it commutes out
and the remaining factors live on the block `0..23`.
-/
module

public import THC.RouteA.Prep.Inner.UniformDefs

/-!
# Li inner PREP, phase 2: spin factorization

`liInnerSpinFactored`: `liMainInner rc = H_spin * block(0..23).embed (core rc)`.
-/

@[expose] public section

noncomputable section

namespace QC14.RouteA.Prep.Inner

open QuantumComputationSpecs QuantumComputationSpecs.Algorithms
  QuantumComputationSpecs.Algorithms.P450GroundEnergy
  QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution
open QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution.SelectSwapQROM hiding czCircuit
open QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution.Comparators (conjCNOTDyn conjXDyn)
open QC14.RouteA.Prep.Route
open QuantumComputation.Specs QuantumComputation.Specs.P450
open QC14.RouteA.Select (mMidUB rBLoc rGInLoc rSigInLoc)
open QC14.RouteA.Prep.OuterWeights.GroverUniform
open QC14.RouteA.Qpe.OuterWeights.GroverUniform QC14.RouteA.Qpe.OuterWeights.SineWindowPrep
open Operator Matrix
open scoped Matrix ComplexOrder MatrixOrder

/-- The payload wires `0..19` inside the 24-wire core. -/
def liPay20In24 : QRegister 20 (6 + 18) := QRegister.block 0 20 (by omega)

/-- The packet wires `20..23` inside the 24-wire core. -/
def liPkt4In24 : QRegister 4 (6 + 18) := QRegister.block 20 4 (by omega)

theorem liIdx7In24_disjoint :
    (QRegister.block 0 6 (by omega) : QRegister 6 (6 + 18)).DisjointWires
      (QRegister.block 20 1 (by omega)) :=
  QRegister.block_disjoint_of_le 0 6 20 1 (by omega) (by omega) (by omega)

/-- The index wires `0..5` and the flag wire `20` inside the 24-wire core. -/
def liIdx7In24 : QRegister 7 (6 + 18) :=
  (QRegister.block 0 6 (by omega) : QRegister 6 (6 + 18)).concat
    (QRegister.block 20 1 (by omega)) liIdx7In24_disjoint

/-- The spin-free core of the Li inner prepare on wires `0..23`. -/
def liInnerCore (rc : Fin (2 ^ 9)) : Unitary (2 ^ (6 + 18)) :=
  liInnerSwap * liPay20In24.embedUnitary (xorLoadUnitary 6 14 64 (liInnerRowFlat rc)) *
    liPkt4In24.embedUnitary liCoinUnitary *
    liIdx7In24.embedUnitary (liInnerUniformWord liInnerWord21)

private theorem liReg_eq {k n : ℕ} {r s : QRegister k n} (h : ∀ i, (r i).val = (s i).val) :
    r = s :=
  QRegister.ext (Function.Embedding.ext fun i ↦ Fin.ext (h i))

/-- The 24-wire block of the mid register used by `PrepMidSpinFactored`. -/
abbrev liBlock24 : QRegister (6 + 18) (mMidUB 18) :=
  QRegister.block 0 (6 + 18) (by dsimp [mMidUB]; omega)

theorem liBlock24_disjoint_spin : liBlock24.DisjointWires (rSigInLoc 18) :=
  QRegister.block_disjoint_of_le 0 (6 + 18) (6 + 18) 1 (by dsimp [mMidUB]; omega)
    (by dsimp [mMidUB]; omega) (by omega)

theorem liSwap24Loc_eq : liSwap24Loc = liBlock24 :=
  liReg_eq (by first | decide | decide +kernel)

theorem liSourcePayload20Loc_eq : liSourcePayload20Loc = liBlock24.compose liPay20In24 :=
  liReg_eq (by first | decide | decide +kernel)

theorem liInitPacket4_compose_eq :
    liInnerInit11Loc.compose liInitPacket4 = liBlock24.compose liPkt4In24 :=
  liReg_eq (by first | decide | decide +kernel)

theorem liInitIndexFlag7_compose_eq :
    liInnerInit11Loc.compose liInitIndexFlag7 = liBlock24.compose liIdx7In24 :=
  liReg_eq (by first | decide | decide +kernel)

theorem liInitSpin_compose_eq :
    liInnerInit11Loc.compose (QRegister.singleton liInitSpinWire) = rSigInLoc 18 :=
  liReg_eq (by first | decide | decide +kernel)

theorem liCircuitH0_eval : (Circuit.H (0 : Fin 1)).eval = PrimitiveGate.H.eval := by
  rw [Circuit.eval_single, QRegister.singleton_eq_whole, QRegister.whole_embedUnitary]

theorem liInnerSpinFactored : PrepMidSpinFactored liMainInner := by
  refine ⟨liInnerCore, fun rc ↦ ?_⟩
  have hG : ∀ V : Unitary (2 ^ (6 + 18)),
      liBlock24.embedUnitary V * (rSigInLoc 18).embedUnitary PrimitiveGate.H.eval =
        (rSigInLoc 18).embedUnitary PrimitiveGate.H.eval * liBlock24.embedUnitary V := fun V ↦
    Subtype.ext (liBlock24.embedMatrix_comm_of_disjoint (rSigInLoc 18) liBlock24_disjoint_spin
      V.1 _)
  have hS : liSwap24Loc.embedUnitary liInnerSwap = liBlock24.embedUnitary liInnerSwap := by
    rw [liSwap24Loc_eq]
  have hX : liSourcePayload20Loc.embedUnitary (xorLoadUnitary 6 14 64 (liInnerRowFlat rc)) =
      liBlock24.embedUnitary
        (liPay20In24.embedUnitary (xorLoadUnitary 6 14 64 (liInnerRowFlat rc))) := by
    rw [liSourcePayload20Loc_eq, QRegister.embedUnitary_compose]
  have hP : liInnerInit11Loc.embedUnitary (liInitPacket4.embedUnitary liCoinUnitary) =
      liBlock24.embedUnitary (liPkt4In24.embedUnitary liCoinUnitary) := by
    rw [← QRegister.embedUnitary_compose, ← QRegister.embedUnitary_compose,
      liInitPacket4_compose_eq]
  have hI : liInnerInit11Loc.embedUnitary
        (liInitIndexFlag7.embedUnitary (liInnerUniformWord liInnerWord21)) =
      liBlock24.embedUnitary (liIdx7In24.embedUnitary (liInnerUniformWord liInnerWord21)) := by
    rw [← QRegister.embedUnitary_compose, ← QRegister.embedUnitary_compose,
      liInitIndexFlag7_compose_eq]
  have hH : liInnerInit11Loc.embedUnitary (Circuit.H liInitSpinWire).eval =
      (rSigInLoc 18).embedUnitary PrimitiveGate.H.eval := by
    rw [Circuit.eval_single, ← QRegister.embedUnitary_compose, liInitSpin_compose_eq]
  show (liSwap24Loc.embedUnitary liInnerSwap *
      liSourcePayload20Loc.embedUnitary (xorLoadUnitary 6 14 64 (liInnerRowFlat rc))) *
    liInnerInit11Loc.embedUnitary (liInnerInit11 (liInnerUniformWord liInnerWord21)) = _
  rw [liInnerInit11, QRegister.embedUnitary_mul, QRegister.embedUnitary_mul, hS, hX, hP, hI, hH,
    liCircuitH0_eval, liInnerCore, QRegister.embedUnitary_mul, QRegister.embedUnitary_mul,
    QRegister.embedUnitary_mul]
  rw [hG (liPkt4In24.embedUnitary liCoinUnitary)]
  simp only [← mul_assoc]
  rw [mul_assoc (liBlock24.embedUnitary liInnerSwap),
    hG (liPay20In24.embedUnitary (xorLoadUnitary 6 14 64 (liInnerRowFlat rc))),
    ← mul_assoc (liBlock24.embedUnitary liInnerSwap), hG liInnerSwap]


end QC14.RouteA.Prep.Inner

end

end
