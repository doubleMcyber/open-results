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
The column proofs follow `orthCoin10_mulVec_zero_eq`, `normSqAmp32Val_of_eq` and
`orthCoin10Unitary_col_zero_normSq` there, for the first 16 of `orthCoin10Gates` and weights in units of `1/256`.
-/
module

public import THC.RouteA.Prep.Packet.CoinGate
public import THC.RouteA.Prep.Alias.Packet

/-!
# The 16-T Li packet coin

`liCoinCircuit` is the first 16 gates of DeepMind's `orthCoin10Gates` on the four packet wires (eight
controlled `H` at 2 T, eight Cliffords). On packet input `0` the output weight of packet state `c` is
`liCoinWeight c / 256` (phase A's weights); on packet input `1` (Grover flag set) the output is basis `0`.
The inverse is the reversed gate list.
-/

@[expose] public section

namespace QC14.RouteA.Prep

open QuantumComputationSpecs QuantumComputationSpecs.Algorithms
  QuantumComputationSpecs.Algorithms.P450GroundEnergy
  QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution
open QuantumComputation.Specs QuantumComputation.Specs.P450
open QC14.RouteA.Select
open QC14.RouteA.Prep.Coin4
open Operator Matrix
open scoped Matrix ComplexOrder MatrixOrder

def liCoinGates : List CoinGate4 :=
  [.x 0, .ch 0 1 (by decide), .cnot 1 0 (by decide), .ch 0 2 (by decide),
   .ch 2 3 (by decide), .ch 3 1 (by decide), .ch 1 2 (by decide),
   .cnot 0 1 (by decide), .cnot 2 0 (by decide), .ch 0 2 (by decide),
   .cnot 3 2 (by decide), .ch 2 3 (by decide), .cnot 3 0 (by decide),
   .ch 0 2 (by decide), .cnot 2 1 (by decide), .cnot 1 3 (by decide)]

/-- The 16-T packet coin circuit on the four packet wires. -/
def liCoinCircuit : Circuit 4 :=
  Circuit.sequence (liCoinGates.map CoinGate4.toCircuit)

/-- Its inverse: the same gates in reverse order (each gate is self-inverse). -/
def liCoinInvCircuit : Circuit 4 :=
  Circuit.sequence (liCoinGates.reverse.map CoinGate4.toCircuit)

/-- Exact `ℤ[√2] / 32` image of packet input `0` (Grover flag clear). -/
def liCoinCol0Amp : Fin (2 ^ 4) → ℤ × ℤ := stepCoinGates liCoinGates basis0Amp

/-- Exact `ℤ[√2] / 32` image of packet input `1` (Grover flag set). -/
def liCoinCol1Amp : Fin (2 ^ 4) → ℤ × ℤ := stepCoinGates liCoinGates basis1Amp

theorem liCoinGoodZero :
    decide (liCoinCol0Amp 0 = (0, 0)) = true := by decide +kernel

theorem liCoinBadColumn :
    ((List.finRange (2 ^ 4)).all fun c ↦
      decide (liCoinCol1Amp c = basis0Amp c)) = true := by decide +kernel

theorem liCoinProb :
    ((List.finRange (2 ^ 4)).all fun c ↦
      decide ((liCoinCol0Amp c).1 * (liCoinCol0Amp c).2 = 0 ∧
        (liCoinCol0Amp c).1 * (liCoinCol0Amp c).1 +
          2 * ((liCoinCol0Amp c).2 * (liCoinCol0Amp c).2) =
          4 * (liCoinWeight c : ℤ))) = true := by decide +kernel

theorem liCoin_count_t : liCoinCircuit.count .T = 16 := by decide +kernel

theorem liCoinInv_count_t : liCoinInvCircuit.count .T = 16 := by decide +kernel

theorem liCoin_count_toff : liCoinCircuit.count .TOFF = 0 := by decide +kernel

theorem liCoinInv_count_toff : liCoinInvCircuit.count .TOFF = 0 := by decide +kernel

theorem liCoinInv_eval : liCoinInvCircuit.eval = liCoinCircuit.eval⁻¹ :=
  eval_sequence_reverse_coinGates liCoinGates

theorem liCoin_valid0 : validCoinGates liCoinGates basis0Amp = true := by decide +kernel

theorem liCoin_valid1 : validCoinGates liCoinGates basis1Amp = true := by decide +kernel

theorem liCoin_mulVec_zero :
    liCoinCircuit.eval.1 *ᵥ basisState 0 = evalAmp32 liCoinCol0Amp := by
  rw [← basis0Amp_eq_basisState]
  exact eval_coinGatesAmp32 liCoinGates basis0Amp liCoin_valid0

theorem liCoin_mulVec_one :
    liCoinCircuit.eval.1 *ᵥ basisState 1 = basisState 0 := by
  have h1 : liCoinCircuit.eval.1 *ᵥ basisState 1 = evalAmp32 liCoinCol1Amp := by
    rw [← basis1Amp_eq_basisState]
    exact eval_coinGatesAmp32 liCoinGates basis1Amp liCoin_valid1
  have heq : liCoinCol1Amp = basis0Amp := funext fun c ↦
    of_decide_eq_true (List.all_eq_true.mp liCoinBadColumn c (List.mem_finRange c))
  rw [h1, heq, basis0Amp_eq_basisState]

theorem liNormSqAmp32Val_of_eq (p : ℤ × ℤ) (w : ℕ)
    (horth : p.1 * p.2 = 0) (hw : p.1 * p.1 + 2 * (p.2 * p.2) = 4 * (w : ℤ)) :
    Complex.normSq (amp32Val p) = (w : ℝ) / 256 := by
  dsimp only [amp32Val]; rw [Complex.normSq_ofReal]
  have hsq : √2 * √2 = (2 : ℝ) := Real.mul_self_sqrt (by norm_num)
  have ho : (p.1 : ℝ) * (p.2 : ℝ) = 0 := by exact_mod_cast horth
  have hwr : (p.1 : ℝ) * (p.1 : ℝ) + 2 * ((p.2 : ℝ) * (p.2 : ℝ)) = 4 * (w : ℝ) := by
    exact_mod_cast hw
  calc (((p.1 : ℝ) + (p.2 : ℝ) * √2) / 32) * (((p.1 : ℝ) + (p.2 : ℝ) * √2) / 32)
      = ((p.1 : ℝ) * (p.1 : ℝ) + (p.2 : ℝ) * (p.2 : ℝ) * (√2 * √2) +
          2 * ((p.1 : ℝ) * (p.2 : ℝ)) * √2) / 1024 := by ring
    _ = (w : ℝ) / 256 := by rw [hsq, ho]; linarith

/-- Packet input `0`: output weight of every packet basis state `c` is `liCoinWeight c / 256`. -/
theorem liCoin_col_zero_normSq (c : Fin (2 ^ 4)) :
    Complex.normSq (liCoinCircuit.eval.1 c 0) = (liCoinWeight c : ℝ) / 256 := by
  have h0 : liCoinCircuit.eval.1 c 0 = (liCoinCircuit.eval.1 *ᵥ basisState 0) c := by
    simp [basisState]
  have hc := of_decide_eq_true (List.all_eq_true.mp liCoinProb c (List.mem_finRange c))
  rw [h0, liCoin_mulVec_zero, evalAmp32_apply]
  exact liNormSqAmp32Val_of_eq (liCoinCol0Amp c) (liCoinWeight c) hc.1 hc.2

/-- Packet input `1` (Grover flag set) goes to packet basis `0`. -/
theorem liCoin_col_one (c : Fin (2 ^ 4)) :
    liCoinCircuit.eval.1 c 1 = if c = 0 then 1 else 0 := by
  have h1 : liCoinCircuit.eval.1 c 1 = (liCoinCircuit.eval.1 *ᵥ basisState 1) c := by
    simp [basisState]
  rw [h1, liCoin_mulVec_one]
  simp [basisState, Pi.single_apply]

end QC14.RouteA.Prep
