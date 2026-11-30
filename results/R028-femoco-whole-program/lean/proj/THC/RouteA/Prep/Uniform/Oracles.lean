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

Modified 2026 (QC14 route A): adapted from DeepMind lean-discoveries a88de8f, GroverUniform.lean, for the Li instance.
`cleanRealizes_cz_whole` and `block_disjoint_block` are copies of DeepMind's private lemmas; the oracle
proofs follow `cleanRealizes_sZero6LocDyn` and `cleanRealizes_rGood23LocDyn` for 10 active wires and
8 temporary ANDs.
-/
module

public import THC.RouteA.Prep.Uniform.Grover

/-!
# The two 32-T Li Grover oracles

`liRGood361LocDyn` realizes `R_good` for `K = 361` on the 10 Grover wires (address `0..8`, flag `9`)
with 8 clean temporary-AND wires `10..17`; `liSZero10LocDyn` realizes the zero reflection
`S_0^+`. Each uses 8 temporary ANDs (32 T) and no Toffoli. The sign functions are checked against
the specification on all `1024` basis states by kernel evaluation.
-/

@[expose] public section

namespace QC14.RouteA.Prep

open QuantumComputationSpecs QuantumComputationSpecs.Algorithms
  QuantumComputationSpecs.Algorithms.P450GroundEnergy
  QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution
open QuantumComputation.Specs QuantumComputation.Specs.P450
open QC14.RouteA.Prep.OuterWeights.GroverUniform
open QC14.RouteA.Qpe.OuterWeights.GroverUniform
open Operator Matrix
open scoped Matrix ComplexOrder MatrixOrder

private theorem block_disjoint_block (a k b s n : ℕ) (ha : a + k ≤ n) (hb : b + s ≤ n)
    (hab : a + k ≤ b) :
    (QRegister.block a k ha).DisjointWires (QRegister.block b s hb) := by
  rw [QRegister.disjoint_iff]
  intro i j h
  have hv := congrArg Fin.val h
  simp only [QRegister.block_apply_val] at hv
  omega

private theorem cleanRealizes_cz_whole {Var : Type} [Fintype Var] [DecidableEq Var]
    {n : ℕ} [NeZero (2 ^ n)] (v : Var) (c t : Wire n) (hct : c ≠ t) :
    CleanDyn.CleanRealizes v
      (QRegister.block 0 n (by omega))
      (QRegister.block n 0 (by omega))
      (bitSignUnitary (fun β ↦ decide (β c = 1 ∧ β t = 1)))
      (.circuit (czCircuit c t hct)) := by
  have hwhole : QRegister.block 0 n (by omega : 0 + n ≤ n) = QRegister.whole n := by
    ext i; simp
  have hdisj := block_disjoint_block 0 n n 0 n (by omega) (by omega) (by omega)
  have hc := CleanDyn.CleanRealizes.circuit v
    (QRegister.block 0 n (by omega)) (QRegister.block n 0 (by omega)) hdisj
    (czCircuit c t hct) rfl
  rwa [hwhole, Circuit.onRegister_whole, czCircuit_eval_bitSignUnitary, ← hwhole] at hc

/-- `R_good` for `361`: phase `-1` iff the flag (wire `9`) is `0` and the address `x < 361`.
Comparator chain `x ≥ 361 = 101101001₂` with eight temporary ANDs on wires `10..17`. -/
def liRGood361LocDyn {Var : Type} (v : Var) : DynamicCircuit Var ((9 + 1) + 8) :=
  conjXBlock 9 (by omega) (.seq (.circuit (Circuit.Z 9)) (
  conjXBlock 0 (by omega) <| conjXBlock 1 (by omega) <|
  andSandBlock v 0 1 10 (by omega) (by omega) (by omega) (by omega) <|
  conjXBlock 2 (by omega) <|
  andSandBlock v 2 10 11 (by omega) (by omega) (by omega) (by omega) <|
  conjXBlock 11 (by omega) <|
  andSandBlock v 3 11 12 (by omega) (by omega) (by omega) (by omega) <|
  conjXBlock 4 (by omega) <| conjXBlock 12 (by omega) <|
  andSandBlock v 4 12 13 (by omega) (by omega) (by omega) (by omega) <|
  conjXBlock 13 (by omega) <|
  andSandBlock v 5 13 14 (by omega) (by omega) (by omega) (by omega) <|
  andSandBlock v 6 14 15 (by omega) (by omega) (by omega) (by omega) <|
  conjXBlock 7 (by omega) <| conjXBlock 15 (by omega) <|
  andSandBlock v 7 15 16 (by omega) (by omega) (by omega) (by omega) <|
  conjXBlock 16 (by omega) <|
  andSandBlock v 8 16 17 (by omega) (by omega) (by omega) (by omega) <|
  .circuit (czCircuit 17 9 (by decide))))

/-- `S_0^+` (`2 |0⟩⟨0| - I`) on wires `0..9` with eight temporary ANDs on wires `10..17`. -/
def liSZero10LocDyn {Var : Type} (v : Var) : DynamicCircuit Var ((9 + 1) + 8) :=
  .seq (.circuit (negIdCircuit 0))
    (conjXBlock 0 (by omega) <| conjXBlock 1 (by omega) <| conjXBlock 2 (by omega) <|
      conjXBlock 3 (by omega) <| conjXBlock 4 (by omega) <| conjXBlock 5 (by omega) <|
      conjXBlock 6 (by omega) <| conjXBlock 7 (by omega) <| conjXBlock 8 (by omega) <|
      conjXBlock 9 (by omega) <|
      andSandBlock v 0 1 10 (by omega) (by omega) (by omega) (by omega) <|
      andSandBlock v 10 2 11 (by omega) (by omega) (by omega) (by omega) <|
      andSandBlock v 11 3 12 (by omega) (by omega) (by omega) (by omega) <|
      andSandBlock v 12 4 13 (by omega) (by omega) (by omega) (by omega) <|
      andSandBlock v 13 5 14 (by omega) (by omega) (by omega) (by omega) <|
      andSandBlock v 14 6 15 (by omega) (by omega) (by omega) (by omega) <|
      andSandBlock v 15 7 16 (by omega) (by omega) (by omega) (by omega) <|
      andSandBlock v 16 8 17 (by omega) (by omega) (by omega) (by omega) <|
      .circuit (czCircuit 17 9 (by decide)))

theorem liRGood361LocDyn_count_t {Var : Type} (v : Var) :
    (liRGood361LocDyn v).count PrimitiveGate.T = 32 := by simp [liRGood361LocDyn]

theorem liRGood361LocDyn_count_toff {Var : Type} (v : Var) :
    (liRGood361LocDyn v).count PrimitiveGate.TOFF = 0 := by simp [liRGood361LocDyn]

theorem liSZero10LocDyn_count_t {Var : Type} (v : Var) :
    (liSZero10LocDyn v).count PrimitiveGate.T = 32 := by simp [liSZero10LocDyn]

theorem liSZero10LocDyn_count_toff {Var : Type} (v : Var) :
    (liSZero10LocDyn v).count PrimitiveGate.TOFF = 0 := by simp [liSZero10LocDyn]

theorem liRGood361LocDyn_clean {Var : Type} [Fintype Var] [DecidableEq Var] (v : Var) :
    CleanDyn.CleanRealizes v
      (QRegister.block 0 (9 + 1) (by decide))
      (QRegister.block (9 + 1) 8 (by decide))
      (rGoodUnitary 9 361) (liRGood361LocDyn v) := by
  let rAct : QRegister 10 18 := QRegister.block 0 10 (by decide)
  let rScr : QRegister 8 18 := QRegister.block 10 8 (by decide)
  have hdisj := block_disjoint_block 0 10 10 8 18 (by omega) (by omega) (by omega)
  have hcz := cleanRealizes_cz_whole (n := 18) v (17 : Wire 18) 9 (by decide)
  have hr0 := cleanRealizes_andSandwich_block (n := 18) (k := 17) (s := 0) (by omega)
    v ⟨8, by omega⟩ ⟨16, by omega⟩ (by decide) _ _ _ hcz (fun _ ↦ rfl)
  have hr1 := cleanRealizes_conjX_block (n := 18) (k := 17) (s := 1) (by omega)
    v ⟨16, by omega⟩ _ _ hr0
  have hr2 := cleanRealizes_andSandwich_block (n := 18) (k := 16) (s := 1) (by omega)
    v ⟨7, by omega⟩ ⟨15, by omega⟩ (by decide) _ _ _ hr1 (fun _ ↦ rfl)
  have hr3 := cleanRealizes_conjX_block (n := 18) (k := 16) (s := 2) (by omega)
    v ⟨15, by omega⟩ _ _ hr2
  have hr4 := cleanRealizes_conjX_block (n := 18) (k := 16) (s := 2) (by omega)
    v ⟨7, by omega⟩ _ _ hr3
  have hr5 := cleanRealizes_andSandwich_block (n := 18) (k := 15) (s := 2) (by omega)
    v ⟨6, by omega⟩ ⟨14, by omega⟩ (by decide) _ _ _ hr4 (fun _ ↦ rfl)
  have hr6 := cleanRealizes_andSandwich_block (n := 18) (k := 14) (s := 3) (by omega)
    v ⟨5, by omega⟩ ⟨13, by omega⟩ (by decide) _ _ _ hr5 (fun _ ↦ rfl)
  have hr7 := cleanRealizes_conjX_block (n := 18) (k := 14) (s := 4) (by omega)
    v ⟨13, by omega⟩ _ _ hr6
  have hr8 := cleanRealizes_andSandwich_block (n := 18) (k := 13) (s := 4) (by omega)
    v ⟨4, by omega⟩ ⟨12, by omega⟩ (by decide) _ _ _ hr7 (fun _ ↦ rfl)
  have hr9 := cleanRealizes_conjX_block (n := 18) (k := 13) (s := 5) (by omega)
    v ⟨12, by omega⟩ _ _ hr8
  have hr10 := cleanRealizes_conjX_block (n := 18) (k := 13) (s := 5) (by omega)
    v ⟨4, by omega⟩ _ _ hr9
  have hr11 := cleanRealizes_andSandwich_block (n := 18) (k := 12) (s := 5) (by omega)
    v ⟨3, by omega⟩ ⟨11, by omega⟩ (by decide) _ _ _ hr10 (fun _ ↦ rfl)
  have hr12 := cleanRealizes_conjX_block (n := 18) (k := 12) (s := 6) (by omega)
    v ⟨11, by omega⟩ _ _ hr11
  have hr13 := cleanRealizes_andSandwich_block (n := 18) (k := 11) (s := 6) (by omega)
    v ⟨2, by omega⟩ ⟨10, by omega⟩ (by decide) _ _ _ hr12 (fun _ ↦ rfl)
  have hr14 := cleanRealizes_conjX_block (n := 18) (k := 11) (s := 7) (by omega)
    v ⟨2, by omega⟩ _ _ hr13
  have hr15 := cleanRealizes_andSandwich_block (n := 18) (k := 10) (s := 7) (by omega)
    v ⟨0, by omega⟩ ⟨1, by omega⟩ (by decide) _ _ _ hr14 (fun _ ↦ rfl)
  have hr16 := cleanRealizes_conjX_block (n := 18) (k := 10) (s := 8) (by omega)
    v ⟨1, by omega⟩ _ _ hr15
  have hr17 := cleanRealizes_conjX_block (n := 18) (k := 10) (s := 8) (by omega)
    v ⟨0, by omega⟩ _ _ hr16
  have hZ9_eq : Circuit.Z (9 : Wire 18) = (Circuit.Z (9 : Wire 10)).onRegister rAct := by
    simp only [Circuit.Z, Circuit.single, Circuit.onRegister_relocates_gate]
    rfl
  have hZ9 : CleanDyn.CleanRealizes v rAct rScr
      (bitSignUnitary (fun β : BitAssignment 10 ↦ decide (β 9 = 1)))
      (.circuit (Circuit.Z 9)) := by
    rw [hZ9_eq, ← circuitZ_eval_bitSignUnitary (9 : Wire 10)]
    exact CleanDyn.CleanRealizes.circuit v rAct rScr hdisj (Circuit.Z 9) rfl
  have hmid := hZ9.seq hr17
  rw [bitSignUnitary_mul] at hmid
  have hconj := cleanRealizes_conjX_block (n := 18) (k := 10) (s := 8) (by omega)
    v ⟨9, by omega⟩ _ _ hmid
  refine hconj.congr_unitary ?_
  dsimp only [bitSignUnitary, rGoodUnitary, rGoodGen]
  congr 1; funext y; revert y; decide +kernel

theorem liSZero10LocDyn_clean {Var : Type} [Fintype Var] [DecidableEq Var] (v : Var) :
    CleanDyn.CleanRealizes v
      (QRegister.block 0 (9 + 1) (by decide))
      (QRegister.block (9 + 1) 8 (by decide))
      (sZeroPosUnitary (9 + 1)) (liSZero10LocDyn v) := by
  let rAct : QRegister 10 18 := QRegister.block 0 10 (by decide)
  let rScr : QRegister 8 18 := QRegister.block 10 8 (by decide)
  have hdisj := block_disjoint_block 0 10 10 8 18 (by omega) (by omega) (by omega)
  have hneg_eq : negIdCircuit (0 : Wire 18) = (negIdCircuit (0 : Wire 10)).onRegister rAct := by
    simp only [negIdCircuit, Circuit.X, Circuit.Z, Circuit.single, Circuit.onRegister_seq,
      Circuit.onRegister_relocates_gate]
    rfl
  have hneg : CleanDyn.CleanRealizes v rAct rScr
      (bitSignUnitary (fun _ : BitAssignment 10 ↦ true)) (.circuit (negIdCircuit 0)) := by
    rw [hneg_eq, ← negIdCircuit_eval_bitSignUnitary (0 : Wire 10)]
    exact CleanDyn.CleanRealizes.circuit v rAct rScr hdisj (negIdCircuit 0) rfl
  have hcz := cleanRealizes_cz_whole (n := 18) v (17 : Wire 18) 9 (by decide)
  have hz0 := cleanRealizes_andSandwich_block (n := 18) (k := 17) (s := 0) (by omega)
    v ⟨16, by omega⟩ ⟨8, by omega⟩ (by decide) _ _ _ hcz (fun _ ↦ rfl)
  have hz1 := cleanRealizes_andSandwich_block (n := 18) (k := 16) (s := 1) (by omega)
    v ⟨15, by omega⟩ ⟨7, by omega⟩ (by decide) _ _ _ hz0 (fun _ ↦ rfl)
  have hz2 := cleanRealizes_andSandwich_block (n := 18) (k := 15) (s := 2) (by omega)
    v ⟨14, by omega⟩ ⟨6, by omega⟩ (by decide) _ _ _ hz1 (fun _ ↦ rfl)
  have hz3 := cleanRealizes_andSandwich_block (n := 18) (k := 14) (s := 3) (by omega)
    v ⟨13, by omega⟩ ⟨5, by omega⟩ (by decide) _ _ _ hz2 (fun _ ↦ rfl)
  have hz4 := cleanRealizes_andSandwich_block (n := 18) (k := 13) (s := 4) (by omega)
    v ⟨12, by omega⟩ ⟨4, by omega⟩ (by decide) _ _ _ hz3 (fun _ ↦ rfl)
  have hz5 := cleanRealizes_andSandwich_block (n := 18) (k := 12) (s := 5) (by omega)
    v ⟨11, by omega⟩ ⟨3, by omega⟩ (by decide) _ _ _ hz4 (fun _ ↦ rfl)
  have hz6 := cleanRealizes_andSandwich_block (n := 18) (k := 11) (s := 6) (by omega)
    v ⟨10, by omega⟩ ⟨2, by omega⟩ (by decide) _ _ _ hz5 (fun _ ↦ rfl)
  have hz7 := cleanRealizes_andSandwich_block (n := 18) (k := 10) (s := 7) (by omega)
    v ⟨0, by omega⟩ ⟨1, by omega⟩ (by decide) _ _ _ hz6 (fun _ ↦ rfl)
  have hzx9 := cleanRealizes_conjX_block (n := 18) (k := 10) (s := 8) (by omega)
    v ⟨9, by omega⟩ _ _ hz7
  have hzx8 := cleanRealizes_conjX_block (n := 18) (k := 10) (s := 8) (by omega)
    v ⟨8, by omega⟩ _ _ hzx9
  have hzx7 := cleanRealizes_conjX_block (n := 18) (k := 10) (s := 8) (by omega)
    v ⟨7, by omega⟩ _ _ hzx8
  have hzx6 := cleanRealizes_conjX_block (n := 18) (k := 10) (s := 8) (by omega)
    v ⟨6, by omega⟩ _ _ hzx7
  have hzx5 := cleanRealizes_conjX_block (n := 18) (k := 10) (s := 8) (by omega)
    v ⟨5, by omega⟩ _ _ hzx6
  have hzx4 := cleanRealizes_conjX_block (n := 18) (k := 10) (s := 8) (by omega)
    v ⟨4, by omega⟩ _ _ hzx5
  have hzx3 := cleanRealizes_conjX_block (n := 18) (k := 10) (s := 8) (by omega)
    v ⟨3, by omega⟩ _ _ hzx4
  have hzx2 := cleanRealizes_conjX_block (n := 18) (k := 10) (s := 8) (by omega)
    v ⟨2, by omega⟩ _ _ hzx3
  have hzx1 := cleanRealizes_conjX_block (n := 18) (k := 10) (s := 8) (by omega)
    v ⟨1, by omega⟩ _ _ hzx2
  have hzx0 := cleanRealizes_conjX_block (n := 18) (k := 10) (s := 8) (by omega)
    v ⟨0, by omega⟩ _ _ hzx1
  have htot := hneg.seq hzx0
  rw [bitSignUnitary_mul] at htot
  refine htot.congr_unitary ?_
  dsimp only [bitSignUnitary, sZeroPosUnitary, sZeroPosGen]
  congr 1; funext y; revert y; decide +kernel

end QC14.RouteA.Prep
