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
Unit U6 phase 2: the Li inner Grover oracles and Grover legs on `7 + 5` wires.
`block_disjoint_block` and `cleanRealizes_cz_whole` are copies of DeepMind's private lemmas (as in
Prep/Uniform/Oracles.lean); the oracle proofs follow `liRGood361LocDyn_clean` and
`liSZero10LocDyn_clean` there.
-/
module

public import THC.RouteA.Prep.Inner.UniformWord

/-!
# Li inner PREP, phase 2: the Grover oracles

`liInnerRGood58LocDyn` realizes `R_good` for `K = 58` on wires `0..6` (index `0..5`, flag `6`)
with four temporary ANDs; `liInnerSZero7LocDyn` realizes `S_0^+` with five. The sign functions
are checked against the specification on all `128` basis states by kernel evaluation.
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

private theorem block_disjoint_block (a k b s n : ℕ) (ha : a + k ≤ n) (hb : b + s ≤ n)
    (hab : a + k ≤ b) :
    (QRegister.block a k ha).DisjointWires (QRegister.block b s hb) := by
  rw [QRegister.disjoint_iff]
  intro i j h
  have hv := congrArg Fin.val h
  simp only [QRegister.block_apply_val] at hv
  omega

/-- `CZ` on two wires of the active prefix `0..k-1`, with scratch `k..k+s-1`. -/
private theorem cleanRealizes_cz_block {Var : Type} [Fintype Var] [DecidableEq Var]
    {n k s : ℕ} [NeZero (2 ^ n)] (hks : k + s ≤ n) (v : Var) (c t : Wire k) (hct : c ≠ t) :
    CleanDyn.CleanRealizes v
      (QRegister.block 0 k (by omega))
      (QRegister.block k s hks)
      (bitSignUnitary (fun β ↦ decide (β c = 1 ∧ β t = 1)))
      (.circuit ((czCircuit c t hct).onRegister (QRegister.block 0 k (by omega)))) := by
  have hdisj := block_disjoint_block 0 k k s n (by omega) hks (by omega)
  rw [← czCircuit_eval_bitSignUnitary c t hct]
  exact CleanDyn.CleanRealizes.circuit v _ _ hdisj (czCircuit c t hct) rfl

/-- `R_good` for `58`: phase `-1` iff the flag (wire `6`) is `0` and `b < 58`
(`b ≥ 58 = 111010₂` iff `b₅ b₄ b₃ (b₁ ∨ b₂)`); four temporary ANDs on wires `7..10`. -/
def liInnerRGood58LocDyn {Var : Type} (v : Var) : DynamicCircuit Var ((6 + 1) + 5) :=
  conjXBlock 6 (by omega) (.seq (.circuit (Circuit.Z 6)) (
  conjXBlock 1 (by omega) <| conjXBlock 2 (by omega) <|
  andSandBlock v 1 2 7 (by omega) (by omega) (by omega) (by omega) <|
  conjXBlock 7 (by omega) <|
  andSandBlock v 3 7 8 (by omega) (by omega) (by omega) (by omega) <|
  andSandBlock v 4 8 9 (by omega) (by omega) (by omega) (by omega) <|
  andSandBlock v 5 9 10 (by omega) (by omega) (by omega) (by omega) <|
  .circuit (czCircuit 10 6 (by decide))))

/-- `S_0^+` on wires `0..6` with five temporary ANDs on wires `7..11`. -/
def liInnerSZero7LocDyn {Var : Type} (v : Var) : DynamicCircuit Var ((6 + 1) + 5) :=
  .seq (.circuit (negIdCircuit 0))
    (conjXBlock 0 (by omega) <| conjXBlock 1 (by omega) <| conjXBlock 2 (by omega) <|
      conjXBlock 3 (by omega) <| conjXBlock 4 (by omega) <| conjXBlock 5 (by omega) <|
      conjXBlock 6 (by omega) <|
      andSandBlock v 0 1 7 (by omega) (by omega) (by omega) (by omega) <|
      andSandBlock v 7 2 8 (by omega) (by omega) (by omega) (by omega) <|
      andSandBlock v 8 3 9 (by omega) (by omega) (by omega) (by omega) <|
      andSandBlock v 9 4 10 (by omega) (by omega) (by omega) (by omega) <|
      andSandBlock v 10 5 11 (by omega) (by omega) (by omega) (by omega) <|
      .circuit (czCircuit 11 6 (by decide)))

theorem liInnerRGood58LocDyn_count_t {Var : Type} (v : Var) :
    (liInnerRGood58LocDyn v).count PrimitiveGate.T = 16 := by simp [liInnerRGood58LocDyn]

theorem liInnerRGood58LocDyn_count_toff {Var : Type} (v : Var) :
    (liInnerRGood58LocDyn v).count PrimitiveGate.TOFF = 0 := by simp [liInnerRGood58LocDyn]

theorem liInnerSZero7LocDyn_count_t {Var : Type} (v : Var) :
    (liInnerSZero7LocDyn v).count PrimitiveGate.T = 20 := by simp [liInnerSZero7LocDyn]

theorem liInnerSZero7LocDyn_count_toff {Var : Type} (v : Var) :
    (liInnerSZero7LocDyn v).count PrimitiveGate.TOFF = 0 := by simp [liInnerSZero7LocDyn]

theorem liInnerRGood58LocDyn_clean {Var : Type} [Fintype Var] [DecidableEq Var] (v : Var) :
    CleanDyn.CleanRealizes v
      (QRegister.block 0 (6 + 1) (by decide))
      (QRegister.block (6 + 1) 5 (by decide))
      (rGoodUnitary 6 58) (liInnerRGood58LocDyn v) := by
  let rAct : QRegister 7 12 := QRegister.block 0 7 (by decide)
  let rScr : QRegister 5 12 := QRegister.block 7 5 (by decide)
  have hdisj := block_disjoint_block 0 7 7 5 12 (by omega) (by omega) (by omega)
  have hcz0 := cleanRealizes_cz_block (n := 12) (k := 11) (s := 1) (by omega) v
    (10 : Wire 11) 6 (by decide)
  have hcz_eq : (czCircuit (10 : Wire 11) 6 (by decide)).onRegister
      (QRegister.block 0 11 (by omega) : QRegister 11 12) = czCircuit (10 : Wire 12) 6 (by decide) := by
    simp only [czCircuit, Circuit.H, Circuit.CNOT, Circuit.single, Circuit.onRegister_seq,
      Circuit.onRegister_relocates_gate]
    have e1 : (QRegister.block 0 11 (by omega) : QRegister 11 12).compose
        (QRegister.singleton (6 : Wire 11)) = QRegister.singleton (6 : Wire 12) := by
      first
      | (ext i; revert i; decide +kernel)
      | (ext i; fin_cases i; rfl)
    have e2 : (QRegister.block 0 11 (by omega) : QRegister 11 12).compose
        (QRegister.pair (10 : Wire 11) 6 (by decide)) =
          QRegister.pair (10 : Wire 12) 6 (by decide) := by
      first
      | (ext i; revert i; decide +kernel)
      | (ext i; fin_cases i <;> rfl)
    rw [e1, e2]
  rw [hcz_eq] at hcz0
  have hr0 := cleanRealizes_andSandwich_block (n := 12) (k := 10) (s := 1) (by omega)
    v ⟨5, by omega⟩ ⟨9, by omega⟩ (by decide) _ _ _ hcz0 (fun _ ↦ rfl)
  have hr1 := cleanRealizes_andSandwich_block (n := 12) (k := 9) (s := 2) (by omega)
    v ⟨4, by omega⟩ ⟨8, by omega⟩ (by decide) _ _ _ hr0 (fun _ ↦ rfl)
  have hr2 := cleanRealizes_andSandwich_block (n := 12) (k := 8) (s := 3) (by omega)
    v ⟨3, by omega⟩ ⟨7, by omega⟩ (by decide) _ _ _ hr1 (fun _ ↦ rfl)
  have hr3 := cleanRealizes_conjX_block (n := 12) (k := 8) (s := 4) (by omega)
    v ⟨7, by omega⟩ _ _ hr2
  have hr4 := cleanRealizes_andSandwich_block (n := 12) (k := 7) (s := 4) (by omega)
    v ⟨1, by omega⟩ ⟨2, by omega⟩ (by decide) _ _ _ hr3 (fun _ ↦ rfl)
  have hr5 := cleanRealizes_conjX_block (n := 12) (k := 7) (s := 5) (by omega)
    v ⟨2, by omega⟩ _ _ hr4
  have hr6 := cleanRealizes_conjX_block (n := 12) (k := 7) (s := 5) (by omega)
    v ⟨1, by omega⟩ _ _ hr5
  have hZ6_eq : Circuit.Z (6 : Wire 12) = (Circuit.Z (6 : Wire 7)).onRegister rAct := by
    simp only [Circuit.Z, Circuit.single, Circuit.onRegister_relocates_gate]
    rfl
  have hZ6 : CleanDyn.CleanRealizes v rAct rScr
      (bitSignUnitary (fun β : BitAssignment 7 ↦ decide (β 6 = 1)))
      (.circuit (Circuit.Z 6)) := by
    rw [hZ6_eq, ← circuitZ_eval_bitSignUnitary (6 : Wire 7)]
    exact CleanDyn.CleanRealizes.circuit v rAct rScr hdisj (Circuit.Z 6) rfl
  have hmid := hZ6.seq hr6
  rw [bitSignUnitary_mul] at hmid
  have hconj := cleanRealizes_conjX_block (n := 12) (k := 7) (s := 5) (by omega)
    v ⟨6, by omega⟩ _ _ hmid
  refine hconj.congr_unitary ?_
  dsimp only [bitSignUnitary, rGoodUnitary, rGoodGen]
  congr 1; funext y; revert y; decide +kernel

theorem liInnerSZero7LocDyn_clean {Var : Type} [Fintype Var] [DecidableEq Var] (v : Var) :
    CleanDyn.CleanRealizes v
      (QRegister.block 0 (6 + 1) (by decide))
      (QRegister.block (6 + 1) 5 (by decide))
      (sZeroPosUnitary (6 + 1)) (liInnerSZero7LocDyn v) := by
  let rAct : QRegister 7 12 := QRegister.block 0 7 (by decide)
  let rScr : QRegister 5 12 := QRegister.block 7 5 (by decide)
  have hdisj := block_disjoint_block 0 7 7 5 12 (by omega) (by omega) (by omega)
  have hneg_eq : negIdCircuit (0 : Wire 12) = (negIdCircuit (0 : Wire 7)).onRegister rAct := by
    simp only [negIdCircuit, Circuit.X, Circuit.Z, Circuit.single, Circuit.onRegister_seq,
      Circuit.onRegister_relocates_gate]
    rfl
  have hneg : CleanDyn.CleanRealizes v rAct rScr
      (bitSignUnitary (fun _ : BitAssignment 7 ↦ true)) (.circuit (negIdCircuit 0)) := by
    rw [hneg_eq, ← negIdCircuit_eval_bitSignUnitary (0 : Wire 7)]
    exact CleanDyn.CleanRealizes.circuit v rAct rScr hdisj (negIdCircuit 0) rfl
  have hcz0 := cleanRealizes_cz_block (n := 12) (k := 12) (s := 0) (by omega) v
    (11 : Wire 12) 6 (by decide)
  have hcz_eq : (czCircuit (11 : Wire 12) 6 (by decide)).onRegister
      (QRegister.block 0 12 (by omega) : QRegister 12 12) = czCircuit (11 : Wire 12) 6 (by decide) := by
    simp only [czCircuit, Circuit.H, Circuit.CNOT, Circuit.single, Circuit.onRegister_seq,
      Circuit.onRegister_relocates_gate]
    have e1 : (QRegister.block 0 12 (by omega) : QRegister 12 12).compose
        (QRegister.singleton (6 : Wire 12)) = QRegister.singleton (6 : Wire 12) := by
      first
      | (ext i; revert i; decide +kernel)
      | (ext i; fin_cases i; rfl)
    have e2 : (QRegister.block 0 12 (by omega) : QRegister 12 12).compose
        (QRegister.pair (11 : Wire 12) 6 (by decide)) =
          QRegister.pair (11 : Wire 12) 6 (by decide) := by
      first
      | (ext i; revert i; decide +kernel)
      | (ext i; fin_cases i <;> rfl)
    rw [e1, e2]
  rw [hcz_eq] at hcz0
  have hz0 := cleanRealizes_andSandwich_block (n := 12) (k := 11) (s := 0) (by omega)
    v ⟨10, by omega⟩ ⟨5, by omega⟩ (by decide) _ _ _ hcz0 (fun _ ↦ rfl)
  have hz1 := cleanRealizes_andSandwich_block (n := 12) (k := 10) (s := 1) (by omega)
    v ⟨9, by omega⟩ ⟨4, by omega⟩ (by decide) _ _ _ hz0 (fun _ ↦ rfl)
  have hz2 := cleanRealizes_andSandwich_block (n := 12) (k := 9) (s := 2) (by omega)
    v ⟨8, by omega⟩ ⟨3, by omega⟩ (by decide) _ _ _ hz1 (fun _ ↦ rfl)
  have hz3 := cleanRealizes_andSandwich_block (n := 12) (k := 8) (s := 3) (by omega)
    v ⟨7, by omega⟩ ⟨2, by omega⟩ (by decide) _ _ _ hz2 (fun _ ↦ rfl)
  have hz4 := cleanRealizes_andSandwich_block (n := 12) (k := 7) (s := 4) (by omega)
    v ⟨0, by omega⟩ ⟨1, by omega⟩ (by decide) _ _ _ hz3 (fun _ ↦ rfl)
  have hzx6 := cleanRealizes_conjX_block (n := 12) (k := 7) (s := 5) (by omega)
    v ⟨6, by omega⟩ _ _ hz4
  have hzx5 := cleanRealizes_conjX_block (n := 12) (k := 7) (s := 5) (by omega)
    v ⟨5, by omega⟩ _ _ hzx6
  have hzx4 := cleanRealizes_conjX_block (n := 12) (k := 7) (s := 5) (by omega)
    v ⟨4, by omega⟩ _ _ hzx5
  have hzx3 := cleanRealizes_conjX_block (n := 12) (k := 7) (s := 5) (by omega)
    v ⟨3, by omega⟩ _ _ hzx4
  have hzx2 := cleanRealizes_conjX_block (n := 12) (k := 7) (s := 5) (by omega)
    v ⟨2, by omega⟩ _ _ hzx3
  have hzx1 := cleanRealizes_conjX_block (n := 12) (k := 7) (s := 5) (by omega)
    v ⟨1, by omega⟩ _ _ hzx2
  have hzx0 := cleanRealizes_conjX_block (n := 12) (k := 7) (s := 5) (by omega)
    v ⟨0, by omega⟩ _ _ hzx1
  have htot := hneg.seq hzx0
  rw [bitSignUnitary_mul] at htot
  refine htot.congr_unitary ?_
  dsimp only [bitSignUnitary, sZeroPosUnitary, sZeroPosGen]
  congr 1; funext y; revert y; decide +kernel

/-! ## Grover legs on `7 + 5` local wires -/

/-- Forward Grover leg on `7 + 5` local wires. -/
def liInnerGroverFwdLoc {Var : Type} (v : Var) (w : List Gate1) :
    DynamicCircuit Var ((0 + (6 + 1)) + 5) :=
  OuterWeights.GroverUniform.prepGroverLocDyn 0 6 5
    (groverStepFwdLocDyn 6 5 w (liInnerRGood58LocDyn v) (liInnerSZero7LocDyn v))

/-- Inverse Grover leg on `7 + 5` local wires. -/
def liInnerGroverBwdLoc {Var : Type} (v : Var) (w : List Gate1) :
    DynamicCircuit Var ((0 + (6 + 1)) + 5) :=
  OuterWeights.GroverUniform.unprepGroverLocDyn 0 6 5
    (groverStepInvLocDyn 6 5 w (liInnerRGood58LocDyn v) (liInnerSZero7LocDyn v))

theorem liInnerGroverFwdLoc_clean {Var : Type} [Fintype Var] [DecidableEq Var] (v : Var)
    (w : List Gate1) :
    CleanDyn.CleanRealizes v (QRegister.block 0 (0 + (6 + 1)) (by omega))
      (QRegister.block (0 + (6 + 1)) 5 (by omega))
      (liInnerUniformWord w) (liInnerGroverFwdLoc v w) := by
  have hg := cleanRealizes_groverStepFwdLocDyn v 6 58 5 w (liInnerRGood58LocDyn v)
    (liInnerSZero7LocDyn v) (liInnerRGood58LocDyn_clean v) (liInnerSZero7LocDyn_clean v)
  exact OuterWeights.GroverUniform.cleanRealizes_prepGroverLocDyn v 0 6 58 5 _ _ hg

theorem liInnerGroverBwdLoc_clean {Var : Type} [Fintype Var] [DecidableEq Var] (v : Var)
    (w : List Gate1) :
    CleanDyn.CleanRealizes v (QRegister.block 0 (0 + (6 + 1)) (by omega))
      (QRegister.block (0 + (6 + 1)) 5 (by omega))
      (liInnerUniformWord w)⁻¹ (liInnerGroverBwdLoc v w) := by
  have hg := cleanRealizes_groverStepInvLocDyn v 6 58 5 w (liInnerRGood58LocDyn v)
    (liInnerSZero7LocDyn v) (liInnerRGood58LocDyn_clean v) (liInnerSZero7LocDyn_clean v)
  exact OuterWeights.GroverUniform.cleanRealizes_unprepGroverLocDyn v 0 6 58 5 _ _ hg

theorem liInnerGroverFwdLoc_count_t {Var : Type} (v : Var) :
    (liInnerGroverFwdLoc v liInnerWord21).count PrimitiveGate.T = 99 := by
  rw [liInnerGroverFwdLoc, OuterWeights.GroverUniform.count_prepGroverLocDyn_t,
    count_groverStepFwdLocDyn_t, liInnerRGood58LocDyn_count_t, liInnerSZero7LocDyn_count_t,
    liInnerWord21_T]

theorem liInnerGroverBwdLoc_count_t {Var : Type} (v : Var) :
    (liInnerGroverBwdLoc v liInnerWord21).count PrimitiveGate.T = 99 := by
  rw [liInnerGroverBwdLoc, OuterWeights.GroverUniform.count_unprepGroverLocDyn_t,
    count_groverStepInvLocDyn_t, liInnerRGood58LocDyn_count_t, liInnerSZero7LocDyn_count_t,
    liInnerWord21_T]

theorem liInnerGroverFwdLoc_count_toff {Var : Type} (v : Var) (w : List Gate1) :
    (liInnerGroverFwdLoc v w).count PrimitiveGate.TOFF = 0 :=
  OuterWeights.GroverUniform.count_prepGroverLocDyn_toff 0 6 5
    (count_groverStepFwdLocDyn_toff 6 5 w (liInnerRGood58LocDyn_count_toff v)
      (liInnerSZero7LocDyn_count_toff v))

theorem liInnerGroverBwdLoc_count_toff {Var : Type} (v : Var) (w : List Gate1) :
    (liInnerGroverBwdLoc v w).count PrimitiveGate.TOFF = 0 :=
  OuterWeights.GroverUniform.count_unprepGroverLocDyn_toff 0 6 5
    (count_groverStepInvLocDyn_toff 6 5 w (liInnerRGood58LocDyn_count_toff v)
      (liInnerSZero7LocDyn_count_toff v))

end QC14.RouteA.Prep.Inner

end

end
