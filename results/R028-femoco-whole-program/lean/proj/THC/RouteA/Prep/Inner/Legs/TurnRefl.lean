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

QC14 route A, unit U6 phase 5. The block lemmas follow `liInnerSZero7LocDyn_clean`
(UniformOracles.lean).
-/
module

public import THC.RouteA.Prep.Inner.Legs.Parts
public import THC.RouteA.Prep.Inner.UniformOracles

/-!
# Li inner PREP, phase 5: the 11-wire reflection is clean

`liRefl11Loc` realizes the zero-state reflection `1 - 2 |0⟩⟨0|` on its 11 active wires with
the nine AND wires as clean scratch; the sign function is checked on all `2048` basis states
by kernel evaluation.
-/

@[expose] public section

noncomputable section

namespace QC14.RouteA.Prep.Inner

open QuantumComputationSpecs QuantumComputationSpecs.Algorithms
  QuantumComputationSpecs.Algorithms.P450GroundEnergy
  QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution
open QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution.SelectSwapQROM hiding czCircuit
open QC14.RouteA.Prep.OuterWeights.GroverUniform
open QC14.RouteA.Qpe.OuterWeights.GroverUniform
open Operator Matrix
open scoped Matrix ComplexOrder MatrixOrder

local instance (priority := 1000000) instNeZeroTwoPowP14U6E3R (k : ℕ) : NeZero (2 ^ k) :=
  ⟨(Nat.two_pow_pos k).ne'⟩

theorem liBlk_disj (a k b s n : ℕ) (ha : a + k ≤ n) (hb : b + s ≤ n) (hab : a + k ≤ b) :
    (QRegister.block a k ha).DisjointWires (QRegister.block b s hb) := by
  rw [QRegister.disjoint_iff]
  intro i j h
  have hv := congrArg Fin.val h
  simp only [QRegister.block_apply_val] at hv
  omega

/-- The zero test on 11 bits. -/
def liZ11 (γ : BitAssignment 11) : Bool := decide (∀ i : Fin 11, γ i = 0)

/-- `1 - 2 |0⟩⟨0|` on 11 wires, as a sign unitary. -/
noncomputable def liU11 : Unitary (2 ^ 11) := bitSignUnitary liZ11

theorem liU11_val :
    liU11.1 = 1 - (2 : ℂ) • zeroProjOn (Finset.univ : Finset (Wire 11)) := by
  change Matrix.diagonal (fun y : Fin (2 ^ 11) ↦ if liZ11 (basisBits 11 y) then (-1 : ℂ) else 1) = _
  rw [zeroProjOn, ← Matrix.diagonal_one, ← Matrix.diagonal_smul, Matrix.diagonal_sub]
  congr 1
  funext y
  simp only [Pi.smul_apply, smul_eq_mul]
  by_cases hy : ∀ i : Fin 11, basisBits 11 y i = 0
  · have h1 : liZ11 (basisBits 11 y) = true := decide_eq_true hy
    rw [if_pos h1, if_pos (fun w _ ↦ hy w)]
    norm_num
  · have h1 : liZ11 (basisBits 11 y) = false := decide_eq_false hy
    rw [if_neg (by rw [h1]; decide), if_neg (fun h ↦ hy fun w ↦ h w (Finset.mem_univ w))]
    norm_num

theorem liCz20_clean {Var : Type} [Fintype Var] [DecidableEq Var] (v : Var) :
    CleanDyn.CleanRealizes v
      (QRegister.block 0 20 (by omega) : QRegister 20 20)
      (QRegister.block 20 0 (by omega))
      (bitSignUnitary (fun β ↦ decide (β (19 : Wire 20) = 1 ∧ β (10 : Wire 20) = 1)))
      (.circuit (czCircuit (19 : Wire 20) 10 (by decide))) := by
  have hdisj := liBlk_disj 0 20 20 0 20 (by omega) (by omega) (by omega)
  have hcz_eq : (czCircuit (19 : Wire 20) 10 (by decide)).onRegister
      (QRegister.block 0 20 (by omega) : QRegister 20 20) = czCircuit (19 : Wire 20) 10 (by decide) := by
    simp only [czCircuit, Circuit.H, Circuit.CNOT, Circuit.single, Circuit.onRegister_seq,
      Circuit.onRegister_relocates_gate]
    have e1 : (QRegister.block 0 20 (by omega) : QRegister 20 20).compose
        (QRegister.singleton (10 : Wire 20)) = QRegister.singleton (10 : Wire 20) := by
      ext i; revert i; decide +kernel
    have e2 : (QRegister.block 0 20 (by omega) : QRegister 20 20).compose
        (QRegister.pair (19 : Wire 20) 10 (by decide)) =
          QRegister.pair (19 : Wire 20) 10 (by decide) := by
      ext i; revert i; decide +kernel
    rw [e1, e2]
  rw [← hcz_eq, ← czCircuit_eval_bitSignUnitary (19 : Wire 20) 10 (by decide)]
  exact CleanDyn.CleanRealizes.circuit v _ _ hdisj (czCircuit (19 : Wire 20) 10 (by decide)) rfl

theorem liRefl11Loc_clean {Var : Type} [Fintype Var] [DecidableEq Var] (v : Var) :
    CleanDyn.CleanRealizes v
      (QRegister.block 0 11 (by omega) : QRegister 11 (11 + 9))
      (QRegister.block 11 9 (by omega))
      liU11 (liRefl11Loc v) := by
  have hcz0 := liCz20_clean v
  have h9 := cleanRealizes_andSandwich_block (n := 20) (k := 19) (s := 0) (by omega)
    v ⟨18, by omega⟩ ⟨9, by omega⟩ (by decide) _ _ _ hcz0 (fun _ ↦ rfl)
  have h8 := cleanRealizes_andSandwich_block (n := 20) (k := 18) (s := 1) (by omega)
    v ⟨17, by omega⟩ ⟨8, by omega⟩ (by decide) _ _ _ h9 (fun _ ↦ rfl)
  have h7 := cleanRealizes_andSandwich_block (n := 20) (k := 17) (s := 2) (by omega)
    v ⟨16, by omega⟩ ⟨7, by omega⟩ (by decide) _ _ _ h8 (fun _ ↦ rfl)
  have h6 := cleanRealizes_andSandwich_block (n := 20) (k := 16) (s := 3) (by omega)
    v ⟨15, by omega⟩ ⟨6, by omega⟩ (by decide) _ _ _ h7 (fun _ ↦ rfl)
  have h5 := cleanRealizes_andSandwich_block (n := 20) (k := 15) (s := 4) (by omega)
    v ⟨14, by omega⟩ ⟨5, by omega⟩ (by decide) _ _ _ h6 (fun _ ↦ rfl)
  have h4 := cleanRealizes_andSandwich_block (n := 20) (k := 14) (s := 5) (by omega)
    v ⟨13, by omega⟩ ⟨4, by omega⟩ (by decide) _ _ _ h5 (fun _ ↦ rfl)
  have h3 := cleanRealizes_andSandwich_block (n := 20) (k := 13) (s := 6) (by omega)
    v ⟨12, by omega⟩ ⟨3, by omega⟩ (by decide) _ _ _ h4 (fun _ ↦ rfl)
  have h2 := cleanRealizes_andSandwich_block (n := 20) (k := 12) (s := 7) (by omega)
    v ⟨11, by omega⟩ ⟨2, by omega⟩ (by decide) _ _ _ h3 (fun _ ↦ rfl)
  have h1 := cleanRealizes_andSandwich_block (n := 20) (k := 11) (s := 8) (by omega)
    v ⟨0, by omega⟩ ⟨1, by omega⟩ (by decide) _ _ _ h2 (fun _ ↦ rfl)
  have x10 := cleanRealizes_conjX_block (n := 20) (k := 11) (s := 9) (by omega)
    v ⟨10, by omega⟩ _ _ h1
  have x9 := cleanRealizes_conjX_block (n := 20) (k := 11) (s := 9) (by omega)
    v ⟨9, by omega⟩ _ _ x10
  have x8 := cleanRealizes_conjX_block (n := 20) (k := 11) (s := 9) (by omega)
    v ⟨8, by omega⟩ _ _ x9
  have x7 := cleanRealizes_conjX_block (n := 20) (k := 11) (s := 9) (by omega)
    v ⟨7, by omega⟩ _ _ x8
  have x6 := cleanRealizes_conjX_block (n := 20) (k := 11) (s := 9) (by omega)
    v ⟨6, by omega⟩ _ _ x7
  have x5 := cleanRealizes_conjX_block (n := 20) (k := 11) (s := 9) (by omega)
    v ⟨5, by omega⟩ _ _ x6
  have x4 := cleanRealizes_conjX_block (n := 20) (k := 11) (s := 9) (by omega)
    v ⟨4, by omega⟩ _ _ x5
  have x3 := cleanRealizes_conjX_block (n := 20) (k := 11) (s := 9) (by omega)
    v ⟨3, by omega⟩ _ _ x4
  have x2 := cleanRealizes_conjX_block (n := 20) (k := 11) (s := 9) (by omega)
    v ⟨2, by omega⟩ _ _ x3
  have x1 := cleanRealizes_conjX_block (n := 20) (k := 11) (s := 9) (by omega)
    v ⟨1, by omega⟩ _ _ x2
  have x0 := cleanRealizes_conjX_block (n := 20) (k := 11) (s := 9) (by omega)
    v ⟨0, by omega⟩ _ _ x1
  refine x0.congr_unitary ?_
  dsimp only [liU11, bitSignUnitary, liZ11]
  congr 1; funext y; revert y; decide +kernel

/-- The placed reflection is clean on the 11 mid wires with the aux scratch. -/
theorem liLegRefl_clean {Var : Type} [Fintype Var] [DecidableEq Var] {N wOuter sUb : ℕ}
    (v : Var) (rUB : QRegister (QC14.RouteA.Select.nUB wOuter 18) N)
    (rScrUb : QRegister sUb N) (h : 768 ≤ sUb) (hDisj : rUB.DisjointWires rScrUb) :
    CleanDyn.CleanRealizes v ((liLegMid rUB).compose liInnerInit11Loc) (liLegAux rScrUb h)
      liU11 (liLegRefl v rUB rScrUb h) :=
  cleanRealizes_placeWithScratchPrefix v liU11 (liRefl11Loc v) _ _ (by omega)
    (((hDisj.compose_left _).compose_right _).compose_left _) (liRefl11Loc_clean v)

end QC14.RouteA.Prep.Inner
