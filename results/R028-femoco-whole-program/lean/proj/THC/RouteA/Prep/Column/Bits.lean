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

Modified 2026 (QC14 route A): basis-map lemmas of unit U5 phase F (outer PREP export),
statements moved from the stage-1 file OuterFSpec.lean.
-/
module

public import THC.RouteA.Prep.Column.Defs

/-!
# U5 phase F: the basis map `liPostBits`

`D · S · X` sends basis states to basis states by `liPostBits`. It is injective (the tag XOR is an
involution, `D · S` is injective), and on an input with address `liFrame x`, packet `c` and spin
`s` it writes `liRoutedIdx x c` into the address register and keeps the spin.
-/

@[expose] public section

namespace QC14.RouteA.Prep

open QuantumComputationSpecs QuantumComputationSpecs.Algorithms
  QuantumComputationSpecs.Algorithms.P450GroundEnergy
  QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution
open QuantumComputation.Specs QuantumComputation.Specs.P450
open QC14.RouteA.Select
open QC14.RouteA.Prep.OuterWeights.GroverUniform
open QC14.RouteA.Qpe.OuterWeights.GroverUniform QC14.RouteA.Qpe.OuterWeights.SineWindowPrep
open QC14.RouteA.Prep.Route
open QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution.SelectSwapQROM
  (CleanRealizesSet CleanUnloadsSet xorLoadUnitary)
open Operator Matrix QProg
open scoped Matrix ComplexOrder MatrixOrder

/-! ## The tag XOR -/

theorem liIdx13Loc_val (i : Fin 13) :
    (liIdx13Loc i).val = if i.val < 9 then i.val else i.val + 5 := by
  revert i; decide +kernel

/-- The packed index read by the tag XOR. -/
def liTagIdx (γ : BitAssignment (mOutUB 9)) : Fin (2 ^ 13) :=
  (basisBits 13).symm (fun i ↦ γ (liIdx13Loc i))

theorem liTagXorBits_apply (γ : BitAssignment (mOutUB 9)) (w : Fin (mOutUB 9)) :
    liTagXorBits γ w = if h : 9 ≤ w.val ∧ w.val < 14 then
      γ w + if liTagTable (liTagIdx γ).val ⟨w.val - 9, by omega⟩ then 1 else 0
    else γ w := rfl

theorem liTagXorBits_off (γ : BitAssignment (mOutUB 9)) (w : Fin (mOutUB 9))
    (hw : w.val < 9 ∨ 14 ≤ w.val) : liTagXorBits γ w = γ w := by
  rw [liTagXorBits_apply, dif_neg (by omega)]

theorem liTagIdx_xor (γ : BitAssignment (mOutUB 9)) : liTagIdx (liTagXorBits γ) = liTagIdx γ := by
  unfold liTagIdx
  congr 1
  funext i
  apply liTagXorBits_off
  rw [liIdx13Loc_val]
  split_ifs <;> omega

theorem liTagXorBits_involutive : Function.Involutive liTagXorBits := by
  intro γ
  funext w
  rw [liTagXorBits_apply (liTagXorBits γ), liTagIdx_xor]
  by_cases h : 9 ≤ w.val ∧ w.val < 14
  · rw [dif_pos h, liTagXorBits_apply, dif_pos h]
    exact zmod2_add_add_self _ _
  · rw [dif_neg h, liTagXorBits_off γ w (by omega)]

theorem liPostBits_injective : Function.Injective liPostBits := by
  intro a b h
  exact liTagXorBits_involutive.injective (liDecodeShiftBits_injective h)

/-! ## Extraction on the input states -/

private theorem liFrame_val_361 (x : Fin 361) :
    (liFrame ⟨x.val, by omega⟩).val = (liFrame361 x).val :=
  liExtPerm512_lt liFrame361 ⟨x.val, by omega⟩ x.isLt

theorem liTagIdx_input (x9 : Fin (2 ^ 9)) (s : Fin 2) (c : Fin 16) :
    (liTagIdx (liInputBits x9 s c)).val = x9.val + 512 * c.val := by
  have hx := x9.isLt
  have hc := c.isLt
  have e : liTagIdx (liInputBits x9 s c) = ⟨x9.val + 512 * c.val, by omega⟩ := by
    unfold liTagIdx
    rw [Equiv.symm_apply_eq]
    funext i
    rw [b2z_testBit, Fin.val_mk, testBit_add_512_mul hx]
    have hv := liIdx13Loc_val i
    by_cases hi : i.val < 9
    · rw [if_pos hi] at hv
      rw [if_pos hi]
      simp only [liInputBits, hv, dif_pos hi, b2z_testBit]
    · rw [if_neg hi] at hv
      rw [if_neg hi]
      simp only [liInputBits, hv, dif_neg (show ¬ i.val + 5 < 9 by omega),
        if_neg (show ¬ i.val + 5 < 14 by omega), dif_pos (show i.val + 5 < 18 by omega),
        b2z_testBit]
      rw [show i.val + 5 - 14 = i.val - 9 by omega]
  rw [e]

theorem liTag5_input (x : Fin 361) (s : Fin 2) (c : Fin 16) :
    liTag5Loc.extractIndex ((basisBits (mOutUB 9)).symm
        (liTagXorBits (liInputBits (liFrame ⟨x.val, by omega⟩) s c))) =
      ⟨liTagValue x c, liTagValue_lt x c⟩ := by
  rw [extractIndex_symm, Equiv.symm_apply_eq]
  funext j
  have hj := j.isLt
  have hv := liTag5Loc_val j
  rw [liTagXorBits_apply, dif_pos (by omega), liTagIdx_input, liFrame_val_361]
  simp only [liTagTable_row, liInputBits, hv, dif_neg (show ¬ 9 + j.val < 9 by omega),
    if_pos (show 9 + j.val < 14 by omega), zero_add, b2z_testBit, b2z, Nat.add_sub_cancel_left]

theorem liRouted_frame (x : Fin 361) (c : Fin 16)
    (h : liShift (liFrame ⟨x.val, by omega⟩).val (liTagValue x c) < 2 ^ 9) :
    (liFrame.symm ⟨liShift (liFrame ⟨x.val, by omega⟩).val (liTagValue x c), h⟩).val =
      (liRoutedIdx x c).val := by
  by_cases hs : liSwap8 ⟨(liAliasTable x).keep, liAliasKeepLt x⟩ c = 0
  · have e : (⟨liShift (liFrame ⟨x.val, by omega⟩).val (liTagValue x c), h⟩ : Fin (2 ^ 9)) =
        ⟨liShift (liFrame ⟨x.val, by omega⟩).val 0,
          liShift_lt (liFrame ⟨x.val, by omega⟩).isLt (by decide)⟩ :=
      Fin.ext (by simp only [liTagValue, if_pos hs])
    rw [e, liRoute_keep]
    simp only [liRoutedIdx, if_pos hs]
  · have e : (⟨liShift (liFrame ⟨x.val, by omega⟩).val (liTagValue x c), h⟩ : Fin (2 ^ 9)) =
        ⟨liShift (liFrame ⟨x.val, by omega⟩).val (liCode x),
          liShift_lt (liFrame ⟨x.val, by omega⟩).isLt (liCode_lt x)⟩ :=
      Fin.ext (by simp only [liTagValue, if_neg hs])
    rw [e, liRoute_alt]
    simp only [liRoutedIdx, if_neg hs]

theorem liPostBits_extract (x : Fin 361) (s : Fin 2) (c : Fin 16) :
    let x9 : Fin (2 ^ 9) := ⟨x.val, by omega⟩
    let o : Fin (2 ^ mOutUB 9) :=
      (basisBits (mOutUB 9)).symm (liPostBits (liInputBits (liFrame x9) s c))
    ((rXoLoc 9).extractIndex o).val = (liRoutedIdx x c).val ∧
      (rSigOutLoc 9).extractIndex o = s := by
  intro x9 o
  have hD := liDecodeShiftBits_extract (liTagXorBits (liInputBits (liFrame x9) s c))
  dsimp only at hD
  obtain ⟨h1, h2⟩ := hD
  refine ⟨?_, ?_⟩
  · have hz : (rXoLoc 9).extractIndex ((basisBits (mOutUB 9)).symm
        (liTagXorBits (liInputBits (liFrame x9) s c))) = liFrame x9 := by
      rw [extractIndex_symm, Equiv.symm_apply_eq]
      funext i
      have hi : (rXoLoc 9 i).val = i.val := by simp [rXoLoc]
      rw [liTagXorBits_off _ _ (by omega)]
      simp only [liInputBits, hi, dif_pos i.isLt]
    have hg : liTag5Loc.extractIndex ((basisBits (mOutUB 9)).symm
        (liTagXorBits (liInputBits (liFrame x9) s c))) = ⟨liTagValue x c, liTagValue_lt x c⟩ :=
      liTag5_input x s c
    simp only [o, liPostBits]
    rw [h1]
    have e : (⟨liShift ((rXoLoc 9).extractIndex ((basisBits (mOutUB 9)).symm
          (liTagXorBits (liInputBits (liFrame x9) s c)))).val
          (liTag5Loc.extractIndex ((basisBits (mOutUB 9)).symm
            (liTagXorBits (liInputBits (liFrame x9) s c)))).val, liShift_lt (Fin.isLt _)
            (Fin.isLt _)⟩ : Fin (2 ^ 9)) =
        ⟨liShift (liFrame x9).val (liTagValue x c),
          liShift_lt (liFrame x9).isLt (liTagValue_lt x c)⟩ :=
      Fin.ext (by simp only [hz, hg])
    rw [e]
    exact liRouted_frame x c _
  · simp only [o, liPostBits]
    rw [extractIndex_symm, Equiv.symm_apply_eq]
    funext i
    have hi : (rSigOutLoc 9 i).val = 18 := by
      have : i.val = 0 := by omega
      simp [rSigOutLoc, this]
    rw [h2 _ (by omega), liTagXorBits_off _ _ (by omega)]
    obtain rfl : i = 0 := Subsingleton.elim _ _
    rfl

end QC14.RouteA.Prep
