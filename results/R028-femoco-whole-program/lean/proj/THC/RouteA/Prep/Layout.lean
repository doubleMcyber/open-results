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

Modified 2026 (QC14 route A): adapted from DeepMind lean-discoveries a88de8f, CompactBilinearPrep.lean, ReordOuter13Bridge.lean, MobiusSubcubeWalk.lean, Outer8Pi145Prep.lean, Outer8TwoRotWalk.lean, for the Li instance.
-/
module

public import THC.RouteA.Select.IdealLayout
public import THC.RouteA.Prep.Alias.Packet
public import THC.RouteA.Prep.Alias.Frame

/-!
# Li outer PREPARE: public layout (QC14 route A, unit U5 phase A)

The outer block has `19` wires: address `0..8`, tag `9..13`, packet `14..17`, spin `18`. This
module fixes the two target predicates of the outer preparation, the tag register, the padded
keep and code columns, and the tag table loaded from `(private coordinate, packet)`.
-/

@[expose] public section

namespace QC14.RouteA.Prep

open QuantumComputationSpecs QuantumComputationSpecs.Algorithms
  QuantumComputationSpecs.Algorithms.P450GroundEnergy
  QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution
open QuantumComputation.Specs QuantumComputation.Specs.P450
open QC14.RouteA.Select
open Operator Matrix
open scoped Matrix ComplexOrder MatrixOrder

/-! ## Target predicates -/

def LiPrepOutValidForWeights {w_go : ℕ} (wOut : Fin 361 → ℕ)
    (prepOut : Unitary (2 ^ mOutUB w_go)) : Prop :=
  (∀ o : Fin (2 ^ mOutUB w_go), 361 ≤ ((rXoLoc w_go).extractIndex o).val → prepOut.1 o 0 = 0) ∧
  (∀ (xo : Fin 361) (so : Fin 2),
    (∑ o ∈ Finset.univ.filter (fun o : Fin (2 ^ mOutUB w_go) ↦
      ((rXoLoc w_go).extractIndex o).val = xo.val ∧ (rSigOutLoc w_go).extractIndex o = so),
      Complex.normSq (prepOut.1 o 0)) = (wOut xo : ℝ) / (2 * 92416))

def LiPrepOutValidPerm512 (σ : Equiv.Perm (Fin (2 ^ 9))) {wOuter : ℕ}
    (prepOutPerm : Unitary (2 ^ mOutUB wOuter)) : Prop :=
  (∀ o' : Fin (2 ^ mOutUB wOuter),
    361 ≤ ((rXoLoc wOuter).extractIndex o').val → prepOutPerm.1 o' 0 = 0) ∧
  (∀ (xo' : Fin 361) (so : Fin 2),
    (∑ o' ∈ Finset.univ.filter (fun o' : Fin (2 ^ mOutUB wOuter) ↦
      ((rXoLoc wOuter).extractIndex o').val = xo'.val ∧ (rSigOutLoc wOuter).extractIndex o' = so),
      Complex.normSq (prepOutPerm.1 o' 0)) =
      if h : (σ ⟨xo'.val, by omega⟩).val < 361 then
        (liOuterWeightNat ⟨(σ ⟨xo'.val, by omega⟩).val, h⟩ : ℝ) / (2 * 92416)
      else 0)

/-- The physical-order weight predicate gives the mathematical-order one under `liXoEquiv`. -/
theorem liPrepOutValidPerm512_of_weights {w_go : ℕ} (prepOut : Unitary (2 ^ mOutUB w_go))
    (h : LiPrepOutValidForWeights (liOuterWeightPerm liOrder) prepOut) :
    LiPrepOutValidPerm512 liXoEquiv prepOut := by
  refine ⟨h.1, fun xo so ↦ ?_⟩
  have e := liXoEquiv_eq_liOrder xo
  have hlt : (liXoEquiv ⟨xo.val, by omega⟩).val < 361 := e ▸ (liOrder xo).isLt
  have ew : (⟨(liXoEquiv ⟨xo.val, by omega⟩).val, hlt⟩ : Fin 361) = liOrder xo := Fin.ext e
  rw [h.2 xo so, dite_eq_left hlt, ew]
  rfl

/-! ## Tag register -/

/-- A zero-prefix register of the outer block, starting at the first tag wire. -/
abbrev liOutZeroPrefixReg (wOuter kZeroOut : ℕ) (hk : kZeroOut ≤ wOuter) :
    QRegister kZeroOut (mOutUB wOuter) :=
  QRegister.block 9 kZeroOut (by dsimp [mOutUB]; omega)

abbrev liTag5Loc : QRegister 5 (mOutUB 9) :=
  liOutZeroPrefixReg 9 5 (by decide)

/-- The tag occupies wires `9..13`. -/
theorem liTag5Loc_val (j : Fin 5) : (liTag5Loc j).val = 9 + j.val := rfl

/-- The tag wires avoid the address wires and the spin wire. -/
theorem liTag5Loc_ne (j : Fin 5) :
    (∀ i : Fin 9, (rXoLoc 9 i).val ≠ (liTag5Loc j).val) ∧
      (∀ i : Fin 1, (rSigOutLoc 9 i).val ≠ (liTag5Loc j).val) := by
  have hj := j.isLt
  refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
  · have hi := i.isLt
    show 0 + i.val ≠ 9 + j.val
    omega
  · show 9 + 9 + i.val ≠ 9 + j.val
    omega

/-! ## Padded columns -/

/-- Keep threshold indexed by the physical row, zero on padding. -/
def liKeepPadded (x : Fin (2 ^ 9)) : ℕ :=
  if h : x.val < 361 then (liAliasTable ⟨x.val, h⟩).keep else 0

/-- Rejection code indexed by the physical row, zero on padding. -/
def liCodePadded (x : Fin (2 ^ 9)) : ℕ :=
  if h : x.val < 361 then liCode ⟨x.val, h⟩ else 0

theorem liKeepPadded_lt (x : Fin (2 ^ 9)) : liKeepPadded x < 256 := by
  unfold liKeepPadded
  split_ifs
  · exact liAliasKeepLt _
  · decide

theorem liCodePadded_lt (x : Fin (2 ^ 9)) : liCodePadded x < 32 := by
  unfold liCodePadded
  split_ifs
  · exact liCode_lt _
  · decide

theorem liPadded_padding (x : Fin (2 ^ 9)) (h : 361 ≤ x.val) :
    liKeepPadded x = 0 ∧ liCodePadded x = 0 := by
  have hn : ¬ x.val < 361 := by omega
  exact ⟨dite_eq_right hn, dite_eq_right hn⟩

/-! ## Tag table -/

def liTagTable (idx : ℕ) (j : Fin 5) : Bool :=
  let x := idx % 512
  let c := (idx / 512) % 16
  let y : Fin 512 := liFrame.symm ⟨x, by omega⟩
  let kv : Fin 256 := ⟨liKeepPadded y % 256, Nat.mod_lt _ (by decide)⟩
  let mk : ZMod 2 := liKeepSel8 (basisBits 8 kv) (basisBits 4 ⟨c, by omega⟩)
  (mk == 0) && (liCodePadded y).testBit j.val

/-- Padding private coordinates load the zero tag. -/
theorem liTagTable_padding (idx : ℕ) (h : 361 ≤ idx % 512) (j : Fin 5) :
    liTagTable idx j = false := by
  have hx : idx % 512 < 2 ^ 9 := Nat.mod_lt _ (by decide)
  have hy : liFrame.symm ⟨idx % 512, hx⟩ = ⟨idx % 512, hx⟩ := (liFrame_padding _ h).2
  have hc : liCodePadded (liFrame.symm ⟨idx % 512, hx⟩) = 0 := by
    rw [hy]
    exact (liPadded_padding _ h).2
  unfold liTagTable
  dsimp only
  rw [Bool.and_eq_false_iff]
  right
  exact (congrArg (fun n ↦ n.testBit j.val) hc).trans (Nat.zero_testBit _)

/-- The tag value of row `x` and packet `c`: zero on keep, the row's code on swap. -/
def liTagValue (x : Fin 361) (c : Fin 16) : ℕ :=
  if liSwap8 ⟨(liAliasTable x).keep, liAliasKeepLt x⟩ c = 0 then 0 else liCode x

/-- At the private coordinate of row `x` the table loads the bits of `liTagValue x c`. -/
theorem liTagTable_row (x : Fin 361) (c : Fin 16) (j : Fin 5) :
    liTagTable ((liFrame361 x).val + 512 * c.val) j = (liTagValue x c).testBit j.val := by
  have hx := x.isLt
  have hz := (liFrame361 x).isLt
  have hc := c.isLt
  have hmod : ((liFrame361 x).val + 512 * c.val) % 512 = (liFrame361 x).val := by omega
  have hdiv : ((liFrame361 x).val + 512 * c.val) / 512 % 16 = c.val := by omega
  let x9 : Fin (2 ^ 9) := ⟨x.val, by omega⟩
  have hf : liFrame x9 = ⟨(liFrame361 x).val, by omega⟩ :=
    Fin.ext (liExtPerm512_lt liFrame361 x9 x.isLt)
  have hy : ∀ h : ((liFrame361 x).val + 512 * c.val) % 512 < 2 ^ 9,
      liFrame.symm ⟨((liFrame361 x).val + 512 * c.val) % 512, h⟩ = x9 := by
    intro h
    rw [Equiv.symm_apply_eq, hf]
    exact Fin.ext hmod
  have hk : liKeepPadded x9 = (liAliasTable x).keep := dite_eq_left x.isLt
  have hcode : liCodePadded x9 = liCode x := dite_eq_left x.isLt
  have hkv : ∀ h : liKeepPadded x9 % 256 < 256,
      (⟨liKeepPadded x9 % 256, h⟩ : Fin 256) = ⟨(liAliasTable x).keep, liAliasKeepLt x⟩ := by
    intro h
    exact Fin.ext (show liKeepPadded x9 % 256 = (liAliasTable x).keep by
      rw [hk, Nat.mod_eq_of_lt (liAliasKeepLt x)])
  have hcf : ∀ h : ((liFrame361 x).val + 512 * c.val) / 512 % 16 < 2 ^ 4,
      (⟨((liFrame361 x).val + 512 * c.val) / 512 % 16, h⟩ : Fin (2 ^ 4)) = c :=
    fun _ ↦ Fin.ext hdiv
  have core : ∀ (y : Fin (2 ^ 9)) (c' : Fin (2 ^ 4)), y = x9 → c' = c →
      ((liKeepSel8 (basisBits 8 ⟨liKeepPadded y % 256, Nat.mod_lt _ (by decide)⟩)
          (basisBits 4 c') == 0) && (liCodePadded y).testBit j.val) =
        (liTagValue x c).testBit j.val := by
    intro y c' hy' hc'
    subst y c'
    rw [hkv, hcode]
    unfold liTagValue liSwap8
    have key : ∀ m : ZMod 2, ∀ n : ℕ,
        ((m == 0) && n.testBit j.val) = (if 1 + m = 0 then 0 else n).testBit j.val := by
      intro m n
      have h2 : ∀ m : ZMod 2, m = 0 ∨ m = 1 := by decide
      rcases h2 m with rfl | rfl
      · rw [ite_eq_right (by decide)]
        simp
      · rw [ite_eq_left (by decide)]
        simp
    exact key _ _
  exact core _ _ (hy _) (hcf _)

theorem liTagValue_lt (x : Fin 361) (c : Fin 16) : liTagValue x c < 32 := by
  unfold liTagValue
  split_ifs
  · decide
  · exact liCode_lt x

theorem liShift_tagValue_lt (x : Fin 361) (c : Fin 16) :
    liShift (liFrame361 x).val (liTagValue x c) < 361 := by
  unfold liTagValue
  split_ifs
  · rw [liShift_zero]
    exact (liFrame361 x).isLt
  · exact liShift_code_lt x

/-- Shifting the private coordinate by the loaded tag and decoding gives the routed row. -/
theorem liFrame_routes (x : Fin 361) (c : Fin 16) :
    liFrame361.symm ⟨liShift (liFrame361 x).val (liTagValue x c), liShift_tagValue_lt x c⟩ =
      liRoutedIdx x c := by
  rw [Equiv.symm_apply_eq]
  apply Fin.ext
  show liShift (liFrame361 x).val (liTagValue x c) = (liFrame361 (liRoutedIdx x c)).val
  unfold liTagValue liRoutedIdx
  dsimp only
  split_ifs
  · exact liShift_zero _
  · exact (liCode_spec x).2.2

end QC14.RouteA.Prep
