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

Modified 2026 (QC14 route A): adapted from DeepMind lean-discoveries a88de8f, NoNegSOSWalkAux.lean, Inner18SuperWalk.lean, BlockEncoding.lean, for the Li instance.
-/
module

public import THC.RouteA.Prep.Inner.Alias.Table
public import THC.RouteA.Select.IdealBranch

/-!
# Li inner sign table

The sign bit of `(x, b)` is `innerW < 16384` on the physical fragments `x < 285` and the 58 columns,
and zero elsewhere. It satisfies the `LiValidDNegBit` contract of the ideal `SELECT`.
-/

@[expose] public section

namespace QC14.RouteA.Prep.Inner

open QC14.RouteA.Select (liNegIn liNegInPadded LiValidDNegBit liRcBits liXoEquiv liXoEquiv_val
  liFragEquiv)

-- The unpacked view is only rewritten here, never evaluated.
attribute [local irreducible] QC14.RouteA.LiDataArrays.innerWArr QC14.E8.LiData.innerW

/-! ## Bridge to the accepted `SELECT` accessors -/

theorem liInnerMantissaFlat_eq_select (rc : Fin 285) (b : Fin 58) :
    liInnerMantissaFlat rc b = QC14.RouteA.Select.liInnerMantissaFlat rc b := by
  unfold liInnerMantissaFlat QC14.RouteA.Select.liInnerMantissaFlat QC14.RouteA.innerMantissa
  dsimp only
  rw [Nat.div_add_mod, show (2 : ℕ) ^ 14 = 16384 from rfl]

theorem liNegIn_eq (rc : Fin 285) (b : Fin 58) :
    liNegIn rc b = decide (liInnerMantissaFlat rc b < 0) := by
  rw [liInnerMantissaFlat_eq_select]
  rfl

theorem liNegIn_word (rc : Fin 285) (b : Fin 58) :
    liNegIn rc b = decide (liInnerWord rc b < 16384) := by
  rw [liNegIn_eq, decide_eq_decide, liInnerMantissaFlat_word]
  omega

/-! ## The physical sign table -/

def liInnerDBit (xo' : Fin (2 ^ 9)) (b : Fin (2 ^ 6)) : Bool :=
  if h : xo'.val < 285 then liNegInPadded (liFragEquiv ⟨xo'.val, by omega⟩) b else false

theorem liInnerDBit_neg (rc : Fin 285) (b : Fin 58) :
    liInnerDBit ⟨rc.val, by omega⟩ ⟨b.val, by omega⟩ = liNegIn rc b := by
  unfold liInnerDBit
  rw [dite_eq_left rc.isLt]
  change liNegInPadded ⟨rc.val, _⟩ ⟨b.val, _⟩ = liNegIn rc b
  unfold QC14.RouteA.Select.liNegInPadded
  exact dite_eq_left ⟨rc.isLt, b.isLt⟩

/-- The sign bit equals `innerW < 16384` at every `(x, b)`. -/
theorem liInnerDBit_eq_word (rc : Fin 285) (b : Fin 58) :
    liInnerDBit ⟨rc.val, by omega⟩ ⟨b.val, by omega⟩ = decide (liInnerWord rc b < 16384) :=
  (liInnerDBit_neg rc b).trans (liNegIn_word rc b)

theorem liInnerDBit_word (rc : Fin 285) (b : Fin 58) :
    liInnerDBit ⟨rc.val, by omega⟩ ⟨b.val, by omega⟩ = true ↔ (QC14.RouteA.LiDataArrays.innerWArr.getD rc.val #[]).getD b.val 16384 < 16384 := by
  rw [liInnerDBit_eq_word, decide_eq_true_iff, liInnerWord_eq]

/-- The sign bit is bit `14` of the packed alias word. -/
theorem liInnerDBit_packed (rc : Fin 285) (b : Fin 58) :
    liInnerDBit ⟨rc.val, by omega⟩ ⟨b.val, by omega⟩ = (liInnerRaw rc b).testBit 14 :=
  (liInnerDBit_eq_word rc b).trans (liInnerSignBit rc b).symm

/-- The scalar column `b = 57` takes its sign from the same table. -/
theorem liInnerDBit_scalar (rc : Fin 285) :
    liInnerDBit ⟨rc.val, by omega⟩ 57 = decide (liInnerWord rc 57 < 16384) :=
  liInnerDBit_eq_word rc 57

theorem liInnerDBit_fragment_zero (xo' : Fin (2 ^ 9)) (b : Fin (2 ^ 6)) (h : 285 ≤ xo'.val) :
    liInnerDBit xo' b = false := by
  unfold liInnerDBit
  exact dite_eq_right (by omega)

theorem liInnerDBit_column_zero (xo' : Fin (2 ^ 9)) (b : Fin (2 ^ 6)) (h : 58 ≤ b.val) :
    liInnerDBit xo' b = false := by
  unfold liInnerDBit
  split_ifs
  · unfold QC14.RouteA.Select.liNegInPadded
    exact dite_eq_right (by omega)
  · rfl

theorem liInnerDBit_valid : LiValidDNegBit liInnerDBit := by
  refine ⟨fun xo' b hx _ ↦ ?_, fun xo' b hx ↦ liInnerDBit_fragment_zero xo' b hx⟩
  unfold liInnerDBit
  rw [dite_eq_left hx]
  refine congrArg (fun r ↦ liNegInPadded r b) (Fin.ext ?_)
  change xo'.val = (liRcBits (liXoEquiv xo')).val
  have e : (liXoEquiv xo').val = xo'.val + 76 := by
    rw [liXoEquiv_val, ite_eq_left hx]
  change xo'.val =
    if (liXoEquiv xo').val < 76 then 0 else ((liXoEquiv xo').val - 76) % 512
  rw [e, ite_eq_right (by omega)]
  omega

end QC14.RouteA.Prep.Inner
