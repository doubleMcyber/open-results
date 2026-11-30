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

Modified 2026 (QC14 route A): adapted from DeepMind lean-discoveries a88de8f, Pi145SOSPermBridge.lean, for the Li instance.
-/
module

public import THC.RouteA.Engine.Defs

/-!
# Li outer order (QC14 route A, unit U7 phase A)

Physical outer index `x` on 9 bits: fragments `0..284`, one-body `285 + k` for `k < 76`, padding
`361..511`. The mathematical order puts the one-body rows `0..75` first and the fragments at
`76 + rc`, `rc = 19 r + c`.
-/

@[expose] public section

namespace QC14.RouteA.Select

/-- Fragment re-labelling on the 9-bit outer register. The Li design keeps the identity. -/
def liFragEquiv : Equiv.Perm (Fin (2 ^ 9)) := Equiv.refl _

/-- Physical to mathematical outer index: `+ 76` on fragments, `- 285` on one-body. -/
def liXoFun (x : Fin (2 ^ 9)) : Fin (2 ^ 9) :=
  if h : x.val < 285 then ⟨x.val + 76, by omega⟩
  else if h' : x.val < 361 then ⟨x.val - 285, by omega⟩
  else x

/-- Mathematical to physical outer index. -/
def liXoInvFun (y : Fin (2 ^ 9)) : Fin (2 ^ 9) :=
  if h : y.val < 76 then ⟨y.val + 285, by omega⟩
  else if h' : y.val < 361 then ⟨y.val - 76, by omega⟩
  else y

theorem liXoFun_val (x : Fin (2 ^ 9)) :
    (liXoFun x).val =
      if x.val < 285 then x.val + 76 else if x.val < 361 then x.val - 285 else x.val := by
  unfold liXoFun
  split_ifs <;> rfl

theorem liXoInvFun_val (y : Fin (2 ^ 9)) :
    (liXoInvFun y).val =
      if y.val < 76 then y.val + 285 else if y.val < 361 then y.val - 76 else y.val := by
  unfold liXoInvFun
  split_ifs <;> rfl

/-- `512`-slot outer permutation fixing the padding indices `361..511`. -/
def liXoEquiv : Equiv.Perm (Fin (2 ^ 9)) where
  toFun := liXoFun
  invFun := liXoInvFun
  left_inv x := by
    apply Fin.ext
    rw [liXoInvFun_val, liXoFun_val]
    split_ifs <;> omega
  right_inv y := by
    apply Fin.ext
    rw [liXoFun_val, liXoInvFun_val]
    split_ifs <;> omega

theorem liXoEquiv_val (x : Fin (2 ^ 9)) :
    (liXoEquiv x).val =
      if x.val < 285 then x.val + 76 else if x.val < 361 then x.val - 285 else x.val :=
  liXoFun_val x

theorem liXoEquiv_fragment (x : Fin (2 ^ 9)) (hx : x.val < 285) :
    (liXoEquiv x).val = 76 + (liFragEquiv ⟨x.val, by omega⟩).val := by
  change (liXoEquiv x).val = 76 + x.val
  rw [liXoEquiv_val, ite_eq_left hx, Nat.add_comm]

theorem liXoEquiv_oneBody (x : Fin (2 ^ 9)) (h285 : 285 ≤ x.val) (h361 : x.val < 361) :
    (liXoEquiv x).val < 76 := by
  rw [liXoEquiv_val, ite_eq_right (by omega), ite_eq_left h361]
  omega

theorem liXoEquiv_padding (x : Fin (2 ^ 9)) (h361 : 361 ≤ x.val) :
    liXoEquiv x = x := by
  apply Fin.ext
  rw [liXoEquiv_val, ite_eq_right (by omega), ite_eq_right (by omega)]

end QC14.RouteA.Select
