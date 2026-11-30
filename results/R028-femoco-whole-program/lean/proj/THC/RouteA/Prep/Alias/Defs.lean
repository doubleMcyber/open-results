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

Modified 2026 (QC14 route A): adapted from DeepMind lean-discoveries a88de8f, AngleTables.lean, BlockEncoding.lean, ReordOuter13Bridge.lean, for the Li instance.
-/
module

public import THC.RouteA.LiSosTables
public import THC.RouteA.Select.OrderPerm

/-!
# Li outer PREPARE: public data definitions (QC14 route A, unit U5 phase A)

Physical outer index `x`: fragments `19 r + c` for `x < 285`, one-body `285 + k` for `k < 76`.
`liOrder` sends a physical index to its mathematical index (one-body first). The outer weights are
the U1 integers behind `outerZArr` and `outerFArr`.
-/

@[expose] public section

namespace QC14.RouteA.Prep

open QC14.RouteA QC14.RouteA.Select

/-! ## Physical order -/

/-- Physical to mathematical outer index on the `361` rows. -/
def liOrderFun (x : Fin 361) : Fin 361 :=
  if h : x.val < 285 then ⟨x.val + 76, by omega⟩ else ⟨x.val - 285, by omega⟩

/-- Mathematical to physical outer index on the `361` rows. -/
def liOrderInvFun (y : Fin 361) : Fin 361 :=
  if h : y.val < 76 then ⟨y.val + 285, by omega⟩ else ⟨y.val - 76, by omega⟩

theorem liOrderFun_val (x : Fin 361) :
    (liOrderFun x).val = if x.val < 285 then x.val + 76 else x.val - 285 := by
  unfold liOrderFun
  split_ifs <;> rfl

theorem liOrderInvFun_val (y : Fin 361) :
    (liOrderInvFun y).val = if y.val < 76 then y.val + 285 else y.val - 76 := by
  unfold liOrderInvFun
  split_ifs <;> rfl

/-- The physical-to-mathematical permutation of the `361` outer rows. -/
def liOrder : Equiv.Perm (Fin 361) where
  toFun := liOrderFun
  invFun := liOrderInvFun
  left_inv x := by
    apply Fin.ext
    rw [liOrderInvFun_val, liOrderFun_val]
    split_ifs <;> omega
  right_inv y := by
    apply Fin.ext
    rw [liOrderFun_val, liOrderInvFun_val]
    split_ifs <;> omega

theorem liOrder_val (x : Fin 361) :
    (liOrder x).val = if x.val < 285 then x.val + 76 else x.val - 285 :=
  liOrderFun_val x

/-- All `76` one-body rows: physical `285 + k` is mathematical `k`. -/
theorem liOrder_oneBody (k : Fin 76) : (liOrder ⟨285 + k.val, by omega⟩).val = k.val := by
  rw [liOrder_val]
  dsimp only
  split_ifs <;> omega

/-- All `285` fragment rows: physical `x` is mathematical `76 + x`. -/
theorem liOrder_fragment (x : Fin 361) (hx : x.val < 285) : (liOrder x).val = 76 + x.val := by
  rw [liOrder_val]
  split_ifs
  omega

/-- `liOrder` is the restriction of the accepted `512`-point permutation `liXoEquiv`. -/
theorem liXoEquiv_eq_liOrder (x : Fin 361) :
    (liXoEquiv ⟨x.val, by omega⟩).val = (liOrder x).val := by
  have hx := x.isLt
  rw [liXoEquiv_val, liOrder_val]
  dsimp only
  split_ifs <;> omega

/-- The coordinate form of the one-body order on the `9`-bit register. -/
theorem liXoEquiv_oneBodyCoord (k : Fin 76) :
    (liXoEquiv ⟨285 + k.val, by omega⟩).val = k.val :=
  (liXoEquiv_eq_liOrder ⟨285 + k.val, by omega⟩).trans (liOrder_oneBody k)

/-! ## Outer weights -/

def liOuterWeightNat (xo : Fin 361) : ℕ :=
  if h : xo.val < 76 then
    (oneBodyWeightInt ⟨xo.val, h⟩).natAbs
  else
    fragmentWeightNat ⟨(xo.val - 76) / 19, by omega⟩ ⟨(xo.val - 76) % 19, by omega⟩

def liOuterWeightPerm (π361 : Equiv.Perm (Fin 361)) (xo' : Fin 361) : ℕ :=
  liOuterWeightNat (π361 xo')

/-- The outer weight of a physical row. -/
abbrev liPhysicalWeight : Fin 361 → ℕ := liOuterWeightPerm liOrder

/-- All `76` one-body rows carry `|m_k|` of the U1 table. -/
theorem liPhysicalWeight_oneBody (k : Fin 76) :
    liPhysicalWeight ⟨285 + k.val, by omega⟩ = (oneBodyWeightInt k).natAbs := by
  have hk : (liOrder ⟨285 + k.val, by omega⟩).val < 76 := by
    rw [liOrder_oneBody]
    exact k.isLt
  unfold liPhysicalWeight liOuterWeightPerm liOuterWeightNat
  rw [dite_eq_left hk]
  exact congrArg (fun i : Fin 76 ↦ (oneBodyWeightInt i).natAbs) (Fin.ext (liOrder_oneBody k))

/-- All `285` fragment rows carry the U1 weight of `(r, c)`, row-major. -/
theorem liPhysicalWeight_fragment (r : Fin 15) (c : Fin 19) :
    liPhysicalWeight ⟨19 * r.val + c.val, by omega⟩ = fragmentWeightNat r c := by
  have h : (liOrder ⟨19 * r.val + c.val, by omega⟩).val = 76 + (19 * r.val + c.val) :=
    liOrder_fragment _ (show 19 * r.val + c.val < 285 by omega)
  have hn : ¬ (liOrder ⟨19 * r.val + c.val, by omega⟩).val < 76 := by omega
  unfold liPhysicalWeight liOuterWeightPerm liOuterWeightNat
  rw [dite_eq_right hn]
  congr 1 <;> apply Fin.ext <;> dsimp only <;> omega

/-- Sign of the weight of a physical row (`true` iff a negative one-body weight). -/
def liPhysicalNeg (x : Fin 361) : Bool :=
  if h : 285 ≤ x.val then decide (oneBodyWeightInt ⟨x.val - 285, by omega⟩ < 0) else false

theorem liPhysicalNeg_oneBody (k : Fin 76) :
    liPhysicalNeg ⟨285 + k.val, by omega⟩ = decide (oneBodyWeightInt k < 0) := by
  have h : 285 ≤ 285 + k.val := by omega
  unfold liPhysicalNeg
  rw [dite_eq_left h]
  exact congrArg (fun i : Fin 76 ↦ decide (oneBodyWeightInt i < 0))
    (Fin.ext (show 285 + k.val - 285 = k.val by omega))

theorem liPhysicalNeg_fragment (x : Fin 361) (hx : x.val < 285) : liPhysicalNeg x = false := by
  unfold liPhysicalNeg
  rw [dite_eq_right (by omega)]

/-! ## `512`-point extension -/

/-- Extends a permutation of the `361` rows by the identity on padding `361..511`. -/
def liExtPerm512 (π : Equiv.Perm (Fin 361)) : Equiv.Perm (Fin (2 ^ 9)) where
  toFun x := if h : x.val < 361 then ⟨(π ⟨x.val, h⟩).val, by omega⟩ else x
  invFun x := if h : x.val < 361 then ⟨(π.symm ⟨x.val, h⟩).val, by omega⟩ else x
  left_inv x := by
    by_cases h : x.val < 361
    · have h2 : (π ⟨x.val, h⟩).val < 361 := (π ⟨x.val, h⟩).isLt
      simp [h, h2]
    · simp [h]
  right_inv x := by
    by_cases h : x.val < 361
    · have h2 : (π.symm ⟨x.val, h⟩).val < 361 := (π.symm ⟨x.val, h⟩).isLt
      simp [h, h2]
    · simp [h]

theorem liExtPerm512_lt (π : Equiv.Perm (Fin 361)) (x : Fin (2 ^ 9)) (h : x.val < 361) :
    (liExtPerm512 π x).val = (π ⟨x.val, h⟩).val := by
  simp [liExtPerm512, h]

theorem liExtPerm512_ge (π : Equiv.Perm (Fin 361)) (x : Fin (2 ^ 9)) (h : 361 ≤ x.val) :
    liExtPerm512 π x = x := by
  have hn : ¬ x.val < 361 := by omega
  simp [liExtPerm512, hn]

theorem liExtPerm512_symm_lt (π : Equiv.Perm (Fin 361)) (x : Fin (2 ^ 9)) (h : x.val < 361) :
    ((liExtPerm512 π).symm x).val = (π.symm ⟨x.val, h⟩).val := by
  simp [liExtPerm512, h]

theorem liExtPerm512_symm_ge (π : Equiv.Perm (Fin 361)) (x : Fin (2 ^ 9)) (h : 361 ≤ x.val) :
    (liExtPerm512 π).symm x = x := by
  have hn : ¬ x.val < 361 := by omega
  simp [liExtPerm512, hn]

/-! ## Alias rows and chunked certificates -/

/-- One alias row: alternate, eight-bit keep threshold, sign of the row and of its alternate. -/
structure AliasEntry (L : ℕ) where
  alt : Fin L
  keep : ℕ
  sign0 : Bool
  signAlt : Bool
  deriving DecidableEq

/-- Certificate of one shard of rows `16 n .. 16 n + len - 1`: the stored bin count equals the U1
weight, the threshold fits in eight bits, and both signs match U1. -/
def liRowCheck (n len : ℕ) (rows : List (AliasEntry 361)) (bins : List ℕ) : Bool :=
  (rows.length == len) && (bins.length == len) &&
    (List.range len).all fun j ↦
      if h : 16 * n + j < 361 then
        match rows[j]?, bins[j]? with
        | some e, some b =>
          (b == liPhysicalWeight ⟨16 * n + j, h⟩) && decide (e.keep < 256) &&
            (e.sign0 == liPhysicalNeg ⟨16 * n + j, h⟩) && (e.signAlt == liPhysicalNeg e.alt)
        | _, _ => false
      else false

theorem liRowCheck_spec {n len : ℕ} {rows : List (AliasEntry 361)} {bins : List ℕ}
    (h : liRowCheck n len rows bins = true) {j : ℕ} (hj : j < len) (x : Fin 361)
    (hx : x.val = 16 * n + j) (d : AliasEntry 361) :
    bins.getD j 0 = liPhysicalWeight x ∧ (rows.getD j d).keep < 256 ∧
      (rows.getD j d).sign0 = liPhysicalNeg x ∧
      (rows.getD j d).signAlt = liPhysicalNeg (rows.getD j d).alt := by
  unfold liRowCheck at h
  simp only [Bool.and_eq_true] at h
  have hj' := List.all_eq_true.mp h.2 j (List.mem_range.mpr hj)
  have hlt : 16 * n + j < 361 := hx ▸ x.isLt
  have hxe : (⟨16 * n + j, hlt⟩ : Fin 361) = x := Fin.ext hx.symm
  rw [dite_eq_left hlt, hxe] at hj'
  cases hr : rows[j]? with
  | none => simp [hr] at hj'
  | some e =>
    cases hb : bins[j]? with
    | none => simp [hr, hb] at hj'
    | some b =>
      simp only [hr, hb, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hj'
      simp only [List.getD_eq_getElem?_getD, hr, hb, Option.getD_some]
      exact ⟨hj'.1.1.1, hj'.1.1.2, hj'.1.2, hj'.2⟩

/-- `p` holds on the rows `16 n .. 16 n + 15` that are below `361`. -/
def liChunk (n : ℕ) (p : Fin 361 → Bool) : Bool :=
  (List.range 16).all fun j ↦ if h : 16 * n + j < 361 then p ⟨16 * n + j, h⟩ else true

theorem liChunk_all {p : Fin 361 → Bool} (h : ∀ n : Fin 23, liChunk n.val p = true)
    (x : Fin 361) : p x = true := by
  have hx := x.isLt
  have hj := List.all_eq_true.mp (h ⟨x.val / 16, by omega⟩) (x.val % 16)
    (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  have hsum : 16 * (x.val / 16) + x.val % 16 = x.val := Nat.div_add_mod x.val 16
  have hlt : 16 * (x.val / 16) + x.val % 16 < 361 := by omega
  rw [dite_eq_left hlt] at hj
  have hxe : (⟨16 * (x.val / 16) + x.val % 16, hlt⟩ : Fin 361) = x := Fin.ext hsum
  rwa [hxe] at hj

end QC14.RouteA.Prep
