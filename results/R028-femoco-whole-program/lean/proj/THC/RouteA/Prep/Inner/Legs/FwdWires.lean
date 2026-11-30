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

QC14 route A, unit U6 phase 5.
-/
module

public import THC.RouteA.Prep.Inner.Legs.FwdOps

/-!
# Li inner PREP, phase 5: ambient wires of the forward leg

Every wire used by the forward leg, written as `rUB ⟨n, _⟩` or `rScrUb ⟨n, _⟩`, plus the
disequalities and the address decomposition `b + 64 xo` used by the semantic proof.
-/

@[expose] public section

namespace QC14.RouteA.Prep.Inner
open QuantumComputationSpecs QuantumComputationSpecs.Algorithms
  QuantumComputationSpecs.Algorithms.P450GroundEnergy
  QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution
open QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution.SelectSwapQROM hiding czCircuit
open QC14.RouteA.Select (mMidUB nUB rMidUB rXo9UB rXo9Loc rOutUB rXoLoc rSigInLoc mOutUB mAncUB)
open Operator Matrix QProg
open scoped Matrix ComplexOrder MatrixOrder Circuit.Notation

local instance (priority := 1000000) instNeZeroTwoPowP13U6E2W (k : ℕ) : NeZero (2 ^ k) :=
  ⟨(Nat.two_pow_pos k).ne'⟩

/-! ## Generic -/

theorem liU_ne {N m : ℕ} (r : QRegister m N) {x y : Fin m} (hxy : x.val ≠ y.val) : r x ≠ r y :=
  fun e ↦ hxy (congrArg Fin.val (r.wires.injective e))

theorem liU_eq {N m : ℕ} (r : QRegister m N) {x y : Fin m} (hxy : x.val = y.val) : r x = r y :=
  congrArg (fun z ↦ r z) (Fin.ext hxy)

theorem liReg_ext {N m : ℕ} {r₁ r₂ : QRegister m N} (h : ∀ i, r₁ i = r₂ i) : r₁ = r₂ :=
  CoherentAlias.qreg_ext fun i ↦ by rw [h i]

theorem liNUB {wOuter : ℕ} : nUB wOuter 18 = 187 + wOuter := by
  show 2 * 76 + ((9 + wOuter + 1) + (6 + 18 + 1)) = 187 + wOuter
  omega

theorem liBits_split (lo hi : ℕ) (hlo : lo < 64) (hhi : hi < 512) (i : Fin 15) :
    (lo + 64 * hi) / 2 ^ i.val % 2 =
      if i.val < 6 then lo / 2 ^ i.val % 2 else hi / 2 ^ (i.val - 6) % 2 := by
  fin_cases i <;> simp <;> omega

theorem liAddr_val (i : Fin 15) :
    (liMid34Addr i).val = if i.val < 6 then i.val else i.val + 19 := by
  revert i
  decide

section
variable {N wOuter : ℕ} (rUB : QRegister (nUB wOuter 18) N)

/-! ## Registers of the address split and the payload -/

/-- Mid wires `0..5` (the column part `b` of the address). -/
def liI6 : QRegister 6 N := (liLegMid rUB).compose (QRegister.block 0 6 (by decide))

/-- Mid wires `6..19` (the 14 payload wires). -/
def liP14 : QRegister 14 N := (liLegMid rUB).compose (QRegister.block 6 14 (by decide))

/-- The nine `xo` wires (the row part of the address). -/
def liHi : QRegister 9 N := rUB.compose (rXo9UB wOuter 18)

theorem liI6P14_disj : (liI6 rUB).DisjointWires (liP14 rUB) :=
  liCompose_disj (liLegMid rUB) (QRegister.block_disjoint_of_le 0 6 6 14 (by decide) (by decide)
    le_rfl)

/-! ## Wire values -/

theorem liMX_val (j : Fin (mMidUB 18 + 9)) :
    ((rMidUB wOuter 18).concat (rXo9UB wOuter 18) (liLegMidXo_disj wOuter) j).val =
      if j.val < 25 then 162 + wOuter + j.val else 127 + j.val := by
  induction j using Fin.addCases with
  | left i =>
    have hi : i.val < 25 := i.isLt
    rw [QRegister.concat_apply_left, Fin.val_castAdd, if_pos hi]
    show 2 * 76 + (9 + wOuter + 1) + i.val = _
    omega
  | right i =>
    have hi : i.val < 9 := i.isLt
    rw [QRegister.concat_apply_right, Fin.val_natAdd,
      if_neg (show ¬ (25 + i.val < 25) by omega)]
    show 2 * 76 + (0 + (0 + i.val)) = 127 + (25 + i.val)
    omega

theorem liMX_apply (j : Fin (mMidUB 18 + 9)) :
    liLegMX rUB j = rUB ⟨if j.val < 25 then 162 + wOuter + j.val else 127 + j.val, by
      have : j.val < 34 := j.isLt
      rw [liNUB]; split <;> omega⟩ := by
  unfold liLegMX
  rw [QRegister.compose_apply]
  exact liU_eq rUB (liMX_val j)

theorem liIdx_apply (i : Fin 15) :
    liLegIdx rUB i = rUB ⟨if i.val < 6 then 162 + wOuter + i.val else 146 + i.val, by
      have := i.isLt
      rw [liNUB]; split <;> omega⟩ := by
  unfold liLegIdx
  rw [QRegister.compose_apply, liMX_apply]
  apply liU_eq
  dsimp only
  have h1 := liAddr_val i
  have h2 := i.isLt
  split_ifs at h1 ⊢ <;> omega

theorem liI6_apply (i : Fin 6) :
    liI6 rUB i = rUB ⟨162 + wOuter + i.val, by have := i.isLt; rw [liNUB]; omega⟩ := by
  unfold liI6 liLegMid
  simp only [QRegister.compose_apply]
  exact liU_eq rUB (by show 2 * 76 + (9 + wOuter + 1) + (0 + i.val) = 162 + wOuter + i.val; omega)

theorem liP14_apply (k : Fin 14) :
    liP14 rUB k = rUB ⟨168 + wOuter + k.val, by have := k.isLt; rw [liNUB]; omega⟩ := by
  unfold liP14 liLegMid
  simp only [QRegister.compose_apply]
  exact liU_eq rUB (by show 2 * 76 + (9 + wOuter + 1) + (6 + k.val) = 168 + wOuter + k.val; omega)

theorem liHi_apply (j : Fin 9) :
    liHi rUB j = rUB ⟨152 + j.val, by have := j.isLt; rw [liNUB]; omega⟩ := by
  unfold liHi
  rw [QRegister.compose_apply]
  exact liU_eq rUB (by show 2 * 76 + (0 + (0 + j.val)) = 152 + j.val; omega)

theorem liXo_apply (j : Fin 9) :
    (rUB.compose ((rOutUB wOuter 18).compose (rXoLoc wOuter))) j = liHi rUB j := by
  rw [liHi_apply]
  simp only [QRegister.compose_apply]
  exact liU_eq rUB (by show 2 * 76 + (0 + j.val) = 152 + j.val; omega)

theorem liSpinW_eq :
    liLegSpinW rUB = rUB ⟨186 + wOuter, by rw [liNUB]; omega⟩ := by
  unfold liLegSpinW liLegMid
  simp only [QRegister.compose_apply]
  exact liU_eq rUB (by show 2 * 76 + (9 + wOuter + 1) + (6 + 18 + 0) = 186 + wOuter; omega)

theorem liSigIn_eq :
    rUB.compose ((rMidUB wOuter 18).compose (rSigInLoc 18)) =
      QRegister.singleton (liLegSpinW rUB) := by
  refine liReg_ext fun i ↦ ?_
  rw [QRegister.singleton_apply, liSpinW_eq]
  simp only [QRegister.compose_apply]
  have hi : i.val = 0 := by have := i.isLt; omega
  exact liU_eq rUB (by
    show 2 * 76 + (9 + wOuter + 1) + (6 + 18 + i.val) = 186 + wOuter
    omega)


/-! ## The payload register and the address -/

theorem liR20 :
    (rUB.compose (rMidUB wOuter 18)).compose liSourcePayload20Loc =
      (liI6 rUB).concat (liP14 rUB) (liI6P14_disj rUB) := by
  refine liReg_ext fun i ↦ ?_
  refine Fin.addCases (m := 6) (n := 14)
    (motive := fun i ↦ ((rUB.compose (rMidUB wOuter 18)).compose liSourcePayload20Loc) i =
      (liI6 rUB).concat (liP14 rUB) (liI6P14_disj rUB) i) (fun j ↦ ?_) (fun k ↦ ?_) i
  · try dsimp only
    rw [QRegister.concat_apply_left, liI6_apply]
    simp only [QRegister.compose_apply]
    exact liU_eq rUB (by
      show 2 * 76 + (9 + wOuter + 1) + (0 + j.val) = 162 + wOuter + j.val
      omega)
  · try dsimp only
    rw [QRegister.concat_apply_right, liP14_apply]
    simp only [QRegister.compose_apply]
    exact liU_eq rUB (by
      show 2 * 76 + (9 + wOuter + 1) + (0 + (6 + k.val)) = 168 + wOuter + k.val
      omega)

theorem liIdx_lo (i : Fin 15) (hi6 : i.val < 6) : liLegIdx rUB i = liI6 rUB ⟨i.val, hi6⟩ := by
  rw [liIdx_apply, liI6_apply]
  exact liU_eq rUB (by dsimp only; rw [if_pos hi6])

theorem liIdx_hi (i : Fin 15) (h6 : 6 ≤ i.val) :
    liLegIdx rUB i = liHi rUB ⟨i.val - 6, by have := i.isLt; omega⟩ := by
  rw [liIdx_apply, liHi_apply]
  exact liU_eq rUB (by dsimp only; rw [if_neg (by omega)]; omega)

theorem liJ_val (β : BitAssignment N) :
    ((basisBits 15).symm fun i ↦ β (liLegIdx rUB i)).val =
      ((basisBits 6).symm fun i ↦ β (liI6 rUB i)).val +
        64 * ((basisBits 9).symm fun i ↦ β (liHi rUB i)).val := by
  generalize hlo : (basisBits 6).symm (fun i ↦ β (liI6 rUB i)) = lo
  generalize hhi : (basisBits 9).symm (fun i ↦ β (liHi rUB i)) = hi
  have elo : ∀ j, β (liI6 rUB j) = basisBits 6 lo j := fun j ↦ by
    rw [← hlo, Equiv.apply_symm_apply]
  have ehi : ∀ j, β (liHi rUB j) = basisBits 9 hi j := fun j ↦ by
    rw [← hhi, Equiv.apply_symm_apply]
  have hlo' : lo.val < 64 := lt_of_lt_of_le lo.isLt (by norm_num)
  have hhi' : hi.val < 512 := lt_of_lt_of_le hi.isLt (by norm_num)
  have hx : lo.val + 64 * hi.val < 2 ^ 15 := by norm_num; omega
  suffices hs : ((basisBits 15).symm fun i ↦ β (liLegIdx rUB i)) = ⟨_, hx⟩ by rw [hs]
  rw [Equiv.symm_apply_eq]
  funext i
  rw [basisBits_eq_div_mod]
  dsimp only
  rw [liBits_split _ _ hlo' hhi' i]
  by_cases hi6 : i.val < 6
  · rw [if_pos hi6, liIdx_lo rUB i hi6, elo, basisBits_eq_div_mod]
  · rw [if_neg hi6, liIdx_hi rUB i (by omega), ehi, basisBits_eq_div_mod]

theorem liAddrRow (β : BitAssignment N) :
    addrNum (liRowA (liLegIdx rUB)) β = ((basisBits 9).symm fun i ↦ β (liHi rUB i)).val := by
  rw [liRowA_addrNum, liJ_val]
  have h1 : ((basisBits 6).symm fun i ↦ β (liI6 rUB i)).val < 64 :=
    lt_of_lt_of_le (Fin.isLt _) (by norm_num)
  have h2 : ((basisBits 9).symm fun i ↦ β (liHi rUB i)).val < 512 :=
    lt_of_lt_of_le (Fin.isLt _) (by norm_num)
  omega

theorem liAddrCol (β : BitAssignment N) :
    addrNum (liColA (liLegIdx rUB)) β = ((basisBits 6).symm fun i ↦ β (liI6 rUB i)).val := by
  rw [liColA_addrNum, liJ_val]
  have h1 : ((basisBits 6).symm fun i ↦ β (liI6 rUB i)).val < 64 :=
    lt_of_lt_of_le (Fin.isLt _) (by norm_num)
  omega

end

section
variable {N sUb : ℕ} (rScrUb : QRegister sUb N) (h : 768 ≤ sUb)

theorem liS_apply (k : ℕ) :
    liLegS rScrUb h k = rScrUb ⟨k % 768, by omega⟩ := by
  unfold liLegS liSlot liLegScr
  rw [QRegister.compose_apply]
  exact liU_eq rScrUb (by show 0 + k % 768 = k % 768; omega)

theorem liS_ne (j k : ℕ) (hj : j < 768) (hk : k < 768) (hjk : j ≠ k) :
    liLegS rScrUb h j ≠ liLegS rScrUb h k := by
  rw [liS_apply, liS_apply]
  apply liU_ne
  dsimp only
  omega

theorem liS_mem (k : ℕ) : liLegS rScrUb h k ∈ rScrUb.image := by
  rw [liS_apply]
  exact (QRegister.mem_image _ _).2 ⟨_, rfl⟩

end

section
variable {N wOuter sUb : ℕ} (rUB : QRegister (nUB wOuter 18) N) (rScrUb : QRegister sUb N)
  (h : 768 ≤ sUb) (hDisj : rUB.DisjointWires rScrUb)

theorem liPl_left (j : Fin 29) :
    liLegPl rUB rScrUb h hDisj (Fin.castAdd 768 j) = liLegMX rUB (liMid34Qrom29 j) := by
  unfold liLegPl
  rw [QRegister.concat_apply_left, QRegister.compose_apply]

theorem liPl_right (k : Fin 768) :
    liLegPl rUB rScrUb h hDisj (Fin.natAdd 29 k) = rScrUb ⟨k.val, by omega⟩ := by
  unfold liLegPl
  rw [QRegister.concat_apply_right]
  unfold liLegScr
  rw [QRegister.compose_apply]
  exact liU_eq rScrUb (by show 0 + k.val = k.val; omega)

theorem liPl_pay (k : Fin 14) :
    liLegPl rUB rScrUb h hDisj (ldPay k) = liP14 rUB k := by
  have e : ldPay k = Fin.castAdd 768 (⟨15 + k.val, by omega⟩ : Fin 29) := Fin.ext rfl
  rw [e, liPl_left, liMX_apply, liP14_apply]
  apply liU_eq
  dsimp only
  have hq := liMid34Qrom29_val ⟨15 + k.val, by omega⟩
  dsimp only at hq
  have := k.isLt
  split_ifs at hq ⊢ <;> omega

theorem liPl_slot (k : ℕ) (hk : k < 712) :
    liLegPl rUB rScrUb h hDisj (ldSlot k) = liLegS rScrUb h k := by
  have e : ldSlot k = Fin.natAdd 29 (⟨k % 712, by omega⟩ : Fin 768) := Fin.ext rfl
  rw [e, liPl_right, liS_apply]
  exact liU_eq rScrUb (by dsimp only; omega)

theorem liPl_T : liLegPl rUB rScrUb h hDisj ldT = liLegS rScrUb h 712 := by
  have e : ldT = Fin.natAdd 29 (⟨712, by omega⟩ : Fin 768) := Fin.ext rfl
  rw [e, liPl_right, liS_apply]

/-! ## Disequalities and membership -/

theorem liPl_ne_spin (i : Fin 797) : liLegPl rUB rScrUb h hDisj i ≠ liLegSpinW rUB := by
  refine Fin.addCases (m := 29) (n := 768)
    (motive := fun i ↦ liLegPl rUB rScrUb h hDisj i ≠ liLegSpinW rUB) (fun j ↦ ?_) (fun k ↦ ?_) i
  · try dsimp only
    rw [liPl_left, liMX_apply, liSpinW_eq]
    apply liU_ne
    dsimp only
    have hq := liMid34Qrom29_val j
    have := j.isLt
    split_ifs at hq ⊢ <;> omega
  · try dsimp only
    rw [liPl_right, liSpinW_eq]
    exact fun e ↦ QRegister.disjoint_iff.1 hDisj _ _ e.symm

theorem liIdx_ne_spin (i : Fin 15) : liLegIdx rUB i ≠ liLegSpinW rUB := by
  rw [liIdx_apply, liSpinW_eq]
  apply liU_ne
  dsimp only
  have := i.isLt
  split_ifs <;> omega

include hDisj in
theorem liS_ne_spin (k : ℕ) : liLegS rScrUb h k ≠ liLegSpinW rUB := by
  rw [liS_apply, liSpinW_eq]
  exact fun e ↦ QRegister.disjoint_iff.1 hDisj _ _ e.symm

include hDisj in
theorem liIdx_ne_S (i : Fin 15) (k : ℕ) : liLegIdx rUB i ≠ liLegS rScrUb h k := by
  rw [liIdx_apply, liS_apply]
  exact QRegister.disjoint_iff.1 hDisj _ _

theorem liS_ne_pay (k : Fin 14) (j : ℕ) :
    liLegS rScrUb h j ≠ liLegPl rUB rScrUb h hDisj (ldPay k) := by
  rw [liPl_pay, liP14_apply, liS_apply]
  exact fun e ↦ QRegister.disjoint_iff.1 hDisj _ _ e.symm

theorem liIdx_ne_pay (i : Fin 15) (k : Fin 14) :
    liLegIdx rUB i ≠ liLegPl rUB rScrUb h hDisj (ldPay k) := by
  rw [liPl_pay, liP14_apply, liIdx_apply]
  apply liU_ne
  dsimp only
  have := i.isLt
  split_ifs <;> omega

theorem liPay_ne_hi (k : Fin 14) (j : Fin 9) :
    liLegPl rUB rScrUb h hDisj (ldPay k) ≠ liHi rUB j := by
  rw [liPl_pay, liP14_apply, liHi_apply]
  apply liU_ne
  dsimp only
  have := j.isLt
  omega

theorem liPay_ne_I6 (k : Fin 14) (j : Fin 6) :
    liLegPl rUB rScrUb h hDisj (ldPay k) ≠ liI6 rUB j := by
  rw [liPl_pay, liP14_apply, liI6_apply]
  apply liU_ne
  dsimp only
  have := j.isLt
  omega

theorem liSpin_ne_hi (j : Fin 9) : liLegSpinW rUB ≠ liHi rUB j := by
  rw [liSpinW_eq, liHi_apply]
  apply liU_ne
  dsimp only
  have := j.isLt
  omega

theorem liSpin_ne_I6 (j : Fin 6) : liLegSpinW rUB ≠ liI6 rUB j := by
  rw [liSpinW_eq, liI6_apply]
  apply liU_ne
  dsimp only
  have := j.isLt
  omega
end

end QC14.RouteA.Prep.Inner
