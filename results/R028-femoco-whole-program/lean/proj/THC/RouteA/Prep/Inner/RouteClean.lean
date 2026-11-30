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
Unit U6 phase 2: the Li inner route circuit realizes the conditional swap
`liInnerSwap` cleanly on `24 + 9` wires, and after placement on the mid register.
-/
module

public import THC.RouteA.Prep.Inner.RouteCirc
public import THC.RouteA.Prep.Route.Shift

/-!
# Li inner PREP, phase 2: clean realization of the route

A program is tracked by its action on clean basis states (`liRouteCR`): a unitary with the
`CleanRealizesSet` contract that sends `ket β` to `ket (f β)` and keeps the scratch set zero.
The eight multiplexers leave every wire below `12` alone and the six Fredkins only touch wires
`0..11`, so each level has the form `β ↦ liCS (Q β) β` for a control bit `Q β`.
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

local instance (priority := 1000000) instNeZeroTwoPowInnerRoute (k : ℕ) : NeZero (2 ^ k) :=
  ⟨(Nat.two_pow_pos k).ne'⟩

/-- Side conditions on concrete wires. -/
macro "li_w" : tactic => `(tactic| first
  | decide
  | omega
  | (simp only [ne_eq, Fin.ext_iff, Fin.val_mk]; omega)
  | (simp [Fin.ext_iff]; omega)
  | simp [Fin.ext_iff])

/-! ## Basis-state semantics of clean programs -/

/-- `P` realizes a unitary with the clean-set contract on `S` that maps clean `ket β` to
`ket (f β)`, and `f` keeps `S` zero. -/
def liRouteCR {Var : Type} [Fintype Var] [DecidableEq Var] {N : ℕ} (v : Var)
    (S : Finset (Wire N)) (P : DynamicCircuit Var N)
    (f : BitAssignment N → BitAssignment N) : Prop :=
  ∃ U : Unitary (2 ^ N), CleanRealizesSet v S U P ∧
    (∀ β : BitAssignment N, (∀ w ∈ S, β w = 0) → U.1.mulVec (ket β) = ket (f β)) ∧
    (∀ β : BitAssignment N, (∀ w ∈ S, β w = 0) → ∀ w ∈ S, f β w = 0)

theorem liRouteCR_congr {Var : Type} [Fintype Var] [DecidableEq Var] {N : ℕ} {v : Var}
    {S : Finset (Wire N)} {P : DynamicCircuit Var N} {f g : BitAssignment N → BitAssignment N}
    (h : liRouteCR v S P f) (hfg : ∀ β : BitAssignment N, (∀ w ∈ S, β w = 0) → f β = g β) :
    liRouteCR v S P g := by
  obtain ⟨U, hU, hm, hz⟩ := h
  refine ⟨U, hU, fun β hβ ↦ ?_, fun β hβ w hw ↦ ?_⟩
  · rw [hm β hβ, hfg β hβ]
  · rw [← hfg β hβ]
    exact hz β hβ w hw

theorem liRouteCR_seq {Var : Type} [Fintype Var] [DecidableEq Var] {N : ℕ} {v : Var}
    {S : Finset (Wire N)} {P₁ P₂ : DynamicCircuit Var N}
    {f₁ f₂ : BitAssignment N → BitAssignment N}
    (h₁ : liRouteCR v S P₁ f₁) (h₂ : liRouteCR v S P₂ f₂) :
    liRouteCR v S (.seq P₁ P₂) (fun β ↦ f₂ (f₁ β)) := by
  obtain ⟨U₁, hU₁, hm₁, hz₁⟩ := h₁
  obtain ⟨U₂, hU₂, hm₂, hz₂⟩ := h₂
  refine ⟨U₂ * U₁, hU₁.seq hU₂, fun β hβ ↦ ?_, fun β hβ ↦ hz₂ _ (hz₁ β hβ)⟩
  simp only [Submonoid.coe_mul, ← Matrix.mulVec_mulVec]
  rw [hm₁ β hβ, hm₂ _ (hz₁ β hβ)]

theorem liRouteCR_cnot {Var : Type} [Fintype Var] [DecidableEq Var] {N : ℕ} (v : Var)
    (S : Finset (Wire N)) (c t : Wire N) (h : c ≠ t) (ht : t ∉ S) :
    liRouteCR v S (.circuit (Circuit.CNOT c t h))
      (fun β ↦ Function.update β t (β t + β c)) := by
  have hz : ∀ β : BitAssignment N, (∀ w ∈ S, β w = 0) → ∀ w ∈ S,
      Function.update β t (β t + β c) w = 0 := by
    intro β hβ w hw
    rw [Function.update_of_ne (by rintro rfl; exact ht hw)]
    exact hβ w hw
  refine ⟨_, CleanRealizesSet.ofCircuit v S _ (by first | simp [Circuit.CNOT] | rfl) ?_,
    fun β _ ↦ ket_CNOT c t h β, hz⟩
  intro β hβ
  rw [ket_CNOT, zeroProjOn_mulVec_ket, if_pos (hz β hβ)]

theorem liRouteCR_x {Var : Type} [Fintype Var] [DecidableEq Var] {N : ℕ} (v : Var)
    (S : Finset (Wire N)) (q : Wire N) (hq : q ∉ S) :
    liRouteCR v S (.circuit (Circuit.X q)) (fun β ↦ Function.update β q (β q + 1)) := by
  have hz : ∀ β : BitAssignment N, (∀ w ∈ S, β w = 0) → ∀ w ∈ S,
      Function.update β q (β q + 1) w = 0 := by
    intro β hβ w hw
    rw [Function.update_of_ne (by rintro rfl; exact hq hw)]
    exact hβ w hw
  refine ⟨_, CleanRealizesSet.ofCircuit v S _ (by first | simp [Circuit.X] | rfl) ?_,
    fun β _ ↦ ket_X q β, hz⟩
  intro β hβ
  rw [ket_X, zeroProjOn_mulVec_ket, if_pos (hz β hβ)]

theorem liRouteCR_and {Var : Type} [Fintype Var] [DecidableEq Var] {N : ℕ} {v : Var}
    {S S' : Finset (Wire N)} (c₁ c₂ anc : Wire N) (h₁₂ : c₁ ≠ c₂) (h₁a : c₁ ≠ anc)
    (h₂a : c₂ ≠ anc) (hAnc : anc ∈ S) (hc₁ : c₁ ∉ S) (hc₂ : c₂ ∉ S) (hS' : S.erase anc = S')
    {body : DynamicCircuit Var N} {f : BitAssignment N → BitAssignment N}
    (h : liRouteCR v S' body f)
    (hf₁ : ∀ β, f β c₁ = β c₁) (hf₂ : ∀ β, f β c₂ = β c₂) (hfa : ∀ β, f β anc = β anc) :
    liRouteCR v S (andSandwichDyn v c₁ c₂ anc h₁₂ h₁a h₂a body)
      (fun β ↦ Function.update (f (Function.update β anc (β anc + β c₁ * β c₂))) anc
        (β anc)) := by
  subst hS'
  obtain ⟨U, hU, hm, hz⟩ := h
  have h1 : ∀ β : BitAssignment N, (∀ w ∈ S, β w = 0) →
      ∀ w ∈ S.erase anc, Function.update β anc (β anc + β c₁ * β c₂) w = 0 := by
    intro β hβ w hw
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hw)]
    exact hβ w (Finset.mem_of_mem_erase hw)
  have key : ∀ β : BitAssignment N, (∀ w ∈ S, β w = 0) →
      ((Circuit.TOFF c₁ c₂ anc h₁₂ h₁a h₂a).eval * U *
          (Circuit.TOFF c₁ c₂ anc h₁₂ h₁a h₂a).eval).1.mulVec (ket β) =
        ket (Function.update (f (Function.update β anc (β anc + β c₁ * β c₂))) anc
          (β anc)) := by
    intro β hβ
    simp only [Submonoid.coe_mul, ← Matrix.mulVec_mulVec]
    rw [ket_TOFF, hm _ (h1 β hβ), ket_TOFF, hf₁, hf₂, hfa, Function.update_of_ne h₁a,
      Function.update_of_ne h₂a, Function.update_self, CharTwo.add_cancel_right]
  refine ⟨_, CleanRealizesSet.andSandwich h₁₂ h₁a h₂a hAnc hc₁ hc₂ hU ?_, key, ?_⟩
  · intro β hβ
    dsimp only
    rw [key β hβ, singleton_projector_zero_mulVec_ket, Function.update_self,
      if_pos (hβ anc hAnc)]
  · intro β hβ w hw
    dsimp only
    by_cases hwa : w = anc
    · rw [hwa, Function.update_self]
      exact hβ anc hAnc
    · rw [Function.update_of_ne hwa]
      exact hz _ (h1 β hβ) w (Finset.mem_erase.mpr ⟨hwa, hw⟩)

/-! ## Scratch sets `{w | k ≤ w}` on `24 + 9` wires -/

/-- Wires `k, k + 1, ..., 32`. -/
def liScr (k : ℕ) : Finset (Wire (24 + 9)) := Finset.univ.filter (fun w ↦ k ≤ w.val)

theorem liScr_mem {k : ℕ} {w : Wire (24 + 9)} : w ∈ liScr k ↔ k ≤ w.val := by
  simp [liScr]

theorem liScr_mem_of {k : ℕ} (w : Wire (24 + 9)) (h : k ≤ w.val) : w ∈ liScr k :=
  liScr_mem.mpr h

theorem liScr_not_mem {k : ℕ} (w : Wire (24 + 9)) (h : w.val < k) : w ∉ liScr k := by
  rw [liScr_mem]
  omega

theorem liScr_erase (k : ℕ) (hk : k < 24 + 9) :
    (liScr k).erase ⟨k, hk⟩ = liScr (k + 1) := by
  ext w
  simp only [Finset.mem_erase, liScr_mem, ne_eq, Fin.ext_iff, Fin.val_mk]
  first | omega | (constructor <;> intro h <;> omega)

theorem liScr24_image (h : 24 + 9 ≤ 24 + 9) : (QRegister.block 24 9 h).image = liScr 24 := by
  ext w
  rw [QRegister.mem_image, liScr_mem]
  constructor
  · rintro ⟨i, rfl⟩
    rw [QRegister.block_apply_val]
    omega
  · intro hw
    refine ⟨⟨w.val - 24, by omega⟩, Fin.ext ?_⟩
    rw [QRegister.block_apply_val]
    simp only [Fin.val_mk]
    omega

/-! ## The conditional swap of wires `0..5` and `6..11` -/

/-- Fredkin on `(i, 6 + i)` controlled by the bit `c`. -/
def liFredF (i : ℕ) (hi : i < 6) (c : ZMod 2) (β : BitAssignment (24 + 9)) :
    BitAssignment (24 + 9) :=
  Function.update
    (Function.update β ⟨i, by omega⟩
      (β ⟨i, by omega⟩ + c * (β ⟨i, by omega⟩ + β ⟨6 + i, by omega⟩)))
    ⟨6 + i, by omega⟩ (β ⟨6 + i, by omega⟩ + c * (β ⟨i, by omega⟩ + β ⟨6 + i, by omega⟩))

/-- The six Fredkins with one control bit `c`. -/
def liCS (c : ZMod 2) (β : BitAssignment (24 + 9)) : BitAssignment (24 + 9) :=
  liFredF 5 (by omega) c (liFredF 4 (by omega) c (liFredF 3 (by omega) c
    (liFredF 2 (by omega) c (liFredF 1 (by omega) c (liFredF 0 (by omega) c β)))))

theorem liFredF_ge {w : Wire (24 + 9)} (hw : 12 ≤ w.val) (i : ℕ) (hi : i < 6) (c : ZMod 2)
    (β : BitAssignment (24 + 9)) : liFredF i hi c β w = β w := by
  have h1 : w ≠ ⟨i, by omega⟩ := by li_w
  have h2 : w ≠ ⟨6 + i, by omega⟩ := by li_w
  simp only [liFredF, Function.update_of_ne h1, Function.update_of_ne h2]

theorem liFredF_upd {d : Wire (24 + 9)} (hd : 12 ≤ d.val) (x : ZMod 2) (i : ℕ) (hi : i < 6)
    (c : ZMod 2) (β : BitAssignment (24 + 9)) :
    liFredF i hi c (Function.update β d x) = Function.update (liFredF i hi c β) d x := by
  have h1 : (⟨i, by omega⟩ : Wire (24 + 9)) ≠ d := by li_w
  have h2 : (⟨6 + i, by omega⟩ : Wire (24 + 9)) ≠ d := by li_w
  simp only [liFredF, Function.update_of_ne h1, Function.update_of_ne h2]
  rw [Function.update_comm (Ne.symm h1), Function.update_comm (Ne.symm h2)]

theorem liFredF_zero (i : ℕ) (hi : i < 6) (β : BitAssignment (24 + 9)) :
    liFredF i hi 0 β = β := by
  simp only [liFredF, zero_mul, add_zero, Function.update_eq_self]

theorem liCS_ge {w : Wire (24 + 9)} (hw : 12 ≤ w.val) (c : ZMod 2)
    (β : BitAssignment (24 + 9)) : liCS c β w = β w := by
  simp only [liCS, liFredF_ge hw]

theorem liCS_upd {d : Wire (24 + 9)} (hd : 12 ≤ d.val) (c : ZMod 2)
    (β : BitAssignment (24 + 9)) (x : ZMod 2) :
    liCS c (Function.update β d x) = Function.update (liCS c β) d x := by
  simp only [liCS, liFredF_upd hd]

theorem liCS_zero (β : BitAssignment (24 + 9)) : liCS 0 β = β := by
  simp only [liCS, liFredF_zero]

theorem liZ2_lo (a b : ZMod 2) : a + 1 * (a + b) = b := by revert a b; decide
theorem liZ2_hi (a b : ZMod 2) : b + 1 * (a + b) = a := by revert a b; decide
theorem liZ2_lo' (a b : ZMod 2) : a + (a + b) = b := by revert a b; decide
theorem liZ2_hi' (a b : ZMod 2) : b + (a + b) = a := by revert a b; decide

theorem liCS_one_lo (n : ℕ) (hn : n < 6) (β : BitAssignment (24 + 9)) :
    liCS 1 β ⟨n, by omega⟩ = β ⟨n + 6, by omega⟩ := by
  interval_cases n <;>
    first
    | (simp +decide only [liCS, liFredF, Function.update_apply, Fin.mk.injEq, liZ2_lo, liZ2_hi,
        liZ2_lo', liZ2_hi', one_mul, ↓reduceIte, Nat.reduceAdd]; done)
    | (simp +decide [liCS, liFredF, Function.update_apply, liZ2_lo, liZ2_hi, liZ2_lo',
        liZ2_hi']; done)

theorem liCS_one_hi (n : ℕ) (hn : n < 6) (β : BitAssignment (24 + 9)) :
    liCS 1 β ⟨6 + n, by omega⟩ = β ⟨n, by omega⟩ := by
  interval_cases n <;>
    first
    | (simp +decide only [liCS, liFredF, Function.update_apply, Fin.mk.injEq, liZ2_lo, liZ2_hi,
        liZ2_lo', liZ2_hi', one_mul, ↓reduceIte, Nat.reduceAdd]; done)
    | (simp +decide [liCS, liFredF, Function.update_apply, liZ2_lo, liZ2_hi, liZ2_lo',
        liZ2_hi']; done)

/-! ## Levels of the form `β ↦ liCS (Q β) β` -/

theorem liRouteCR_congrQ {Var : Type} [Fintype Var] [DecidableEq Var] {v : Var}
    {S : Finset (Wire (24 + 9))} {P : DynamicCircuit Var (24 + 9)}
    {Q₁ Q₂ : BitAssignment (24 + 9) → ZMod 2}
    (h : liRouteCR v S P (fun β ↦ liCS (Q₁ β) β))
    (hQ : ∀ β : BitAssignment (24 + 9), (∀ w ∈ S, β w = 0) → Q₁ β = Q₂ β) :
    liRouteCR v S P (fun β ↦ liCS (Q₂ β) β) :=
  liRouteCR_congr h (fun β hβ ↦ by rw [hQ β hβ])

theorem liLvl_cnot {Var : Type} [Fintype Var] [DecidableEq Var] (v : Var)
    {S : Finset (Wire (24 + 9))} (c t : Wire (24 + 9)) (hct : c ≠ t) (hc : 12 ≤ c.val)
    (ht : 12 ≤ t.val) (htS : t ∉ S) {P : DynamicCircuit Var (24 + 9)}
    {Q : BitAssignment (24 + 9) → ZMod 2}
    (h : liRouteCR v S P (fun β ↦ liCS (Q β) β)) :
    liRouteCR v S (conjCNOTDyn c t hct P)
      (fun β ↦ liCS (Q (Function.update β t (β t + β c))) β) := by
  have h1 := liRouteCR_cnot v S c t hct htS
  refine liRouteCR_congr (liRouteCR_seq h1 (liRouteCR_seq h h1)) ?_
  intro β _
  funext w
  by_cases hw : w = t
  · rw [hw]
    simp only [Function.update_self, liCS_ge ht, liCS_ge hc, Function.update_of_ne hct,
      CharTwo.add_cancel_right]
  · simp only [Function.update_of_ne hw, liCS_upd ht]

theorem liLvl_x {Var : Type} [Fintype Var] [DecidableEq Var] (v : Var)
    {S : Finset (Wire (24 + 9))} (q : ℕ) (hq : q < 24 + 9) (h12 : 12 ≤ q)
    (hqS : (⟨q, hq⟩ : Wire (24 + 9)) ∉ S) {P : DynamicCircuit Var (24 + 9)}
    {Q : BitAssignment (24 + 9) → ZMod 2}
    (h : liRouteCR v S P (fun β ↦ liCS (Q β) β)) :
    liRouteCR v S (conjXBlock q hq P)
      (fun β ↦ liCS (Q (Function.update β ⟨q, hq⟩ (β ⟨q, hq⟩ + 1))) β) := by
  have h1 := liRouteCR_x v S ⟨q, hq⟩ hqS
  refine liRouteCR_congr (liRouteCR_seq h1 (liRouteCR_seq h h1)) ?_
  intro β _
  funext w
  by_cases hw : w = ⟨q, hq⟩
  · rw [hw]
    simp only [Function.update_self, liCS_ge (w := ⟨q, hq⟩) h12, CharTwo.add_cancel_right]
  · simp only [Function.update_of_ne hw, liCS_upd (d := ⟨q, hq⟩) h12]

theorem liLvl_and {Var : Type} [Fintype Var] [DecidableEq Var] (v : Var)
    {S S' : Finset (Wire (24 + 9))} (c₁ c₂ anc : Wire (24 + 9)) (h₁₂ : c₁ ≠ c₂)
    (h₁a : c₁ ≠ anc) (h₂a : c₂ ≠ anc) (hAnc : anc ∈ S) (hc₁ : c₁ ∉ S) (hc₂ : c₂ ∉ S)
    (h1 : 12 ≤ c₁.val) (h2 : 12 ≤ c₂.val) (ha : 12 ≤ anc.val) (hS' : S.erase anc = S')
    {P : DynamicCircuit Var (24 + 9)} {Q : BitAssignment (24 + 9) → ZMod 2}
    (h : liRouteCR v S' P (fun β ↦ liCS (Q β) β)) :
    liRouteCR v S (andSandwichDyn v c₁ c₂ anc h₁₂ h₁a h₂a P)
      (fun β ↦ liCS (Q (Function.update β anc (β anc + β c₁ * β c₂))) β) := by
  refine liRouteCR_congr (liRouteCR_and c₁ c₂ anc h₁₂ h₁a h₂a hAnc hc₁ hc₂ hS' h
    (fun β ↦ liCS_ge h1 _ _) (fun β ↦ liCS_ge h2 _ _) (fun β ↦ liCS_ge ha _ _)) ?_
  intro β _
  funext w
  by_cases hw : w = anc
  · rw [hw]
    simp only [Function.update_self, liCS_ge ha]
  · simp only [Function.update_of_ne hw, liCS_upd ha]

/-- The state seen by the body of one multiplexer: `y ← y + x`, `out ← out + s y`,
`out ← out + x`. -/
def liMuxSt (s x y out : Wire (24 + 9)) (β : BitAssignment (24 + 9)) :
    BitAssignment (24 + 9) :=
  let β₁ := Function.update β y (β y + β x)
  let β₂ := Function.update β₁ out (β₁ out + β₁ s * β₁ y)
  Function.update β₂ out (β₂ out + β₂ x)

theorem liMuxSt_apply (s x y out : Wire (24 + 9)) (hsy : s ≠ y) (hso : s ≠ out)
    (hxy : x ≠ y) (hxo : x ≠ out) (hyo : y ≠ out) (β : BitAssignment (24 + 9))
    (w : Wire (24 + 9)) :
    liMuxSt s x y out β w =
      if w = out then β out + β s * (β y + β x) + β x
      else if w = y then β y + β x else β w := by
  simp only [liMuxSt]
  by_cases hwo : w = out
  · rw [hwo, if_pos rfl]
    simp only [Function.update_self, Function.update_of_ne hxo, Function.update_of_ne hxy,
      Function.update_of_ne hsy, Function.update_of_ne (Ne.symm hyo)]
  · rw [if_neg hwo]
    by_cases hwy : w = y
    · rw [hwy, if_pos rfl]
      simp only [Function.update_self, Function.update_of_ne hyo]
    · rw [if_neg hwy]
      simp only [Function.update_of_ne hwo, Function.update_of_ne hwy]

theorem liAndSand_eq {Var : Type} {n : ℕ} (v : Var) (c₁ c₂ anc : ℕ) (hc₁ : c₁ < anc)
    (hc₂ : c₂ < anc) (hanc : anc < n) (h₁₂ : c₁ ≠ c₂) (mid : DynamicCircuit Var n) :
    andSandBlock v c₁ c₂ anc hc₁ hc₂ hanc h₁₂ mid =
      andSandwichDyn v ⟨c₁, by omega⟩ ⟨c₂, by omega⟩ ⟨anc, hanc⟩ (Fin.ne_of_val_ne h₁₂)
        (Fin.ne_of_val_ne (show c₁ ≠ anc by omega)) (Fin.ne_of_val_ne (show c₂ ≠ anc by omega))
        mid := rfl

set_option maxHeartbeats 800000 in
theorem liLvl_mux {Var : Type} [Fintype Var] [DecidableEq Var] (v : Var) (s x y out : ℕ)
    (hs : s < out) (hy : y < out) (hout : out < 24 + 9) (hsy : s ≠ y) (hx : x < 24 + 9)
    (hxy : x ≠ y) (hxo : x ≠ out) (h12s : 12 ≤ s) (h12x : 12 ≤ x) (h12y : 12 ≤ y)
    {P : DynamicCircuit Var (24 + 9)} {Q : BitAssignment (24 + 9) → ZMod 2}
    (h : liRouteCR v (liScr (out + 1)) P (fun β ↦ liCS (Q β) β)) :
    liRouteCR v (liScr out) (liMuxDyn v s x y out hs hy hout hsy hx hxy hxo P)
      (fun β ↦ liCS (Q (liMuxSt ⟨s, by omega⟩ ⟨x, hx⟩ ⟨y, by omega⟩ ⟨out, hout⟩ β)) β) := by
  rw [liMuxDyn, liAndSand_eq]
  have h12o : 12 ≤ out := by omega
  have hi := liLvl_cnot v (S := liScr (out + 1)) ⟨x, hx⟩ ⟨out, hout⟩
    (Fin.ne_of_val_ne hxo) h12x h12o (liScr_not_mem _ (Nat.lt_succ_self out)) h
  have ha := liLvl_and v (S := liScr out) (S' := liScr (out + 1)) ⟨s, by omega⟩ ⟨y, by omega⟩
    ⟨out, hout⟩ (Fin.ne_of_val_ne hsy) (Fin.ne_of_val_ne (by omega : s ≠ out))
    (Fin.ne_of_val_ne (by omega : y ≠ out)) (liScr_mem_of _ (Nat.le_refl out))
    (liScr_not_mem _ hs) (liScr_not_mem _ hy) h12s h12y h12o
    (liScr_erase out hout) hi
  have hc := liLvl_cnot v (S := liScr out) ⟨x, hx⟩ ⟨y, by omega⟩ (Fin.ne_of_val_ne hxy) h12x
    h12y (liScr_not_mem _ hy) ha
  refine liRouteCR_congrQ hc ?_
  intro β _
  simp only [liMuxSt]

/-! ## Fredkins and the swap block -/

theorem liFred_cr {Var : Type} [Fintype Var] [DecidableEq Var] (v : Var) (i : ℕ) (hi : i < 6) :
    liRouteCR v (liScr 32) (liFredkinDyn v i hi)
      (fun β ↦ liFredF i hi (β ⟨31, by omega⟩) β) := by
  have hij : (⟨i, by omega⟩ : Wire (24 + 9)) ≠ ⟨6 + i, by omega⟩ := by li_w
  have hia : (⟨i, by omega⟩ : Wire (24 + 9)) ≠ ⟨32, by omega⟩ := by li_w
  have hig : (⟨i, by omega⟩ : Wire (24 + 9)) ≠ ⟨31, by omega⟩ := by li_w
  have hja : (⟨6 + i, by omega⟩ : Wire (24 + 9)) ≠ ⟨32, by omega⟩ := by li_w
  have hjg : (⟨6 + i, by omega⟩ : Wire (24 + 9)) ≠ ⟨31, by omega⟩ := by li_w
  have hga : (⟨31, by omega⟩ : Wire (24 + 9)) ≠ ⟨32, by omega⟩ := by li_w
  have hb := liRouteCR_cnot v (liScr 33) ⟨32, by omega⟩ ⟨6 + i, by omega⟩ (Ne.symm hja)
    (liScr_not_mem _ (by li_w))
  have ha := liRouteCR_and (S := liScr 32) (S' := liScr 33) ⟨31, by omega⟩ ⟨i, by omega⟩
    ⟨32, by omega⟩ (Ne.symm hig) hga hia (liScr_mem_of _ (by li_w))
    (liScr_not_mem _ (by li_w)) (liScr_not_mem _ (by li_w)) (liScr_erase 32 (by omega)) hb
    (fun β ↦ Function.update_of_ne (Ne.symm hjg) _ β)
    (fun β ↦ Function.update_of_ne hij _ β)
    (fun β ↦ Function.update_of_ne (Ne.symm hja) _ β)
  have hc := liRouteCR_cnot v (liScr 32) ⟨6 + i, by omega⟩ ⟨i, by omega⟩ (Ne.symm hij)
    (liScr_not_mem _ (by li_w))
  refine liRouteCR_congr (liRouteCR_seq hc (liRouteCR_seq ha hc)) ?_
  intro β hβ
  have h32 : β ⟨32, by omega⟩ = 0 := hβ _ (liScr_mem_of _ (by li_w))
  have h2 : (2 : ZMod 2) = 0 := by decide
  funext w
  by_cases hwi : w = ⟨i, by omega⟩
  · rw [hwi]
    simp only [liFredF, Function.update_self, Function.update_of_ne hij,
      Function.update_of_ne hia, Function.update_of_ne hig, Function.update_of_ne hja,
      Function.update_of_ne hjg, Function.update_of_ne hga, Function.update_of_ne (Ne.symm hij),
      Function.update_of_ne (Ne.symm hia), Function.update_of_ne (Ne.symm hig),
      Function.update_of_ne (Ne.symm hja), Function.update_of_ne (Ne.symm hjg),
      Function.update_of_ne (Ne.symm hga)]
    linear_combination h32 + β ⟨6 + i, by omega⟩ * h2
  by_cases hwj : w = ⟨6 + i, by omega⟩
  · rw [hwj]
    simp only [liFredF, Function.update_self, Function.update_of_ne hij,
      Function.update_of_ne hia, Function.update_of_ne hig, Function.update_of_ne hja,
      Function.update_of_ne hjg, Function.update_of_ne hga, Function.update_of_ne (Ne.symm hij),
      Function.update_of_ne (Ne.symm hia), Function.update_of_ne (Ne.symm hig),
      Function.update_of_ne (Ne.symm hja), Function.update_of_ne (Ne.symm hjg),
      Function.update_of_ne (Ne.symm hga)]
    linear_combination h32
  by_cases hwa : w = ⟨32, by omega⟩
  · rw [hwa]
    simp only [liFredF, Function.update_self, Function.update_of_ne hij,
      Function.update_of_ne hia, Function.update_of_ne hig, Function.update_of_ne hja,
      Function.update_of_ne hjg, Function.update_of_ne hga, Function.update_of_ne (Ne.symm hij),
      Function.update_of_ne (Ne.symm hia), Function.update_of_ne (Ne.symm hig),
      Function.update_of_ne (Ne.symm hja), Function.update_of_ne (Ne.symm hjg),
      Function.update_of_ne (Ne.symm hga)]
  · simp only [liFredF, Function.update_of_ne hwi, Function.update_of_ne hwj,
      Function.update_of_ne hwa]

theorem liFred_step {Var : Type} [Fintype Var] [DecidableEq Var] (v : Var) (i : ℕ)
    (hi : i < 6) {P : DynamicCircuit Var (24 + 9)}
    (g : ZMod 2 → BitAssignment (24 + 9) → BitAssignment (24 + 9))
    (h : liRouteCR v (liScr 32) P (fun β ↦ g (β ⟨31, by omega⟩) β)) :
    liRouteCR v (liScr 32) (.seq (liFredkinDyn v i hi) P)
      (fun β ↦ g (β ⟨31, by omega⟩) (liFredF i hi (β ⟨31, by omega⟩) β)) := by
  refine liRouteCR_congr (liRouteCR_seq (liFred_cr v i hi) h) ?_
  intro β _
  rw [liFredF_ge (w := ⟨31, by omega⟩) (by li_w)]

theorem liSwaps_cr {Var : Type} [Fintype Var] [DecidableEq Var] (v : Var) :
    liRouteCR v (liScr 32) (liInnerSwapsDyn v)
      (fun β ↦ liCS (Function.update β ⟨31, by omega⟩ (β ⟨31, by omega⟩ + 1) ⟨31, by omega⟩)
        β) := by
  have H5 := liFred_cr v 5 (by omega)
  have H4 := liFred_step v 4 (by omega) (fun c β ↦ liFredF 5 (by omega) c β) H5
  have H3 := liFred_step v 3 (by omega)
    (fun c β ↦ liFredF 5 (by omega) c (liFredF 4 (by omega) c β)) H4
  have H2 := liFred_step v 2 (by omega)
    (fun c β ↦ liFredF 5 (by omega) c (liFredF 4 (by omega) c (liFredF 3 (by omega) c β))) H3
  have H1 := liFred_step v 1 (by omega)
    (fun c β ↦ liFredF 5 (by omega) c (liFredF 4 (by omega) c (liFredF 3 (by omega) c
      (liFredF 2 (by omega) c β)))) H2
  have H0 := liFred_step v 0 (by omega)
    (fun c β ↦ liFredF 5 (by omega) c (liFredF 4 (by omega) c (liFredF 3 (by omega) c
      (liFredF 2 (by omega) c (liFredF 1 (by omega) c β))))) H1
  have Hc : liRouteCR v (liScr 32)
      (.seq (liFredkinDyn v 0 (by omega)) <| .seq (liFredkinDyn v 1 (by omega)) <|
        .seq (liFredkinDyn v 2 (by omega)) <| .seq (liFredkinDyn v 3 (by omega)) <|
        .seq (liFredkinDyn v 4 (by omega)) (liFredkinDyn v 5 (by omega)))
      (fun β ↦ liCS (β ⟨31, by omega⟩) β) := H0
  exact liLvl_x v (S := liScr 32) 31 (by omega) (by omega) (liScr_not_mem _ (by li_w))
    (Q := fun β ↦ β ⟨31, by omega⟩) Hc

/-! ## The keep selector and the whole route -/

/-- The keep bit `liKeepSel8` read from wires `12..19` and `20..23`. -/
def liKeepTop (β : BitAssignment (24 + 9)) : ZMod 2 :=
  liKeepSel8 (fun i ↦ β ⟨12 + i.val, by omega⟩) (fun j ↦ β ⟨20 + j.val, by omega⟩)

theorem liKeepTop_eq (β : BitAssignment (24 + 9)) :
    liKeepTop β =
      liMux2 (β ⟨23, by omega⟩)
        (liMux2 (β ⟨22, by omega⟩)
          (liMux2 (β ⟨21, by omega⟩) (β ⟨12, by omega⟩) (β ⟨17, by omega⟩))
          (liMux2 (β ⟨20, by omega⟩)
            (liMux2 (β ⟨21, by omega⟩) (β ⟨16, by omega⟩) (β ⟨13, by omega⟩))
            (liMux2 (β ⟨21, by omega⟩) (β ⟨18, by omega⟩) (β ⟨14, by omega⟩))))
        (liMux2 (β ⟨22, by omega⟩)
          (liMux2 (β ⟨21, by omega⟩) (β ⟨15, by omega⟩) (β ⟨19, by omega⟩)) 0) := by
  rfl

theorem liRouteLoc_cr {Var : Type} [Fintype Var] [DecidableEq Var] (v : Var) :
    liRouteCR v (liScr 24) (liInnerRouteLoc v) (fun β ↦ liCS (1 + liKeepTop β) β) := by
  have h0 := liSwaps_cr v
  have h1 := liLvl_mux v 23 29 30 31 (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) h0
  have h2 := liLvl_and v (S := liScr 30) (S' := liScr (30 + 1)) ⟨22, by omega⟩ ⟨28, by omega⟩
    ⟨30, by omega⟩ (by li_w) (by li_w) (by li_w) (liScr_mem_of _ (by li_w))
    (liScr_not_mem _ (by li_w)) (liScr_not_mem _ (by li_w)) (by li_w) (by li_w) (by li_w)
    (liScr_erase 30 (by omega)) h1
  have h3 := liLvl_x v (S := liScr 30) 22 (by omega) (by omega) (liScr_not_mem _ (by li_w)) h2
  have h4 := liLvl_mux v 22 24 27 29 (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) h3
  have h5 := liLvl_mux v 21 15 19 28 (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) h4
  have h6 := liLvl_mux v 20 25 26 27 (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) h5
  have h7 := liLvl_mux v 21 18 14 26 (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) h6
  have h8 := liLvl_mux v 21 16 13 25 (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) h7
  have h9 := liLvl_mux v 21 12 17 24 (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) h8
  refine liRouteCR_congrQ h9 ?_
  intro β hβ
  have z : ∀ (k : ℕ) (hk : k < 24 + 9), 24 ≤ k → β ⟨k, hk⟩ = 0 :=
    fun k hk h ↦ hβ _ (liScr_mem_of _ h)
  have z24 := z 24 (by omega) (by omega)
  have z25 := z 25 (by omega) (by omega)
  have z26 := z 26 (by omega) (by omega)
  have z27 := z 27 (by omega) (by omega)
  have z28 := z 28 (by omega) (by omega)
  have z29 := z 29 (by omega) (by omega)
  have z30 := z 30 (by omega) (by omega)
  have z31 := z 31 (by omega) (by omega)
  rw [liKeepTop_eq]
  simp +decide only [liMuxSt, Function.update_apply, Fin.mk.injEq, ↓reduceIte, liMux2,
    z24, z25, z26, z27, z28, z29, z30, z31]
  ring

theorem liInnerRouteLoc_clean {Var : Type} [Fintype Var] [DecidableEq Var] (v : Var) :
    CleanDyn.CleanRealizes v (QRegister.block 0 24 (by decide)) (QRegister.block 24 9 (by decide))
      liInnerSwap (liInnerRouteLoc v) := by
  refine (Solution.SelectSwapQROM.cleanRealizes_iff_set v _ _ _ _).mpr ?_
  rw [liScr24_image]
  obtain ⟨U, hU, hm, -⟩ := liRouteLoc_cr v
  refine hU.congr_unitary ?_
  intro β hβ
  have h0 : 0 + 24 ≤ 24 + 9 := by omega
  have hg : ∀ (j : ℕ) (hj : j < 24),
      β ((QRegister.block 0 24 h0) ⟨j, hj⟩) = β ⟨j, by omega⟩ := by
    intro j hj
    exact congrArg β (Fin.ext (by rw [QRegister.block_apply_val]; simp))
  have hK : liSwap8 (liInnerKeepOf (fun i ↦ β ((QRegister.block 0 24 h0) i)))
      (liInnerPktOf (fun i ↦ β ((QRegister.block 0 24 h0) i))) = 1 + liKeepTop β := by
    simp only [liSwap8, liInnerKeepOf, liInnerPktOf, Equiv.apply_symm_apply, hg]
    rfl
  have hfun : liCS (1 + liKeepTop β) β = fun w ↦ if hw : w.val < 24 then
      liSwap24Bits (fun i ↦ β ((QRegister.block 0 24 h0) i)) ⟨w.val, hw⟩ else β w := by
    funext w
    obtain ⟨n, hn⟩ := w
    dsimp only
    by_cases hw : n < 24
    · rw [dif_pos hw, liSwap24Bits_eq, hK]
      rcases bit_cases (liKeepTop β) with h | h
      · rw [h, add_zero, if_neg (show ¬ ((1 : ZMod 2) = 0) by decide)]
        simp only [liSwapRaw, Fin.val_mk]
        by_cases h6 : n < 6
        · rw [dif_pos h6, liCS_one_lo n h6, hg]
        · by_cases h12 : n < 12
          · rw [dif_neg h6, dif_pos h12, hg]
            obtain ⟨m, rfl⟩ : ∃ m, n = 6 + m := ⟨n - 6, by omega⟩
            rw [liCS_one_hi m (by omega)]
            exact congrArg β (Fin.ext (show m = 6 + m - 6 by omega))
          · rw [dif_neg h6, dif_neg h12, hg,
              liCS_ge (w := ⟨n, hn⟩) (show 12 ≤ n by omega)]
      · rw [h, show (1 + 1 : ZMod 2) = 0 by decide, if_pos rfl, liCS_zero]
        try dsimp only
        rw [hg]
    · rw [dif_neg hw, liCS_ge (w := ⟨n, hn⟩) (show 12 ≤ n by omega)]
  rw [hm β hβ, liInnerSwap, embed_bijToUnitary_mulVec_ket, writeReg_block0]
  exact congrArg ket hfun

theorem liInnerRoute_clean {Var : Type} [Fintype Var] [DecidableEq Var] {N sScr : ℕ}
    [NeZero (2 ^ N)] (v : Var)
    (rMid : QRegister (mMidUB 18) N) (rScr : QRegister sScr N)
    (hs : 9 ≤ sScr) (hMidScr : rMid.DisjointWires rScr) :
    CleanDyn.CleanRealizes v rMid rScr (liSwap24Loc.embedUnitary liInnerSwap)
      (liInnerRoute v rMid rScr) := by
  exact (cleanRealizes_placeWithScratchPrefix v liInnerSwap (liInnerRouteLoc v)
    (rMid.compose liSwap24Loc) rScr hs (hMidScr.compose_left _)
    (liInnerRouteLoc_clean v)).subregister hMidScr (Finset.Subset.refl _)


end QC14.RouteA.Prep.Inner

end

end
