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
Unit U6 phase 2: the objects of the Li inner initializer, packet, route and
distribution (definitions verbatim from `Spec_frozen.lean`).
-/
module

public import THC.RouteA.Prep.Inner.Layout
public import THC.RouteA.Prep.Inner.Alias.Table
public import THC.RouteA.Prep.Uniform.Legs
public import THC.RouteA.Prep.Alias.Packet
public import THC.RouteA.Prep.Route.Unary
public import THC.RouteA.Engine.AliasPrep
public import THC.RouteA.Engine.Comparators

/-!
# Li inner PREP, phase 2: definitions

Mid layout (`mMidUB 18 = 25` wires): `b` on `0..5`, alternate on `6..11`, keep on `12..19`,
packet on `20..23` (wire `20` is the Grover flag), spin on `24`.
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

/-! ## Undrafted objects named by the DRAFTS preamble -/

/-- The shared U5 packet unitary on four wires. -/
abbrev liCoinUnitary : Unitary (2 ^ 4) := liCoinCircuit.eval

/-- Keep field (wires `12..19`) of a 24-wire assignment. -/
def liInnerKeepOf (γ : BitAssignment 24) : Fin 256 :=
  (basisBits 8).symm (fun i ↦ γ ⟨12 + i.val, by omega⟩)

/-- Packet field (wires `20..23`) of a 24-wire assignment. -/
def liInnerPktOf (γ : BitAssignment 24) : Fin 16 :=
  (basisBits 4).symm (fun i ↦ γ ⟨20 + i.val, by omega⟩)

/-- Swap `b` (wires `0..5`) with the alternate (wires `6..11`) iff the packet rejects the keep. -/
def liSwap24Bits (γ : BitAssignment 24) : BitAssignment 24 :=
  if liSwap8 (liInnerKeepOf γ) (liInnerPktOf γ) = 0 then γ else
    fun w ↦ if h : w.val < 6 then γ ⟨w.val + 6, by omega⟩
      else if h' : w.val < 12 then γ ⟨w.val - 6, by omega⟩ else γ w

/-- The unconditional exchange of wires `0..5` and `6..11`. -/
def liSwapRaw (γ : BitAssignment 24) : BitAssignment 24 :=
  fun w ↦ if h : w.val < 6 then γ ⟨w.val + 6, by omega⟩
    else if h' : w.val < 12 then γ ⟨w.val - 6, by omega⟩ else γ w

theorem liSwap24Bits_eq (γ : BitAssignment 24) :
    liSwap24Bits γ =
      if liSwap8 (liInnerKeepOf γ) (liInnerPktOf γ) = 0 then γ else liSwapRaw γ := rfl

theorem liInnerKeepOf_swapRaw (γ : BitAssignment 24) :
    liInnerKeepOf (liSwapRaw γ) = liInnerKeepOf γ := by
  unfold liInnerKeepOf liSwapRaw
  congr 1
  funext i
  simp only [Fin.val_mk]
  rw [dif_neg (by omega), dif_neg (by omega)]

theorem liInnerPktOf_swapRaw (γ : BitAssignment 24) :
    liInnerPktOf (liSwapRaw γ) = liInnerPktOf γ := by
  unfold liInnerPktOf liSwapRaw
  congr 1
  funext i
  simp only [Fin.val_mk]
  rw [dif_neg (by omega), dif_neg (by omega)]

theorem liSwapRaw_involutive : Function.Involutive liSwapRaw := by
  intro γ
  funext w
  fin_cases w <;> rfl

theorem liSwap24Bits_involutive : Function.Involutive liSwap24Bits := by
  intro γ
  by_cases h : liSwap8 (liInnerKeepOf γ) (liInnerPktOf γ) = 0
  · rw [liSwap24Bits_eq γ, if_pos h, liSwap24Bits_eq γ, if_pos h]
  · rw [liSwap24Bits_eq γ, if_neg h, liSwap24Bits_eq, liInnerKeepOf_swapRaw,
      liInnerPktOf_swapRaw, if_neg h, liSwapRaw_involutive]

/-- The conditional swap unitary on wires `0..23`. -/
def liInnerSwap : Unitary (2 ^ 24) :=
  (BijectiveBitMap.ofInvolutive liSwap24Bits liSwap24Bits_involutive).toUnitary

/-- `liSwap24Bits` on the first 24 of the 25 mid wires (spin untouched). -/
def liSwapBits (γ : BitAssignment (mMidUB 18)) : BitAssignment (mMidUB 18) :=
  fun w ↦ if h : w.val < 24 then
    liSwap24Bits (fun i ↦ γ ⟨i.val, by dsimp [mMidUB]; omega⟩) ⟨w.val, h⟩ else γ w

/-- Source index (wires `0..5`) of a mid assignment. -/
def liInnerIdxOf (γ : BitAssignment (mMidUB 18)) : Fin (2 ^ 6) :=
  (basisBits 6).symm (fun i ↦ γ ⟨i.val, by dsimp [mMidUB]; omega⟩)

/-! ## Drafted declarations (DRAFTS.md, verbatim) -/

def liInnerSpinCancel (xo : Fin (2 ^ 9)) : Bool := decide (285 ≤ xo.val ∧ xo.val < 361)

def PrepMidSpinFactored {wInner2 : ℕ} (prepMid : Fin (2 ^ 9) → Unitary (2 ^ mMidUB wInner2))
    : Prop :=
  ∃ core : Fin (2 ^ 9) → Unitary (2 ^ (6 + wInner2)), ∀ rc,
    prepMid rc = (rSigInLoc wInner2).embedUnitary (Circuit.H 0).eval *
      (QRegister.block 0 (6 + wInner2) (by
        dsimp [mMidUB]
        omega)).embedUnitary (core rc)

def liInnerFlat  (idx : ℕ) (k : Fin 14) : Bool :=
  liInnerPadded ⟨(idx / 64) % 512, by omega⟩ ⟨idx % 64, by omega⟩ k

def liInnerRowFlat (rc : Fin (2 ^ 9)) (idx : ℕ) (k : Fin 14) : Bool :=
  liInnerPadded rc ⟨idx % 64, by omega⟩ k

/-- Classical image of the 14-bit QROM xor of row `rc` into wires `6..19`. -/
def liInnerXorBits (rc : Fin (2 ^ 9)) (γ : BitAssignment (mMidUB 18)) :
    BitAssignment (mMidUB 18) :=
  fun w ↦ if h : 6 ≤ w.val ∧ w.val < 20 then
      γ w + (if liInnerRowFlat rc (liInnerIdxOf γ).val ⟨w.val - 6, by omega⟩ then 1 else 0)
    else γ w

theorem liInnerPadded_congr {a a' : Fin 512} {b b' : Fin (2 ^ 6)} (ha : a.val = a'.val)
    (hb : b.val = b'.val) (k : Fin 14) : liInnerPadded a b k = liInnerPadded a' b' k := by
  obtain rfl := Fin.ext ha
  obtain rfl := Fin.ext hb
  rfl

theorem liInnerFlat_combine
    (rc : Fin (2 ^ 9)) (x : Fin (2 ^ 6)) (k : Fin 14) :
    liInnerFlat (CoherentAlias.combineAddr x rc).val k =
      liInnerPadded rc x k := by
  have hv : (CoherentAlias.combineAddr x rc).val = x.val + 64 * rc.val := by
    rw [CoherentAlias.combineAddr_val]
    norm_num
  have hx : x.val < 64 := x.isLt
  have hrc : rc.val < 512 := rc.isLt
  unfold liInnerFlat
  exact liInnerPadded_congr
    (by first | omega | (simp only [Fin.val_mk]; omega) | (simp only [Fin.val_mk, hv]; omega))
    (by first | omega | (simp only [Fin.val_mk]; omega) | (simp only [Fin.val_mk, hv]; omega)) k

def liInnerInit11 (u : Unitary (2 ^ 7)) : Unitary (2 ^ 11) :=
  liInitPacket4.embedUnitary liCoinUnitary *
    (Circuit.H liInitSpinWire).eval *
    liInitIndexFlag7.embedUnitary u

noncomputable abbrev liInnerUniformWord (rotWord : List OuterWeights.GroverUniform.Gate1) :
    Unitary (2 ^ 7) :=
  OuterWeights.GroverUniform.prepGroverUnitary 0 6 58 (OuterWeights.GroverUniform.wordToCircuit1
    rotWord).eval

def liInnerPrepare (u : Unitary (2 ^ 7)) (rc : Fin (2 ^ 9)) : Unitary (2 ^ mMidUB 18) :=
  (liSwap24Loc.embedUnitary liInnerSwap *
    liSourcePayload20Loc.embedUnitary (xorLoadUnitary 6 14 64 (liInnerRowFlat rc))) *
  liInnerInit11Loc.embedUnitary (liInnerInit11 u)

abbrev liInnerWordMid (rotWord : List Gate1) (rc : Fin (2 ^ 9)) : Unitary (2 ^ mMidUB 18) :=
  liInnerPrepare (liInnerUniformWord rotWord) rc

abbrev liInnerMid (W_ideal : Unitary (2 ^ 1)) (rc : Fin (2 ^ 9)) : Unitary (2 ^ mMidUB 18) :=
  liInnerPrepare (prepGroverUnitary 0 6 58 W_ideal) rc

def liInnerL1 (W : Unitary 2) : ℝ :=
  let p : ℝ := (29 : ℝ) / 32 * Complex.normSq (W.1 0 0)
  2 * (1 - p) * (1 - 4 * p) ^ 2

def liInnerCheckWord (tExpected epsNum epsDen : ℕ) (w : List Gate1) : Bool :=
  (wordCountT w == tExpected) &&
  decide (0 < epsDen) &&
  let M := evalWordCyc w
  let D : ℕ := 2 ^ M.k
  let qZ2 := M.a.normSqZ2
  let oneSubP := (Z2.ofNat (32 * D)).sub (qZ2.scaleNat 29)
  let oneSub4P := (Z2.ofNat (8 * D)).sub (qZ2.scaleNat 29)
  let numZ2 := oneSubP.mul (oneSub4P.mul oneSub4P)
  ((Z2.ofNat (epsNum * 1024 * D ^ 3)).sub (numZ2.scaleNat epsDen)).geZero

def liInnerWord21 : List OuterWeights.GroverUniform.Gate1 :=
  [.H, .T, .H, .T, .H, .T, .H, .T, .H, .T, .S, .H, .T, .S, .H, .T, .S, .H, .T, .H, .T, .H, .T, .S, .H, .T, .S, .H, .T, .S, .H, .T, .H, .T, .S, .H, .T, .S, .H, .T, .S, .H, .T, .S, .H, .T, .H, .T, .S, .H, .T, .S, .H, .T, .S, .H, .X]

noncomputable abbrev liMainInner : Fin (2 ^ 9) → Unitary (2 ^ mMidUB 18) :=
  liInnerWordMid liInnerWord21

def liInnerInput (x : Fin (2 ^ 6)) (s : Fin 2) (c : Fin 16) : BitAssignment (mMidUB 18) :=
  fun w ↦
    if hw0 : w.val < 6 then basisBits 6 x ⟨w.val, hw0⟩
    else if hwK : 20 ≤ w.val ∧ w.val < 24 then basisBits 4 c ⟨w.val - 20, by omega⟩
    else if w.val = 24 then (s.val : ZMod 2)
    else 0

def liInnerPost (rc : Fin (2 ^ 9)) (γ : BitAssignment (mMidUB 18)) : BitAssignment (mMidUB 18) :=
  liSwapBits (liInnerXorBits rc γ)

def liInnerRouted (rc : Fin 285) (x : Fin 58) (c : Fin 16) : Fin 58 :=
  let kv : Fin 256 := ⟨(liInnerAlias rc x).keep, liInnerKeepLt rc x⟩
  if liSwap8 kv c = 0 then x else (liInnerAlias rc x).alt

def liInnerDest (rc : Fin 285) (j : Fin 64) (c : Fin 16) : ℕ :=
  if h : j.val < 58 then (liInnerRouted rc ⟨j.val, h⟩ c).val else 0

noncomputable def liExactInnerProb (rc : Fin 285) (b : Fin 58) : ℝ :=
  ((liInnerMantissaFlat rc b).natAbs : ℝ) / 14848

noncomputable def liInnerSourceMass (j : Fin 64) (q : Fin 16) : ℝ :=
  ∑ s : Fin 2, Complex.normSq ((liInnerInit11 (liInnerUniformWord liInnerWord21)).1 ⟨j.val + 64 * q.val + 1024 * s.val, by omega⟩ 0)

noncomputable def liInnerMarginal  (rc : Fin 285) (b : Fin 58) : ℝ :=
  ∑ j : Fin 64, ∑ q : Fin 16, if liInnerDest rc j q = b.val then liInnerSourceMass j q else 0

def LiInnerQuant (pIn : Fin 285 → Fin 58 → ℝ) {wInner2 : ℕ}
    (prepMid : Fin (2 ^ 9) → Unitary (2 ^ mMidUB wInner2)) : Prop :=
  (∀ (rc : Fin 285) (m : Fin (2 ^ mMidUB wInner2)),
    58 ≤ ((rBLoc wInner2).extractIndex m).val → (prepMid ⟨rc.val, by omega⟩).1 m 0 = 0) ∧
  (∀ (rc : Fin 285) (b : Fin 58) (si : Fin 2),
    (∑ m ∈ Finset.univ.filter (fun m : Fin (2 ^ mMidUB wInner2) ↦
        ((rBLoc wInner2).extractIndex m).val = b.val ∧ (rSigInLoc wInner2).extractIndex m = si),
      Complex.normSq ((prepMid ⟨rc.val, by omega⟩).1 m 0)) = pIn rc b / 2) ∧
  (∀ (rc : Fin (2 ^ 9)) (si : Fin 2),
    (∑ m ∈ Finset.univ.filter (fun m : Fin (2 ^ mMidUB wInner2) ↦ (rSigInLoc wInner2).extractIndex m
      = si),
      Complex.normSq ((prepMid rc).1 m 0)) = 1 / 2)

end QC14.RouteA.Prep.Inner

end

end
