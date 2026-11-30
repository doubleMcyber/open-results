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
Unit U6 phase 2: the classical image of the Li inner postprocessing (14-bit QROM
xor, then the conditional swap) on basis inputs: injectivity, the routed index, padding and fold.
-/
module

public import THC.RouteA.Prep.Inner.UniformDefs

/-!
# Li inner PREP, phase 2: routing on basis states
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

local macro "fin_omega" : tactic =>
  `(tactic| first
    | omega
    | (simp only [Fin.val_mk] at *; omega)
    | (simp at *; omega))

/-! ## Bit helpers -/

theorem liInner_symm_testBit {k : ℕ} (n : ℕ) (h : n < 2 ^ k) :
    (basisBits k).symm (fun i ↦ if n.testBit i.val then 1 else 0) = ⟨n, h⟩ := by
  apply (basisBits k).injective
  rw [Equiv.apply_symm_apply]
  funext i
  rw [basisBits_eq_testBit]

theorem liInner_symm_spin (s : Fin 2) (f : BitAssignment 1) (hf : f 0 = (s.val : ZMod 2)) :
    (basisBits 1).symm f = s := by
  apply (basisBits 1).injective
  rw [Equiv.apply_symm_apply]
  funext i
  have hi : i = 0 := Subsingleton.elim i 0
  rw [hi, hf, basisBits_eq_div_mod]
  fin_cases s <;> first | rfl | decide | simp

/-! ## Inputs -/

theorem liInnerInput_lt6 (x : Fin (2 ^ 6)) (s : Fin 2) (c : Fin 16) (w : Fin (mMidUB 18))
    (h : w.val < 6) : liInnerInput x s c w = basisBits 6 x ⟨w.val, h⟩ := by
  simp only [liInnerInput]
  rw [dif_pos h]

theorem liInnerInput_mid (x : Fin (2 ^ 6)) (s : Fin 2) (c : Fin 16) (w : Fin (mMidUB 18))
    (h1 : 6 ≤ w.val) (h2 : w.val < 20) : liInnerInput x s c w = 0 := by
  simp only [liInnerInput]
  rw [dif_neg (by omega), dif_neg (by omega), if_neg (by omega)]

theorem liInnerInput_pkt (x : Fin (2 ^ 6)) (s : Fin 2) (c : Fin 16) (w : Fin (mMidUB 18))
    (h1 : 20 ≤ w.val) (h2 : w.val < 24) :
    liInnerInput x s c w = basisBits 4 c ⟨w.val - 20, by omega⟩ := by
  simp only [liInnerInput]
  rw [dif_neg (by omega), dif_pos ⟨h1, h2⟩]

theorem liInnerInput_spin (x : Fin (2 ^ 6)) (s : Fin 2) (c : Fin 16) (w : Fin (mMidUB 18))
    (h : w.val = 24) : liInnerInput x s c w = (s.val : ZMod 2) := by
  simp only [liInnerInput]
  rw [dif_neg (by omega), dif_neg (by omega), if_pos h]

theorem liInnerIdxOf_input (x : Fin (2 ^ 6)) (s : Fin 2) (c : Fin 16) :
    liInnerIdxOf (liInnerInput x s c) = x := by
  apply (basisBits 6).injective
  unfold liInnerIdxOf
  rw [Equiv.apply_symm_apply]
  funext i
  have hi := i.isLt
  rw [liInnerInput_lt6 _ _ _ _ (by fin_omega)]
  try rfl

/-! ## The xor -/

theorem liInnerXorBits_apply_out (rc : Fin (2 ^ 9)) (γ : BitAssignment (mMidUB 18))
    (w : Fin (mMidUB 18)) (h : ¬ (6 ≤ w.val ∧ w.val < 20)) : liInnerXorBits rc γ w = γ w := by
  simp only [liInnerXorBits]
  rw [dif_neg h]

theorem liInnerXorBits_apply_in (rc : Fin (2 ^ 9)) (γ : BitAssignment (mMidUB 18))
    (w : Fin (mMidUB 18)) (h : 6 ≤ w.val ∧ w.val < 20) :
    liInnerXorBits rc γ w = γ w +
      (if liInnerRowFlat rc (liInnerIdxOf γ).val ⟨w.val - 6, by omega⟩ then 1 else 0) := by
  simp only [liInnerXorBits]
  rw [dif_pos h]

theorem liInnerIdxOf_xorBits (rc : Fin (2 ^ 9)) (γ : BitAssignment (mMidUB 18)) :
    liInnerIdxOf (liInnerXorBits rc γ) = liInnerIdxOf γ := by
  unfold liInnerIdxOf
  congr 1
  funext i
  have hi := i.isLt
  exact liInnerXorBits_apply_out _ _ _ (by fin_omega)

theorem liInnerXorBits_involutive (rc : Fin (2 ^ 9)) : Function.Involutive (liInnerXorBits rc) := by
  intro γ
  funext w
  by_cases h : 6 ≤ w.val ∧ w.val < 20
  · rw [liInnerXorBits_apply_in _ _ _ h, liInnerXorBits_apply_in _ _ _ h, liInnerIdxOf_xorBits,
      add_assoc, zmod2_add_self, add_zero]
  · rw [liInnerXorBits_apply_out _ _ _ h, liInnerXorBits_apply_out _ _ _ h]

theorem liInnerBits_lt (rc : Fin 285) (x : Fin 58) (k : Fin 14) (h : k.val < 6) :
    liInnerBits rc x k = (liInnerAlias rc x).alt.val.testBit k.val := by
  unfold liInnerBits
  rw [if_pos h]

theorem liInnerBits_ge (rc : Fin 285) (x : Fin 58) (k : Fin 14) (h : ¬ k.val < 6) :
    liInnerBits rc x k = (liInnerAlias rc x).keep.testBit (k.val - 6) := by
  unfold liInnerBits
  rw [if_neg h]

/-- Row flat bits on a real `(rc, x)` cell are the alias bits. -/
theorem liInnerRowFlat_valid (rc : Fin 285) (x : Fin 58) (k : Fin 14) :
    liInnerRowFlat ⟨rc.val, by omega⟩ x.val k = liInnerBits rc x k := by
  have hx := x.isLt
  have hmod : x.val % 64 = x.val := Nat.mod_eq_of_lt (by omega)
  first
  | (simp [liInnerRowFlat, liInnerPadded, hmod, hx]; done)
  | (unfold liInnerRowFlat liInnerPadded
     rw [dif_pos ⟨rc.isLt, by simp only [Fin.val_mk, hmod]; exact hx⟩]
     congr 1
     exact Fin.ext hmod)

/-- Row flat bits on a padded cell vanish. -/
theorem liInnerRowFlat_pad (rc : Fin (2 ^ 9)) (x : Fin (2 ^ 6))
    (h : ¬ (rc.val < 285 ∧ x.val < 58)) (k : Fin 14) :
    liInnerRowFlat rc x.val k = false := by
  have hx64 : x.val < 64 := by simpa using x.isLt
  have hmod : x.val % 64 = x.val := Nat.mod_eq_of_lt hx64
  unfold liInnerRowFlat liInnerPadded
  rw [dif_neg (by simp only [Fin.val_mk, hmod]; exact h)]

theorem liInnerXor_valid_mid (rc : Fin 285) (x : Fin 58) (s : Fin 2) (c : Fin 16)
    (w : Fin (mMidUB 18)) (h1 : 6 ≤ w.val) (h2 : w.val < 20) :
    liInnerXorBits ⟨rc.val, by omega⟩ (liInnerInput ⟨x.val, by omega⟩ s c) w =
      if liInnerBits rc x ⟨w.val - 6, by omega⟩ then 1 else 0 := by
  rw [liInnerXorBits_apply_in _ _ _ ⟨h1, h2⟩, liInnerIdxOf_input,
    liInnerInput_mid _ _ _ _ h1 h2, zero_add]
  exact congrArg (fun b : Bool ↦ if b then (1 : ZMod 2) else 0)
    (liInnerRowFlat_valid rc x ⟨w.val - 6, by omega⟩)

theorem liInnerXor_pad (rc : Fin (2 ^ 9)) (x : Fin (2 ^ 6)) (h : ¬ (rc.val < 285 ∧ x.val < 58))
    (s : Fin 2) (c : Fin 16) :
    liInnerXorBits rc (liInnerInput x s c) = liInnerInput x s c := by
  funext w
  by_cases hw : 6 ≤ w.val ∧ w.val < 20
  · rw [liInnerXorBits_apply_in _ _ _ hw, liInnerIdxOf_input, liInnerRowFlat_pad rc x h]
    simp
  · exact liInnerXorBits_apply_out _ _ _ hw

/-! ## The swap -/

theorem liSwapBits_apply_lt (γ : BitAssignment (mMidUB 18)) (w : Fin (mMidUB 18))
    (h : w.val < 24) :
    liSwapBits γ w =
      liSwap24Bits (fun i ↦ γ ⟨i.val, by dsimp [mMidUB]; omega⟩) ⟨w.val, h⟩ := by
  simp only [liSwapBits]
  rw [dif_pos h]

theorem liSwapBits_apply_ge (γ : BitAssignment (mMidUB 18)) (w : Fin (mMidUB 18))
    (h : ¬ w.val < 24) : liSwapBits γ w = γ w := by
  simp only [liSwapBits]
  rw [dif_neg h]

theorem liSwapBits_restrict (γ : BitAssignment (mMidUB 18)) :
    (fun i : Fin 24 ↦ liSwapBits γ ⟨i.val, by dsimp [mMidUB]; omega⟩) =
      liSwap24Bits (fun i ↦ γ ⟨i.val, by dsimp [mMidUB]; omega⟩) := by
  funext i
  rw [liSwapBits_apply_lt _ _ i.isLt]

theorem liSwapBits_involutive : Function.Involutive liSwapBits := by
  intro γ
  funext w
  by_cases h : w.val < 24
  · rw [liSwapBits_apply_lt _ _ h, liSwapBits_restrict, liSwap24Bits_involutive]
    try rfl
  · rw [liSwapBits_apply_ge _ _ h, liSwapBits_apply_ge _ _ h]

theorem liSwapRaw_lt6 (γ : BitAssignment 24) (w : Fin 24) (h : w.val < 6) :
    liSwapRaw γ w = γ ⟨w.val + 6, by omega⟩ := by
  simp only [liSwapRaw]
  rw [dif_pos h]

theorem liSwapRaw_ge12 (γ : BitAssignment 24) (w : Fin 24) (h : 12 ≤ w.val) :
    liSwapRaw γ w = γ w := by
  simp only [liSwapRaw]
  rw [dif_neg (by omega), dif_neg (by omega)]

theorem liInnerSwap_mul_self : liInnerSwap * liInnerSwap = 1 := by
  apply Subtype.ext
  apply SelectSwapQROM.matrix_ext_ket
  intro β
  change (liInnerSwap.1 * liInnerSwap.1).mulVec _ = (1 : Matrix _ _ ℂ).mulVec _
  rw [← Matrix.mulVec_mulVec]
  unfold liInnerSwap
  rw [BijectiveBitMap.toUnitary_mulVec_ket, BijectiveBitMap.toUnitary_mulVec_ket,
    Matrix.one_mulVec]
  show SelectSwapQROM.ket (liSwap24Bits (liSwap24Bits β)) = _
  rw [liSwap24Bits_involutive β]

theorem liInnerPost_injective (rc : Fin (2 ^ 9)) : Function.Injective (liInnerPost rc) := by
  show Function.Injective (liSwapBits ∘ liInnerXorBits rc)
  exact liSwapBits_involutive.injective.comp (liInnerXorBits_involutive rc).injective

/-! ## Keep and packet fields after the xor -/

theorem liInnerKeepOf_post (rc : Fin 285) (x : Fin 58) (s : Fin 2) (c : Fin 16) :
    liInnerKeepOf (fun i : Fin 24 ↦ liInnerXorBits ⟨rc.val, by omega⟩
      (liInnerInput ⟨x.val, by omega⟩ s c) ⟨i.val, by dsimp [mMidUB]; omega⟩) =
      ⟨(liInnerAlias rc x).keep, liInnerKeepLt rc x⟩ := by
  apply (basisBits 8).injective
  unfold liInnerKeepOf
  rw [Equiv.apply_symm_apply]
  funext i
  have hi := i.isLt
  rw [basisBits_eq_testBit]
  show liInnerXorBits _ _ ⟨12 + i.val, _⟩ = _
  rw [liInnerXor_valid_mid rc x s c _ (by fin_omega) (by fin_omega),
    liInnerBits_ge _ _ _ (by fin_omega)]
  have e : 12 + i.val - 6 - 6 = i.val := by omega
  simp only [Fin.val_mk, e]

theorem liInnerPktOf_post (rc : Fin (2 ^ 9)) (x : Fin (2 ^ 6)) (s : Fin 2) (c : Fin 16) :
    liInnerPktOf (fun i : Fin 24 ↦ liInnerXorBits rc (liInnerInput x s c)
      ⟨i.val, by dsimp [mMidUB]; omega⟩) = c := by
  apply (basisBits 4).injective
  unfold liInnerPktOf
  rw [Equiv.apply_symm_apply]
  funext i
  have hi := i.isLt
  show liInnerXorBits rc (liInnerInput x s c) ⟨20 + i.val, _⟩ = _
  rw [liInnerXorBits_apply_out _ _ _ (by fin_omega),
    liInnerInput_pkt _ _ _ _ (by fin_omega) (by fin_omega)]
  exact congrArg _ (Fin.ext (by simp))

theorem liInnerKeepOf_input (x : Fin (2 ^ 6)) (s : Fin 2) (c : Fin 16) :
    liInnerKeepOf (fun i : Fin 24 ↦ liInnerInput x s c ⟨i.val, by dsimp [mMidUB]; omega⟩) = 0 := by
  apply (basisBits 8).injective
  unfold liInnerKeepOf
  rw [Equiv.apply_symm_apply]
  funext i
  have hi := i.isLt
  show liInnerInput x s c ⟨12 + i.val, _⟩ = _
  rw [liInnerInput_mid _ _ _ _ (by fin_omega) (by fin_omega), basisBits_eq_testBit]
  show (0 : ZMod 2) = if Nat.testBit 0 i.val then 1 else 0
  simp

theorem liSwap8_zero_ne (c : Fin 16) : liSwap8 0 c ≠ 0 := by
  first
  | (rw [ne_eq, liSwap8_eq_zero_iff]
     show ¬ Nat.testBit 0 (liFib c) = true
     simp)
  | (revert c; decide)

/-! ## Post bits -/

theorem liInnerPost_b (rc : Fin 285) (x : Fin 58) (s : Fin 2) (c : Fin 16) (i : Fin 6) :
    liInnerPost ⟨rc.val, by omega⟩ (liInnerInput ⟨x.val, by omega⟩ s c)
        ⟨i.val, by dsimp [mMidUB]; omega⟩ =
      if liSwap8 ⟨(liInnerAlias rc x).keep, liInnerKeepLt rc x⟩ c = 0 then
        basisBits 6 ⟨x.val, by omega⟩ i
      else if (liInnerAlias rc x).alt.val.testBit i.val then 1 else 0 := by
  have hi := i.isLt
  rw [liInnerPost, liSwapBits_apply_lt _ _ (by fin_omega), liSwap24Bits_eq, liInnerKeepOf_post,
    liInnerPktOf_post]
  by_cases hsw : liSwap8 ⟨(liInnerAlias rc x).keep, liInnerKeepLt rc x⟩ c = 0
  · rw [if_pos hsw, if_pos hsw]
    show liInnerXorBits _ _ ⟨i.val, _⟩ = _
    rw [liInnerXorBits_apply_out _ _ _ (by fin_omega), liInnerInput_lt6 _ _ _ _ (by fin_omega)]
    try rfl
  · rw [if_neg hsw, if_neg hsw, liSwapRaw_lt6 _ _ (by fin_omega)]
    show liInnerXorBits _ _ ⟨i.val + 6, _⟩ = _
    rw [liInnerXor_valid_mid rc x s c _ (by fin_omega) (by fin_omega),
      liInnerBits_lt _ _ _ (by fin_omega)]
    simp only [Fin.val_mk, Nat.add_sub_cancel]

theorem liInnerPost_spin (rc : Fin (2 ^ 9)) (x : Fin (2 ^ 6)) (s : Fin 2) (c : Fin 16)
    (w : Fin (mMidUB 18)) (hw : w.val = 24) :
    liInnerPost rc (liInnerInput x s c) w = (s.val : ZMod 2) := by
  rw [liInnerPost, liSwapBits_apply_ge _ _ (by omega), liInnerXorBits_apply_out _ _ _ (by omega),
    liInnerInput_spin _ _ _ _ hw]

theorem liInnerPost_sig (rc : Fin (2 ^ 9)) (x : Fin (2 ^ 6)) (s : Fin 2) (c : Fin 16) :
    (rSigInLoc 18).extractIndex
      ((basisBits (mMidUB 18)).symm (liInnerPost rc (liInnerInput x s c))) = s := by
  rw [QRegister.extractIndex]
  apply liInner_symm_spin
  rw [Equiv.apply_symm_apply]
  exact liInnerPost_spin rc x s c _ (by first | rfl | simp [rSigInLoc] | decide)

theorem liInnerPost_pad_b (rc : Fin (2 ^ 9)) (x : Fin (2 ^ 6)) (h : ¬ (rc.val < 285 ∧ x.val < 58))
    (s : Fin 2) (c : Fin 16) (i : Fin 6) :
    liInnerPost rc (liInnerInput x s c) ⟨i.val, by dsimp [mMidUB]; omega⟩ = 0 := by
  have hi := i.isLt
  rw [liInnerPost, liInnerXor_pad rc x h, liSwapBits_apply_lt _ _ (by fin_omega), liSwap24Bits_eq,
    liInnerKeepOf_input, if_neg (liSwap8_zero_ne _), liSwapRaw_lt6 _ _ (by fin_omega)]
  show liInnerInput x s c ⟨i.val + 6, _⟩ = 0
  exact liInnerInput_mid _ _ _ _ (by fin_omega) (by fin_omega)

theorem liInnerPost_pad_keep (rc : Fin (2 ^ 9)) (x : Fin (2 ^ 6))
    (h : ¬ (rc.val < 285 ∧ x.val < 58)) (s : Fin 2) (c : Fin 16) (k : Fin 8) :
    liInnerPost rc (liInnerInput x s c) ⟨12 + k.val, by dsimp [mMidUB]; omega⟩ = 0 := by
  have hk := k.isLt
  rw [liInnerPost, liInnerXor_pad rc x h, liSwapBits_apply_lt _ _ (by fin_omega), liSwap24Bits_eq,
    liInnerKeepOf_input, if_neg (liSwap8_zero_ne _), liSwapRaw_ge12 _ _ (by fin_omega)]
  show liInnerInput x s c ⟨12 + k.val, _⟩ = 0
  exact liInnerInput_mid _ _ _ _ (by fin_omega) (by fin_omega)

theorem liInnerPost_pad_extract (rc : Fin (2 ^ 9)) (x : Fin (2 ^ 6))
    (h : ¬ (rc.val < 285 ∧ x.val < 58)) (s : Fin 2) (c : Fin 16) :
    (rBLoc 18).extractIndex
      ((basisBits (mMidUB 18)).symm (liInnerPost rc (liInnerInput x s c))) = 0 := by
  apply (basisBits 6).injective
  funext i
  rw [QRegister.basisBits_extractIndex, Equiv.apply_symm_apply, basisBits_eq_testBit]
  have hw : (rBLoc 18) i = ⟨i.val, by dsimp [mMidUB]; omega⟩ := Fin.ext (by simp [rBLoc])
  rw [hw, liInnerPost_pad_b rc x h]
  show (0 : ZMod 2) = if Nat.testBit 0 i.val then 1 else 0
  simp

theorem liInnerRouted_pos (rc : Fin 285) (x : Fin 58) (c : Fin 16)
    (h : liSwap8 ⟨(liInnerAlias rc x).keep, liInnerKeepLt rc x⟩ c = 0) :
    liInnerRouted rc x c = x := by
  dsimp only [liInnerRouted]
  rw [if_pos h]

theorem liInnerRouted_neg (rc : Fin 285) (x : Fin 58) (c : Fin 16)
    (h : ¬ liSwap8 ⟨(liInnerAlias rc x).keep, liInnerKeepLt rc x⟩ c = 0) :
    liInnerRouted rc x c = (liInnerAlias rc x).alt := by
  dsimp only [liInnerRouted]
  rw [if_neg h]

theorem liInnerPost_valid_extract (rc : Fin 285) (x : Fin 58) (s : Fin 2) (c : Fin 16) :
    (rBLoc 18).extractIndex ((basisBits (mMidUB 18)).symm
      (liInnerPost ⟨rc.val, by omega⟩ (liInnerInput ⟨x.val, by omega⟩ s c))) =
      ⟨(liInnerRouted rc x c).val, by omega⟩ := by
  apply (basisBits 6).injective
  funext i
  rw [QRegister.basisBits_extractIndex, Equiv.apply_symm_apply]
  have hw : (rBLoc 18) i = ⟨i.val, by dsimp [mMidUB]; omega⟩ := Fin.ext (by simp [rBLoc])
  rw [hw, liInnerPost_b]
  by_cases hsw : liSwap8 ⟨(liInnerAlias rc x).keep, liInnerKeepLt rc x⟩ c = 0
  · rw [if_pos hsw]
    have e : (⟨(liInnerRouted rc x c).val, by omega⟩ : Fin (2 ^ 6)) = ⟨x.val, by omega⟩ :=
      Fin.ext (by rw [Fin.val_mk, Fin.val_mk, liInnerRouted_pos rc x c hsw])
    rw [e]
  · rw [if_neg hsw]
    have e : (⟨(liInnerRouted rc x c).val, by omega⟩ : Fin (2 ^ 6)) =
        ⟨(liInnerAlias rc x).alt.val, by omega⟩ :=
      Fin.ext (by rw [Fin.val_mk, Fin.val_mk, liInnerRouted_neg rc x c hsw])
    rw [e, basisBits_eq_testBit]

theorem liInnerPost_extract (rc : Fin 285) (x : Fin 58) (s : Fin 2) (c : Fin 16) :
    let x6 : Fin (2 ^ 6) := ⟨x.val, by omega⟩
    let o : Fin (2 ^ mMidUB 18) :=
      (basisBits (mMidUB 18)).symm (liInnerPost ⟨rc.val, by omega⟩ (liInnerInput x6 s c))
    ((rBLoc 18).extractIndex o).val = (liInnerRouted rc x c).val ∧
      (rSigInLoc 18).extractIndex o = s := by
  dsimp only
  refine ⟨?_, liInnerPost_sig _ _ s c⟩
  rw [liInnerPost_valid_extract]
  try rfl

theorem liInnerPost_padded (rc : Fin (2 ^ 9)) (x : Fin 64) (hx : 58 ≤ x.val) (s : Fin 2) (c : Fin 16) :
    let x6 : Fin (2 ^ 6) := ⟨x.val, by omega⟩
    let o : Fin (2 ^ mMidUB 18) :=
      (basisBits (mMidUB 18)).symm (liInnerPost rc (liInnerInput x6 s c))
    ((rBLoc 18).extractIndex o).val = 0 ∧ (rSigInLoc 18).extractIndex o = s := by
  dsimp only
  have h : ¬ (rc.val < 285 ∧ (⟨x.val, by omega⟩ : Fin (2 ^ 6)).val < 58) := by
    simp only [Fin.val_mk]; omega
  refine ⟨?_, liInnerPost_sig _ _ s c⟩
  rw [liInnerPost_pad_extract rc _ h]
  try rfl

theorem liInnerPost_support (rc : Fin (2 ^ 9)) (x : Fin (2 ^ 6)) (s : Fin 2) (c : Fin 16) :
    ((rBLoc 18).extractIndex
      ((basisBits (mMidUB 18)).symm (liInnerPost rc (liInnerInput x s c)))).val < 58 := by
  by_cases hv : rc.val < 285 ∧ x.val < 58
  · have e := liInnerPost_valid_extract ⟨rc.val, hv.1⟩ ⟨x.val, hv.2⟩ s c
    have e' : (rBLoc 18).extractIndex ((basisBits (mMidUB 18)).symm
        (liInnerPost rc (liInnerInput x s c))) =
          ⟨(liInnerRouted ⟨rc.val, hv.1⟩ ⟨x.val, hv.2⟩ c).val, by omega⟩ := e
    rw [e']
    exact (liInnerRouted _ _ _).isLt
  · rw [liInnerPost_pad_extract rc x hv]
    decide

theorem liInnerFold (rc : Fin (2 ^ 9)) (x : Fin (2 ^ 6)) (h : 285 ≤ rc.val ∨ 58 ≤ x.val)
    (s : Fin 2) (c : Fin 16) :
    ((rBLoc 18).extractIndex
      ((basisBits (mMidUB 18)).symm (liInnerPost rc (liInnerInput x s c)))).val = 0 ∧
    ∀ k : Fin 8, liInnerPost rc (liInnerInput x s c) ⟨12 + k.val, by dsimp [mMidUB]; omega⟩ = 0 := by
  have hv : ¬ (rc.val < 285 ∧ x.val < 58) := by omega
  refine ⟨?_, fun k ↦ liInnerPost_pad_keep rc x hv s c k⟩
  rw [liInnerPost_pad_extract rc x hv]
  try rfl

end QC14.RouteA.Prep.Inner

end

end
