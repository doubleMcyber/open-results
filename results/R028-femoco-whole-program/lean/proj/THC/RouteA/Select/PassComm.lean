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

Modified 2026 (QC14 route A): adapted from DeepMind lean-discoveries a88de8f, LowBitPi145Select.lean, Pi145Select24Aux.lean, SelectDyn.lean, for the Li instance.
-/
module

public import THC.RouteA.Select.PassRay

/-!
# `PassComm`: one-body mid-core and inner-work commutation of the Li physical pass

Ports from DeepMind: `diag_proj_comm_lowBit` (`LowBitPi145Select.lean`),
`muxUnitary_pullback_ctrl`, `muxUnitary_comm_embedMatrix_of_disjoint`, `rMidInnerUB`,
`rMidInnerInCat` (`Pi145Select24Aux.lean`), `muxUnitary_congr`, `selOutCtrlLoc`, `selMidCtrlLoc`,
`selCtrlInAnc` (`SelectDyn.lean`), and the `LowBitPi145Select` mid-core registers and
`SelectCatPi145OneBodyMidCoreComm` under `2 ^ 8 => 2 ^ 9`, `5 + wInner2 => 6 + wInner2`,
`pi145XoEquiv => liXoEquiv`, `58 => 76`.

The pass is a multiplexer over `rAllUB` whose branch only reads `(x, σ_out, b, σ_in)`.  It is
pulled back to the `17`-wire control `liCtrlInAnc` (no `g_in`), which gives the inner-work
commutation, and on one-body rows (where the branch ignores `b`) to the `11`-wire control
`liCtrl11InAnc` (no `b`, no `g_in`), which gives the mid-core commutation.
-/

@[expose] public section

namespace QC14.RouteA.Select.Pass

open QuantumComputationSpecs QuantumComputationSpecs.Algorithms
  QuantumComputationSpecs.Algorithms.P450GroundEnergy
  QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution
open QuantumComputation.Specs QuantumComputation.Specs.P450
open QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution.BlockEncodingCore
open QC14.RouteA.Qpe.BlockEncodingCore (splitBlockEquiv splitBlockEquiv_fst splitBlockEquiv_snd)
open QC14.RouteA.Select.Router
open Operator Matrix Circuit QProg
open scoped Matrix ComplexOrder MatrixOrder Circuit.Notation

/-! ## Frozen registers and the commutation structure -/

/-- Non-spin inner block `[b : 6 | g_in : wInner2]` inside `mMidUB wInner2`. -/
abbrev rMidCoreLocLowBit (wInner2 : ℕ) : QRegister (6 + wInner2) (mMidUB wInner2) :=
  QRegister.block 0 (6 + wInner2) (by dsimp [mMidUB]; omega)

/-- `rMidCoreLocLowBit wInner2` embedded inside `nUB wOuter wInner2 + kCat`. -/
abbrev rMidCoreInCatLowBit (wOuter wInner2 kCat : ℕ) : QRegister (6 + wInner2) (nUB wOuter wInner2 +
  kCat) :=
    ((rUBInCat wOuter wInner2 kCat).compose (rMidUB wOuter wInner2)).compose
      (rMidCoreLocLowBit wInner2)

/-- `rXoUB wOuter wInner2` embedded inside `nUB wOuter wInner2 + kCat`. -/
abbrev rXoPolyInCatLowBit (wOuter wInner2 kCat : ℕ) : QRegister 9 (nUB wOuter wInner2 + kCat) :=
  (rUBInCat wOuter
    wInner2 kCat).compose (rXoUB wOuter wInner2)

/-- Inner garbage register `g_in` inside `nUB wOuter wInner2`. -/
abbrev rMidInnerUB (wOuter wInner2 : ℕ) : QRegister wInner2 (nUB wOuter wInner2) :=
  (rMidUB wOuter wInner2).compose (rGInLoc wInner2)

/-- `rMidInnerUB wOuter wInner2` embedded inside `nUB wOuter wInner2 + kCat`. -/
def rMidInnerInCat (wOuter wInner2 kCat : ℕ) : QRegister wInner2 (nUB wOuter wInner2 + kCat) :=
  (rUBInCat wOuter wInner2 kCat).compose (rMidInnerUB wOuter wInner2)

structure LiOneBodyMidCoreComm {wOuter wInner2 kCat : ℕ}
    (selectCat : Unitary (2 ^ (nUB wOuter wInner2 + kCat))) : Prop where
  proj_comm : ∀ xo' : Fin (2 ^ 9),
    (rXoPolyInCatLowBit wOuter wInner2 kCat).basisOutcomeProjector xo' *
    selectCat.1 = selectCat.1 * (rXoPolyInCatLowBit wOuter wInner2 kCat).basisOutcomeProjector xo'
  midCore_comm : ∀ (xo' : Fin (2 ^ 9)) (V : Unitary (2 ^ (6 + wInner2))),
    (liXoEquiv xo').val < 76 →
    ((rXoPolyInCatLowBit wOuter wInner2 kCat).basisOutcomeProjector xo' * selectCat.1) *
    (rMidCoreInCatLowBit wOuter wInner2 kCat).embedMatrix V.1 = (rMidCoreInCatLowBit wOuter wInner2
    kCat).embedMatrix V.1 * ((rXoPolyInCatLowBit wOuter wInner2 kCat).basisOutcomeProjector xo' *
    selectCat.1)

/-! ## Pilot: one-body branches ignore `b` -/

theorem liBranchUnitary_oneBody_b_indep (xo : Fin (2 ^ 9)) (so si : Fin 2) (b b' : Fin (2 ^ 6))
    (h76 : xo.val < 76) :
    liBranchUnitary xo so b si = liBranchUnitary xo so b' si := by
  have hob : liIsOneBody xo = true := by
    simp [liIsOneBody, h76]
  have hrow : liRowIdx xo b = liRowIdx xo b' := by
    unfold liRowIdx
    rw [dif_pos h76, dif_pos h76]
  have hph : liNegPhase xo b si = liNegPhase xo b' si := by
    simp [liNegPhase, hob]
  have hen : liEnabled xo b si = liEnabled xo b' si := by
    simp [liEnabled, hob]
  apply Subtype.ext
  simp only [liBranchUnitary, hph, hen, hrow]

/-- Pilot: on a one-body row the pass branch does not depend on `b`. -/
theorem liPassBranch_oneBody_b_indep (oddPass : Bool) (xo' : Fin (2 ^ 9)) (so si : Fin 2)
    (b b' : Fin (2 ^ 6)) (hxo' : (liXoEquiv xo').val < 76) :
    liPassBranch oddPass xo' so b si = liPassBranch oddPass xo' so b' si := by
  have h285 : ¬ xo'.val < 285 := by
    intro hlt
    rw [QC14.RouteA.Select.liXoEquiv_val, if_pos hlt] at hxo'
    omega
  unfold liPassBranch
  rw [if_neg h285]
  split_ifs
  · exact liBranchUnitary_oneBody_b_indep _ _ _ _ _ hxo'
  · rfl

/-! ## Generic multiplexer lemmas (DeepMind ports) -/

/-- Port of DeepMind `diag_proj_comm_lowBit`. -/
theorem passDiag_proj_comm {N k₁ k₂ : ℕ} (r₁ : QRegister k₁ N) (r₂ : QRegister k₂ N)
    (x : Fin (2 ^ k₁)) (y : Fin (2 ^ k₂)) : r₁.basisOutcomeProjector x * r₂.basisOutcomeProjector y =
    r₂.basisOutcomeProjector y * r₁.basisOutcomeProjector x := by
  rw [r₁.basisOutcomeProjector_eq_diagonal, r₂.basisOutcomeProjector_eq_diagonal,
    Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  congr 1; funext g; exact mul_comm _ _

/-- Port of DeepMind `muxUnitary_congr`. -/
theorem passMux_congr {n k_c k_t : ℕ}
    (rCtrl : QRegister k_c n) (rTgt : QRegister k_t n)
    {hdisj₁ hdisj₂ : rCtrl.DisjointWires rTgt}
    {F₁ F₂ : Fin (2 ^ k_c) → Unitary (2 ^ k_t)}
    (hF : ∀ c, F₁ c = F₂ c) :
    muxUnitary rCtrl rTgt hdisj₁ F₁ = muxUnitary rCtrl rTgt hdisj₂ F₂ := by
  rw [show F₁ = F₂ from funext hF]

/-- Port of DeepMind `muxUnitary_pullback_ctrl`. -/
theorem passMux_pullback_ctrl {n kC kT k₀ : ℕ} (rCtrl : QRegister kC n) (rTgt : QRegister kT n)
    (hdisj : rCtrl.DisjointWires rTgt) (subCtrl : QRegister k₀ kC) {hdisjL : (rCtrl.compose
    subCtrl).DisjointWires rTgt} (f₀ : Fin (2 ^ k₀) → Unitary (2 ^ kT)) : muxUnitary (rCtrl.compose
    subCtrl) rTgt hdisjL f₀ = muxUnitary rCtrl rTgt hdisj fun c ↦ f₀ (subCtrl.extractIndex c) := by
  apply Subtype.ext
  ext i g
  let c₀ := rCtrl.extractIndex g
  have hg (g' : Fin (2 ^ n)) (h : rCtrl.extractIndex g' ≠ c₀) :
      Pi.single (M := fun _ ↦ ℂ) g 1 g' = 0 :=
    Pi.single_eq_of_ne (fun he ↦ h (congrArg rCtrl.extractIndex he)) 1
  have hg₀ (g' : Fin (2 ^ n))
      (h : (rCtrl.compose subCtrl).extractIndex g' ≠ subCtrl.extractIndex c₀) :
      Pi.single (M := fun _ ↦ ℂ) g 1 g' = 0 :=
    Pi.single_eq_of_ne (fun he ↦ h ((congrArg (rCtrl.compose subCtrl).extractIndex he).trans
      (QRegister.extractIndex_compose _ _ _))) 1
  have hlhs : ((muxUnitary (rCtrl.compose subCtrl) rTgt hdisjL f₀).1 *ᵥ Pi.single g 1) i =
      (rTgt.embedMatrix (f₀ (subCtrl.extractIndex c₀)).1 *ᵥ Pi.single g 1) i := by
    rw [muxUnitary_mulVec_of_proj (rCtrl.compose subCtrl) rTgt hdisjL f₀ (subCtrl.extractIndex c₀)
      _ hg₀]
  have hrhs : ((muxUnitary rCtrl rTgt hdisj (fun c ↦ f₀ (subCtrl.extractIndex c))).1 *ᵥ Pi.single g
      1) i = (rTgt.embedMatrix (f₀ (subCtrl.extractIndex c₀)).1 *ᵥ Pi.single g 1) i := by
    rw [muxUnitary_mulVec_of_proj rCtrl rTgt hdisj _ c₀ _ hg]
  rw [Matrix.mulVec_single_one, Matrix.col_apply] at hlhs hrhs
  exact hlhs.trans hrhs.symm

/-- Port of DeepMind `muxUnitary_comm_embedMatrix_of_disjoint`. -/
theorem passMux_comm_embedMatrix_of_disjoint {N kCtrl kTgt kOther : ℕ} (rCtrl : QRegister kCtrl
    N) (rTgt : QRegister kTgt N) (rOther : QRegister kOther N) (hdisj : rCtrl.DisjointWires rTgt)
    (hdCO : rCtrl.DisjointWires rOther) (hdTO : rTgt.DisjointWires rOther) (f : Fin (2 ^ kCtrl) →
    Unitary (2 ^ kTgt)) (A : Operator (2 ^ kOther)) : (muxUnitary rCtrl rTgt hdisj f).1 *
    rOther.embedMatrix A = rOther.embedMatrix A * (muxUnitary rCtrl rTgt hdisj f).1 := by
  dsimp only [muxUnitary, QRegister.basisOutcomeProjector]
  rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  have hc1 := rOther.embedMatrix_comm_of_disjoint rCtrl (QRegister.disjoint_comm.mp hdCO)
    A (compProj c)
  have hc2 := rOther.embedMatrix_comm_of_disjoint rTgt (QRegister.disjoint_comm.mp hdTO) A (f c).1
  rw [mul_assoc, ← hc2, ← mul_assoc, ← hc1, mul_assoc]

/-- A projector on a sub-register of the control only sees the branches with that value. -/
theorem passProj_mul_mux_congr {n kc kt kx : ℕ} (rC : QRegister kc n) (rT : QRegister kt n)
    (h : rC.DisjointWires rT) (sub : QRegister kx kc) (x : Fin (2 ^ kx))
    (F G : Fin (2 ^ kc) → Unitary (2 ^ kt)) (hFG : ∀ c, sub.extractIndex c = x → F c = G c) :
    (rC.compose sub).basisOutcomeProjector x * (muxUnitary rC rT h F).1 =
      (rC.compose sub).basisOutcomeProjector x * (muxUnitary rC rT h G).1 := by
  dsimp only [muxUnitary]
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  by_cases hc : sub.extractIndex c = x
  · rw [hFG c hc]
  · have h0 : (rC.compose sub).basisOutcomeProjector x * rC.basisOutcomeProjector c = 0 := by
      rw [QRegister.basisOutcomeProjector_eq_diagonal, QRegister.basisOutcomeProjector_eq_diagonal,
        Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_zero]
      congr 1
      funext g
      rw [QRegister.extractIndex_compose]
      by_cases hg : rC.extractIndex g = c
      · rw [hg, if_neg hc, zero_mul]
      · rw [if_neg hg, mul_zero]
    rw [← mul_assoc, ← mul_assoc, h0, zero_mul, zero_mul]

/-! ## Control sub-registers (ports of DeepMind `selOutCtrlLoc`, `selMidCtrlLoc`, `selCtrlInAnc`) -/

/-- `10`-wire `(xo : 9, so : 1)` control subregister inside `mOutUB w_go`. -/
def liOutCtrlLoc (w_go : ℕ) : QRegister (9 + 1) (mOutUB w_go) :=
  (rXoLoc w_go).concat (rSigOutLoc w_go)
    (by
      rw [QRegister.disjoint_iff]; intro i j h
      have hv := congrArg Fin.val h; simp [rXoLoc, rSigOutLoc] at hv; omega)

/-- `7`-wire `(b : 6, si : 1)` control subregister inside `mMidUB w_gi`. -/
def liMidCtrlLoc (w_gi : ℕ) : QRegister (6 + 1) (mMidUB w_gi) :=
  (rBLoc w_gi).concat (rSigInLoc w_gi)
    (by
      rw [QRegister.disjoint_iff]; intro i j h
      have hv := congrArg Fin.val h; simp [rBLoc, rSigInLoc] at hv; omega)

/-- `17`-wire `(xo : 9, so : 1, b : 6, si : 1)` control subregister inside `mAncUB w_go w_gi`. -/
def liCtrlInAnc (w_go w_gi : ℕ) : QRegister 17 (mAncUB w_go w_gi) :=
  ((QRegister.block 0 (mOutUB w_go) (by dsimp [mAncUB]; omega)).compose
    (liOutCtrlLoc w_go)).concat
  ((QRegister.block (mOutUB w_go) (mMidUB w_gi) (by dsimp [mAncUB]; omega)).compose
    (liMidCtrlLoc w_gi))
  (by
    rw [QRegister.disjoint_iff]; intro i j h
    have hv := congrArg Fin.val h; simp at hv; omega)

/-- `11`-wire `(xo : 9, so : 1, si : 1)` control subregister inside `mAncUB w_go w_gi`. -/
def liCtrl11InAnc (w_go w_gi : ℕ) : QRegister 11 (mAncUB w_go w_gi) :=
  ((QRegister.block 0 (mOutUB w_go) (by dsimp [mAncUB]; omega)).compose
    (liOutCtrlLoc w_go)).concat
  ((QRegister.block (mOutUB w_go) (mMidUB w_gi) (by dsimp [mAncUB]; omega)).compose
    (rSigInLoc w_gi))
  (by
    rw [QRegister.disjoint_iff]; intro i j h
    have hv := congrArg Fin.val h; simp at hv; omega)

theorem liCtrlInAnc_val {w_go w_gi : ℕ} (i : Fin 17) :
    (liCtrlInAnc w_go w_gi i).val =
      if i.val < 9 then i.val else if i.val < 10 then 9 + w_go
      else if i.val < 16 then mOutUB w_go + (i.val - 10) else mOutUB w_go + (6 + w_gi) := by
  have hi_lt := i.isLt
  by_cases h9 : i.val < 9
  · rw [if_pos h9]
    have hi : i = Fin.castAdd (6 + 1) (Fin.castAdd 1 (⟨i.val, h9⟩ : Fin 9)) := Fin.ext rfl
    rw [hi, liCtrlInAnc, QRegister.concat_apply_left, QRegister.compose_apply,
      liOutCtrlLoc, QRegister.concat_apply_left]
    simp
  · by_cases h10 : i.val < 10
    · rw [if_neg h9, if_pos h10]
      have hi : i = Fin.castAdd (6 + 1) (Fin.natAdd 9 (0 : Fin 1)) := Fin.ext (by simp; omega)
      rw [hi, liCtrlInAnc, QRegister.concat_apply_left, QRegister.compose_apply,
        liOutCtrlLoc, QRegister.concat_apply_right]
      simp
    · by_cases h16 : i.val < 16
      · rw [if_neg h9, if_neg h10, if_pos h16]
        have hi : i = Fin.natAdd (9 + 1) (Fin.castAdd 1 (⟨i.val - 10, by omega⟩ : Fin 6)) :=
          Fin.ext (by simp; omega)
        rw [hi, liCtrlInAnc, QRegister.concat_apply_right, QRegister.compose_apply,
          liMidCtrlLoc, QRegister.concat_apply_left]
        simp
      · rw [if_neg h9, if_neg h10, if_neg h16]
        have hi : i = Fin.natAdd (9 + 1) (Fin.natAdd 6 (0 : Fin 1)) :=
          Fin.ext (by simp; omega)
        rw [hi, liCtrlInAnc, QRegister.concat_apply_right, QRegister.compose_apply,
          liMidCtrlLoc, QRegister.concat_apply_right]
        simp

theorem liCtrl11InAnc_val {w_go w_gi : ℕ} (i : Fin 11) :
    (liCtrl11InAnc w_go w_gi i).val =
      if i.val < 9 then i.val else if i.val < 10 then 9 + w_go
      else mOutUB w_go + (6 + w_gi) := by
  have hi_lt := i.isLt
  by_cases h9 : i.val < 9
  · rw [if_pos h9]
    have hi : i = Fin.castAdd 1 (Fin.castAdd 1 (⟨i.val, h9⟩ : Fin 9)) := Fin.ext rfl
    rw [hi, liCtrl11InAnc, QRegister.concat_apply_left, QRegister.compose_apply,
      liOutCtrlLoc, QRegister.concat_apply_left]
    simp
  · by_cases h10 : i.val < 10
    · rw [if_neg h9, if_pos h10]
      have hi : i = Fin.castAdd 1 (Fin.natAdd 9 (0 : Fin 1)) := Fin.ext (by simp; omega)
      rw [hi, liCtrl11InAnc, QRegister.concat_apply_left, QRegister.compose_apply,
        liOutCtrlLoc, QRegister.concat_apply_right]
      simp
    · rw [if_neg h9, if_neg h10]
      have hi : i = Fin.natAdd (9 + 1) (0 : Fin 1) := Fin.ext (by simp; omega)
      rw [hi, liCtrl11InAnc, QRegister.concat_apply_right, QRegister.compose_apply]
      simp

/-! ## Decoding through the control sub-registers -/

theorem decodeSelectCtrl_eq_compose {w_go w_gi : ℕ} (a : Fin (2 ^ mAncUB w_go w_gi)) :
    decodeSelectCtrl a =
      (((QRegister.block 0 (mOutUB w_go) (by dsimp [mAncUB]; omega)).compose
          (rXoLoc w_go)).extractIndex a,
        ((QRegister.block 0 (mOutUB w_go) (by dsimp [mAncUB]; omega)).compose
          (rSigOutLoc w_go)).extractIndex a,
        ((QRegister.block (mOutUB w_go) (mMidUB w_gi) (by dsimp [mAncUB]; omega)).compose
          (rBLoc w_gi)).extractIndex a,
        ((QRegister.block (mOutUB w_go) (mMidUB w_gi) (by dsimp [mAncUB]; omega)).compose
          (rSigInLoc w_gi)).extractIndex a) := by
  simp only [decodeSelectCtrl, splitBlockEquiv_fst, splitBlockEquiv_snd,
    QRegister.extractIndex_compose]

theorem liCtrlInAnc_xo (w_go w_gi : ℕ) :
    (liCtrlInAnc w_go w_gi).compose (QRegister.block 0 9 (by omega)) =
      (QRegister.block 0 (mOutUB w_go) (by dsimp [mAncUB]; omega)).compose (rXoLoc w_go) :=
  CoherentAlias.qreg_ext fun j ↦ by
    have := j.isLt
    rw [QRegister.compose_apply, QRegister.compose_apply, liCtrlInAnc_val]
    simp only [QRegister.block_apply_val]
    have h9 : (0 + j.val < 9) := by omega
    simp only [h9, if_false, if_true]
    omega

theorem liCtrlInAnc_so (w_go w_gi : ℕ) :
    (liCtrlInAnc w_go w_gi).compose (QRegister.block 9 1 (by omega)) =
      (QRegister.block 0 (mOutUB w_go) (by dsimp [mAncUB]; omega)).compose (rSigOutLoc w_go) :=
  CoherentAlias.qreg_ext fun j ↦ by
    have := j.isLt
    rw [QRegister.compose_apply, QRegister.compose_apply, liCtrlInAnc_val]
    simp only [QRegister.block_apply_val]
    have h9 : ¬ (9 + j.val < 9) := by omega
    have h10 : (9 + j.val < 10) := by omega
    simp only [h9, h10, if_false, if_true]
    omega

theorem liCtrlInAnc_b (w_go w_gi : ℕ) :
    (liCtrlInAnc w_go w_gi).compose (QRegister.block 10 6 (by omega)) =
      (QRegister.block (mOutUB w_go) (mMidUB w_gi) (by dsimp [mAncUB]; omega)).compose
        (rBLoc w_gi) :=
  CoherentAlias.qreg_ext fun j ↦ by
    have := j.isLt
    rw [QRegister.compose_apply, QRegister.compose_apply, liCtrlInAnc_val]
    simp only [QRegister.block_apply_val]
    have h9 : ¬ (10 + j.val < 9) := by omega
    have h10 : ¬ (10 + j.val < 10) := by omega
    have h16 : (10 + j.val < 16) := by omega
    simp only [h9, h10, h16, if_false, if_true]
    omega

theorem liCtrlInAnc_si (w_go w_gi : ℕ) :
    (liCtrlInAnc w_go w_gi).compose (QRegister.block 16 1 (by omega)) =
      (QRegister.block (mOutUB w_go) (mMidUB w_gi) (by dsimp [mAncUB]; omega)).compose
        (rSigInLoc w_gi) :=
  CoherentAlias.qreg_ext fun j ↦ by
    have := j.isLt
    rw [QRegister.compose_apply, QRegister.compose_apply, liCtrlInAnc_val]
    simp only [QRegister.block_apply_val]
    have h9 : ¬ (16 + j.val < 9) := by omega
    have h10 : ¬ (16 + j.val < 10) := by omega
    have h16 : ¬ (16 + j.val < 16) := by omega
    simp only [h9, h10, h16, if_false, if_true]
    omega

theorem liCtrl11InAnc_xo (w_go w_gi : ℕ) :
    (liCtrl11InAnc w_go w_gi).compose (QRegister.block 0 9 (by omega)) =
      (QRegister.block 0 (mOutUB w_go) (by dsimp [mAncUB]; omega)).compose (rXoLoc w_go) :=
  CoherentAlias.qreg_ext fun j ↦ by
    have := j.isLt
    rw [QRegister.compose_apply, QRegister.compose_apply, liCtrl11InAnc_val]
    simp only [QRegister.block_apply_val]
    have h9 : (0 + j.val < 9) := by omega
    simp only [h9, if_false, if_true]
    omega

theorem liCtrl11InAnc_so (w_go w_gi : ℕ) :
    (liCtrl11InAnc w_go w_gi).compose (QRegister.block 9 1 (by omega)) =
      (QRegister.block 0 (mOutUB w_go) (by dsimp [mAncUB]; omega)).compose (rSigOutLoc w_go) :=
  CoherentAlias.qreg_ext fun j ↦ by
    have := j.isLt
    rw [QRegister.compose_apply, QRegister.compose_apply, liCtrl11InAnc_val]
    simp only [QRegister.block_apply_val]
    have h9 : ¬ (9 + j.val < 9) := by omega
    have h10 : (9 + j.val < 10) := by omega
    simp only [h9, h10, if_false, if_true]
    omega

theorem liCtrl11InAnc_si (w_go w_gi : ℕ) :
    (liCtrl11InAnc w_go w_gi).compose (QRegister.block 10 1 (by omega)) =
      (QRegister.block (mOutUB w_go) (mMidUB w_gi) (by dsimp [mAncUB]; omega)).compose
        (rSigInLoc w_gi) :=
  CoherentAlias.qreg_ext fun j ↦ by
    have := j.isLt
    rw [QRegister.compose_apply, QRegister.compose_apply, liCtrl11InAnc_val]
    simp only [QRegister.block_apply_val]
    have h9 : ¬ (10 + j.val < 9) := by omega
    have h10 : ¬ (10 + j.val < 10) := by omega
    simp only [h9, h10, if_false, if_true]
    omega

/-- Branch of the pass read from the `17`-wire control `(xo, so, b, si)`. -/
noncomputable def liBranch17 (oddPass : Bool) (c : Fin (2 ^ 17)) : Unitary (2 ^ (2 * 76)) :=
  liPassBranch oddPass ((QRegister.block 0 9 (by omega)).extractIndex c)
    ((QRegister.block 9 1 (by omega)).extractIndex c)
    ((QRegister.block 10 6 (by omega)).extractIndex c)
    ((QRegister.block 16 1 (by omega)).extractIndex c)

/-- Branch of the pass at `b = 0`, read from the `11`-wire control `(xo, so, si)`. -/
noncomputable def liBranch11 (oddPass : Bool) (c : Fin (2 ^ 11)) : Unitary (2 ^ (2 * 76)) :=
  liPassBranch oddPass ((QRegister.block 0 9 (by omega)).extractIndex c)
    ((QRegister.block 9 1 (by omega)).extractIndex c) 0
    ((QRegister.block 10 1 (by omega)).extractIndex c)

theorem disjoint_rCtrl17_rSysUB (w_go w_gi : ℕ) :
    ((rAllUB w_go w_gi).compose (liCtrlInAnc w_go w_gi)).DisjointWires (rSysUB w_go w_gi) :=
  QRegister.disjoint_iff.mpr fun _ j ↦
    QRegister.disjoint_iff.mp (disjoint_rAllUB_rSysUB w_go w_gi) _ j

theorem disjoint_rCtrl11_rSysUB (w_go w_gi : ℕ) :
    ((rAllUB w_go w_gi).compose (liCtrl11InAnc w_go w_gi)).DisjointWires (rSysUB w_go w_gi) :=
  QRegister.disjoint_iff.mpr fun _ j ↦
    QRegister.disjoint_iff.mp (disjoint_rAllUB_rSysUB w_go w_gi) _ j

theorem liPassPure_eq_mux17 (oddPass : Bool) (w_go w_gi : ℕ) :
    liPassPure oddPass w_go w_gi =
      muxUnitary ((rAllUB w_go w_gi).compose (liCtrlInAnc w_go w_gi)) (rSysUB w_go w_gi)
        (disjoint_rCtrl17_rSysUB w_go w_gi) (liBranch17 oddPass) := by
  rw [passMux_pullback_ctrl (rAllUB w_go w_gi) (rSysUB w_go w_gi) (disjoint_rAllUB_rSysUB w_go w_gi)
    (liCtrlInAnc w_go w_gi)]
  unfold liPassPure
  refine passMux_congr _ _ fun a ↦ ?_
  dsimp only
  rw [decodeSelectCtrl_eq_compose]
  unfold liBranch17
  rw [← QRegister.extractIndex_compose, ← QRegister.extractIndex_compose,
    ← QRegister.extractIndex_compose, ← QRegister.extractIndex_compose, liCtrlInAnc_xo,
    liCtrlInAnc_so, liCtrlInAnc_b, liCtrlInAnc_si]

/-! ## Inner-work commutation -/

theorem disjoint_rCtrl17_rMidInnerUB (w_go w_gi : ℕ) :
    ((rAllUB w_go w_gi).compose (liCtrlInAnc w_go w_gi)).DisjointWires
      (rMidInnerUB w_go w_gi) := by
  rw [QRegister.disjoint_iff]
  intro i j h
  have hv := congrArg Fin.val h
  have := i.isLt
  have := j.isLt
  have hm : mOutUB w_go = 9 + w_go + 1 := rfl
  simp only [QRegister.compose_apply, QRegister.block_apply_val, liCtrlInAnc_val] at hv
  (try split_ifs at hv) <;> omega

theorem disjoint_rSysUB_rMidInnerUB (w_go w_gi : ℕ) :
    (rSysUB w_go w_gi).DisjointWires (rMidInnerUB w_go w_gi) := by
  rw [QRegister.disjoint_iff]
  intro i j h
  have hv := congrArg Fin.val h
  have := i.isLt
  have := j.isLt
  have hm : mOutUB w_go = 9 + w_go + 1 := rfl
  simp only [QRegister.compose_apply, QRegister.block_apply_val] at hv
  omega

theorem liPassPure_innerComm (oddPass : Bool) (w_go w_gi : ℕ) (A : Operator (2 ^ w_gi)) :
    (liPassPure oddPass w_go w_gi).1 * (rMidInnerUB w_go w_gi).embedMatrix A =
      (rMidInnerUB w_go w_gi).embedMatrix A * (liPassPure oddPass w_go w_gi).1 := by
  rw [liPassPure_eq_mux17]
  exact passMux_comm_embedMatrix_of_disjoint _ _ _ _ (disjoint_rCtrl17_rMidInnerUB w_go w_gi)
    (disjoint_rSysUB_rMidInnerUB w_go w_gi) _ A

/-! ## Projector and mid-core commutation -/

theorem disjoint_rXoUB_rSysUB (w_go w_gi : ℕ) :
    (rXoUB w_go w_gi).DisjointWires (rSysUB w_go w_gi) := by
  rw [QRegister.disjoint_iff]
  intro i j h
  have hv := congrArg Fin.val h
  have := i.isLt
  have := j.isLt
  simp only [QRegister.compose_apply, QRegister.block_apply_val] at hv
  omega

theorem disjoint_rXoUB_rMidCoreUB (w_go w_gi : ℕ) :
    (rXoUB w_go w_gi).DisjointWires ((rMidUB w_go w_gi).compose (rMidCoreLocLowBit w_gi)) := by
  rw [QRegister.disjoint_iff]
  intro i j h
  have hv := congrArg Fin.val h
  have := i.isLt
  have := j.isLt
  have hm : mOutUB w_go = 9 + w_go + 1 := rfl
  simp only [QRegister.compose_apply, QRegister.block_apply_val] at hv
  omega

theorem disjoint_rSysUB_rMidCoreUB (w_go w_gi : ℕ) :
    (rSysUB w_go w_gi).DisjointWires ((rMidUB w_go w_gi).compose (rMidCoreLocLowBit w_gi)) := by
  rw [QRegister.disjoint_iff]
  intro i j h
  have hv := congrArg Fin.val h
  have := i.isLt
  have := j.isLt
  have hm : mOutUB w_go = 9 + w_go + 1 := rfl
  simp only [QRegister.compose_apply, QRegister.block_apply_val] at hv
  omega

theorem disjoint_rCtrl11_rMidCoreUB (w_go w_gi : ℕ) :
    ((rAllUB w_go w_gi).compose (liCtrl11InAnc w_go w_gi)).DisjointWires
      ((rMidUB w_go w_gi).compose (rMidCoreLocLowBit w_gi)) := by
  rw [QRegister.disjoint_iff]
  intro i j h
  have hv := congrArg Fin.val h
  have := i.isLt
  have := j.isLt
  have hm : mOutUB w_go = 9 + w_go + 1 := rfl
  simp only [QRegister.compose_apply, QRegister.block_apply_val, liCtrl11InAnc_val] at hv
  (try split_ifs at hv) <;> omega

theorem rXoUB_eq_compose_rAllUB (w_go w_gi : ℕ) :
    rXoUB w_go w_gi = (rAllUB w_go w_gi).compose
      ((QRegister.block 0 (mOutUB w_go) (by dsimp [mAncUB]; omega)).compose (rXoLoc w_go)) :=
  CoherentAlias.qreg_ext fun j ↦ by
    simp only [QRegister.compose_apply, QRegister.block_apply_val]
    omega

theorem liPassPure_projComm (oddPass : Bool) (w_go w_gi : ℕ) (x : Fin (2 ^ 9)) :
    (rXoUB w_go w_gi).basisOutcomeProjector x * (liPassPure oddPass w_go w_gi).1 =
      (liPassPure oddPass w_go w_gi).1 * (rXoUB w_go w_gi).basisOutcomeProjector x := by
  have hc : ∀ B, (rXoUB w_go w_gi).basisOutcomeProjector x * (rSysUB w_go w_gi).embedMatrix B =
      (rSysUB w_go w_gi).embedMatrix B * (rXoUB w_go w_gi).basisOutcomeProjector x := fun B ↦
    (rXoUB w_go w_gi).embedMatrix_comm_of_disjoint (rSysUB w_go w_gi)
      (disjoint_rXoUB_rSysUB w_go w_gi) (compProj x) B
  unfold liPassPure
  dsimp only [muxUnitary]
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [← mul_assoc, passDiag_proj_comm (rXoUB w_go w_gi) (rAllUB w_go w_gi) x c]
  simp only [mul_assoc, hc]

theorem liPassPure_midCoreComm (oddPass : Bool) (w_go w_gi : ℕ) (x : Fin (2 ^ 9))
    (V : Unitary (2 ^ (6 + w_gi))) (hx : (liXoEquiv x).val < 76) :
    ((rXoUB w_go w_gi).basisOutcomeProjector x * (liPassPure oddPass w_go w_gi).1) *
      ((rMidUB w_go w_gi).compose (rMidCoreLocLowBit w_gi)).embedMatrix V.1 =
    ((rMidUB w_go w_gi).compose (rMidCoreLocLowBit w_gi)).embedMatrix V.1 *
      ((rXoUB w_go w_gi).basisOutcomeProjector x * (liPassPure oddPass w_go w_gi).1) := by
  have hS : (rXoUB w_go w_gi).basisOutcomeProjector x * (liPassPure oddPass w_go w_gi).1 =
      (rXoUB w_go w_gi).basisOutcomeProjector x *
        (muxUnitary ((rAllUB w_go w_gi).compose (liCtrl11InAnc w_go w_gi)) (rSysUB w_go w_gi)
          (disjoint_rCtrl11_rSysUB w_go w_gi) (liBranch11 oddPass)).1 := by
    rw [rXoUB_eq_compose_rAllUB, passMux_pullback_ctrl (rAllUB w_go w_gi) (rSysUB w_go w_gi)
      (disjoint_rAllUB_rSysUB w_go w_gi) (liCtrl11InAnc w_go w_gi)]
    unfold liPassPure
    refine passProj_mul_mux_congr _ _ _ _ _ _ _ fun a ha ↦ ?_
    dsimp only
    rw [decodeSelectCtrl_eq_compose]
    unfold liBranch11
    rw [← QRegister.extractIndex_compose, ← QRegister.extractIndex_compose,
      ← QRegister.extractIndex_compose, liCtrl11InAnc_xo, liCtrl11InAnc_so, liCtrl11InAnc_si, ha]
    exact liPassBranch_oneBody_b_indep _ _ _ _ _ _ hx
  have hE : (muxUnitary ((rAllUB w_go w_gi).compose (liCtrl11InAnc w_go w_gi)) (rSysUB w_go w_gi)
      (disjoint_rCtrl11_rSysUB w_go w_gi) (liBranch11 oddPass)).1 *
        ((rMidUB w_go w_gi).compose (rMidCoreLocLowBit w_gi)).embedMatrix V.1 =
      ((rMidUB w_go w_gi).compose (rMidCoreLocLowBit w_gi)).embedMatrix V.1 *
        (muxUnitary ((rAllUB w_go w_gi).compose (liCtrl11InAnc w_go w_gi)) (rSysUB w_go w_gi)
          (disjoint_rCtrl11_rSysUB w_go w_gi) (liBranch11 oddPass)).1 :=
    passMux_comm_embedMatrix_of_disjoint _ _ _ _ (disjoint_rCtrl11_rMidCoreUB w_go w_gi)
      (disjoint_rSysUB_rMidCoreUB w_go w_gi) _ V.1
  have hX : (rXoUB w_go w_gi).basisOutcomeProjector x *
        ((rMidUB w_go w_gi).compose (rMidCoreLocLowBit w_gi)).embedMatrix V.1 =
      ((rMidUB w_go w_gi).compose (rMidCoreLocLowBit w_gi)).embedMatrix V.1 *
        (rXoUB w_go w_gi).basisOutcomeProjector x :=
    (rXoUB w_go w_gi).embedMatrix_comm_of_disjoint _ (disjoint_rXoUB_rMidCoreUB w_go w_gi)
      (compProj x) V.1
  rw [hS]
  simp only [mul_assoc, hE]
  simp only [← mul_assoc, hX]

/-! ## Frozen statements -/

theorem liPassCat_oneBodyMidCoreComm (oddPass : Bool) (wOuter wInner2 : ℕ) :
    LiOneBodyMidCoreComm (liPassCat oddPass wOuter wInner2) := by
  have e1 : ∀ x : Fin (2 ^ 9),
      (rXoPolyInCatLowBit wOuter wInner2 11).basisOutcomeProjector x =
        (rUBInCat wOuter wInner2 11).embedMatrix
          ((rXoUB wOuter wInner2).basisOutcomeProjector x) := fun x ↦ by
    unfold QRegister.basisOutcomeProjector
    exact QRegister.embedMatrix_compose _ _ _
  refine ⟨fun x ↦ ?_, fun x V hx ↦ ?_⟩
  · rw [e1]
    unfold liPassCat
    rw [QRegister.embedUnitary_val]
    simp only [← QRegister.embedMatrix_mul]
    rw [liPassPure_projComm]
  · have e2 : (rMidCoreInCatLowBit wOuter wInner2 11).embedMatrix V.1 =
        (rUBInCat wOuter wInner2 11).embedMatrix
          (((rMidUB wOuter wInner2).compose (rMidCoreLocLowBit wInner2)).embedMatrix V.1) := by
      rw [show rMidCoreInCatLowBit wOuter wInner2 11 = (rUBInCat wOuter wInner2 11).compose
          ((rMidUB wOuter wInner2).compose (rMidCoreLocLowBit wInner2)) from
          QRegister.compose_assoc _ _ _, QRegister.embedMatrix_compose]
    rw [e1, e2]
    unfold liPassCat
    rw [QRegister.embedUnitary_val]
    simp only [← QRegister.embedMatrix_mul]
    rw [liPassPure_midCoreComm oddPass wOuter wInner2 x V hx]

theorem liPassCat_innerComm (oddPass : Bool) (wOuter wInner2 : ℕ) (A : Operator (2 ^ wInner2)) :
    (liPassCat oddPass wOuter wInner2).1 * (rMidInnerInCat wOuter wInner2 11).embedMatrix A =
      (rMidInnerInCat wOuter wInner2 11).embedMatrix A * (liPassCat oddPass wOuter wInner2).1 := by
  unfold liPassCat rMidInnerInCat
  rw [QRegister.embedUnitary_val, QRegister.embedMatrix_compose]
  simp only [← QRegister.embedMatrix_mul]
  rw [liPassPure_innerComm]

end QC14.RouteA.Select.Pass

end
