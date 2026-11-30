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

Modified 2026 (QC14 route A): adapted from DeepMind lean-discoveries a88de8f, NoNegSOSWalkAux.lean, for the Li instance.
-/
module

public import THC.RouteA.Select.PassRay
public import THC.RouteA.Prep.Inner.Layout
public import THC.RouteA.Engine.SelectSwapQROM

/-!
# `DNegInterface`: the Li `D_neg` phase on the `b ++ x` address (QC14 route A, U7 phase I)

`liDNegUB` duplicates the definition-only `dNegUB` of `Prep/Inner/Sign` (not an accepted import
of phase I) on the same register `liBXo15UB`.
-/

@[expose] public section

namespace QC14.RouteA.Select

open QuantumComputationSpecs QuantumComputationSpecs.Algorithms
  QuantumComputationSpecs.Algorithms.P450GroundEnergy
  QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution
open QuantumComputation.Specs QuantumComputation.Specs.P450
open QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution.BlockEncodingCore
  (muxUnitary muxUnitary_mulVec_of_proj)
open QC14.RouteA.Prep.Inner (liBXo15UB)
open QC14.RouteA.Select.Pass
open Operator Matrix Circuit QProg
open scoped Matrix ComplexOrder MatrixOrder Circuit.Notation

theorem matrix_eq_of_mulVec_single {n : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℂ} (h : ∀ g, A *ᵥ Pi.single g 1 = B *ᵥ Pi.single g 1) : A = B := by
  ext i g
  simpa only [Matrix.mulVec_single_one, Matrix.col_apply] using congrFun (h g) i

/-- Flat `15`-bit (`6` `b`-LSBs + `9` `xo'`-MSBs, `idx = 64 * xo' + b`) Boolean phase table. -/
def liDNegTable (dBit : Fin (2 ^ 9) → Fin (2 ^ 6) → Bool) (idx : ℕ) : Bool :=
  dBit ⟨(idx / 64) % 512, by omega⟩ ⟨idx % 64, by omega⟩

/-- `15`-wire diagonal `D_neg` phase unitary on `(b : 6) ++ (xo' : 9)`. -/
noncomputable def liDNegUnit (dBit : Fin (2 ^ 9) → Fin (2 ^ 6) → Bool) : Unitary (2 ^ 15) :=
  SelectSwapQROM.diagPhaseUnitary 15 32768 (liDNegTable dBit)

@[simp] theorem liDNegUnit_mul_self (dBit : Fin (2 ^ 9) → Fin (2 ^ 6) → Bool) :
    liDNegUnit dBit * liDNegUnit dBit = 1 :=
  SelectSwapQROM.diagPhaseUnitary_mul_self 15 32768 (liDNegTable dBit)

@[simp] theorem liDNegUnit_inv (dBit : Fin (2 ^ 9) → Fin (2 ^ 6) → Bool) :
    (liDNegUnit dBit)⁻¹ = liDNegUnit dBit :=
  inv_eq_of_mul_eq_one_right (liDNegUnit_mul_self dBit)

/-- Walk-space `D_neg` unitary on `nUB wOuter wInner2`. -/
noncomputable def liDNegUB (wOuter wInner2 : ℕ) (dBit : Fin (2 ^ 9) → Fin (2 ^ 6) → Bool) :
    Unitary (2 ^ nUB wOuter wInner2) := (liBXo15UB wOuter wInner2).embedUnitary (liDNegUnit dBit)

/-- Catalyzed walk-space `D_neg` unitary on `nUB wOuter wInner2 + 11`. -/
noncomputable def dNegCat (wOuter wInner2 : ℕ) (dBit : Fin (2 ^ 9) → Fin (2 ^ 6) → Bool) :
    Unitary (2 ^ (nUB wOuter wInner2 + 11)) :=
      (rUBInCat wOuter wInner2 11).embedUnitary (liDNegUB wOuter wInner2 dBit)

@[simp] theorem liDNegUB_mul_self (wOuter wInner2 : ℕ) (dBit : Fin (2 ^ 9) → Fin (2 ^ 6) → Bool) :
    liDNegUB wOuter wInner2 dBit * liDNegUB wOuter wInner2 dBit = 1 := by
  rw [liDNegUB, ← QRegister.embedUnitary_mul, liDNegUnit_mul_self, QRegister.embedUnitary_one]

@[simp] theorem liDNegUB_inv (wOuter wInner2 : ℕ) (dBit : Fin (2 ^ 9) → Fin (2 ^ 6) → Bool) :
    (liDNegUB wOuter wInner2 dBit)⁻¹ = liDNegUB wOuter wInner2 dBit :=
  inv_eq_of_mul_eq_one_right (liDNegUB_mul_self wOuter wInner2 dBit)

@[simp] theorem dNegCat_mul_self (wOuter wInner2 : ℕ) (dBit : Fin (2 ^ 9) → Fin (2 ^ 6) → Bool) :
    dNegCat wOuter wInner2 dBit * dNegCat wOuter wInner2 dBit = 1 := by
  rw [dNegCat, ← QRegister.embedUnitary_mul, liDNegUB_mul_self, QRegister.embedUnitary_one]

@[simp] theorem dNegCat_inv (wOuter wInner2 : ℕ) (dBit : Fin (2 ^ 9) → Fin (2 ^ 6) → Bool) :
    (dNegCat wOuter wInner2 dBit)⁻¹ = dNegCat wOuter wInner2 dBit :=
  inv_eq_of_mul_eq_one_right (dNegCat_mul_self wOuter wInner2 dBit)

theorem extractIndex_liBXo15UB_val {wOuter wInner2 : ℕ} (k : Fin (2 ^ nUB wOuter wInner2)) :
    ((liBXo15UB wOuter wInner2).extractIndex k).val =
      64 * ((rXoLoc wOuter).extractIndex ((rOutUB wOuter wInner2).extractIndex k)).val +
        ((rBLoc wInner2).extractIndex ((rMidUB wOuter wInner2).extractIndex k)).val := by
  let β := basisBits (nUB wOuter wInner2) k
  have hSplit : ((liBXo15UB wOuter wInner2).extractIndex k).val =
      2 ^ 6 * ((basisBits 9).symm
          (fun i ↦ β ((liBXo15UB wOuter wInner2).slice 6 9 (by decide) i))).val +
        ((basisBits 6).symm
          (fun i ↦ β ((liBXo15UB wOuter wInner2).slice 0 6 (by decide) i))).val :=
    SelectSwapQROM.localIdx_split_add (s := 6) (k := 9) (liBXo15UB wOuter wInner2) β
  have hOff : (liBXo15UB wOuter wInner2).slice 0 6 (by decide) =
      (rMidUB wOuter wInner2).compose (rBLoc wInner2) :=
    CoherentAlias.qreg_ext fun i ↦ congrArg Fin.val
      ((congrArg (liBXo15UB wOuter wInner2) (Fin.ext (by
        dsimp [QRegister.slice]
        omega))).trans
        (QRegister.concat_apply_left _ _ _ i))
  have hHi : (liBXo15UB wOuter wInner2).slice 6 9 (by decide) =
      (rOutUB wOuter wInner2).compose (rXoLoc wOuter) :=
    CoherentAlias.qreg_ext fun i ↦ congrArg Fin.val
      ((congrArg (liBXo15UB wOuter wInner2) (Fin.ext (by dsimp [QRegister.slice]))).trans
        (QRegister.concat_apply_right _ _ _ i))
  rw [hOff, hHi] at hSplit
  have hB : (basisBits 6).symm (fun i ↦ β (((rMidUB wOuter wInner2).compose (rBLoc wInner2))
      i)) =
      (rBLoc wInner2).extractIndex ((rMidUB wOuter wInner2).extractIndex k) :=
    (basisBits 6).injective <| funext fun i ↦ by
      rw [Equiv.apply_symm_apply]
      change β (((rMidUB wOuter wInner2).compose (rBLoc wInner2)) i) =
        basisBits 6 ((rBLoc wInner2).extractIndex ((rMidUB wOuter wInner2).extractIndex k)) i
      rw [QRegister.basisBits_extractIndex, QRegister.basisBits_extractIndex]
      rfl
  have hXo : (basisBits 9).symm (fun i ↦ β (((rOutUB wOuter wInner2).compose (rXoLoc wOuter))
      i)) =
      (rXoLoc wOuter).extractIndex ((rOutUB wOuter wInner2).extractIndex k) :=
    (basisBits 9).injective <| funext fun i ↦ by
      rw [Equiv.apply_symm_apply]
      change β (((rOutUB wOuter wInner2).compose (rXoLoc wOuter)) i) =
        basisBits 9 ((rXoLoc wOuter).extractIndex ((rOutUB wOuter wInner2).extractIndex k)) i
      rw [QRegister.basisBits_extractIndex, QRegister.basisBits_extractIndex]
      rfl
  rw [hB, hXo] at hSplit
  simpa using hSplit

theorem liDNegUB_apply_diagonal {wOuter wInner2 : ℕ} (dBit : Fin (2 ^ 9) → Fin (2 ^ 6) → Bool)
    (v : Fin (2 ^ nUB wOuter wInner2) → ℂ) (k : Fin (2 ^ nUB wOuter wInner2)) :
    ((liDNegUB wOuter wInner2 dBit).1 *ᵥ v) k =
      (if dBit ((rXoLoc wOuter).extractIndex ((rOutUB wOuter wInner2).extractIndex k))
          ((rBLoc wInner2).extractIndex ((rMidUB wOuter wInner2).extractIndex k))
        then (-1 : ℂ) else 1) * v k := by
  rw [liDNegUB, QRegister.embedUnitary_val]
  dsimp only [liDNegUnit, SelectSwapQROM.diagPhaseUnitary]
  rw [QRegister.embedMatrix_diagonal_mulVec (liBXo15UB wOuter wInner2) _ v k]
  set xo' := (rXoLoc wOuter).extractIndex ((rOutUB wOuter wInner2).extractIndex k)
  set b := (rBLoc wInner2).extractIndex ((rMidUB wOuter wInner2).extractIndex k)
  have hlt : ((liBXo15UB wOuter wInner2).extractIndex k).val < 32768 :=
    ((liBXo15UB wOuter wInner2).extractIndex k).isLt
  have hTab : liDNegTable dBit ((liBXo15UB wOuter wInner2).extractIndex k).val = dBit xo' b := by
    dsimp only [liDNegTable]
    rw [extractIndex_liBXo15UB_val k]
    have hb := b.isLt
    have hxo := xo'.isLt
    exact congrArg₂ dBit
      (Fin.ext (by
        change ((64 * xo'.val + b.val) / 64) % 512 = xo'.val
        omega))
      (Fin.ext (by
        change (64 * xo'.val + b.val) % 64 = b.val
        omega))
  simp only [hlt, true_and, hTab]

theorem liDNegUB_mulVec_embedKet {wOuter wInner2 : ℕ} (dBit : Fin (2 ^ 9) → Fin (2 ^ 6) → Bool)
    (ψ : Fin (2 ^ (2 * 76)) → ℂ) (o' : Fin (2 ^ mOutUB wOuter)) (m : Fin (2 ^ mMidUB wInner2)) :
    (liDNegUB wOuter wInner2 dBit).1 *ᵥ embedKet ψ o' m =
      (if dBit ((rXoLoc wOuter).extractIndex o') ((rBLoc wInner2).extractIndex m)
        then (-1 : ℂ) else 1) • embedKet ψ o' m := by
  funext k
  rw [liDNegUB_apply_diagonal, Pi.smul_apply, smul_eq_mul]
  dsimp [embedKet]
  by_cases h : (rOutUB wOuter wInner2).extractIndex k =
      o' ∧ (rMidUB wOuter wInner2).extractIndex k = m
  · rcases h with ⟨hOut, hMid⟩
    simp only [hOut, hMid, and_self, ↓reduceIte]
  · simp only [h, ↓reduceIte, mul_zero]

/-- `D_neg` acts as the identity off the valid fragments `x < 285`. -/
theorem liDNegUB_mulVec_embedKet_of_ge285 {wOuter wInner2 : ℕ}
    {dBit : Fin (2 ^ 9) → Fin (2 ^ 6) → Bool} (hd : LiValidDNegBit dBit)
    (ψ : Fin (2 ^ (2 * 76)) → ℂ) (o' : Fin (2 ^ mOutUB wOuter)) (m : Fin (2 ^ mMidUB wInner2))
    (h285 : 285 ≤ ((rXoLoc wOuter).extractIndex o').val) :
    (liDNegUB wOuter wInner2 dBit).1 *ᵥ embedKet ψ o' m = embedKet ψ o' m := by
  rw [liDNegUB_mulVec_embedKet, hd.2 _ _ h285]
  simp only [Bool.false_eq_true, ↓reduceIte, one_smul]

theorem embedUnitary_diagPhaseUnitary_comm_muxUnitary {N c t k L : ℕ}
    (rCtrl : QRegister c N) (rTgt : QRegister t N) (hDisj : rCtrl.DisjointWires rTgt)
    (F : Fin (2 ^ c) → Unitary (2 ^ t)) (rIdx : QRegister k N) (P : ℕ → Bool)
    (hIdxTgt : rIdx.DisjointWires rTgt) :
    muxUnitary rCtrl rTgt hDisj F * rIdx.embedUnitary (SelectSwapQROM.diagPhaseUnitary k L P) =
      rIdx.embedUnitary (SelectSwapQROM.diagPhaseUnitary k L P) *
        muxUnitary rCtrl rTgt hDisj F := by
  let d : Fin (2 ^ k) → ℂ := fun idx ↦ if idx.val < L ∧ P idx.val then (-1 : ℂ) else 1
  let D : Operator (2 ^ N) := rIdx.embedMatrix (Matrix.diagonal d)
  have hD (v : Fin (2 ^ N) → ℂ) (g : Fin (2 ^ N)) : (D *ᵥ v) g = d (rIdx.extractIndex g) * v g :=
    QRegister.embedMatrix_diagonal_mulVec rIdx d v g
  have hTerm (x : Fin (2 ^ c)) (v : Fin (2 ^ N) → ℂ) :
      (rCtrl.basisOutcomeProjector x * (rTgt.embedMatrix (F x).1 * D)) *ᵥ v =
        (D * (rCtrl.basisOutcomeProjector x * rTgt.embedMatrix (F x).1)) *ᵥ v := by
    funext g
    simp only [← Matrix.mulVec_mulVec]
    rw [rCtrl.basisOutcomeProjector_mulVec, hD, rCtrl.basisOutcomeProjector_mulVec]
    by_cases hx : rCtrl.extractIndex g = x
    · simp only [hx, ↓reduceIte]
      rw [rTgt.embedMatrix_mulVec_apply, rTgt.embedMatrix_mulVec_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun t' _ ↦ ?_
      change (F x).1 (rTgt.extractIndex g) t' * (D *ᵥ v) (rTgt.replaceIndex g t') =
        d (rIdx.extractIndex g) * ((F x).1 (rTgt.extractIndex g) t' * v (rTgt.replaceIndex g t'))
      rw [hD, rIdx.extractIndex_replaceIndex_of_disjoint rTgt hIdxTgt g t']
      ring
    · simp only [hx, ↓reduceIte, mul_zero]
  apply Subtype.ext
  rw [Submonoid.coe_mul, Submonoid.coe_mul, QRegister.embedUnitary_val]
  dsimp only [SelectSwapQROM.diagPhaseUnitary, muxUnitary]
  refine matrix_eq_of_mulVec_single fun j ↦ ?_
  rw [Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mulVec, Matrix.sum_mulVec]
  exact Finset.sum_congr rfl fun x _ ↦ by
    simpa only [Matrix.mul_assoc] using hTerm x (Pi.single j 1)

theorem disjoint_liBXo15UB_rSysUB (wOuter wInner2 : ℕ) :
    (liBXo15UB wOuter wInner2).DisjointWires (rSysUB wOuter wInner2) :=
  QRegister.disjoint_iff.mpr fun i j h ↦ by
    by_cases hi : i.val < 6
    · rw [show i = Fin.castAdd 9 ⟨i.val, hi⟩ from Fin.ext rfl,
        liBXo15UB, QRegister.concat_apply_left] at h
      exact (disjoint_rSysUB_rMidUB wOuter wInner2).ne j _ h.symm
    · have hiLt := i.isLt
      rw [show i = Fin.natAdd 6 (⟨i.val - 6, by omega⟩ : Fin 9) from
          Fin.ext (by
            dsimp
            omega),
        liBXo15UB, QRegister.concat_apply_right] at h
      exact (disjoint_rSysUB_rOutUB wOuter wInner2).ne j _ h.symm

theorem liPassPure_comm_liDNegUB (oddPass : Bool) (wOuter wInner2 : ℕ)
    (dBit : Fin (2 ^ 9) → Fin (2 ^ 6) → Bool) :
    liPassPure oddPass wOuter wInner2 * liDNegUB wOuter wInner2 dBit =
      liDNegUB wOuter wInner2 dBit * liPassPure oddPass wOuter wInner2 :=
  embedUnitary_diagPhaseUnitary_comm_muxUnitary _ _ _ _ _ _ (disjoint_liBXo15UB_rSysUB wOuter
    wInner2)

/-- On valid fragments (`x < 285`, `b < 58`), `D_neg` on either side of a pass cancels the inner
negation sign. -/
theorem liDNegUB_mul_liPass_twoBody {wOuter wInner2 : ℕ}
    {dBit : Fin (2 ^ 9) → Fin (2 ^ 6) → Bool} (hd : LiValidDNegBit dBit) (oddPass : Bool)
    (ψ : Fin (2 ^ (2 * 76)) → ℂ) (o' : Fin (2 ^ mOutUB wOuter)) (m : Fin (2 ^ mMidUB wInner2))
    (hxo' : ((rXoLoc wOuter).extractIndex o').val < 285)
    (hb : ((rBLoc wInner2).extractIndex m).val < 58) :
    let br := liBranchUnitary (liXoEquiv ((rXoLoc wOuter).extractIndex o'))
      ((rSigOutLoc wOuter).extractIndex o') ((rBLoc wInner2).extractIndex m)
      ((rSigInLoc wInner2).extractIndex m)
    ((liDNegUB wOuter wInner2 dBit * liPassPure oddPass wOuter wInner2).1 *ᵥ embedKet ψ
        o' m =
        embedKet (br.1 *ᵥ ψ) o' m) ∧
      ((liPassPure oddPass wOuter wInner2 * liDNegUB wOuter wInner2 dBit).1 *ᵥ embedKet
        ψ o' m =
        embedKet (br.1 *ᵥ ψ) o' m) := by
  dsimp only
  have hP := liPass_mulVec_twoBody_noNeg oddPass ψ o' m hxo' hb
  dsimp only at hP
  have hD := liDNegUB_mulVec_embedKet (wOuter := wOuter) (wInner2 := wInner2) dBit
    ((liBranchUnitary (liXoEquiv ((rXoLoc wOuter).extractIndex o'))
      ((rSigOutLoc wOuter).extractIndex o') ((rBLoc wInner2).extractIndex m)
      ((rSigInLoc wInner2).extractIndex m)).1 *ᵥ ψ) o' m
  rw [hd.1 _ _ hxo' hb] at hD
  have h1 : (liDNegUB wOuter wInner2 dBit * liPassPure oddPass wOuter wInner2).1 *ᵥ
      embedKet ψ o' m =
      embedKet ((liBranchUnitary (liXoEquiv ((rXoLoc wOuter).extractIndex o'))
        ((rSigOutLoc wOuter).extractIndex o') ((rBLoc wInner2).extractIndex m)
        ((rSigInLoc wInner2).extractIndex m)).1 *ᵥ ψ) o' m := by
    rw [Submonoid.coe_mul, ← Matrix.mulVec_mulVec, hP]
    split_ifs at hD ⊢ with hn
    · rw [Matrix.mulVec_smul, hD, smul_smul]
      norm_num
    · rw [hD, one_smul]
  refine ⟨h1, ?_⟩
  rw [liPassPure_comm_liDNegUB]
  exact h1

end QC14.RouteA.Select
