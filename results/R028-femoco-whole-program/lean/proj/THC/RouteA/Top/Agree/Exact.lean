/-
Copyright 2026 doubleMcyber. Licensed under the Apache License, Version 2.0.
-/
module

public import THC.RouteA.Top.Agree.Half
public import THC.RouteA.Prep.Layout

/-!
# `liHBlocked` as an outer-weighted sum of exact half-step operators (QC14 route A, unit U8a)

Any `prepOut` with the `LiPrepOutValidPerm512 liXoEquiv` weights reproduces the spin-blocked SOS
form of `liHBlocked` when each outer row carries its exact half-step operator `liExHalf`.
-/

@[expose] public section

namespace QC14.RouteA.Top.Agree

open QuantumComputationSpecs QuantumComputationSpecs.Algorithms
  QuantumComputationSpecs.Algorithms.P450GroundEnergy
  QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution
open QuantumComputation.Specs QuantumComputation.Specs.P450
open QC14.E8.LiSpec QC14.E8.LiData QC14.RouteA.LiDataArrays
open QC14.RouteA.Select
open Operator Matrix
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator

attribute [local irreducible] leafAngles1 leafAngles2 leafAngles3 oneBodyAngles outerZ outerF innerW
  sOuterMant sOuterExp sInnerMant sInnerExp leafAngleTableArr oneBodyAngleTableArr outerZArr
  outerFArr innerWArr sOuterMantArr sOuterExpArr sInnerMantArr sInnerExpArr
  oneBodyWeightInt fragmentWeightNat innerMantissa lamOuter zTilde fOuter wTilde sInner sOuter
  leafVec oneBodyVec

/-- Exact half-step operator of outer row `x` with outer spin `so`. -/
noncomputable def liExHalf (x : Fin (2 ^ 9)) (so : Fin 2) : Operator (2 ^ (2 * 76)) :=
  if h : x.val < 285 then liBlockedFragmentLCU ⟨x.val / 19, by omega⟩ ⟨x.val % 19, by omega⟩
  else if h2 : x.val < 361 then liBlockedOneBodyProjector ⟨x.val - 285, by omega⟩ so
  else 0

/-- `Eᴴ E` for the exact half-step operator. -/
noncomputable def liExT (x : Fin (2 ^ 9)) (so : Fin 2) : Operator (2 ^ (2 * 76)) :=
  (liExHalf x so)ᴴ * liExHalf x so

theorem liExHalf_frag (i : Fin 285) (so : Fin 2) :
    liExHalf ⟨i.val, by omega⟩ so = liBlockedFragmentLCU ⟨i.val / 19, by omega⟩ ⟨i.val % 19, by omega⟩ := by
  unfold liExHalf
  rw [dif_pos i.isLt]

theorem liExHalf_oneBody (k : Fin 76) (so : Fin 2) :
    liExHalf ⟨285 + k.val, by omega⟩ so = liBlockedOneBodyProjector k so := by
  unfold liExHalf
  rw [dif_neg (show ¬ (285 + k.val < 285) by omega), dif_pos (show 285 + k.val < 361 by omega)]
  exact congrArg (fun k' ↦ liBlockedOneBodyProjector k' so) (Fin.ext (by dsimp only; omega))

theorem liExHalf_high (j : Fin 151) (so : Fin 2) : liExHalf ⟨361 + j.val, by omega⟩ so = 0 := by
  unfold liExHalf
  rw [dif_neg (show ¬ (361 + j.val < 285) by omega), dif_neg (show ¬ (361 + j.val < 361) by omega)]

/-- Outer fiber weight of `(x, so)`. -/
noncomputable def liOutW (prepOut : Unitary (2 ^ mOutUB 9)) (x : Fin (2 ^ 9)) (so : Fin 2) : ℝ :=
  ∑ o' ∈ Finset.univ.filter (fun o' : Fin (2 ^ mOutUB 9) ↦ liOutKey o' = (x, so)),
    Complex.normSq (prepOut.1 o' 0)
where
  /-- Outer `(xo, σ_out)` key, typed `Fin (2 ^ 9) × Fin 2`. -/
  liOutKey (o' : Fin (2 ^ mOutUB 9)) : Fin (2 ^ 9) × Fin 2 :=
    ((rXoLoc 9).extractIndex o', (rSigOutLoc 9).extractIndex o')

theorem liOuter_fiber (prepOut : Unitary (2 ^ mOutUB 9)) :
    ∑ o' : Fin (2 ^ mOutUB 9), (Complex.normSq (prepOut.1 o' 0) : ℂ) •
        liExT ((rXoLoc 9).extractIndex o') ((rSigOutLoc 9).extractIndex o') =
      ∑ x : Fin (2 ^ 9), ∑ so : Fin 2, (liOutW prepOut x so : ℂ) • liExT x so :=
  (liSum_smul_fiberwise liOutW.liOutKey (fun o' ↦ Complex.normSq (prepOut.1 o' 0))
    (fun o' ↦ liExT ((rXoLoc 9).extractIndex o') ((rSigOutLoc 9).extractIndex o'))
    (fun p ↦ liExT p.1 p.2) (fun _ ↦ rfl)).trans (Fintype.sum_prod_type _)

theorem liOutW_eq (prepOut : Unitary (2 ^ mOutUB 9))
    (hValid : Prep.LiPrepOutValidPerm512 liXoEquiv prepOut) (x : Fin (2 ^ 9)) (hx : x.val < 361)
    (so : Fin 2) :
    liOutW prepOut x so =
      if h : (liXoEquiv x).val < 361 then
        (Prep.liOuterWeightNat ⟨(liXoEquiv x).val, h⟩ : ℝ) / (2 * 92416)
      else 0 := by
  have h : (∑ o' ∈ Finset.univ.filter (fun o' : Fin (2 ^ mOutUB 9) ↦
      ((rXoLoc 9).extractIndex o').val = x.val ∧ (rSigOutLoc 9).extractIndex o' = so),
      Complex.normSq (prepOut.1 o' 0)) =
      if h : (liXoEquiv x).val < 361 then
        (Prep.liOuterWeightNat ⟨(liXoEquiv x).val, h⟩ : ℝ) / (2 * 92416)
      else 0 := hValid.2 ⟨x.val, hx⟩ so
  rw [← h]
  unfold liOutW
  refine Finset.sum_congr (Finset.filter_congr fun o' _ ↦ ?_) fun _ _ ↦ rfl
  show ((rXoLoc 9).extractIndex o', (rSigOutLoc 9).extractIndex o') = (x, so) ↔ _
  rw [Prod.mk.injEq]
  exact and_congr_left' Fin.ext_iff

theorem liOutW_frag (prepOut : Unitary (2 ^ mOutUB 9))
    (hValid : Prep.LiPrepOutValidPerm512 liXoEquiv prepOut) (i : Fin 285) (so : Fin 2) :
    liOutW prepOut ⟨i.val, by omega⟩ so =
      (fragmentWeightNat ⟨i.val / 19, by omega⟩ ⟨i.val % 19, by omega⟩ : ℝ) / (2 * 92416) := by
  have hv : (liXoEquiv ⟨i.val, by omega⟩).val = i.val + 76 :=
    liXoEquiv_val_lt285 ⟨i.val, by omega⟩ i.isLt
  have hlt : (liXoEquiv ⟨i.val, by omega⟩).val < 361 := by omega
  rw [liOutW_eq prepOut hValid _ (by dsimp only; omega) so, dif_pos hlt]
  have hw : Prep.liOuterWeightNat ⟨(liXoEquiv ⟨i.val, by omega⟩).val, hlt⟩ =
      fragmentWeightNat ⟨i.val / 19, by omega⟩ ⟨i.val % 19, by omega⟩ := by
    unfold Prep.liOuterWeightNat
    rw [dif_neg (by dsimp only; omega)]
    congr 1 <;> exact Fin.ext (by dsimp only; omega)
  rw [hw]

theorem liOutW_oneBody (prepOut : Unitary (2 ^ mOutUB 9))
    (hValid : Prep.LiPrepOutValidPerm512 liXoEquiv prepOut) (k : Fin 76) (so : Fin 2) :
    liOutW prepOut ⟨285 + k.val, by omega⟩ so =
      ((oneBodyWeightInt k).natAbs : ℝ) / (2 * 92416) := by
  have hv : (liXoEquiv ⟨285 + k.val, by omega⟩).val = k.val := by
    rw [liXoEquiv_val_oneBody _ (by dsimp only; omega) (by dsimp only; omega)]
    dsimp only
    omega
  have hlt : (liXoEquiv ⟨285 + k.val, by omega⟩).val < 361 := by omega
  rw [liOutW_eq prepOut hValid _ (by dsimp only; omega) so, dif_pos hlt]
  have hw : Prep.liOuterWeightNat ⟨(liXoEquiv ⟨285 + k.val, by omega⟩).val, hlt⟩ =
      (oneBodyWeightInt k).natAbs := by
    unfold Prep.liOuterWeightNat
    rw [dif_pos (by dsimp only; omega)]
    exact congrArg (fun k' ↦ (oneBodyWeightInt k').natAbs) (Fin.ext (by dsimp only; omega))
  rw [hw]

/-! ## Index splits -/

theorem liSum_fin512 {M : Type*} [AddCommMonoid M] (f : Fin (2 ^ 9) → M) :
    ∑ x, f x = ∑ i : Fin 285, f ⟨i.val, by omega⟩ +
      (∑ k : Fin 76, f ⟨285 + k.val, by omega⟩ + ∑ j : Fin 151, f ⟨361 + j.val, by omega⟩) := by
  have h : ∑ x, f x = ∑ i : Fin (285 + (76 + 151)), f ⟨i.val, by omega⟩ := rfl
  rw [h, Fin.sum_univ_add, Fin.sum_univ_add]
  have e : ∀ (a b : Fin (2 ^ 9)), a.val = b.val → f a = f b :=
    fun a b hab ↦ congrArg f (Fin.ext hab)
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ ↦ e _ _ ?_)
    (congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ ↦ e _ _ ?_)
      (Finset.sum_congr rfl fun i _ ↦ e _ _ ?_))
  all_goals simp only [Fin.val_natAdd, Fin.val_castAdd]
  all_goals omega

theorem liSum_fin285 {M : Type*} [AddCommMonoid M] (g : Fin 15 → Fin 19 → M) :
    ∑ i : Fin 285, g ⟨i.val / 19, by omega⟩ ⟨i.val % 19, by omega⟩ = ∑ r, ∑ c, g r c := by
  rw [← Fintype.sum_prod_type']
  refine (Fintype.sum_equiv (finProdFinEquiv : Fin 15 × Fin 19 ≃ Fin 285)
    (fun p : Fin 15 × Fin 19 ↦ g p.1 p.2) _ fun p ↦ ?_).symm
  have hv : (finProdFinEquiv p : Fin (15 * 19)).val = p.2.val + 19 * p.1.val := rfl
  have h1 := p.1.isLt
  have h2 := p.2.isLt
  congr 1 <;> refine Fin.ext ?_ <;> dsimp only <;> rw [hv] <;> omega

/-! ## Coefficients -/

theorem liCoef_frag (r : Fin 15) (c : Fin 19) :
    ((2 * liLambda : ℝ) : ℂ) * ((2 * ((fragmentWeightNat r c : ℝ) / (2 * 92416)) : ℝ) : ℂ) =
      (fragmentOuterWeight r c : ℂ) := by
  rw [← Complex.ofReal_mul, fragmentOuterWeight_eq]
  congr 1
  unfold liLambda
  ring

theorem liCoef_oneBody (k : Fin 76) :
    ((2 * liLambda : ℝ) : ℂ) * ((((oneBodyWeightInt k).natAbs : ℝ) / (2 * 92416) : ℝ) : ℂ) =
      ((|(zTilde k : ℝ)| : ℝ) : ℂ) := by
  rw [← Complex.ofReal_mul]
  congr 1
  have hl : (0 : ℝ) < (lamOuter : ℝ) := lamOuter_pos
  rw [natAbs_cast_real, zTilde_eq_weightInt]
  push_cast
  rw [abs_div, abs_mul, abs_of_pos hl, abs_of_pos (by norm_num : (0 : ℝ) < 92416)]
  unfold liLambda
  ring

/-! ## The exact identity -/

theorem liHBlocked_eq_exHalf (prepOut : Unitary (2 ^ mOutUB 9))
    (hValid : Prep.LiPrepOutValidPerm512 liXoEquiv prepOut) :
    liHBlocked = (liLowerBound : ℂ) • 1 +
      ((2 * liLambda : ℝ) : ℂ) • ∑ o' : Fin (2 ^ mOutUB 9),
        (Complex.normSq (prepOut.1 o' 0) : ℂ) •
          liExT ((rXoLoc 9).extractIndex o') ((rSigOutLoc 9).extractIndex o') := by
  rw [liHBlocked_eq_blockedSos, liOuter_fiber, liSum_fin512]
  have hF : ∀ i : Fin 285, ((2 * liLambda : ℝ) : ℂ) •
      ∑ so : Fin 2, (liOutW prepOut ⟨i.val, by omega⟩ so : ℂ) • liExT ⟨i.val, by omega⟩ so =
      (fragmentOuterWeight ⟨i.val / 19, by omega⟩ ⟨i.val % 19, by omega⟩ : ℂ) •
        ((liBlockedFragmentLCU ⟨i.val / 19, by omega⟩ ⟨i.val % 19, by omega⟩)ᴴ *
          liBlockedFragmentLCU ⟨i.val / 19, by omega⟩ ⟨i.val % 19, by omega⟩) := by
    intro i
    unfold liExT
    simp only [liExHalf_frag, liOutW_frag prepOut hValid, Fin.sum_univ_two]
    rw [← add_smul, smul_smul, ← Complex.ofReal_add, ← two_mul, liCoef_frag]
  have hO : ∀ k : Fin 76, ((2 * liLambda : ℝ) : ℂ) •
      ∑ so : Fin 2, (liOutW prepOut ⟨285 + k.val, by omega⟩ so : ℂ) •
        liExT ⟨285 + k.val, by omega⟩ so =
      ∑ σ : Fin 2, ((|(zTilde k : ℝ)| : ℝ) : ℂ) •
        ((liBlockedOneBodyProjector k σ)ᴴ * liBlockedOneBodyProjector k σ) := by
    intro k
    unfold liExT
    simp only [liExHalf_oneBody, liOutW_oneBody prepOut hValid, Finset.smul_sum, smul_smul,
      liCoef_oneBody]
  have hZ : ∀ j : Fin 151, ∑ so : Fin 2, (liOutW prepOut ⟨361 + j.val, by omega⟩ so : ℂ) •
      liExT ⟨361 + j.val, by omega⟩ so = 0 := by
    intro j
    unfold liExT
    simp only [liExHalf_high, Matrix.conjTranspose_zero, Matrix.zero_mul, smul_zero,
      Finset.sum_const_zero]
  rw [Finset.sum_eq_zero fun j _ ↦ hZ j, add_zero, smul_add, add_comm, Finset.smul_sum,
    Finset.smul_sum, Finset.sum_congr rfl fun k _ ↦ hO k, Finset.sum_congr rfl fun i _ ↦ hF i,
    liSum_fin285 (fun r c ↦ (fragmentOuterWeight r c : ℂ) •
      ((liBlockedFragmentLCU r c)ᴴ * liBlockedFragmentLCU r c))]
  abel

end QC14.RouteA.Top.Agree
