/-
Copyright 2026 doubleMcyber. Licensed under the Apache License, Version 2.0.
-/
module

public import THC.RouteA.Top.AgreeDefs
public import THC.RouteA.Select.IdealBranch

/-!
# Spin-blocked SOS form of `liHBlocked` (QC14 route A, unit U8a)

Conjugating `thcHamiltonian_sub_lowerBound_eq_sos` by the fermionic uninterleave permutation
turns every `orbitalReflection` into `blockedOrbitalReflection`.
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
open scoped Matrix ComplexOrder MatrixOrder

attribute [local irreducible] leafAngles1 leafAngles2 leafAngles3 oneBodyAngles outerZ outerF innerW
  sOuterMant sOuterExp sInnerMant sInnerExp leafAngleTableArr oneBodyAngleTableArr outerZArr
  outerFArr innerWArr sOuterMantArr sOuterExpArr sInnerMantArr sInnerExpArr
  oneBodyWeightInt fragmentWeightNat innerMantissa lamOuter zTilde fOuter wTilde sInner sOuter
  leafVec oneBodyVec

/-- Spin-blocked one-body projector `(1 - sgn(t_k) R^{blk}_{φ_k, σ}) / 2`. -/
noncomputable def liBlockedOneBodyProjector (k : Fin 76) (σ : Fin 2) : Operator (2 ^ (2 * 76)) :=
  (2 : ℂ)⁻¹ • (1 - (oneBodySign k : ℂ) • blockedOrbitalReflection (oneBodyVec k) σ)

/-- Spin-blocked fragment LCU operator. -/
noncomputable def liBlockedFragmentLCU (r : Fin 15) (c : Fin 19) : Operator (2 ^ (2 * 76)) :=
  ((14848 : ℂ)⁻¹) •
    ((innerMantissa r c 57 : ℂ) • (1 : Operator (2 ^ (2 * 76))) -
      ∑ b : Fin 57, ∑ σ : Fin 2,
        ((innerMantissa r c b.castSucc : ℂ) / 2) •
          blockedOrbitalReflection (leafVec (leafIndex r b)) σ)

/-- Conjugation by the uninterleave permutation. -/
noncomputable def liConj (X : Operator (2 ^ (2 * 76))) : Operator (2 ^ (2 * 76)) :=
  (fswapUninterleave 76).eval.1 * X * (fswapUninterleave 76).eval.1ᴴ

theorem liU_mul_conjTranspose :
    (fswapUninterleave 76).eval.1 * (fswapUninterleave 76).eval.1ᴴ = 1 := by
  rw [← Matrix.star_eq_conjTranspose]; exact (fswapUninterleave 76).eval.2.2

theorem liU_conjTranspose_mul :
    (fswapUninterleave 76).eval.1ᴴ * (fswapUninterleave 76).eval.1 = 1 := by
  rw [← Matrix.star_eq_conjTranspose]; exact (fswapUninterleave 76).eval.2.1

theorem liConj_add (X Y : Operator (2 ^ (2 * 76))) : liConj (X + Y) = liConj X + liConj Y := by
  unfold liConj; rw [Matrix.mul_add, Matrix.add_mul]

theorem liConj_sub (X Y : Operator (2 ^ (2 * 76))) : liConj (X - Y) = liConj X - liConj Y := by
  unfold liConj; rw [Matrix.mul_sub, Matrix.sub_mul]

theorem liConj_smul (a : ℂ) (X : Operator (2 ^ (2 * 76))) : liConj (a • X) = a • liConj X := by
  unfold liConj; rw [mul_smul_comm, smul_mul_assoc]

theorem liConj_one : liConj 1 = 1 := by
  unfold liConj; rw [Matrix.mul_one, liU_mul_conjTranspose]

theorem liConj_sum {ι : Type*} (s : Finset ι) (f : ι → Operator (2 ^ (2 * 76))) :
    liConj (∑ i ∈ s, f i) = ∑ i ∈ s, liConj (f i) := by
  unfold liConj; rw [Finset.mul_sum, Finset.sum_mul]

theorem liConj_conjTranspose_mul_self (X : Operator (2 ^ (2 * 76))) :
    liConj (Xᴴ * X) = (liConj X)ᴴ * liConj X := by
  unfold liConj
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (fswapUninterleave 76).eval.1ᴴ (fswapUninterleave 76).eval.1,
    liU_conjTranspose_mul, Matrix.one_mul]

theorem liConj_orbitalReflection (u : Fin 76 → ℝ) (σ : Fin 2) :
    liConj (orbitalReflection 76 u σ) = blockedOrbitalReflection u σ :=
  fswapUninterleave_conj_orbitalReflection u σ

theorem liConj_oneBodyProjector (k : Fin 76) (σ : Fin 2) :
    liConj (oneBodyProjector k σ) = liBlockedOneBodyProjector k σ := by
  unfold oneBodyProjector liBlockedOneBodyProjector
  rw [liConj_smul, liConj_sub, liConj_one, liConj_smul, liConj_orbitalReflection]

theorem liConj_fragmentLCU (r : Fin 15) (c : Fin 19) :
    liConj (fragmentLCU r c) = liBlockedFragmentLCU r c := by
  unfold fragmentLCU liBlockedFragmentLCU
  simp only [liConj_smul, liConj_sub, liConj_one, liConj_sum, liConj_orbitalReflection]

/-- Spin-blocked SOS decomposition of `liHBlocked`. -/
theorem liHBlocked_eq_blockedSos :
    liHBlocked = (liLowerBound : ℂ) • 1 +
      ((∑ k : Fin 76, ∑ σ : Fin 2,
        ((|(zTilde k : ℝ)| : ℝ) : ℂ) •
          ((liBlockedOneBodyProjector k σ)ᴴ * liBlockedOneBodyProjector k σ)) +
      (∑ r : Fin 15, ∑ c : Fin 19,
        (fragmentOuterWeight r c : ℂ) •
          ((liBlockedFragmentLCU r c)ᴴ * liBlockedFragmentLCU r c))) := by
  have h := thcHamiltonian_sub_lowerBound_eq_sos
  rw [sub_eq_iff_eq_add'] at h
  change liConj (thcHamiltonian liDfthc) = _
  rw [h]
  simp only [liConj_add, liConj_smul, liConj_one, liConj_sum, liConj_conjTranspose_mul_self,
    liConj_oneBodyProjector, liConj_fragmentLCU]

end QC14.RouteA.Top.Agree
