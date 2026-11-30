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

Modified 2026 (QC14 route A): adapted from DeepMind lean-discoveries a88de8f,
OuterAliasPrep.lean (preservesWires_mul, preservesWires_embedMatrix_of_disjoint) and
ZeroCmp20OuterParam.lean (preservesWires_conj_embedEquiv, outerConjPreservesZero_of_disjoint,
outerConjPreservesZero_mul_left_equiv) for the Li outer unit of unit U5 phase F.
-/
module

public import THC.RouteA.Prep.Column.Col

/-!
# U5 phase F: wire preservation of the outer unit under conjugation

`liPrepOutUnit u = (D · S · X) · Init(u)` with `D · S · X` a basis permutation (`liPostBits`) and
`Init(u)` supported on the 14 non-tag wires, so conjugation keeps the tag wires.
-/

@[expose] public section

namespace QC14.RouteA.Prep

open QuantumComputationSpecs QuantumComputationSpecs.Algorithms
  QuantumComputationSpecs.Algorithms.P450GroundEnergy
  QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution
open QuantumComputation.Specs QuantumComputation.Specs.P450
open QC14.RouteA.Select
open QC14.RouteA.Prep.OuterWeights.GroverUniform
open QC14.RouteA.Prep.Route
open Operator Matrix QProg
open scoped Matrix ComplexOrder MatrixOrder

theorem liPres_mul {N : ℕ} {A B : Operator (2 ^ N)} {T : Finset (Wire N)}
    (hA : LiPreservesWires A T) (hB : LiPreservesWires B T) :
    LiPreservesWires (A * B) T := by
  intro i j ⟨w, hw, hij⟩
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  by_cases hik : basisBits N i w = basisBits N k w
  · rw [hB k j ⟨w, hw, fun hkj ↦ hij (hik.trans hkj)⟩, mul_zero]
  · rw [hA i k ⟨w, hw, hik⟩, zero_mul]

theorem liPres_embed_disjoint {N k : ℕ} (r : QRegister k N)
    (M : Operator (2 ^ k)) (T : Finset (Wire N)) (hDisj : Disjoint r.image T) :
    LiPreservesWires (r.embedMatrix M) T := by
  intro i j ⟨w, hw, hij⟩
  have hcol : (r.embedMatrix M) i j =
      ((r.embedMatrix M) *ᵥ CoherentAlias.ket (basisBits N j)) i := by
    simp [CoherentAlias.ket, basisState]
  rw [hcol, CoherentAlias.embedMatrix_mulVec_ket, Finset.sum_apply]
  refine Finset.sum_eq_zero fun l _ ↦ ?_
  have hwNot : w ∉ Set.range r.wires := by
    rintro ⟨u, rfl⟩
    exact Finset.disjoint_left.mp hDisj ((QRegister.mem_image r _).mpr ⟨u, rfl⟩) hw
  have hne : (basisBits N).symm (CoherentAlias.writeReg (basisBits N j) r (basisBits k l)) ≠ i := by
    intro heq
    apply hij
    have hwEq := congrFun (congrArg (basisBits N) heq) w
    rw [CoherentAlias.basisBits_symm_apply,
      CoherentAlias.writeReg_apply_of_not_mem _ _ _ w hwNot] at hwEq
    exact hwEq.symm
  simp [CoherentAlias.ket, basisState, hne.symm]

theorem liPres_conj_embedEquiv {N k : ℕ} {A : Operator (2 ^ N)}
    {T : Finset (Wire N)} (hA : LiPreservesWires A T)
    (rSub : QRegister k N) (hSub : rSub.image ⊆ T)
    (U : Unitary (2 ^ k)) (perm : Equiv.Perm (BitAssignment k))
    (hUk : ∀ γ : BitAssignment k,
      U.1.mulVec (CoherentAlias.ket γ) = CoherentAlias.ket (perm γ)) :
    LiPreservesWires ((rSub.embedUnitary U)⁻¹.1 * A * (rSub.embedUnitary U).1) T := by
  let gFwd : BitAssignment N → BitAssignment N :=
    fun β ↦ CoherentAlias.writeReg β rSub (perm (fun i ↦ β (rSub i)))
  let gInv : BitAssignment N → BitAssignment N :=
    fun β ↦ CoherentAlias.writeReg β rSub (perm.symm (fun i ↦ β (rSub i)))
  have hgLeft (β : BitAssignment N) : gInv (gFwd β) = β := by
    funext w
    by_cases hw : w ∈ Set.range rSub.wires
    · obtain ⟨i, rfl⟩ := hw
      dsimp only [gInv, gFwd]
      rw [CoherentAlias.writeReg_apply_reg]
      have hfn : (fun j ↦ CoherentAlias.writeReg β rSub (perm fun u ↦ β (rSub u)) (rSub j)) =
          perm (fun u ↦ β (rSub u)) :=
        funext fun j ↦ CoherentAlias.writeReg_apply_reg _ _ _ j
      rw [hfn, perm.symm_apply_apply]
    · dsimp only [gInv, gFwd]
      rw [CoherentAlias.writeReg_apply_of_not_mem _ _ _ w hw,
        CoherentAlias.writeReg_apply_of_not_mem _ _ _ w hw]
  have hgRight (β : BitAssignment N) : gFwd (gInv β) = β := by
    funext w
    by_cases hw : w ∈ Set.range rSub.wires
    · obtain ⟨i, rfl⟩ := hw
      dsimp only [gInv, gFwd]
      rw [CoherentAlias.writeReg_apply_reg]
      have hfn : (fun j ↦ CoherentAlias.writeReg β rSub (perm.symm fun u ↦ β (rSub u)) (rSub j)) =
          perm.symm (fun u ↦ β (rSub u)) :=
        funext fun j ↦ CoherentAlias.writeReg_apply_reg _ _ _ j
      rw [hfn, perm.apply_symm_apply]
    · dsimp only [gInv, gFwd]
      rw [CoherentAlias.writeReg_apply_of_not_mem _ _ _ w hw,
        CoherentAlias.writeReg_apply_of_not_mem _ _ _ w hw]
  have hUinvk (γ : BitAssignment k) :
      (U⁻¹).1.mulVec (CoherentAlias.ket γ) = CoherentAlias.ket (perm.symm γ) := by
    have h1 := congrArg (U⁻¹.1.mulVec ·) (hUk (perm.symm γ))
    rw [perm.apply_symm_apply, Matrix.mulVec_mulVec,
      show (U⁻¹).1 * U.1 = 1 from congrArg Subtype.val (inv_mul_cancel U),
      Matrix.one_mulVec] at h1
    exact h1.symm
  have hWFwd (β : BitAssignment N) :
      (rSub.embedUnitary U).1.mulVec (CoherentAlias.ket β) =
        CoherentAlias.ket (gFwd β) := by
    rw [QRegister.embedUnitary_val, CoherentAlias.embedMatrix_mulVec_ket]
    have hcol (l : Fin (2 ^ k)) :
        U.1 l (CoherentAlias.localIdx rSub β) =
          (U.1.mulVec (CoherentAlias.ket (fun i ↦ β (rSub i)))) l := by
      change U.1 l _ = (U.1.mulVec (basisState (CoherentAlias.localIdx rSub β))) l
      simp [basisState]
    simp_rw [hcol, hUk (fun i ↦ β (rSub i))]
    rw [Finset.sum_eq_single ((basisBits k).symm (perm (fun i ↦ β (rSub i))))]
    · simp only [CoherentAlias.ket, basisState, Pi.single_eq_same, one_smul,
        CoherentAlias.basisBits_symm_apply]; rfl
    · intro l _ hl; simp [CoherentAlias.ket, basisState, Pi.single_eq_of_ne hl]
    · simp
  have hWInvVec (β : BitAssignment N) :
      ((rSub.embedUnitary U)⁻¹).1.mulVec (CoherentAlias.ket β) =
        CoherentAlias.ket (gInv β) := by
    rw [← QRegister.embedUnitary_inv, QRegister.embedUnitary_val,
      CoherentAlias.embedMatrix_mulVec_ket]
    have hcol (l : Fin (2 ^ k)) :
        (U⁻¹).1 l (CoherentAlias.localIdx rSub β) =
          ((U⁻¹).1.mulVec (CoherentAlias.ket (fun i ↦ β (rSub i)))) l := by
      change (U⁻¹).1 l _ = ((U⁻¹).1.mulVec (basisState (CoherentAlias.localIdx rSub β))) l
      simp [basisState]
    simp_rw [hcol, hUinvk (fun i ↦ β (rSub i))]
    rw [Finset.sum_eq_single ((basisBits k).symm (perm.symm (fun i ↦ β (rSub i))))]
    · simp only [CoherentAlias.ket, basisState, Pi.single_eq_same, one_smul,
        CoherentAlias.basisBits_symm_apply]; rfl
    · intro l _ hl; simp [CoherentAlias.ket, basisState, Pi.single_eq_of_ne hl]
    · simp
  have hWInvAny (vec : Fin (2 ^ N) → ℂ) (i : Fin (2 ^ N)) :
      (((rSub.embedUnitary U)⁻¹).1 *ᵥ vec) i =
        vec ((basisBits N).symm (gFwd (basisBits N i))) := by
    have hv : vec = ∑ m : Fin (2 ^ N), vec m • CoherentAlias.ket (basisBits N m) := by
      funext x; simp [CoherentAlias.ket, basisState, Pi.single_apply]
    conv_lhs => rw [hv]
    rw [Matrix.mulVec_sum, Finset.sum_apply]
    simp_rw [Matrix.mulVec_smul, hWInvVec, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single ((basisBits N).symm (gFwd (basisBits N i)))]
    · rw [CoherentAlias.ket, basisState, CoherentAlias.basisBits_symm_apply, hgLeft,
        CoherentAlias.symm_basisBits_apply, Pi.single_eq_same, mul_one]
    · intro m _ hm
      have hne : (basisBits N).symm (gInv (basisBits N m)) ≠ i := by
        intro heq; apply hm
        have h1 := congrArg (fun x ↦ (basisBits N).symm (gFwd (basisBits N x))) heq
        simpa only [CoherentAlias.basisBits_symm_apply, hgRight,
          CoherentAlias.symm_basisBits_apply] using h1
      simp [CoherentAlias.ket, basisState, hne.symm]
    · simp
  intro i j ⟨w, hw, hij⟩
  have hentry : ((rSub.embedUnitary U)⁻¹.1 * A * (rSub.embedUnitary U).1) i j =
      A ((basisBits N).symm (gFwd (basisBits N i)))
        ((basisBits N).symm (gFwd (basisBits N j))) := by
    have hcol : ((rSub.embedUnitary U)⁻¹.1 * A * (rSub.embedUnitary U).1) i j =
        (((rSub.embedUnitary U)⁻¹.1 * A * (rSub.embedUnitary U).1) *ᵥ
          CoherentAlias.ket (basisBits N j)) i := by
      simp [CoherentAlias.ket, basisState]
    rw [hcol, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      hWInvAny, hWFwd]
    change (A *ᵥ CoherentAlias.ket (gFwd (basisBits N j))) _ = _
    simp [CoherentAlias.ket, basisState]
  rw [hentry]
  apply hA
  simp only [CoherentAlias.basisBits_symm_apply]
  by_contra hall
  push Not at hall
  apply hij
  have hlocEq : (fun u ↦ gFwd (basisBits N i) (rSub u)) =
      fun u ↦ gFwd (basisBits N j) (rSub u) :=
    funext fun u ↦ hall (rSub u) (hSub ((QRegister.mem_image rSub _).mpr ⟨u, rfl⟩))
  have hgEq : gInv (gFwd (basisBits N i)) w = gInv (gFwd (basisBits N j)) w := by
    by_cases hwR : w ∈ Set.range rSub.wires
    · obtain ⟨u, rfl⟩ := hwR
      change CoherentAlias.writeReg (gFwd (basisBits N i)) rSub _ (rSub u) =
        CoherentAlias.writeReg (gFwd (basisBits N j)) rSub _ (rSub u)
      rw [CoherentAlias.writeReg_apply_reg, CoherentAlias.writeReg_apply_reg, hlocEq]
    · change CoherentAlias.writeReg (gFwd (basisBits N i)) rSub _ w =
        CoherentAlias.writeReg (gFwd (basisBits N j)) rSub _ w
      rw [CoherentAlias.writeReg_apply_of_not_mem _ _ _ w hwR,
        CoherentAlias.writeReg_apply_of_not_mem _ _ _ w hwR]
      exact hall w hw
  rwa [hgLeft, hgLeft] at hgEq

theorem liOuterConj_of_disjoint {wOuter kZeroOut kInit : ℕ} (hkOut : kZeroOut ≤ wOuter)
    (rInit : QRegister kInit (mOutUB wOuter))
    (hDisj : rInit.DisjointWires (liOutZeroPrefixReg wOuter kZeroOut hkOut))
    (uInit : Unitary (2 ^ kInit)) :
    OuterConjPreservesZero wOuter kZeroOut hkOut (rInit.embedUnitary uInit) := by
  intro N rOut S_ext hDisjOut U_core hPres
  let S_all := S_ext ∪ (rOut.compose (liOutZeroPrefixReg wOuter kZeroOut hkOut)).image
  have hSubAll : S_all ⊆ rOut.image ∪ S_ext :=
    Finset.union_subset Finset.subset_union_right
      ((rOut.image_compose_subset _).trans Finset.subset_union_left)
  have hCoreSub : LiPreservesWires U_core S_all :=
    fun i j ⟨w, hw, hne⟩ ↦ hPres i j ⟨w, hSubAll hw, hne⟩
  have hDisjInit : Disjoint (rOut.compose rInit).image S_all := by
    refine Finset.disjoint_union_right.mpr
      ⟨Disjoint.mono_left (rOut.image_compose_subset _) hDisjOut,
       SelectSwapQROM.disjoint_image_of_disjointWires (QRegister.disjoint_iff.mpr fun i j hij ↦
         hDisj.ne i j (rOut.wires.injective hij))⟩
  have hW : LiPreservesWires (rOut.embedUnitary (rInit.embedUnitary uInit)).1 S_all := by
    rw [← QRegister.embedUnitary_compose]
    exact liPres_embed_disjoint _ _ S_all hDisjInit
  have hWinv :
      LiPreservesWires ((rOut.embedUnitary (rInit.embedUnitary uInit))⁻¹).1 S_all := by
    rw [← QRegister.embedUnitary_inv, ← QRegister.embedUnitary_inv,
      ← QRegister.embedUnitary_compose]
    exact liPres_embed_disjoint _ _ S_all hDisjInit
  exact liPres_mul (liPres_mul hWinv hCoreSub) hW

theorem liOuterConj_mul_left_equiv {wOuter kZeroOut : ℕ} {hkOut : kZeroOut ≤ wOuter}
    {uPerm uRest : Unitary (2 ^ mOutUB wOuter)}
    (perm : Equiv.Perm (BitAssignment (mOutUB wOuter)))
    (hPerm : ∀ γ : BitAssignment (mOutUB wOuter),
      uPerm.1.mulVec (CoherentAlias.ket γ) = CoherentAlias.ket (perm γ))
    (hRest : OuterConjPreservesZero wOuter kZeroOut hkOut uRest) :
    OuterConjPreservesZero wOuter kZeroOut hkOut (uPerm * uRest) := by
  intro N rOut S_ext hDisjOut U_core hPres
  have hPermPres := liPres_conj_embedEquiv hPres rOut Finset.subset_union_left uPerm perm hPerm
  have hStep := hRest rOut S_ext hDisjOut hPermPres
  have hRewrite :
      (rOut.embedUnitary (uPerm * uRest))⁻¹.1 * U_core * (rOut.embedUnitary (uPerm * uRest)).1 =
      (rOut.embedUnitary uRest)⁻¹.1 *
        ((rOut.embedUnitary uPerm)⁻¹.1 * U_core * (rOut.embedUnitary uPerm).1) *
        (rOut.embedUnitary uRest).1 := by
    rw [rOut.embedUnitary_mul, _root_.mul_inv_rev]
    simp only [Submonoid.coe_mul, Matrix.mul_assoc]
  rwa [hRewrite]

/-! ## The outer unit -/

/-- `liPostBits` as a permutation of the outer basis. -/
noncomputable def liPostPerm : Equiv.Perm (BitAssignment (mOutUB 9)) :=
  Equiv.ofBijective liPostBits
    ⟨liPostBits_injective, Finite.injective_iff_surjective.mp liPostBits_injective⟩

theorem liPrepOutWordPreserves (rotWord : List Gate1) :
    OuterConjPreservesZero 9 5 (by decide) (liPrepOutWordImpl rotWord) := by
  show OuterConjPreservesZero 9 5 _ (liPrepOutUnit (liUnifWord rotWord))
  unfold liPrepOutUnit
  refine liOuterConj_mul_left_equiv liPostPerm (fun γ ↦ ?_)
    (liOuterConj_of_disjoint _ liNonTag14Loc liNonTag14Loc_disjoint_tag _)
  simp only [Submonoid.coe_mul]
  exact liPerm_mulVec_ket γ

end QC14.RouteA.Prep
