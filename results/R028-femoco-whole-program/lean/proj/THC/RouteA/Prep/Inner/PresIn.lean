/-
QC14 route A (unit U8d): the Li analogue of P450 `hPresHalf`.
-/
module

public import THC.RouteA.Prep.Inner.PresCore
public import THC.RouteA.Prep.Inner.Distribution
public import THC.RouteA.Select.IdealMux
public import THC.RouteA.Select.PassRay

/-!
# `hPresIn`: the Li inner mux sandwich keeps out, scr and the mid zero prefix

`liInnerPrepare u rc = (swap24 * xorLoad20) * init11 u`. The first two factors are basis
permutations on mid wires `0..23`; `init11` acts on mid wires `0..5, 20..24`, which miss the mid
zero prefix (`6..19`). The spin-cancel mux acts on mid wire `24` only.
-/

@[expose] public section

namespace QC14.RouteA.Prep.Inner

open QuantumComputationSpecs QuantumComputationSpecs.Algorithms
  QuantumComputationSpecs.Algorithms.P450GroundEnergy
  QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution
open QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution.BlockEncodingCore (muxUnitary)
open QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution.SelectSwapQROM (xorLoadUnitary)
open QuantumComputation.Specs QuantumComputation.Specs.P450
open QC14.RouteA.Select (mMidUB mOutUB rSigInLoc)
open Operator Matrix
open scoped Matrix ComplexOrder MatrixOrder

/-! ## Index-level helpers -/

theorem wcImage_sub {N n a b : ℕ} (r : QRegister n N) (x : QRegister a n) (y : QRegister b n)
    (h : ∀ i, ∃ j, x i = y j) : (r.compose x).image ⊆ (r.compose y).image := by
  intro q hq
  rw [QRegister.mem_image] at hq ⊢
  obtain ⟨i, rfl⟩ := hq
  obtain ⟨j, hj⟩ := h i
  exact ⟨j, by rw [QRegister.compose_apply, QRegister.compose_apply, hj]⟩

theorem wcImage_disj {N n a b : ℕ} (r : QRegister n N) (x : QRegister a n) (y : QRegister b n)
    (h : ∀ i j, x i ≠ y j) : Disjoint (r.compose x).image (r.compose y).image := by
  rw [Finset.disjoint_left]
  intro q hx hy
  rw [QRegister.mem_image] at hx hy
  obtain ⟨i, rfl⟩ := hx
  obtain ⟨j, hj⟩ := hy
  rw [QRegister.compose_apply, QRegister.compose_apply] at hj
  exact h i j (r.wires.injective hj).symm

/-! ## One branch: conjugation by `liInnerPrepare u rc` on a mid register -/

theorem liMidZ_sub_block24 :
    ∀ i : Fin 14, ∃ j : Fin (6 + 18),
      midZeroPrefixReg 18 14 (by decide) i = liBlock24 j := fun i ↦
  ⟨⟨i.val + 6, by have := i.isLt; omega⟩, Fin.ext (by
    simp only [midZeroPrefixReg, Qpe.Cat11CompactPhase2Bridge.blockZeroReg, QRegister.block_apply_val]; omega)⟩

theorem liInit11_disj_midZ :
    ∀ (i : Fin 11) (j : Fin 14), liInnerInit11Loc i ≠ midZeroPrefixReg 18 14 (by decide) j := by
  intro i j hij
  have hv := congrArg Fin.val hij
  rw [liInnerInit11Loc_val] at hv
  simp only [midZeroPrefixReg, Qpe.Cat11CompactPhase2Bridge.blockZeroReg, QRegister.block_apply_val] at hv
  have := i.isLt
  have := j.isLt
  split_ifs at hv <;> omega

theorem liPres_conj_liInnerPrepare {N : ℕ} (rMid : QRegister (mMidUB 18) N)
    (S₀ : Finset (Wire N)) (hMidS₀ : Disjoint rMid.image S₀) (u : Unitary (2 ^ 7))
    (rc : Fin (2 ^ 9)) {X : Operator (2 ^ N)}
    (hX : LiPreservesWires X (S₀ ∪ (rMid.compose liBlock24).image)) :
    LiPreservesWires ((rMid.embedUnitary (liInnerPrepare u rc))⁻¹.1 * X *
        (rMid.embedUnitary (liInnerPrepare u rc)).1)
      (S₀ ∪ (rMid.compose (midZeroPrefixReg 18 14 (by decide))).image) := by
  have hsw : liInnerSwap = Operator.permutationUnitary
      (Route.BijectiveBitMap.ofInvolutive liSwap24Bits liSwap24Bits_involutive).toPerm := rfl
  rw [liInnerPrepare, QRegister.embedUnitary_mul, QRegister.embedUnitary_mul, wcConj_mul,
    wcConj_mul, ← QRegister.embedUnitary_compose, ← QRegister.embedUnitary_compose,
    ← QRegister.embedUnitary_compose, hsw, xorLoadUnitary]
  refine wcPres_conj_disjoint ?_ _ ?_ _
  · refine wcPres_mono (T := S₀ ∪ (rMid.compose liBlock24).image) ?_ ?_
    · refine wcPres_conj_perm (wcPres_conj_perm hX _ ?_ _) _ ?_ _
      · rw [liSwap24Loc_eq]
        exact Finset.subset_union_right
      · rw [liSourcePayload20Loc_eq, ← QRegister.compose_assoc]
        exact (QRegister.image_compose_subset _ _).trans Finset.subset_union_right
    · exact Finset.union_subset_union (subset_refl _)
        (wcImage_sub rMid (midZeroPrefixReg 18 14 (by decide)) liBlock24 liMidZ_sub_block24)
  · exact Finset.disjoint_union_right.mpr
      ⟨Finset.disjoint_of_subset_left (QRegister.image_compose_subset _ _) hMidS₀,
        wcImage_disj rMid liInnerInit11Loc (midZeroPrefixReg 18 14 (by decide))
          liInit11_disj_midZ⟩

/-! ## The full sandwich -/

/-- Mid wires `0..23` lie in the ancilla block. -/
theorem liMid24_sub_all : ∀ i : Fin (6 + 18), ∃ j : Fin (Select.mAncUB 9 18),
    Select.rMidUB 9 18 (liBlock24 i) = Select.rAllUB 9 18 j := fun i ↦
  ⟨⟨i.val + 19, by have := i.isLt; simp only [Select.mAncUB, mOutUB, mMidUB]; omega⟩,
    Fin.ext (by simp only [QRegister.block_apply_val, mOutUB, mMidUB]; omega)⟩

theorem liOut_sub_all : ∀ i : Fin (mOutUB 9), ∃ j : Fin (Select.mAncUB 9 18),
    Select.rOutUB 9 18 i = Select.rAllUB 9 18 j := fun i ↦
  ⟨⟨i.val, by have := i.isLt; simp only [Select.mAncUB, mOutUB, mMidUB] at *; omega⟩,
    Fin.ext (by simp only [QRegister.block_apply_val])⟩

theorem liXo_sub_all : ∀ i : Fin 9, ∃ j : Fin (Select.mAncUB 9 18),
    Select.rOutUB 9 18 (Select.rXoLoc 9 i) = Select.rAllUB 9 18 j := fun i ↦
  ⟨⟨i.val, by have := i.isLt; simp only [Select.mAncUB, mOutUB, mMidUB]; omega⟩,
    Fin.ext (by simp only [QRegister.block_apply_val]; omega)⟩

theorem liXo9_sub_out : ∀ i : Fin 9, ∃ j : Fin (mOutUB 9),
    Select.rXo9UB 9 18 i = Select.rOutUB 9 18 j := fun i ↦
  ⟨⟨i.val, by have := i.isLt; simp only [mOutUB]; omega⟩,
    Fin.ext (by simp only [Select.rXo9UB, Select.rXo9Loc, QRegister.compose_apply,
      QRegister.block_apply_val]; omega)⟩

theorem liSpin_disj_out : ∀ (i : Fin 1) (j : Fin (mOutUB 9)),
    Select.rMidUB 9 18 (rSigInLoc 18 i) ≠ Select.rOutUB 9 18 j := by
  intro i j hij
  have hv := congrArg Fin.val hij
  simp only [QRegister.block_apply_val, mOutUB] at hv
  have := j.isLt
  simp only [mOutUB] at this
  omega

theorem liSpin_disj_mid24 : ∀ (i : Fin 1) (j : Fin (6 + 18)),
    Select.rMidUB 9 18 (rSigInLoc 18 i) ≠ Select.rMidUB 9 18 (liBlock24 j) := by
  intro i j hij
  have hv := congrArg Fin.val hij
  simp only [QRegister.block_apply_val, mOutUB] at hv
  have := j.isLt
  omega

theorem liMid_disj_out : ∀ (i : Fin (mMidUB 18)) (j : Fin (mOutUB 9)),
    Select.rMidUB 9 18 i ≠ Select.rOutUB 9 18 j := by
  intro i j hij
  have hv := congrArg Fin.val hij
  simp only [QRegister.block_apply_val, mOutUB] at hv
  have := j.isLt
  simp only [mOutUB] at this
  omega

/-- Generic form of `hPresIn` (P450 `hPresHalf`) for the Li inner PREP `liMainInner`, over any
main register `R` and scratch set `Scr` disjoint from the `U_B` block. -/
theorem liPresIn_gen {N : ℕ} (R : QRegister (Select.nUB 9 18 + 11) N) (Scr : Finset (Wire N))
    (hRS : Disjoint (R.compose (Select.Pass.rUBInCat 9 18 11)).image Scr)
    (V : Unitary (2 ^ (Select.nUB 9 18 + 11)))
    (hV : LiPreservesWires (R.embedUnitary V).1
      (((R.compose (Select.Pass.rUBInCat 9 18 11)).compose (Select.rAllUB 9 18)).image ∪ Scr)) :
    LiPreservesWires (R.embedUnitary
        ((Select.Pass.rUBInCat 9 18 11).embedUnitary (Select.asymMidMux 9 18 liMainInner)⁻¹ * V *
          (Select.Pass.rUBInCat 9 18 11).embedUnitary (Select.asymMidMux 9 18 liMainInner))).1
      (((R.compose (Select.Pass.rUBInCat 9 18 11)).compose (Select.rOutUB 9 18)).image ∪
        (Scr ∪ (((R.compose (Select.Pass.rUBInCat 9 18 11)).compose (Select.rMidUB 9 18)).compose
          (midZeroPrefixReg 18 14 (by decide))).image)) := by
  set rUB := R.compose (Select.Pass.rUBInCat 9 18 11) with hrUB
  have hexp : (R.embedUnitary
      ((Select.Pass.rUBInCat 9 18 11).embedUnitary (Select.asymMidMux 9 18 liMainInner)⁻¹ * V *
        (Select.Pass.rUBInCat 9 18 11).embedUnitary (Select.asymMidMux 9 18 liMainInner))).1 =
      (rUB.embedUnitary (Select.asymMidMux 9 18 liMainInner))⁻¹.1 * (R.embedUnitary V).1 *
        (rUB.embedUnitary (Select.asymMidMux 9 18 liMainInner)).1 := by
    rw [hrUB, QRegister.embedUnitary_compose, QRegister.embedUnitary_mul,
      QRegister.embedUnitary_mul, QRegister.embedUnitary_inv, QRegister.embedUnitary_inv]
    all_goals rfl
  rw [hexp, ← Finset.union_assoc]
  have hasym : Select.asymMidMux 9 18 liMainInner = Select.liSpinCancelUBMux 9 18 *
      Select.prepMidDirectXo9MuxUnitary 9 18 (fun rc ↦ liMainInner (Select.liFragEquiv rc)) :=
    rfl
  rw [hasym, QRegister.embedUnitary_mul, wcConj_mul]
  -- intermediate set: out, scr and mid wires 0..23
  have hT1T0 : (rUB.compose (Select.rOutUB 9 18)).image ∪ Scr ∪
      ((rUB.compose (Select.rMidUB 9 18)).compose liBlock24).image ⊆
        (rUB.compose (Select.rAllUB 9 18)).image ∪ Scr := by
    refine Finset.union_subset (Finset.union_subset_union
      (wcImage_sub rUB (Select.rOutUB 9 18) (Select.rAllUB 9 18) liOut_sub_all)
      (subset_refl _)) ?_
    rw [QRegister.compose_assoc]
    exact (wcImage_sub rUB ((Select.rMidUB 9 18).compose liBlock24) (Select.rAllUB 9 18)
      liMid24_sub_all).trans Finset.subset_union_left
  have hStepC : LiPreservesWires
      ((rUB.embedUnitary (Select.liSpinCancelUBMux 9 18))⁻¹.1 * (R.embedUnitary V).1 *
        (rUB.embedUnitary (Select.liSpinCancelUBMux 9 18)).1)
      ((rUB.compose (Select.rOutUB 9 18)).image ∪ Scr ∪
        ((rUB.compose (Select.rMidUB 9 18)).compose liBlock24).image) := by
    refine wcPres_mux_conj rUB ((Select.rOutUB 9 18).compose (Select.rXoLoc 9))
      ((Select.rMidUB 9 18).compose (rSigInLoc 18)) _ _ hV ?_ fun c ↦ ?_
    · exact (wcImage_sub rUB ((Select.rOutUB 9 18).compose (Select.rXoLoc 9))
        (Select.rAllUB 9 18) liXo_sub_all).trans Finset.subset_union_left
    · refine wcPres_conj_disjoint (wcPres_mono hV hT1T0) _ ?_ _
      refine Finset.disjoint_union_right.mpr ⟨Finset.disjoint_union_right.mpr ⟨?_, ?_⟩, ?_⟩
      · exact wcImage_disj rUB ((Select.rMidUB 9 18).compose (rSigInLoc 18))
          (Select.rOutUB 9 18) liSpin_disj_out
      · exact Finset.disjoint_of_subset_left (QRegister.image_compose_subset _ _) hRS
      · rw [QRegister.compose_assoc]
        exact wcImage_disj rUB ((Select.rMidUB 9 18).compose (rSigInLoc 18))
          ((Select.rMidUB 9 18).compose liBlock24) liSpin_disj_mid24
  refine wcPres_mux_conj rUB (Select.rXo9UB 9 18) (Select.rMidUB 9 18) _ _ hStepC ?_ fun c ↦ ?_
  · exact (wcImage_sub rUB (Select.rXo9UB 9 18) (Select.rOutUB 9 18) liXo9_sub_out).trans
      (Finset.subset_union_left.trans Finset.subset_union_left)
  · refine liPres_conj_liInnerPrepare (rUB.compose (Select.rMidUB 9 18)) _ ?_ _ _ ?_
    · refine Finset.disjoint_union_right.mpr ⟨?_, ?_⟩
      · exact wcImage_disj rUB (Select.rMidUB 9 18) (Select.rOutUB 9 18) liMid_disj_out
      · exact Finset.disjoint_of_subset_left (QRegister.image_compose_subset _ _) hRS
    · exact hStepC

end QC14.RouteA.Prep.Inner
