/-
Copyright 2026 doubleMcyber. Licensed under the Apache License, Version 2.0.
-/
module

public import THC.E8.LiInst

/-!
# Route A step 8: hypotheses of the E8 evaluator theorem for the Li instance (QC14 P8)

FROZEN STATEMENTS (2026-11-27). The statements were fixed before the proofs were written; helper lemmas may
be added above the frozen theorems.
-/

@[expose] public section

namespace QC14.E8.LiInst

open Finset Matrix QuantumComputation.Specs QC14.E8Generic QC14.E8Eval QC14.E8.LiSpec QC14.E8.LiCert
open scoped Matrix

/-! ## Helper lemmas -/

/-- A ladder leaf of 75 indices is the evaluator's `givensLeaf` of the zero-padded index function. -/
lemma li_ladder_eq (k : Fin 75 → ℕ) (k' : ℕ → ℕ) (h : ∀ (j : ℕ) (hj : j < 75), k' j = k ⟨j, hj⟩)
    (h0 : ∀ j : ℕ, ¬ j < 75 → k' j = 0) :
    liGivensLeaf k = givensLeaf 15 (fun q : Fin 76 ↦ ((k' q.val : ℕ) : ℤ)) := by
  unfold liGivensLeaf
  congr 1
  funext p
  split_ifs with hp
  · rw [h p.val hp]
  · rw [h0 p.val hp, Nat.cast_zero]

lemma li_leafVec_eq (μ : Fin 855) :
    leafVec μ = givensLeaf 15 (fun q : Fin 76 ↦ ((liKc μ.val q.val : ℕ) : ℤ)) := by
  refine li_ladder_eq _ _ (fun j hj ↦ ?_) (fun j hj ↦ ?_)
  · unfold liKc
    rw [dif_pos ⟨μ.isLt, hj⟩]
  · unfold liKc
    rw [dif_neg (fun h ↦ hj h.2)]

lemma li_oneBodyVec_eq (k : Fin 76) :
    oneBodyVec k = givensLeaf 15 (fun q : Fin 76 ↦ ((liVc k.val q.val : ℕ) : ℤ)) := by
  refine li_ladder_eq _ _ (fun j hj ↦ ?_) (fun j hj ↦ ?_)
  · unfold liVc
    rw [dif_pos ⟨k.isLt, hj⟩]
  · unfold liVc
    rw [dif_neg (fun h ↦ hj h.2)]

/-- Only the block `r = μ / 57` contributes to the leaf one-body weight. -/
lemma li_alpha_sum (μ : Fin 855) :
    (∑ r : Fin 15, ∑ c : Fin 19, (fOuter r c : ℝ) * (WTilde r c : ℝ) * fragVec r c μ) =
      (liAlphaQ μ.val : ℝ) := by
  have hr : μ.val / 57 < 15 := by omega
  rw [Finset.sum_eq_single (⟨μ.val / 57, hr⟩ : Fin 15)]
  · unfold liAlphaQ
    rw [dif_pos μ.isLt, Rat.cast_sum]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [Rat.cast_mul, Rat.cast_mul]
    unfold fragVec
    rw [if_pos rfl]
  · intro r _ hne
    refine Finset.sum_eq_zero fun c _ ↦ ?_
    have h : ¬ μ.val / 57 = r.val := fun h ↦ hne (Fin.ext h.symm)
    unfold fragVec
    rw [if_neg h, mul_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h

lemma li_fragVec_eq (r : Fin 15) (c : Fin 19) :
    fragVec r c = fun μ : Fin 855 ↦
      if μ.val / 57 = r.val then (liWQ r.val c.val (μ.val % 57) : ℝ) else 0 := by
  funext μ
  have hb : μ.val % 57 < 57 := Nat.mod_lt _ (by norm_num)
  unfold fragVec liWQ
  rw [dif_pos ⟨r.isLt, c.isLt, hb⟩]

lemma li_virt_mem (σ : Fin 2) (q : Fin 76) : q ∈ (liOcc σ)ᶜ ↔ q.val ∈ liVl σ := by
  have hq := q.isLt
  rw [Finset.mem_compl, mem_liOcc]
  obtain rfl | rfl : σ = 0 ∨ σ = 1 := by omega
  · simp [liVl, List.mem_range'_1]
  · simp [liVl, List.mem_range'_1]

lemma li_virt_bnd (σ : Fin 2) (x : ℕ) (hx : x ∈ liVl σ) : x < 76 := by
  unfold liVl at hx
  split_ifs at hx <;> rw [List.mem_range'_1] at hx <;> omega

lemma li_virt_nodup (σ : Fin 2) : (liVl σ).Nodup := by
  unfold liVl
  split_ifs <;> exact List.nodup_range'

lemma li_cols_length (σ : Fin 2) : (liEvIn.cols σ).length = (liVl σ).length := by
  show (EvIn.colsOfRot 76 (liVl σ) liGivens).length = (liVl σ).length
  unfold EvIn.colsOfRot
  rw [List.length_map, List.length_range]

/-- `EvIn.colsOK_of_rot` with the rotation count as a variable, so that unification never evaluates the
length of a concrete rotation list. -/
lemma li_colsOK_of_length (E : EvIn) (gs : List (Fin E.N × Fin E.N × ℚ)) (hne : ∀ g ∈ gs, g.1 ≠ g.2.1)
    (Vl : Fin 2 → List ℕ) (hbnd : ∀ σ, ∀ x ∈ Vl σ, x < E.N)
    (hcols : ∀ σ, E.cols σ = EvIn.colsOfRot E.N (Vl σ) gs) (n : ℕ) (hlen : gs.length = n)
    (hr : E.rQ = 2 * n) : E.ColsOK (colQ (pyGivensProd E.N gs) Vl) :=
  E.colsOK_of_rot gs hne Vl hbnd hcols (by rw [hlen]; exact hr)

/-! ## Hypotheses of `EvIn.rotDetEnergy_le_evalUp'` for `liEvIn` (frozen statements) -/

theorem li_N : liEvIn.N = 76 := rfl

theorem li_M : (855 : ℕ) = liEvIn.R * liEvIn.B := rfl

theorem li_chi : ∀ μ : Fin 855, liDfthc.chi μ = liEvIn.chiK (liEvIn.kc μ.val) := by
  intro μ
  exact li_leafVec_eq μ

theorem li_h1 : liDfthc.h1eMod =
    (∑ j : Fin liEvIn.J, (liEvIn.aQ j.val : ℝ) • vecMulVec (liEvIn.chiK (liEvIn.vc j.val))
        (liEvIn.chiK (liEvIn.vc j.val)) : Matrix (Fin 76) (Fin 76) ℝ) +
      ∑ μ : Fin 855, (liEvIn.αQ μ.val : ℝ) • vecMulVec (liDfthc.chi μ) (liDfthc.chi μ) := by
  show (∑ k : Fin 76, (zTilde k : ℝ) • vecMulVec (oneBodyVec k) (oneBodyVec k) +
      ∑ μ : Fin 855, (∑ r : Fin 15, ∑ c : Fin 19, (fOuter r c : ℝ) * (WTilde r c : ℝ) * fragVec r c μ) •
        vecMulVec (leafVec μ) (leafVec μ) : Matrix (Fin 76) (Fin 76) ℝ) =
    (∑ j : Fin 76, (liAQ j.val : ℝ) •
        vecMulVec (givensLeaf 15 (fun q : Fin 76 ↦ ((liVc j.val q.val : ℕ) : ℤ)))
          (givensLeaf 15 (fun q : Fin 76 ↦ ((liVc j.val q.val : ℕ) : ℤ))) : Matrix (Fin 76) (Fin 76) ℝ) +
      ∑ μ : Fin 855, (liAlphaQ μ.val : ℝ) • vecMulVec (leafVec μ) (leafVec μ)
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun k _ ↦ ?_) (Finset.sum_congr rfl fun μ _ ↦ ?_)
  · have h1 : liAQ k.val = zTilde k := by
      unfold liAQ
      rw [dif_pos k.isLt]
    rw [h1, li_oneBodyVec_eq]
  · rw [li_alpha_sum]

theorem li_zeta : liDfthc.zeta = ∑ r : Fin liEvIn.R, ∑ c : Fin liEvIn.C, (liEvIn.fQ r.val c.val : ℝ) •
    vecMulVec
      (fun μ : Fin 855 ↦ if μ.val / liEvIn.B = r.val then (liEvIn.wQ r.val c.val (μ.val % liEvIn.B) : ℝ) else 0)
      (fun μ : Fin 855 ↦ if μ.val / liEvIn.B = r.val then (liEvIn.wQ r.val c.val (μ.val % liEvIn.B) : ℝ) else 0) := by
  show (∑ r : Fin 15, ∑ c : Fin 19, (fOuter r c : ℝ) • vecMulVec (fragVec r c) (fragVec r c) :
      Matrix (Fin 855) (Fin 855) ℝ) =
    ∑ r : Fin 15, ∑ c : Fin 19, (liFQ r.val c.val : ℝ) •
      vecMulVec
        (fun μ : Fin 855 ↦ if μ.val / 57 = r.val then (liWQ r.val c.val (μ.val % 57) : ℝ) else 0)
        (fun μ : Fin 855 ↦ if μ.val / 57 = r.val then (liWQ r.val c.val (μ.val % 57) : ℝ) else 0)
  refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
  have h1 : liFQ r.val c.val = fOuter r c := by
    unfold liFQ
    rw [dif_pos ⟨r.isLt, c.isLt⟩]
  rw [h1, li_fragVec_eq]

theorem li_virtOK : liEvIn.VirtOK liOcc liVl :=
  ⟨li_virt_nodup, li_virt_mem, li_virt_bnd, li_cols_length⟩

theorem li_colsOK : liEvIn.ColsOK (colQ (pyGivensProd 76 liGivens) liVl) :=
  li_colsOK_of_length liEvIn liGivens liGivens_ne liVl li_virt_bnd (fun _ ↦ rfl) 1513 liGivens_length rfl

end QC14.E8.LiInst
