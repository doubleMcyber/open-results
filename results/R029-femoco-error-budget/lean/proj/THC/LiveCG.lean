/-
Copyright 2026 QC14 contributors. Licensed under the Apache License, Version 2.0.
-/
module

public import THC.PartsCG
public import THC.DecodeCS
public import THC.PairProgramY

/-! P4.10c. The live permutation of P4.9 composed with the decoder work flip. The work flip is
an XOR on the decoder work register controlled by seed and raw, so it commutes with every gate
that avoids seed, raw and work: the tail, SELECT and the catalyst. -/

@[expose] public section

namespace QC14.LiveCG

open QuantumComputation QuantumComputation.Specs Matrix Operator QProg
open QuantumComputation.Specs.ArcsinImpl
open QC14.Catalytic QC14.GivensPlane QC14.WeightsC QC14.PairBlock QC14.PairPrep
open QC14.PairProgramS QC14.PartsCG QC14.CompactWord QC14.AliasCircuitM
open QC14.PrepPruneY QC14.PairProgramY QC14.DecodeC QC14.DecodeCS QC14.SelectR QC14.PairProgramM
open scoped Matrix

variable {N M a beth n : ℕ}

section Flip

open PairProgramLR

variable [NeZero N] (seed : QRegister (gP N M a) n) (raw : QRegister (wordBitsC N M a) n)
  (work : QRegister (decWorkC N M a) n)

/-- A wire that is neither seed, raw word nor decoder work. -/
abbrev cgWAv (x : Wire n) : Prop := (∀ j, x ≠ seed j) ∧ (∀ j, x ≠ raw j) ∧ (∀ j, x ≠ work j)

theorem cgFlip_write {k : ℕ} (r : QRegister k n) (hr : ∀ i, cgWAv seed raw work (r i))
    (x : BitAssignment k) (η : BitAssignment n) :
    dcFlip seed raw work (writeReg η r x) = writeReg (dcFlip seed raw work η) r x := by
  have hv : dcVals seed raw (writeReg η r x) = dcVals seed raw η :=
    dcVals_congr seed raw _ _
      (fun j ↦ writeReg_apply_of_not_mem _ _ _ _ (by rintro ⟨i, hi⟩; exact (hr i).1 j hi))
      (fun j ↦ writeReg_apply_of_not_mem _ _ _ _ (by rintro ⟨i, hi⟩; exact (hr i).2.1 j hi))
  funext y
  by_cases hy : y ∈ Set.range r.wires
  · obtain ⟨j, rfl⟩ := hy
    rw [dcFlip_off seed raw work _ _ (hr j).2.2]
    exact (writeReg_apply_reg η r x j).trans (writeReg_apply_reg _ r x j).symm
  · rw [writeReg_apply_of_not_mem _ _ _ _ hy]
    unfold dcFlip
    rw [hv]
    unfold dcState
    simp only [Pi.add_apply]
    rw [writeReg_apply_of_not_mem _ _ _ _ hy]

theorem cgFlip_loc {k : ℕ} (r : QRegister k n) (hr : ∀ i j, r i ≠ work j) (η : BitAssignment n) :
    localIdx r (dcFlip seed raw work η) = localIdx r η :=
  dcFlip_loc seed raw work r hr η

theorem cgX_comm {k : ℕ} (r : QRegister k n) (hr : ∀ i, cgWAv seed raw work (r i))
    (U : Unitary (2 ^ k)) :
    (r.embedUnitary U).1 * plPM (dcFlip seed raw work) =
      plPM (dcFlip seed raw work) * (r.embedUnitary U).1 := by
  apply matrix_ext_ket
  intro β
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, plPM_ket, QRegister.embedUnitary_val,
    embedMatrix_mulVec_ket, embedMatrix_mulVec_ket, Matrix.mulVec_sum,
    cgFlip_loc seed raw work r (fun i j ↦ (hr i).2.2 j)]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [Matrix.mulVec_smul, plPM_ket, cgFlip_write seed raw work r hr]

theorem cgX_circ (c : Circuit n) (hc : ∀ x ∈ c.support, cgWAv seed raw work x) :
    c.eval.1 * plPM (dcFlip seed raw work) = plPM (dcFlip seed raw work) * c.eval.1 := by
  induction c with
  | identity => simp
  | gate g r =>
    exact cgX_comm seed raw work r (fun i ↦ hc _ ((QRegister.mem_image r _).2 ⟨i, rfl⟩)) g.eval
  | seq c₁ c₂ ih₁ ih₂ =>
    have h1 := ih₁ (fun x hx ↦ hc x (Finset.mem_union_left _ hx))
    have h2 := ih₂ (fun x hx ↦ hc x (Finset.mem_union_right _ hx))
    show c₂.eval.1 * c₁.eval.1 * _ = _ * (c₂.eval.1 * c₁.eval.1)
    rw [mul_assoc, h1, ← mul_assoc, h2, mul_assoc]

theorem cgX_vec (c : Circuit n) (hc : ∀ x ∈ c.support, cgWAv seed raw work x)
    (u : Fin (2 ^ n) → ℂ) :
    c.eval.1 *ᵥ (plPM (dcFlip seed raw work) *ᵥ u) =
      plPM (dcFlip seed raw work) *ᵥ (c.eval.1 *ᵥ u) := by
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, cgX_circ seed raw work c hc]

theorem cgX_cat {b : ℕ} (rCat : QRegister b n) (hr : ∀ i, cgWAv seed raw work (rCat i))
    (γ : BitAssignment n) :
    plPM (dcFlip seed raw work) *ᵥ catalystKet rCat γ =
      catalystKet rCat (dcFlip seed raw work γ) := by
  unfold catalystKet
  rw [Matrix.mulVec_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [Matrix.mulVec_smul, plPM_ket, cgFlip_write seed raw work rCat hr]

end Flip

section Av

variable [NeZero N] (d : DataS N M a n) (s : BaseCG N M a beth n) (hs : ∀ i j, d i ≠ s j)

/-- Avoidance of the live decoder wires in the CG layout. -/
abbrev cgWfAv (x : Wire n) : Prop := cgWAv (psSeed d) (cgRaw s) (cgTmp s) x

include hs in
theorem cgWf_data (j : ℕ) (hj : j < 2 * N + bP N M) : cgWfAv d s (d ⟨j, by omega⟩) :=
  ⟨fun i ↦ psNe d _ _ (by change j ≠ 2 * N + (bP N M + i.val); omega),
   fun _ ↦ hs _ _, fun _ ↦ hs _ _⟩

include hs in
theorem cgWf_base (j : ℕ) (hj : j < baseWidthCG N M a beth)
    (hn : j < coreWorkCG N M a ∨ (coreWorkCG N M a + wordBitsC N M a ≤ j ∧
      j < coreWorkCG N M a + wordBitsC N M a + selRScr N (bIC N M) beth)) :
    cgWfAv d s (s ⟨j, hj⟩) :=
  ⟨fun _ e ↦ hs _ _ e.symm,
   fun q ↦ psNe s _ _ (by change j ≠ coreWorkCG N M a + q.val; have := q.isLt; omega),
   fun q ↦ psNe s _ _ (by
    change j ≠ coreWorkCG N M a + wordBitsC N M a + selRScr N (bIC N M) beth + q.val; omega)⟩

theorem cgWf_tail : ∀ x ∈ (tailCG d s hs).support, cgWfAv d s x := by
  intro x hx
  simp only [tailCG, pmTail, Circuit.support_seq, Finset.mem_union] at hx
  rcases hx with h | h
  · obtain ⟨i, rfl⟩ := (QRegister.mem_image _ _).1 h
    have hb : bP N M = idxC N M + 1 := rfl
    exact cgWf_data d s hs (2 * N + idxC N M) (by omega)
  · obtain ⟨i, rfl⟩ := (QRegister.mem_image _ _).1 (Circuit.support_onRegister_subset _ _ h)
    induction i using Fin.addCases with
    | left j =>
      unfold QC14.PairProgram.cswReg
      rw [QRegister.concat_apply_left]
      exact cgWf_data d s hs (2 * N + j.val) (by have := j.isLt; omega)
    | right j =>
      unfold QC14.PairProgram.cswReg
      rw [QRegister.concat_apply_right]
      have := j.isLt
      have := pmBase_le N M a
      have := cgAnc_core N M a
      have := cgCore_le N M a beth
      exact cgWf_base d s hs (0 + (0 + (0 + j.val))) (by omega) (Or.inl (by omega))

include hs in
theorem cgWf_sel (j : Fin (selRScr N (bIC N M) beth)) : cgWfAv d s (selSliceCG s j) := by
  have hj := j.isLt
  exact cgWf_base d s hs (coreWorkCG N M a + wordBitsC N M a + j.val)
    (by unfold baseWidthCG; omega) (Or.inr ⟨by omega, by omega⟩)

end Av

variable [hN : NeZero N] (thc : THCFactorization N M) (D : CData N M)
  (d : DataS N M a n) (r : WorkCG N M a beth n) (hd : ∀ i j, d i ≠ r j)

noncomputable def liveBitsCG : BitAssignment n → BitAssignment n :=
  dcFlip (psSeed d) (cgRaw (baseCG r)) (cgTmp (baseCG r)) ∘ liveBitsY (cgW d (baseCG r) (cgBaseNe d r hd)) (tableC thc D a) (bankCG r)

noncomputable abbrev liveCG := PairProgramLR.plPM (liveBitsCG thc D d r hd)

theorem liveBitsCG_apply (γ : BitAssignment n) :
    liveBitsCG thc D d r hd γ =
      dcFlip (psSeed d) (cgRaw (baseCG r)) (cgTmp (baseCG r)) (liveBitsY (cgW d (baseCG r) (cgBaseNe d r hd)) (tableC thc D a) (bankCG r) γ) := rfl

theorem liveCG_eq : liveCG thc D d r hd = PairProgramLR.plPM (dcFlip (psSeed d) (cgRaw (baseCG r)) (cgTmp (baseCG r))) *
    PairProgramLR.plPM (liveBitsY (cgW d (baseCG r) (cgBaseNe d r hd)) (tableC thc D a) (bankCG r)) :=
  PairProgramW.pwPM_comp _ _

theorem cgCat_av (c : QRegister beth n) (hsc : r.DisjointWires c)
    (hdisj : d.DisjointWires (r.concat c hsc)) (i : Fin beth) :
    psAv (cgW d (baseCG r) (cgBaseNe d r hd)) (c i) ∧ ∀ q, c i ≠ bankCG r q := by
  have hTC := (disjoint_cat d r c hsc hdisj).1
  exact ⟨⟨fun j e ↦ by rw [cgW_xw] at e; exact hTC.ne _ i e.symm,
    fun j e ↦ by rw [cgW_sw] at e; exact hsc.ne _ i e.symm⟩,
    fun q e ↦ hsc.ne _ i e.symm⟩

theorem cgCat_wf (c : QRegister beth n) (hsc : r.DisjointWires c)
    (hdisj : d.DisjointWires (r.concat c hsc)) (i : Fin beth) : cgWfAv d (baseCG r) (c i) := by
  have hTC := (disjoint_cat d r c hsc hdisj).1
  exact ⟨fun j e ↦ hTC.ne _ i e.symm, fun j e ↦ hsc.ne _ i e.symm, fun j e ↦ hsc.ne _ i e.symm⟩

theorem liveCG_vec (c : Circuit n)
    (hc : ∀ x ∈ c.support, (psAv (cgW d (baseCG r) (cgBaseNe d r hd)) x ∧ ∀ q, x ≠ bankCG r q) ∧
      cgWfAv d (baseCG r) x) (u : Fin (2 ^ n) → ℂ) :
    c.eval.1 *ᵥ (liveCG thc D d r hd *ᵥ u) = liveCG thc D d r hd *ᵥ (c.eval.1 *ᵥ u) := by
  rw [liveCG_eq, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    cgX_vec _ _ _ c (fun x hx ↦ (hc x hx).2),
    pyyX_vec (cgW d (baseCG r) (cgBaseNe d r hd)) (tableC thc D a) (bankCG r)
      (cgBank_xw d r hd) (cgBank_aw d r hd) c (fun x hx ↦ (hc x hx).1)]

theorem liveCG_catKet (c : QRegister beth n) (hsc : r.DisjointWires c)
    (hdisj : d.DisjointWires (r.concat c hsc)) (γ : BitAssignment n) :
    liveCG thc D d r hd *ᵥ catalystKet c γ = catalystKet c (liveBitsCG thc D d r hd γ) := by
  rw [liveCG_eq, ← Matrix.mulVec_mulVec,
    pyyX_cat _ _ _ (cgBank_xw d r hd) (cgBank_aw d r hd) c (cgCat_av d r hd c hsc hdisj) γ,
    cgX_cat _ _ _ c (cgCat_wf d r c hsc hdisj) _]
  rfl

theorem selLiveCG {Var : Type} [DecidableEq Var] {P : QProg Var (2 ^ n)} (c : QRegister beth n)
    (hsc : r.DisjointWires c) (hdisj : d.DisjointWires (r.concat c hsc))
    (hs : (selSliceCG (baseCG r)).DisjointWires c) (S : Unitary (2 ^ (2 * N + bP N M)))
    (h : CatKet d (selSliceCG (baseCG r)) c hs P
      ((blkS (2 * N) (bP N M) (gP N M a)).embedUnitary S)) :
    ∃ R, LowerKraus P R ∧ ∀ γ, localIdx (r.concat c hsc) γ = 0 →
      (R * liveCG thc D d r hd) *ᵥ catalystKet c γ =
        (liveCG thc D d r hd *
          (d.embedUnitary ((blkS (2 * N) (bP N M) (gP N M a)).embedUnitary S)).1) *ᵥ
            catalystKet c γ := by
  obtain ⟨R, hR, hk⟩ := h
  refine ⟨R, hR, fun γ hγ ↦ ?_⟩
  have hX := cgBank_xw d r hd
  have hA := cgBank_aw d r hd
  have hcav := cgCat_av d r hd c hsc hdisj
  have hz := eq_zero_of_localIdx_eq_zero _ γ hγ
  have hzS : ∀ j, γ (r j) = 0 := fun j ↦ by
    have := hz (Fin.castAdd beth j); rwa [QRegister.concat_apply_left] at this
  have hzC : ∀ j, γ (c j) = 0 := fun j ↦ by
    have := hz (Fin.natAdd (workWidthCG N M a beth) j); rwa [QRegister.concat_apply_right] at this
  have hav : ∀ i, psAv (cgW d (baseCG r) (cgBaseNe d r hd)) (((selSliceCG (baseCG r)).concat c hs) i) ∧
      ∀ q, ((selSliceCG (baseCG r)).concat c hs) i ≠ bankCG r q := by
    intro i
    induction i using Fin.addCases with
    | left j =>
      rw [QRegister.concat_apply_left]
      exact cgSel_av d r hd j
    | right j =>
      rw [QRegister.concat_apply_right]
      exact hcav j
  have hwf : ∀ i, cgWfAv d (baseCG r) (((selSliceCG (baseCG r)).concat c hs) i) := by
    intro i
    induction i using Fin.addCases with
    | left j =>
      rw [QRegister.concat_apply_left]
      exact cgWf_sel d (baseCG r) (cgBaseNe d r hd) j
    | right j =>
      rw [QRegister.concat_apply_right]
      exact cgCat_wf d r c hsc hdisj j
  have hcl : localIdx ((selSliceCG (baseCG r)).concat c hs) (liveBitsCG thc D d r hd γ) = 0 := by
    rw [liveBitsCG_apply, cgFlip_loc _ _ _ _ (fun i j ↦ (hwf i).2.2 j), pyyFlip_loc _ _ _ hX hA _ hav]
    refine localIdx_eq_zero_of_forall _ _ fun i ↦ ?_
    induction i using Fin.addCases with
    | left j => rw [QRegister.concat_apply_left]; exact hzS _
    | right j => rw [QRegister.concat_apply_right]; exact hzC j
  have hdav : ∀ i, psAv (cgW d (baseCG r) (cgBaseNe d r hd))
      ((d.compose (blkS (2 * N) (bP N M) (gP N M a))) i) ∧
      ∀ q, (d.compose (blkS (2 * N) (bP N M) (gP N M a))) i ≠ bankCG r q :=
    fun i ↦ ⟨cgAv_data d (baseCG r) (cgBaseNe d r hd) (0 + i.val) (by have := i.isLt; omega),
      cgData_bank d r hd (0 + i.val) (by have := i.isLt; omega)⟩
  have hdwf : ∀ i, cgWfAv d (baseCG r) ((d.compose (blkS (2 * N) (bP N M) (gP N M a))) i) :=
    fun i ↦ cgWf_data d (baseCG r) (cgBaseNe d r hd) (0 + i.val) (by have := i.isLt; omega)
  have hcomm : (d.embedUnitary ((blkS (2 * N) (bP N M) (gP N M a)).embedUnitary S)).1 *
      liveCG thc D d r hd = liveCG thc D d r hd *
        (d.embedUnitary ((blkS (2 * N) (bP N M) (gP N M a)).embedUnitary S)).1 := by
    rw [← QRegister.embedUnitary_compose, liveCG_eq]
    exact Commute.mul_right (cgX_comm _ _ _ _ hdwf S) (pyyX_comm _ _ _ hX hA _ hdav S)
  rw [← hcomm]
  simp only [← Matrix.mulVec_mulVec]
  rw [liveCG_catKet thc D d r hd c hsc hdisj, hk _ hcl]

end QC14.LiveCG
