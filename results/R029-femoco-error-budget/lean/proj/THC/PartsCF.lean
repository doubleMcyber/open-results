/-
Copyright 2026 QC14 contributors. Licensed under the Apache License, Version 2.0.
-/
module

public import THC.PairProgramW
public import THC.DecodeC

/-! P4.9b. Compact lookup and decoder placement. The base contains the shared core, raw word
and SELECT scratch, in that order. The retained bank starts at the end of the base. -/

@[expose] public section

namespace QC14.PartsCF

open QuantumComputation QuantumComputation.Specs Matrix Finset Operator QProg
open QuantumComputation.Specs.ArcsinImpl
open QC14.WeightsC QC14.PairBlock QC14.PairPrep QC14.PairProgramM
open QC14.Catalytic QC14.GivensPlane QC14.SelectR QC14.PairSelR
open QC14.SpatialAlias QC14.AliasCircuitM QC14.AliasCircuitS
open scoped Matrix
open QC14.PairProgramS QC14.PrepRetain QC14.CompactWord QC14.DecodeC

def coreWorkCF (N M a : ℕ) : ℕ :=
  let m := slotBitsS N M
  max (ancPM N M a) (max (amWork m (wordBitsC N M a) + (m + 1)) (decWorkC N M a))

def baseWidthCF (N M a beth : ℕ) : ℕ :=
  coreWorkCF N M a + wordBitsC N M a + selRScr N (bIC N M) beth

abbrev BaseCF (N M a beth n : ℕ) := QRegister (baseWidthCF N M a beth) n

def workWidthCF (N M a beth : ℕ) : ℕ :=
  baseWidthCF N M a beth + bankWidth (slotBitsS N M) (wordBitsC N M a)

abbrev WorkCF (N M a beth n : ℕ) := QRegister (workWidthCF N M a beth) n

variable {n N M a beth : ℕ}

abbrev baseCF (r : WorkCF N M a beth n) : BaseCF N M a beth n :=
  r.slice 0 _ (by unfold workWidthCF; omega)

abbrev bankCF (r : WorkCF N M a beth n) : QRegister (bankWidth (slotBitsS N M) (wordBitsC N M a)) n :=
  r.slice (baseWidthCF N M a beth) _ le_rfl

abbrev cfBaseNe (d : DataS N M a n) (r : WorkCF N M a beth n) (hd : ∀ i j, d i ≠ r j) :
    ∀ i j, d i ≠ baseCF r j := fun _ _ ↦ hd _ _

/-! Lookup uses the low core followed by its address ancillas. Decoder, tail and ideal lookup
helpers reuse the low core at different times. The address is a view of the seed. -/

/-- Width-generic carrier (a field typed at `decWorkC N M a` makes the structure elaborator
evaluate the decoder network symbolically and time out); `PartsCF` fixes `k := decWorkC`. -/
structure PartsCFW (N M a n k : ℕ) where
  wires : SelectPauliImpl.Wires (slotBitsS N M) (wordBitsC N M a) n
  lk : QRegister (amWork (slotBitsS N M) (wordBitsC N M a)) n
  idx : QRegister (bP N M) n
  seed : QRegister (gP N M a) n
  raw : QRegister (wordBitsC N M a) n
  tmp : QRegister k n
  dd : dcDisj idx seed raw tmp

abbrev PartsCF (N M a n : ℕ) := PartsCFW N M a n (decWorkC N M a)

theorem cfCore_le (N M a beth : ℕ) : coreWorkCF N M a ≤ baseWidthCF N M a beth := by
  unfold baseWidthCF; omega

theorem cfAnc_core (N M a : ℕ) : ancPM N M a ≤ coreWorkCF N M a := le_max_left _ _

theorem cfLookup_core (N M a : ℕ) :
    amWork (slotBitsS N M) (wordBitsC N M a) + (slotBitsS N M + 1) ≤ coreWorkCF N M a := by
  unfold coreWorkCF; exact le_trans (le_max_left _ _) (le_max_right _ _)

theorem cfTmp_core (N M a : ℕ) : decWorkC N M a ≤ coreWorkCF N M a := by
  unfold coreWorkCF; exact le_trans (le_max_right _ _) (le_max_right _ _)

theorem cfAnc_le (N M a beth : ℕ) : 0 + ancPM N M a ≤ baseWidthCF N M a beth := by
  have := cfAnc_core N M a; have := cfCore_le N M a beth; omega

theorem cfLk_le (N M a beth : ℕ) :
    0 + amWork (slotBitsS N M) (wordBitsC N M a) ≤ baseWidthCF N M a beth := by
  have := cfLookup_core N M a; have := cfCore_le N M a beth; omega

theorem cfAw_le (N M a beth : ℕ) :
    amWork (slotBitsS N M) (wordBitsC N M a) + (slotBitsS N M + 1) ≤ baseWidthCF N M a beth := by
  have := cfLookup_core N M a; have := cfCore_le N M a beth; omega

theorem cfTmp_le (N M a beth : ℕ) : 0 + decWorkC N M a ≤ baseWidthCF N M a beth := by
  have := cfTmp_core N M a; have := cfCore_le N M a beth; omega

theorem cfHelp_le (N M a beth : ℕ) : 0 + (gP N M a + 1) ≤ baseWidthCF N M a beth := by
  have := pmBase_le N M a; have := cfAnc_core N M a; have := cfCore_le N M a beth; omega

theorem cfRaw_le (N M a beth : ℕ) :
    coreWorkCF N M a + wordBitsC N M a ≤ baseWidthCF N M a beth := by
  unfold baseWidthCF; omega

abbrev cfAnc (r : BaseCF N M a beth n) : QRegister (ancPM N M a) n :=
  r.slice 0 (ancPM N M a) (cfAnc_le N M a beth)

abbrev cfLk (r : BaseCF N M a beth n) : QRegister (amWork (slotBitsS N M) (wordBitsC N M a)) n :=
  r.slice 0 _ (cfLk_le N M a beth)

abbrev cfAw (r : BaseCF N M a beth n) : QRegister (slotBitsS N M + 1) n :=
  r.slice (amWork (slotBitsS N M) (wordBitsC N M a)) (slotBitsS N M + 1) (cfAw_le N M a beth)

abbrev cfTmp (r : BaseCF N M a beth n) : QRegister (decWorkC N M a) n :=
  r.slice 0 (decWorkC N M a) (cfTmp_le N M a beth)

abbrev cfHelp (r : BaseCF N M a beth n) : QRegister (gP N M a + 1) n :=
  r.slice 0 (gP N M a + 1) (cfHelp_le N M a beth)

abbrev cfRaw (r : BaseCF N M a beth n) : QRegister (wordBitsC N M a) n :=
  r.slice (coreWorkCF N M a) (wordBitsC N M a) (cfRaw_le N M a beth)

/-- Lookup wires: target = raw word, address = seed bits `2 .. 2 + m`. -/
def cfW (d : DataS N M a n) (r : BaseCF N M a beth n) (hd : ∀ i j, d i ≠ r j) :
    SelectPauliImpl.Wires (slotBitsS N M) (wordBitsC N M a) n where
  sw j := cfRaw r j
  xw i := psSeed d ⟨2 + i.val, by have := psSlot_le N M a; omega⟩
  aw k := cfAw r k
  sw_inj := fun _ _ h ↦ (cfRaw r).wires.injective h
  xw_inj := fun x y h ↦ by
    have h2 := congrArg Fin.val ((psSeed d).wires.injective h)
    change 2 + x.val = 2 + y.val at h2
    exact Fin.ext (by omega)
  aw_inj := fun _ _ h ↦ (cfAw r).wires.injective h
  sx := fun _ _ e ↦ hd _ _ e.symm
  sa := fun q k ↦ psNe r _ _ (by
    change coreWorkCF N M a + q.val ≠ amWork (slotBitsS N M) (wordBitsC N M a) + k.val
    have := k.isLt; have := cfLookup_core N M a; omega)
  xa := fun _ _ ↦ hd _ _

theorem cfDD (d : DataS N M a n) (r : BaseCF N M a beth n) (hd : ∀ i j, d i ≠ r j) :
    dcDisj (psIdx d) (psSeed d) (cfRaw r) (cfTmp r) where
  iseed := QRegister.disjoint_iff.2 fun i j ↦ psNe d _ _ (by
    change 2 * N + i.val ≠ 2 * N + (bP N M + j.val); have := i.isLt; omega)
  iraw := QRegister.disjoint_iff.2 fun _ _ ↦ hd _ _
  iwork := QRegister.disjoint_iff.2 fun _ _ ↦ hd _ _
  sr := QRegister.disjoint_iff.2 fun _ _ ↦ hd _ _
  sw := QRegister.disjoint_iff.2 fun _ _ ↦ hd _ _
  rwires := QRegister.disjoint_iff.2 fun i j ↦ psNe r _ _ (by
    change coreWorkCF N M a + i.val ≠ 0 + j.val; have := j.isLt; have := cfTmp_core N M a; omega)

theorem cfLookup_lk (d : DataS N M a n) (r : BaseCF N M a beth n) (hd : ∀ i j, d i ≠ r j) :
    (amReg (cfW d r hd)).DisjointWires (cfLk r) :=
  amReg_disjoint _ _ (fun i j ↦ psNe r _ _ (by
    change coreWorkCF N M a + i.val ≠ 0 + j.val; have := j.isLt; have := cfLookup_core N M a; omega))
    (fun _ _ ↦ hd _ _)

theorem cfSlot (d : DataS N M a n) (r : BaseCF N M a beth n) (hd : ∀ i j, d i ≠ r j)
    (β : BitAssignment n) : amRow (cfW d r hd) β = slotS N M (localIdx (psSeed d) β).val := by
  apply (basisBits (slotBitsS N M)).injective
  funext i
  have h1 : basisBits (slotBitsS N M) (amRow (cfW d r hd) β) i =
      β (psSeed d ⟨2 + i.val, by have := psSlot_le N M a; omega⟩) := by
    unfold amRow; rw [Equiv.apply_symm_apply]; rfl
  have e : ∀ x : ℕ, (x / 4 % 2 ^ slotBitsS N M).testBit i.val = x.testBit (2 + i.val) := by
    intro x
    rw [Nat.testBit_mod_two_pow, show (4 : ℕ) = 2 ^ 2 by norm_num, Nat.testBit_div_two_pow,
      decide_eq_true i.isLt, Bool.true_and, Nat.add_comm]
  rw [h1, psBit (psSeed d) β, basisBits_eq_testBit, basisBits_eq_testBit,
    show (slotS N M (localIdx (psSeed d) β).val).val =
      (localIdx (psSeed d) β).val / 4 % 2 ^ slotBitsS N M from rfl, e]

def partsCF [NeZero N] (d : DataS N M a n) (r : BaseCF N M a beth n)
    (hd : ∀ i j, d i ≠ r j) : PartsCF N M a n where
  wires := cfW d r hd
  lk := cfLk r
  idx := psIdx d
  seed := psSeed d
  raw := cfRaw r
  tmp := cfTmp r
  dd := cfDD d r hd

theorem partsCF_lookup [NeZero N] (d : DataS N M a n) (r : BaseCF N M a beth n)
    (hd : ∀ i j, d i ≠ r j) :
    let p := partsCF d r hd
    (∀ β, amRow p.wires β = slotS N M (localIdx p.seed β).val) ∧
      (∀ j, p.wires.sw j = p.raw j) ∧ (amReg p.wires).DisjointWires p.lk :=
  ⟨cfSlot d r hd, fun _ ↦ rfl, cfLookup_lk d r hd⟩

def tailCF (d : DataS N M a n) (r : BaseCF N M a beth n) (hd : ∀ i j, d i ≠ r j) : Circuit n :=
  pmTail d (cfAnc r) (fun _ _ ↦ hd _ _)

def selSliceCF (r : BaseCF N M a beth n) : QRegister (selRScr N (bIC N M) beth) n :=
  r.slice (coreWorkCF N M a + wordBitsC N M a) _ le_rfl

theorem cfSelDisj_base (d : DataS N M a n) (r : BaseCF N M a beth n) (c : QRegister beth n)
    (hsc : r.DisjointWires c) (hd : d.DisjointWires (r.concat c hsc)) :
    ∃ h : (selSliceCF r).DisjointWires c,
      (d.compose (blkS (2*N) (bP N M) (gP N M a))).DisjointWires ((selSliceCF r).concat c h) := by
  refine ⟨PairProgramQ.pqDisj_sub (PairProgramQ.pqSlice_wires r _ _ _) hsc, ?_⟩
  apply QRegister.DisjointWires.compose_left
  have hr : ∀ i, ∃ j, selSliceCF r i = (r.concat c hsc) j :=
    fun i ↦ ⟨Fin.castAdd beth ⟨coreWorkCF N M a + wordBitsC N M a + i.val,
      by have := i.isLt; unfold baseWidthCF; omega⟩, by rw [QRegister.concat_apply_left]; rfl⟩
  have hs : ∀ i, ∃ j, c i = (r.concat c hsc) j :=
    fun i ↦ ⟨Fin.natAdd (baseWidthCF N M a beth) i, by rw [QRegister.concat_apply_right]⟩
  exact QRegister.disjoint_comm.mp
    (PairProgramQ.pqDisj_sub (PairProgramQ.pqConcat_wires hr hs) (QRegister.disjoint_comm.mp hd))

section Wires

variable (d : DataS N M a n) (r : BaseCF N M a beth n) (hd : ∀ i j, d i ≠ r j)

theorem cfW_xw (i : Fin (slotBitsS N M)) :
    (cfW d r hd).xw i = psSeed d ⟨2 + i.val, by have := psSlot_le N M a; omega⟩ := rfl

theorem cfW_sw (j : Fin (wordBitsC N M a)) : (cfW d r hd).sw j = cfRaw r j := rfl

theorem cfTmp_after_lookup
    (tab : Fin (2 ^ slotBitsS N M) → BitAssignment (wordBitsC N M a)) (ζ : BitAssignment n) :
    localIdx (cfTmp r) (amFlip (cfW d r hd) tab ζ) = localIdx (cfTmp r) ζ :=
  psFlip_loc (cfW d r hd) tab (cfTmp r) (fun j ↦
    ⟨fun _ e ↦ hd _ _ e.symm, fun i e ↦ (cfDD d r hd).rwires.ne i j e.symm⟩) ζ

theorem cfAv_data (j : ℕ) (hj : j < 2 * N + bP N M) : psAv (cfW d r hd) (d ⟨j, by omega⟩) :=
  ⟨fun i ↦ by
    rw [cfW_xw]
    exact psNe d _ _ (by change j ≠ 2 * N + (bP N M + (2 + i.val)); omega),
   fun q ↦ by rw [cfW_sw]; exact hd _ _⟩

theorem cfAv_base (j : ℕ) (hj : j < baseWidthCF N M a beth)
    (hn : j < coreWorkCF N M a ∨ coreWorkCF N M a + wordBitsC N M a ≤ j) :
    psAv (cfW d r hd) (r ⟨j, hj⟩) :=
  ⟨fun i ↦ by rw [cfW_xw]; exact fun e ↦ hd _ _ e.symm,
   fun q ↦ by
    rw [cfW_sw]
    exact psNe r _ _ (by change j ≠ coreWorkCF N M a + q.val; have := q.isLt; omega)⟩

theorem cfTail_base_av : ∀ x ∈ (tailCF d r hd).support, psAv (cfW d r hd) x := by
  intro x hx
  simp only [tailCF, pmTail, Circuit.support_seq, Finset.mem_union] at hx
  rcases hx with h | h
  · obtain ⟨i, rfl⟩ := (QRegister.mem_image _ _).1 h
    have hb : bP N M = idxC N M + 1 := rfl
    exact cfAv_data d r hd (2 * N + idxC N M) (by omega)
  · obtain ⟨i, rfl⟩ := (QRegister.mem_image _ _).1 (Circuit.support_onRegister_subset _ _ h)
    induction i using Fin.addCases with
    | left j =>
      unfold QC14.PairProgram.cswReg
      rw [QRegister.concat_apply_left]
      exact cfAv_data d r hd (2 * N + j.val) (by have := j.isLt; omega)
    | right j =>
      unfold QC14.PairProgram.cswReg
      rw [QRegister.concat_apply_right]
      have := j.isLt
      have := pmBase_le N M a
      have := cfAnc_core N M a
      have := cfCore_le N M a beth
      exact cfAv_base d r hd (0 + (0 + (0 + j.val))) (by omega) (Or.inl (by omega))

theorem cfTail_ket (β : BitAssignment n) (h0 : localIdx r β = 0) :
    (tailCF d r hd).eval.1 *ᵥ ket β =
      (d.embedUnitary ((blkA (2 * N) (bP N M) (gP N M a)).embedUnitary (pmTailU N M a))).1 *ᵥ
        ket β :=
  pmTail_ket d (cfAnc r) (fun _ _ ↦ hd _ _) β (QC14.localIdx_slice_zero r _ _ _ β h0)

theorem cfTailInv_ket (β : BitAssignment n) (h0 : localIdx r β = 0) :
    (tailCF d r hd).inverse.eval.1 *ᵥ ket β =
      (d.embedUnitary (star ((blkA (2 * N) (bP N M) (gP N M a)).embedUnitary
        (pmTailU N M a)))).1 *ᵥ ket β :=
  pmTailInv_ket d (cfAnc r) (fun _ _ ↦ hd _ _) β (QC14.localIdx_slice_zero r _ _ _ β h0)

end Wires

section LoadedWord

variable [NeZero N] (thc : THCFactorization N M) (D : CData N M) (d : DataS N M a n)
variable (r : BaseCF N M a beth n) (hd : ∀ i j, d i ≠ r j)

theorem cfDel_xw (ζ : BitAssignment n) (i : Fin (slotBitsS N M)) :
    psDel thc D d ζ ((cfW d r hd).xw i) = 0 := by
  rw [cfW_xw]; exact psDel_seed thc D d ζ _

include hd in
theorem cfSel_ket (ζ : BitAssignment n) (hζ : localIdx (cfHelp r) ζ = 0) :
    ((psI d).embedUnitary (selectPauliUnitary (gP N M a) (bP N M) (2 ^ gP N M a)
      (PrepareImpl.tblOf (bP N M) (gP N M a) (spatialF thc D a)))).1 *ᵥ ket ζ =
      ket (ζ + psDel thc D d ζ) := by
  classical
  have hz : ∀ j, ζ (cfHelp r j) = 0 := (QC14.localIdx_eq_zero_iff _ _).1 hζ
  have hdP : (psI d).DisjointWires (cfHelp r) := QRegister.disjoint_iff.2 (fun _ _ ↦ hd _ _)
  have hk : (cfHelp r).basisOutcomeProjector 0 *ᵥ ket ζ = ket ζ := by
    rw [TableLookupSteps.basisOutcomeProjector_mulVec_ket, if_pos hζ]
  have hS := congrArg (fun A : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ ↦ A *ᵥ ket ζ)
    (PrepareImpl.sel_clean (bP N M) (gP N M a)
      (PrepareImpl.tblOf (bP N M) (gP N M a) (spatialF thc D a)) (psI d) (cfHelp r) hdP)
  simp only [← Matrix.mulVec_mulVec, hk] at hS
  rw [← hS]
  have hx : ∀ i : Fin (gP N M a),
      ζ (psSeed d i) = AliasCircuit.bitN (localIdx (psSeed d) ζ).val i.val := fun i ↦ by
    rw [psBit (psSeed d) ζ i, basisBits_eq_div_mod]; rfl
  refine Eq.trans (AliasCircuit.lookup_ket
    (SelectPauliImpl.mkWires (b := gP N M a) (N := bP N M) (psI d) (cfHelp r) hdP.ne)
    (fun j q ↦ basisBits (bP N M) (spatialF thc D a j) q) (localIdx (psSeed d) ζ) ζ
    (fun k ↦ hz k) (fun i ↦ hx i)) ?_
  rw [AliasCircuit.sysAdd_xrow]
  unfold psDel
  refine congrArg ket (congrArg (ζ + ·) (Finset.sum_congr rfl (fun q _ ↦ ?_)))
  rw [basisBits_eq_div_mod]; rfl

/-- Only the raw field must start at zero. In particular the retained bank can be live. -/
theorem cfLoadedDelta (ζ : BitAssignment n) (hraw0 : localIdx (cfRaw r) ζ = 0) :
    DecodeC.dcDelta (psIdx d) (psSeed d) (cfRaw r)
      (amFlip (cfW d r hd) (tableC thc D a) ζ) = psDel thc D d ζ := by
  have hz : ∀ j, ζ (cfRaw r j) = 0 := (QC14.localIdx_eq_zero_iff _ _).1 hraw0
  have hseed : localIdx (psSeed d) (amFlip (cfW d r hd) (tableC thc D a) ζ) =
      localIdx (psSeed d) ζ := by
    show (basisBits _).symm (fun i ↦ amFlip (cfW d r hd) (tableC thc D a) ζ (psSeed d i)) =
      (basisBits _).symm (fun i ↦ ζ (psSeed d i))
    congr 1; funext i
    exact psFlip_off _ _ ζ _ (fun j ↦ by rw [cfW_sw]; exact hd _ _)
  have hR := rowWordC_spec thc D a (localIdx (psSeed d) ζ)
  have hraw : (localIdx (cfRaw r) (amFlip (cfW d r hd) (tableC thc D a) ζ)).val =
      rowWordC thc D a (slotS N M (localIdx (psSeed d) ζ).val) := by
    have e : localIdx (cfRaw r) (amFlip (cfW d r hd) (tableC thc D a) ζ) =
        (basisBits _).symm (fun j ↦
          AliasCircuit.bitN (rowWordC thc D a (slotS N M (localIdx (psSeed d) ζ).val)) j.val) := by
      show (basisBits _).symm (fun j ↦ amFlip (cfW d r hd) (tableC thc D a) ζ ((cfW d r hd).sw j)) = _
      congr 1; funext j
      unfold amFlip
      rw [Pi.add_apply, AliasCircuit.lookup_sysAdd_sw, cfSlot d r hd ζ,
        show ζ ((cfW d r hd).sw j) = 0 from hz _, zero_add]
      rfl
    rw [e, psBits_val hR.1]
  -- `dcDelta` is stated with `TableLookupSteps.localIdx`; restate the two facts in that form.
  have e1 : TableLookupSteps.localIdx (psSeed d) (amFlip (cfW d r hd) (tableC thc D a) ζ) =
      localIdx (psSeed d) ζ := hseed
  have e2 : (TableLookupSteps.localIdx (cfRaw r) (amFlip (cfW d r hd) (tableC thc D a) ζ)).val =
      rowWordC thc D a (slotS N M (localIdx (psSeed d) ζ).val) := hraw
  unfold DecodeC.dcDelta psDel
  rw [e2, e1, hR.2]

end LoadedWord

section Bank

variable (d : DataS N M a n) (r : WorkCF N M a beth n) (hd : ∀ i j, d i ≠ r j)

theorem cfBase_bank (i : Fin (baseWidthCF N M a beth))
    (q : Fin (bankWidth (slotBitsS N M) (wordBitsC N M a))) : baseCF r i ≠ bankCF r q :=
  psNe r _ _ (by change 0 + i.val ≠ baseWidthCF N M a beth + q.val; omega)

theorem cfSlice_bank {t : ℕ} (o : ℕ) (h : o + t ≤ baseWidthCF N M a beth) (i : Fin t)
    (q : Fin (bankWidth (slotBitsS N M) (wordBitsC N M a))) :
    (baseCF r).slice o t h i ≠ bankCF r q :=
  cfBase_bank r ⟨o + i.val, by omega⟩ q

include hd in
theorem cfData_bank (j : ℕ) (hj : j < 2 * N + (bP N M + gP N M a))
    (q : Fin (bankWidth (slotBitsS N M) (wordBitsC N M a))) : d ⟨j, hj⟩ ≠ bankCF r q :=
  hd _ _

theorem cfBank_xw : ∀ q i, bankCF r q ≠ (cfW d (baseCF r) (cfBaseNe d r hd)).xw i := fun q i ↦ by
  rw [cfW_xw]; exact fun e ↦ hd _ _ e.symm

theorem cfBank_aw : ∀ q t, bankCF r q ≠ (cfW d (baseCF r) (cfBaseNe d r hd)).aw t := fun q t ↦ by
  show bankCF r q ≠ cfAw (baseCF r) t
  exact fun e ↦ cfSlice_bank r _ _ t q e.symm

theorem cfLookup_bank : (amReg (cfW d (baseCF r) (cfBaseNe d r hd))).DisjointWires (bankCF r) :=
  QRegister.disjoint_iff.2 fun i q ↦ by
    change (if h : i.val < wordBitsC N M a then (cfW d (baseCF r) (cfBaseNe d r hd)).sw ⟨i.val, h⟩
      else (cfW d (baseCF r) (cfBaseNe d r hd)).xw ⟨i.val - wordBitsC N M a, by omega⟩) ≠ bankCF r q
    by_cases h : i.val < wordBitsC N M a
    · rw [dif_pos h, cfW_sw]
      exact cfSlice_bank r _ _ _ q
    · rw [dif_neg h]
      exact fun e ↦ cfBank_xw d r hd q _ e.symm

theorem cfLk_bank : (cfLk (baseCF r)).DisjointWires (bankCF r) :=
  QRegister.disjoint_iff.2 fun i q ↦ cfSlice_bank r _ _ i q

theorem cfTail_av : ∀ x ∈ (tailCF d (baseCF r) (cfBaseNe d r hd)).support,
    psAv (cfW d (baseCF r) (cfBaseNe d r hd)) x ∧ ∀ q, x ≠ bankCF r q := by
  intro x hx
  refine ⟨cfTail_base_av d (baseCF r) (cfBaseNe d r hd) x hx, fun q ↦ ?_⟩
  simp only [tailCF, pmTail, Circuit.support_seq, Finset.mem_union] at hx
  rcases hx with h | h
  · obtain ⟨i, rfl⟩ := (QRegister.mem_image _ _).1 h
    have hb : bP N M = idxC N M + 1 := rfl
    exact cfData_bank d r hd (2 * N + idxC N M) (by omega) q
  · obtain ⟨i, rfl⟩ := (QRegister.mem_image _ _).1 (Circuit.support_onRegister_subset _ _ h)
    induction i using Fin.addCases with
    | left j =>
      unfold QC14.PairProgram.cswReg
      rw [QRegister.concat_apply_left]
      exact cfData_bank d r hd (2 * N + j.val) (by have := j.isLt; omega) q
    | right j =>
      unfold QC14.PairProgram.cswReg
      rw [QRegister.concat_apply_right]
      have := j.isLt
      have := pmBase_le N M a
      have := cfAnc_core N M a
      have := cfCore_le N M a beth
      exact cfBase_bank r ⟨0 + (0 + (0 + j.val)), by omega⟩ q

theorem cfSel_av (j : Fin (selRScr N (bIC N M) beth)) :
    psAv (cfW d (baseCF r) (cfBaseNe d r hd)) (selSliceCF (baseCF r) j) ∧
      ∀ q, selSliceCF (baseCF r) j ≠ bankCF r q := by
  have hj := j.isLt
  exact ⟨cfAv_base d (baseCF r) (cfBaseNe d r hd) (coreWorkCF N M a + wordBitsC N M a + j.val)
    (by unfold baseWidthCF; omega) (Or.inr (by omega)), fun q ↦ cfSlice_bank r _ _ j q⟩

end Bank

theorem selDisjCF (d : DataS N M a n) (r : WorkCF N M a beth n) (c : QRegister beth n)
    (hsc : r.DisjointWires c) (hd : d.DisjointWires (r.concat c hsc)) :
    ∃ h : (selSliceCF (baseCF r)).DisjointWires c,
      (d.compose (blkS (2*N) (bP N M) (gP N M a))).DisjointWires
        ((selSliceCF (baseCF r)).concat c h) := by
  have h0 : (baseCF r).DisjointWires c := hsc.compose_left _
  apply cfSelDisj_base d (baseCF r) c h0
  apply QRegister.disjoint_iff.2
  intro i j
  induction j using Fin.addCases with
  | left q => rw [QRegister.concat_apply_left]; exact (disjoint_cat d r c hsc hd).2.ne i _
  | right q => rw [QRegister.concat_apply_right]; exact (disjoint_cat d r c hsc hd).1.ne i q

end QC14.PartsCF
