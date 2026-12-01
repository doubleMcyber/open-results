/-
Copyright 2026 QC14 contributors. Licensed under the Apache License, Version 2.0.
-/
module

public import THC.PartsCF

/-! P4.10b. Compact lookup and decoder placement for the live decoder. The base contains the
shared core, raw word, SELECT scratch and the decoder work register, in that order. The decoder
work no longer shares the core, so it can stay live through the tail and SELECT. The retained
bank starts at the end of the base. -/

@[expose] public section

namespace QC14.PartsCG

open QuantumComputation QuantumComputation.Specs Matrix Finset Operator QProg
open QuantumComputation.Specs.ArcsinImpl
open QC14.WeightsC QC14.PairBlock QC14.PairPrep QC14.PairProgramM
open QC14.Catalytic QC14.GivensPlane QC14.SelectR QC14.PairSelR
open QC14.SpatialAlias QC14.AliasCircuitM QC14.AliasCircuitS
open scoped Matrix
open QC14.PairProgramS QC14.PrepRetain QC14.CompactWord QC14.DecodeC

def coreWorkCG (N M a : ℕ) : ℕ :=
  let m := slotBitsS N M
  max (ancPM N M a) (amWork m (wordBitsC N M a) + (m + 1))

def baseWidthCG (N M a beth : ℕ) : ℕ :=
  coreWorkCG N M a + wordBitsC N M a + selRScr N (bIC N M) beth + decWorkC N M a

abbrev BaseCG (N M a beth n : ℕ) := QRegister (baseWidthCG N M a beth) n

def workWidthCG (N M a beth : ℕ) : ℕ :=
  baseWidthCG N M a beth + bankWidth (slotBitsS N M) (wordBitsC N M a)

abbrev WorkCG (N M a beth n : ℕ) := QRegister (workWidthCG N M a beth) n

variable {n N M a beth : ℕ}

abbrev baseCG (r : WorkCG N M a beth n) : BaseCG N M a beth n :=
  r.slice 0 _ (by unfold workWidthCG; omega)

abbrev bankCG (r : WorkCG N M a beth n) : QRegister (bankWidth (slotBitsS N M) (wordBitsC N M a)) n :=
  r.slice (baseWidthCG N M a beth) _ le_rfl

abbrev cgBaseNe (d : DataS N M a n) (r : WorkCG N M a beth n) (hd : ∀ i j, d i ≠ r j) :
    ∀ i j, d i ≠ baseCG r j := fun _ _ ↦ hd _ _

/-! Lookup uses the low core followed by its address ancillas. Decoder, tail and ideal lookup
helpers reuse the low core at different times. The address is a view of the seed. -/

abbrev PartsCG (N M a n : ℕ) := QC14.PartsCF.PartsCF N M a n

theorem cgCore_le (N M a beth : ℕ) : coreWorkCG N M a ≤ baseWidthCG N M a beth := by
  unfold baseWidthCG; omega

theorem cgAnc_core (N M a : ℕ) : ancPM N M a ≤ coreWorkCG N M a := le_max_left _ _

theorem cgLookup_core (N M a : ℕ) :
    amWork (slotBitsS N M) (wordBitsC N M a) + (slotBitsS N M + 1) ≤ coreWorkCG N M a := by
  unfold coreWorkCG; exact le_max_right _ _

theorem cgAnc_le (N M a beth : ℕ) : 0 + ancPM N M a ≤ baseWidthCG N M a beth := by
  have := cgAnc_core N M a; have := cgCore_le N M a beth; omega

theorem cgLk_le (N M a beth : ℕ) :
    0 + amWork (slotBitsS N M) (wordBitsC N M a) ≤ baseWidthCG N M a beth := by
  have := cgLookup_core N M a; have := cgCore_le N M a beth; omega

theorem cgAw_le (N M a beth : ℕ) :
    amWork (slotBitsS N M) (wordBitsC N M a) + (slotBitsS N M + 1) ≤ baseWidthCG N M a beth := by
  have := cgLookup_core N M a; have := cgCore_le N M a beth; omega

theorem cgTmp_le (N M a beth : ℕ) :
    coreWorkCG N M a + wordBitsC N M a + selRScr N (bIC N M) beth + decWorkC N M a ≤
      baseWidthCG N M a beth := by
  unfold baseWidthCG; omega

theorem cgSel_le (N M a beth : ℕ) :
    coreWorkCG N M a + wordBitsC N M a + selRScr N (bIC N M) beth ≤ baseWidthCG N M a beth := by
  unfold baseWidthCG; omega

theorem cgHelp_le (N M a beth : ℕ) : 0 + (gP N M a + 1) ≤ baseWidthCG N M a beth := by
  have := pmBase_le N M a; have := cgAnc_core N M a; have := cgCore_le N M a beth; omega

theorem cgRaw_le (N M a beth : ℕ) :
    coreWorkCG N M a + wordBitsC N M a ≤ baseWidthCG N M a beth := by
  unfold baseWidthCG; omega

abbrev cgAnc (r : BaseCG N M a beth n) : QRegister (ancPM N M a) n :=
  r.slice 0 (ancPM N M a) (cgAnc_le N M a beth)

abbrev cgLk (r : BaseCG N M a beth n) : QRegister (amWork (slotBitsS N M) (wordBitsC N M a)) n :=
  r.slice 0 _ (cgLk_le N M a beth)

abbrev cgAw (r : BaseCG N M a beth n) : QRegister (slotBitsS N M + 1) n :=
  r.slice (amWork (slotBitsS N M) (wordBitsC N M a)) (slotBitsS N M + 1) (cgAw_le N M a beth)

abbrev cgTmp (r : BaseCG N M a beth n) : QRegister (decWorkC N M a) n :=
  r.slice (coreWorkCG N M a + wordBitsC N M a + selRScr N (bIC N M) beth) (decWorkC N M a)
    (cgTmp_le N M a beth)

abbrev cgHelp (r : BaseCG N M a beth n) : QRegister (gP N M a + 1) n :=
  r.slice 0 (gP N M a + 1) (cgHelp_le N M a beth)

abbrev cgRaw (r : BaseCG N M a beth n) : QRegister (wordBitsC N M a) n :=
  r.slice (coreWorkCG N M a) (wordBitsC N M a) (cgRaw_le N M a beth)

/-- Lookup wires: target = raw word, address = seed bits `2 .. 2 + m`. -/
def cgW (d : DataS N M a n) (r : BaseCG N M a beth n) (hd : ∀ i j, d i ≠ r j) :
    SelectPauliImpl.Wires (slotBitsS N M) (wordBitsC N M a) n where
  sw j := cgRaw r j
  xw i := psSeed d ⟨2 + i.val, by have := psSlot_le N M a; omega⟩
  aw k := cgAw r k
  sw_inj := fun _ _ h ↦ (cgRaw r).wires.injective h
  xw_inj := fun x y h ↦ by
    have h2 := congrArg Fin.val ((psSeed d).wires.injective h)
    change 2 + x.val = 2 + y.val at h2
    exact Fin.ext (by omega)
  aw_inj := fun _ _ h ↦ (cgAw r).wires.injective h
  sx := fun _ _ e ↦ hd _ _ e.symm
  sa := fun q k ↦ psNe r _ _ (by
    change coreWorkCG N M a + q.val ≠ amWork (slotBitsS N M) (wordBitsC N M a) + k.val
    have := k.isLt; have := cgLookup_core N M a; omega)
  xa := fun _ _ ↦ hd _ _

theorem cgDD (d : DataS N M a n) (r : BaseCG N M a beth n) (hd : ∀ i j, d i ≠ r j) :
    dcDisj (psIdx d) (psSeed d) (cgRaw r) (cgTmp r) where
  iseed := QRegister.disjoint_iff.2 fun i j ↦ psNe d _ _ (by
    change 2 * N + i.val ≠ 2 * N + (bP N M + j.val); have := i.isLt; omega)
  iraw := QRegister.disjoint_iff.2 fun _ _ ↦ hd _ _
  iwork := QRegister.disjoint_iff.2 fun _ _ ↦ hd _ _
  sr := QRegister.disjoint_iff.2 fun _ _ ↦ hd _ _
  sw := QRegister.disjoint_iff.2 fun _ _ ↦ hd _ _
  rwires := QRegister.disjoint_iff.2 fun i j ↦ psNe r _ _ (by
    change coreWorkCG N M a + i.val ≠
      coreWorkCG N M a + wordBitsC N M a + selRScr N (bIC N M) beth + j.val
    have := i.isLt; omega)

theorem cgLookup_lk (d : DataS N M a n) (r : BaseCG N M a beth n) (hd : ∀ i j, d i ≠ r j) :
    (amReg (cgW d r hd)).DisjointWires (cgLk r) :=
  amReg_disjoint _ _ (fun i j ↦ psNe r _ _ (by
    change coreWorkCG N M a + i.val ≠ 0 + j.val; have := j.isLt; have := cgLookup_core N M a; omega))
    (fun _ _ ↦ hd _ _)

theorem cgSlot (d : DataS N M a n) (r : BaseCG N M a beth n) (hd : ∀ i j, d i ≠ r j)
    (β : BitAssignment n) : amRow (cgW d r hd) β = slotS N M (localIdx (psSeed d) β).val := by
  apply (basisBits (slotBitsS N M)).injective
  funext i
  have h1 : basisBits (slotBitsS N M) (amRow (cgW d r hd) β) i =
      β (psSeed d ⟨2 + i.val, by have := psSlot_le N M a; omega⟩) := by
    unfold amRow; rw [Equiv.apply_symm_apply]; rfl
  have e : ∀ x : ℕ, (x / 4 % 2 ^ slotBitsS N M).testBit i.val = x.testBit (2 + i.val) := by
    intro x
    rw [Nat.testBit_mod_two_pow, show (4 : ℕ) = 2 ^ 2 by norm_num, Nat.testBit_div_two_pow,
      decide_eq_true i.isLt, Bool.true_and, Nat.add_comm]
  rw [h1, psBit (psSeed d) β, basisBits_eq_testBit, basisBits_eq_testBit,
    show (slotS N M (localIdx (psSeed d) β).val).val =
      (localIdx (psSeed d) β).val / 4 % 2 ^ slotBitsS N M from rfl, e]

def partsCG [NeZero N] (d : DataS N M a n) (r : BaseCG N M a beth n)
    (hd : ∀ i j, d i ≠ r j) : PartsCG N M a n where
  wires := cgW d r hd
  lk := cgLk r
  idx := psIdx d
  seed := psSeed d
  raw := cgRaw r
  tmp := cgTmp r
  dd := cgDD d r hd

theorem partsCG_lookup [NeZero N] (d : DataS N M a n) (r : BaseCG N M a beth n)
    (hd : ∀ i j, d i ≠ r j) :
    let p := partsCG d r hd
    (∀ β, amRow p.wires β = slotS N M (localIdx p.seed β).val) ∧
      (∀ j, p.wires.sw j = p.raw j) ∧ (amReg p.wires).DisjointWires p.lk :=
  ⟨cgSlot d r hd, fun _ ↦ rfl, cgLookup_lk d r hd⟩

def tailCG (d : DataS N M a n) (r : BaseCG N M a beth n) (hd : ∀ i j, d i ≠ r j) : Circuit n :=
  pmTail d (cgAnc r) (fun _ _ ↦ hd _ _)

def selSliceCG (r : BaseCG N M a beth n) : QRegister (selRScr N (bIC N M) beth) n :=
  r.slice (coreWorkCG N M a + wordBitsC N M a) _ (cgSel_le N M a beth)

theorem cgSelDisj_base (d : DataS N M a n) (r : BaseCG N M a beth n) (c : QRegister beth n)
    (hsc : r.DisjointWires c) (hd : d.DisjointWires (r.concat c hsc)) :
    ∃ h : (selSliceCG r).DisjointWires c,
      (d.compose (blkS (2*N) (bP N M) (gP N M a))).DisjointWires ((selSliceCG r).concat c h) := by
  refine ⟨PairProgramQ.pqDisj_sub (PairProgramQ.pqSlice_wires r _ _ _) hsc, ?_⟩
  apply QRegister.DisjointWires.compose_left
  have hr : ∀ i, ∃ j, selSliceCG r i = (r.concat c hsc) j :=
    fun i ↦ ⟨Fin.castAdd beth ⟨coreWorkCG N M a + wordBitsC N M a + i.val,
      by have := i.isLt; unfold baseWidthCG; omega⟩, by rw [QRegister.concat_apply_left]; rfl⟩
  have hs : ∀ i, ∃ j, c i = (r.concat c hsc) j :=
    fun i ↦ ⟨Fin.natAdd (baseWidthCG N M a beth) i, by rw [QRegister.concat_apply_right]⟩
  exact QRegister.disjoint_comm.mp
    (PairProgramQ.pqDisj_sub (PairProgramQ.pqConcat_wires hr hs) (QRegister.disjoint_comm.mp hd))

section Wires

variable (d : DataS N M a n) (r : BaseCG N M a beth n) (hd : ∀ i j, d i ≠ r j)

theorem cgW_xw (i : Fin (slotBitsS N M)) :
    (cgW d r hd).xw i = psSeed d ⟨2 + i.val, by have := psSlot_le N M a; omega⟩ := rfl

theorem cgW_sw (j : Fin (wordBitsC N M a)) : (cgW d r hd).sw j = cgRaw r j := rfl

theorem cgTmp_after_lookup
    (tab : Fin (2 ^ slotBitsS N M) → BitAssignment (wordBitsC N M a)) (ζ : BitAssignment n) :
    localIdx (cgTmp r) (amFlip (cgW d r hd) tab ζ) = localIdx (cgTmp r) ζ :=
  psFlip_loc (cgW d r hd) tab (cgTmp r) (fun j ↦
    ⟨fun _ e ↦ hd _ _ e.symm, fun i e ↦ (cgDD d r hd).rwires.ne i j e.symm⟩) ζ

theorem cgAv_data (j : ℕ) (hj : j < 2 * N + bP N M) : psAv (cgW d r hd) (d ⟨j, by omega⟩) :=
  ⟨fun i ↦ by
    rw [cgW_xw]
    exact psNe d _ _ (by change j ≠ 2 * N + (bP N M + (2 + i.val)); omega),
   fun q ↦ by rw [cgW_sw]; exact hd _ _⟩

theorem cgAv_base (j : ℕ) (hj : j < baseWidthCG N M a beth)
    (hn : j < coreWorkCG N M a ∨ coreWorkCG N M a + wordBitsC N M a ≤ j) :
    psAv (cgW d r hd) (r ⟨j, hj⟩) :=
  ⟨fun i ↦ by rw [cgW_xw]; exact fun e ↦ hd _ _ e.symm,
   fun q ↦ by
    rw [cgW_sw]
    exact psNe r _ _ (by change j ≠ coreWorkCG N M a + q.val; have := q.isLt; omega)⟩

theorem cgTail_base_av : ∀ x ∈ (tailCG d r hd).support, psAv (cgW d r hd) x := by
  intro x hx
  simp only [tailCG, pmTail, Circuit.support_seq, Finset.mem_union] at hx
  rcases hx with h | h
  · obtain ⟨i, rfl⟩ := (QRegister.mem_image _ _).1 h
    have hb : bP N M = idxC N M + 1 := rfl
    exact cgAv_data d r hd (2 * N + idxC N M) (by omega)
  · obtain ⟨i, rfl⟩ := (QRegister.mem_image _ _).1 (Circuit.support_onRegister_subset _ _ h)
    induction i using Fin.addCases with
    | left j =>
      unfold QC14.PairProgram.cswReg
      rw [QRegister.concat_apply_left]
      exact cgAv_data d r hd (2 * N + j.val) (by have := j.isLt; omega)
    | right j =>
      unfold QC14.PairProgram.cswReg
      rw [QRegister.concat_apply_right]
      have := j.isLt
      have := pmBase_le N M a
      have := cgAnc_core N M a
      have := cgCore_le N M a beth
      exact cgAv_base d r hd (0 + (0 + (0 + j.val))) (by omega) (Or.inl (by omega))

theorem cgTail_ket (β : BitAssignment n) (h0 : localIdx r β = 0) :
    (tailCG d r hd).eval.1 *ᵥ ket β =
      (d.embedUnitary ((blkA (2 * N) (bP N M) (gP N M a)).embedUnitary (pmTailU N M a))).1 *ᵥ
        ket β :=
  pmTail_ket d (cgAnc r) (fun _ _ ↦ hd _ _) β (QC14.localIdx_slice_zero r _ _ _ β h0)

theorem cgTailInv_ket (β : BitAssignment n) (h0 : localIdx r β = 0) :
    (tailCG d r hd).inverse.eval.1 *ᵥ ket β =
      (d.embedUnitary (star ((blkA (2 * N) (bP N M) (gP N M a)).embedUnitary
        (pmTailU N M a)))).1 *ᵥ ket β :=
  pmTailInv_ket d (cgAnc r) (fun _ _ ↦ hd _ _) β (QC14.localIdx_slice_zero r _ _ _ β h0)

end Wires

section LoadedWord

variable [NeZero N] (thc : THCFactorization N M) (D : CData N M) (d : DataS N M a n)
variable (r : BaseCG N M a beth n) (hd : ∀ i j, d i ≠ r j)

theorem cgDel_xw (ζ : BitAssignment n) (i : Fin (slotBitsS N M)) :
    psDel thc D d ζ ((cgW d r hd).xw i) = 0 := by
  rw [cgW_xw]; exact psDel_seed thc D d ζ _

include hd in
theorem cgSel_ket (ζ : BitAssignment n) (hζ : localIdx (cgHelp r) ζ = 0) :
    ((psI d).embedUnitary (selectPauliUnitary (gP N M a) (bP N M) (2 ^ gP N M a)
      (PrepareImpl.tblOf (bP N M) (gP N M a) (spatialF thc D a)))).1 *ᵥ ket ζ =
      ket (ζ + psDel thc D d ζ) := by
  classical
  have hz : ∀ j, ζ (cgHelp r j) = 0 := (QC14.localIdx_eq_zero_iff _ _).1 hζ
  have hdP : (psI d).DisjointWires (cgHelp r) := QRegister.disjoint_iff.2 (fun _ _ ↦ hd _ _)
  have hk : (cgHelp r).basisOutcomeProjector 0 *ᵥ ket ζ = ket ζ := by
    rw [TableLookupSteps.basisOutcomeProjector_mulVec_ket, if_pos hζ]
  have hS := congrArg (fun A : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ ↦ A *ᵥ ket ζ)
    (PrepareImpl.sel_clean (bP N M) (gP N M a)
      (PrepareImpl.tblOf (bP N M) (gP N M a) (spatialF thc D a)) (psI d) (cgHelp r) hdP)
  simp only [← Matrix.mulVec_mulVec, hk] at hS
  rw [← hS]
  have hx : ∀ i : Fin (gP N M a),
      ζ (psSeed d i) = AliasCircuit.bitN (localIdx (psSeed d) ζ).val i.val := fun i ↦ by
    rw [psBit (psSeed d) ζ i, basisBits_eq_div_mod]; rfl
  refine Eq.trans (AliasCircuit.lookup_ket
    (SelectPauliImpl.mkWires (b := gP N M a) (N := bP N M) (psI d) (cgHelp r) hdP.ne)
    (fun j q ↦ basisBits (bP N M) (spatialF thc D a j) q) (localIdx (psSeed d) ζ) ζ
    (fun k ↦ hz k) (fun i ↦ hx i)) ?_
  rw [AliasCircuit.sysAdd_xrow]
  unfold psDel
  refine congrArg ket (congrArg (ζ + ·) (Finset.sum_congr rfl (fun q _ ↦ ?_)))
  rw [basisBits_eq_div_mod]; rfl

/-- Only the raw field must start at zero. In particular the retained bank can be live. -/
theorem cgLoadedDelta (ζ : BitAssignment n) (hraw0 : localIdx (cgRaw r) ζ = 0) :
    DecodeC.dcDelta (psIdx d) (psSeed d) (cgRaw r)
      (amFlip (cgW d r hd) (tableC thc D a) ζ) = psDel thc D d ζ := by
  have hz : ∀ j, ζ (cgRaw r j) = 0 := (QC14.localIdx_eq_zero_iff _ _).1 hraw0
  have hseed : localIdx (psSeed d) (amFlip (cgW d r hd) (tableC thc D a) ζ) =
      localIdx (psSeed d) ζ := by
    show (basisBits _).symm (fun i ↦ amFlip (cgW d r hd) (tableC thc D a) ζ (psSeed d i)) =
      (basisBits _).symm (fun i ↦ ζ (psSeed d i))
    congr 1; funext i
    exact psFlip_off _ _ ζ _ (fun j ↦ by rw [cgW_sw]; exact hd _ _)
  have hR := rowWordC_spec thc D a (localIdx (psSeed d) ζ)
  have hraw : (localIdx (cgRaw r) (amFlip (cgW d r hd) (tableC thc D a) ζ)).val =
      rowWordC thc D a (slotS N M (localIdx (psSeed d) ζ).val) := by
    have e : localIdx (cgRaw r) (amFlip (cgW d r hd) (tableC thc D a) ζ) =
        (basisBits _).symm (fun j ↦
          AliasCircuit.bitN (rowWordC thc D a (slotS N M (localIdx (psSeed d) ζ).val)) j.val) := by
      show (basisBits _).symm (fun j ↦ amFlip (cgW d r hd) (tableC thc D a) ζ ((cgW d r hd).sw j)) = _
      congr 1; funext j
      unfold amFlip
      rw [Pi.add_apply, AliasCircuit.lookup_sysAdd_sw, cgSlot d r hd ζ,
        show ζ ((cgW d r hd).sw j) = 0 from hz _, zero_add]
      rfl
    rw [e, psBits_val hR.1]
  -- `dcDelta` is stated with `TableLookupSteps.localIdx`; restate the two facts in that form.
  have e1 : TableLookupSteps.localIdx (psSeed d) (amFlip (cgW d r hd) (tableC thc D a) ζ) =
      localIdx (psSeed d) ζ := hseed
  have e2 : (TableLookupSteps.localIdx (cgRaw r) (amFlip (cgW d r hd) (tableC thc D a) ζ)).val =
      rowWordC thc D a (slotS N M (localIdx (psSeed d) ζ).val) := hraw
  unfold DecodeC.dcDelta psDel
  rw [e2, e1, hR.2]

end LoadedWord

section Bank

variable (d : DataS N M a n) (r : WorkCG N M a beth n) (hd : ∀ i j, d i ≠ r j)

theorem cgBase_bank (i : Fin (baseWidthCG N M a beth))
    (q : Fin (bankWidth (slotBitsS N M) (wordBitsC N M a))) : baseCG r i ≠ bankCG r q :=
  psNe r _ _ (by change 0 + i.val ≠ baseWidthCG N M a beth + q.val; omega)

theorem cgSlice_bank {t : ℕ} (o : ℕ) (h : o + t ≤ baseWidthCG N M a beth) (i : Fin t)
    (q : Fin (bankWidth (slotBitsS N M) (wordBitsC N M a))) :
    (baseCG r).slice o t h i ≠ bankCG r q :=
  cgBase_bank r ⟨o + i.val, by omega⟩ q

include hd in
theorem cgData_bank (j : ℕ) (hj : j < 2 * N + (bP N M + gP N M a))
    (q : Fin (bankWidth (slotBitsS N M) (wordBitsC N M a))) : d ⟨j, hj⟩ ≠ bankCG r q :=
  hd _ _

theorem cgBank_xw : ∀ q i, bankCG r q ≠ (cgW d (baseCG r) (cgBaseNe d r hd)).xw i := fun q i ↦ by
  rw [cgW_xw]; exact fun e ↦ hd _ _ e.symm

theorem cgBank_aw : ∀ q t, bankCG r q ≠ (cgW d (baseCG r) (cgBaseNe d r hd)).aw t := fun q t ↦ by
  show bankCG r q ≠ cgAw (baseCG r) t
  exact fun e ↦ cgSlice_bank r _ _ t q e.symm

theorem cgLookup_bank : (amReg (cgW d (baseCG r) (cgBaseNe d r hd))).DisjointWires (bankCG r) :=
  QRegister.disjoint_iff.2 fun i q ↦ by
    change (if h : i.val < wordBitsC N M a then (cgW d (baseCG r) (cgBaseNe d r hd)).sw ⟨i.val, h⟩
      else (cgW d (baseCG r) (cgBaseNe d r hd)).xw ⟨i.val - wordBitsC N M a, by omega⟩) ≠ bankCG r q
    by_cases h : i.val < wordBitsC N M a
    · rw [dif_pos h, cgW_sw]
      exact cgSlice_bank r _ _ _ q
    · rw [dif_neg h]
      exact fun e ↦ cgBank_xw d r hd q _ e.symm

theorem cgLk_bank : (cgLk (baseCG r)).DisjointWires (bankCG r) :=
  QRegister.disjoint_iff.2 fun i q ↦ cgSlice_bank r _ _ i q

theorem cgTail_av : ∀ x ∈ (tailCG d (baseCG r) (cgBaseNe d r hd)).support,
    psAv (cgW d (baseCG r) (cgBaseNe d r hd)) x ∧ ∀ q, x ≠ bankCG r q := by
  intro x hx
  refine ⟨cgTail_base_av d (baseCG r) (cgBaseNe d r hd) x hx, fun q ↦ ?_⟩
  simp only [tailCG, pmTail, Circuit.support_seq, Finset.mem_union] at hx
  rcases hx with h | h
  · obtain ⟨i, rfl⟩ := (QRegister.mem_image _ _).1 h
    have hb : bP N M = idxC N M + 1 := rfl
    exact cgData_bank d r hd (2 * N + idxC N M) (by omega) q
  · obtain ⟨i, rfl⟩ := (QRegister.mem_image _ _).1 (Circuit.support_onRegister_subset _ _ h)
    induction i using Fin.addCases with
    | left j =>
      unfold QC14.PairProgram.cswReg
      rw [QRegister.concat_apply_left]
      exact cgData_bank d r hd (2 * N + j.val) (by have := j.isLt; omega) q
    | right j =>
      unfold QC14.PairProgram.cswReg
      rw [QRegister.concat_apply_right]
      have := j.isLt
      have := pmBase_le N M a
      have := cgAnc_core N M a
      have := cgCore_le N M a beth
      exact cgBase_bank r ⟨0 + (0 + (0 + j.val)), by omega⟩ q

theorem cgSel_av (j : Fin (selRScr N (bIC N M) beth)) :
    psAv (cgW d (baseCG r) (cgBaseNe d r hd)) (selSliceCG (baseCG r) j) ∧
      ∀ q, selSliceCG (baseCG r) j ≠ bankCG r q := by
  have hj := j.isLt
  exact ⟨cgAv_base d (baseCG r) (cgBaseNe d r hd) (coreWorkCG N M a + wordBitsC N M a + j.val)
    (by unfold baseWidthCG; omega) (Or.inr (by omega)), fun q ↦ cgSlice_bank r _ _ j q⟩

end Bank

theorem selDisjCG (d : DataS N M a n) (r : WorkCG N M a beth n) (c : QRegister beth n)
    (hsc : r.DisjointWires c) (hd : d.DisjointWires (r.concat c hsc)) :
    ∃ h : (selSliceCG (baseCG r)).DisjointWires c,
      (d.compose (blkS (2*N) (bP N M) (gP N M a))).DisjointWires
        ((selSliceCG (baseCG r)).concat c h) := by
  have h0 : (baseCG r).DisjointWires c := hsc.compose_left _
  apply cgSelDisj_base d (baseCG r) c h0
  apply QRegister.disjoint_iff.2
  intro i j
  induction j using Fin.addCases with
  | left q => rw [QRegister.concat_apply_left]; exact (disjoint_cat d r c hsc hd).2.ne i _
  | right q => rw [QRegister.concat_apply_right]; exact (disjoint_cat d r c hsc hd).1.ne i q

end QC14.PartsCG
