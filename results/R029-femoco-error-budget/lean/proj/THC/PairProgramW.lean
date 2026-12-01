/-
Copyright 2026 QC14 contributors. Licensed under the Apache License, Version 2.0.
-/
module

public import THC.PrepRetain
public import THC.PairProgramP

/-! P4.7 pair program. FROZEN on lead approval: `workWidthW`, `pairTW`, the pair
program signature and its two final contracts. Worker-defined: wire helpers, PREP
proofs and SELECT transfer. `liveW` specifies both correlated registers. -/

@[expose] public section

namespace QC14.PairProgramW

open QuantumComputation QuantumComputation.Specs Matrix Finset Operator QProg
open QuantumComputation.Specs.ArcsinImpl
open QuantumComputation.Specs.SelectSwapImpl (ssT)
open QC14.Catalytic QC14.GivensPlane QC14.BlockLCU QC14.WeightsC
open QC14.PairPrep QC14.PairBlock QC14.SpatialAlias QC14.AliasCircuitM QC14.AliasCircuitS
open QC14.PairProgramS QC14.PairProgramP QC14.PrepRetain QC14.PairProgramM
open QC14 (blkA blkS)
open scoped Matrix

def workWidthW (N M a beth : ℕ) : ℕ :=
  scratchS N M a beth + bankWidth (slotBitsS N M) (wordBitsS N M a)

abbrev WorkW (N M a beth n : ℕ) := QRegister (workWidthW N M a beth) n

def pairTW (N M a beth : ℕ) : ℕ := aliasTW N M a + 16 * bIC N M + selTP N M beth

variable {N M a beth n : ℕ}

abbrev baseW (r : WorkW N M a beth n) : WorkS N M a beth n :=
  r.slice 0 _ (by unfold workWidthW; omega)

abbrev bankW (r : WorkW N M a beth n) : QRegister (bankWidth (slotBitsS N M) (wordBitsS N M a)) n :=
  r.slice (scratchS N M a beth) _ le_rfl

abbrev baseNe (d : DataS N M a n) (r : WorkW N M a beth n) (hd : ∀ i j, d i ≠ r j) :
    ∀ i j, d i ≠ baseW r j := fun _ _ ↦ hd _ _

/-! ### The bank flip as a second lookup on the same address -/

section Bank

open PairProgramLR

variable {m w : ℕ} (W : SelectPauliImpl.Wires m w n) (tab : Fin (2 ^ m) → BitAssignment w)
  (bank : QRegister (bankWidth m w) n)
  (hsx : ∀ q i, bank q ≠ W.xw i) (hsa : ∀ q k, bank q ≠ W.aw k)

/-- Lookup wires whose targets are the bank and whose address is the alias address. -/
def pwWb : SelectPauliImpl.Wires m (bankWidth m w) n where
  sw j := bank j
  xw := W.xw
  aw := W.aw
  sw_inj := fun _ _ h ↦ bank.wires.injective h
  xw_inj := W.xw_inj
  aw_inj := W.aw_inj
  sx := hsx
  sa := hsa
  xa := W.xa

theorem pwBank_eq : bankFlip W tab bank = amFlip (pwWb W bank hsx hsa) (bankBits tab) := by
  funext β q
  by_cases hq : q ∈ Set.range bank.wires
  · obtain ⟨j, rfl⟩ := hq
    exact (pwBankFlip_bank W tab bank β j).trans
      (pwAmFlip_sw (pwWb W bank hsx hsa) (bankBits tab) β j).symm
  · rw [pwBankFlip_off W tab bank β q hq]
    exact (pwAmFlip_off (pwWb W bank hsx hsa) (bankBits tab) β q
      (fun i h ↦ hq ⟨i, h.symm⟩)).symm

include hsx hsa in
theorem pwBankFlip_add (η δ : BitAssignment n) (hδ : ∀ i, δ (W.xw i) = 0) :
    bankFlip W tab bank (η + δ) = bankFlip W tab bank η + δ := by
  rw [pwBank_eq W tab bank hsx hsa]
  exact psFlip_add _ _ η δ hδ

theorem pwPM_comp (f g : BitAssignment n → BitAssignment n) :
    plPM (f ∘ g) = plPM f * plPM g := by
  apply matrix_ext_ket
  intro β
  rw [← Matrix.mulVec_mulVec, plPM_ket, plPM_ket, plPM_ket, Function.comp_apply]

include hsx hsa in
theorem pwLive_eq : plPM (liveBits W tab bank) =
    plPM (amFlip W tab) * plPM (amFlip (pwWb W bank hsx hsa) (bankBits tab)) := by
  show plPM (amFlip W tab ∘ bankFlip W tab bank) = _
  rw [pwBank_eq W tab bank hsx hsa, pwPM_comp]

include hsx hsa in
theorem pwX_comm {k : ℕ} (rr : QRegister k n) (hr : ∀ i, psAv W (rr i) ∧ ∀ j, rr i ≠ bank j)
    (U : Unitary (2 ^ k)) :
    (rr.embedUnitary U).1 * plPM (liveBits W tab bank) =
      plPM (liveBits W tab bank) * (rr.embedUnitary U).1 := by
  rw [pwLive_eq W tab bank hsx hsa]
  exact Commute.mul_right (psX_comm W tab rr (fun i ↦ (hr i).1) U)
    (psX_comm (pwWb W bank hsx hsa) (bankBits tab) rr (fun i ↦ ⟨(hr i).1.1, (hr i).2⟩) U)

include hsx hsa in
theorem pwX_circ (c : Circuit n) (hc : ∀ x ∈ c.support, psAv W x ∧ ∀ j, x ≠ bank j) :
    c.eval.1 * plPM (liveBits W tab bank) = plPM (liveBits W tab bank) * c.eval.1 := by
  rw [pwLive_eq W tab bank hsx hsa]
  exact Commute.mul_right (psX_circ W tab c (fun x hx ↦ (hc x hx).1))
    (psX_circ (pwWb W bank hsx hsa) (bankBits tab) c (fun x hx ↦ ⟨(hc x hx).1.1, (hc x hx).2⟩))

include hsx hsa in
theorem pwX_vec (c : Circuit n) (hc : ∀ x ∈ c.support, psAv W x ∧ ∀ j, x ≠ bank j)
    (u : Fin (2 ^ n) → ℂ) :
    c.eval.1 *ᵥ (plPM (liveBits W tab bank) *ᵥ u) =
      plPM (liveBits W tab bank) *ᵥ (c.eval.1 *ᵥ u) := by
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, pwX_circ W tab bank hsx hsa c hc]

include hsx hsa in
theorem pwX_cat {b : ℕ} (rCat : QRegister b n) (hr : ∀ i, psAv W (rCat i) ∧ ∀ j, rCat i ≠ bank j)
    (γ : BitAssignment n) :
    plPM (liveBits W tab bank) *ᵥ catalystKet rCat γ =
      catalystKet rCat (liveBits W tab bank γ) := by
  show _ = catalystKet rCat (amFlip W tab (bankFlip W tab bank γ))
  rw [pwLive_eq W tab bank hsx hsa, ← Matrix.mulVec_mulVec,
    psX_cat (pwWb W bank hsx hsa) (bankBits tab) rCat (fun i ↦ ⟨(hr i).1.1, (hr i).2⟩),
    psX_cat W tab rCat (fun i ↦ (hr i).1), ← pwBank_eq W tab bank hsx hsa]

include hsx hsa in
theorem pwFlip_loc {k : ℕ} (rr : QRegister k n) (hr : ∀ i, psAv W (rr i) ∧ ∀ j, rr i ≠ bank j)
    (η : BitAssignment n) : localIdx rr (liveBits W tab bank η) = localIdx rr η := by
  show localIdx rr (amFlip W tab (bankFlip W tab bank η)) = _
  rw [psFlip_loc W tab rr (fun i ↦ (hr i).1), pwBank_eq W tab bank hsx hsa,
    psFlip_loc (pwWb W bank hsx hsa) (bankBits tab) rr (fun i ↦ ⟨(hr i).1.1, (hr i).2⟩)]

end Bank

section Legs

variable [hN : NeZero N] (thc : THCFactorization N M) (D : CData N M)
  (d : DataS N M a n) (r : WorkW N M a beth n) (hd : ∀ i j, d i ≠ r j)

noncomputable def prepLegW {Var : Type} (v : Var) (undo : Bool) : DynamicCircuit Var n :=
  let d0 := baseNe d r hd
  let p := partsS d (baseW r) d0
  let gates := Circuit.seq (decodeS p.idx p.seed p.raw p.tmp p.dd) (tailS d (baseW r) d0)
  let tab := tableS thc D a
  if undo then
    .seq (.circuit gates.inverse)
      (.seq (closeLookup v p.wires tab p.lk (bankW r)) (.circuit (amH d)))
  else
    .seq (.circuit (amH d))
      (.seq (stage v p.wires tab p.lk (bankW r)) (.circuit gates))

noncomputable abbrev liveW := PairProgramLR.plPM
  (liveBits (psW d (baseW r) (baseNe d r hd)) (tableS thc D a) (bankW r))

/-! ### Wire facts for the retained bank -/

theorem pwBase_bank (i : Fin (scratchS N M a beth))
    (q : Fin (bankWidth (slotBitsS N M) (wordBitsS N M a))) : baseW r i ≠ bankW r q :=
  psNe r _ _ (by change 0 + i.val ≠ scratchS N M a beth + q.val; omega)

theorem pwSl_bank {t : ℕ} (o : ℕ) (h : o + t ≤ scratchS N M a beth) (i : Fin t)
    (q : Fin (bankWidth (slotBitsS N M) (wordBitsS N M a))) :
    (baseW r).slice o t h i ≠ bankW r q :=
  pwBase_bank r ⟨o + i.val, by omega⟩ q

include hd in
theorem pwD_bank (j : ℕ) (hj : j < 2 * N + (bP N M + gP N M a))
    (q : Fin (bankWidth (slotBitsS N M) (wordBitsS N M a))) : d ⟨j, hj⟩ ≠ bankW r q :=
  hd _ _

theorem pwHsx : ∀ q i, bankW r q ≠ (psW d (baseW r) (baseNe d r hd)).xw i := fun q i ↦ by
  rw [psW_xw]; exact fun e ↦ hd _ _ e.symm

theorem pwHsa : ∀ q t, bankW r q ≠ (psW d (baseW r) (baseNe d r hd)).aw t := fun q t ↦ by
  show bankW r q ≠ psAw (baseW r) t
  exact fun e ↦ pwSl_bank r _ _ t q e.symm

theorem pwDb : (amReg (psW d (baseW r) (baseNe d r hd))).DisjointWires (bankW r) :=
  QRegister.disjoint_iff.2 fun i q ↦ by
    change (if h : i.val < wordBitsS N M a then (psW d (baseW r) (baseNe d r hd)).sw ⟨i.val, h⟩
      else (psW d (baseW r) (baseNe d r hd)).xw ⟨i.val - wordBitsS N M a, by omega⟩) ≠ bankW r q
    by_cases h : i.val < wordBitsS N M a
    · rw [dif_pos h, psW_sw]
      exact pwSl_bank r _ _ _ q
    · rw [dif_neg h]
      exact fun e ↦ pwHsx d r hd q _ e.symm

theorem pwLb : (psLk (baseW r)).DisjointWires (bankW r) :=
  QRegister.disjoint_iff.2 fun i q ↦ pwSl_bank r _ _ i q

theorem pwTail_av : ∀ x ∈ (tailS d (baseW r) (baseNe d r hd)).support,
    psAv (psW d (baseW r) (baseNe d r hd)) x ∧ ∀ q, x ≠ bankW r q := by
  intro x hx
  refine ⟨psTail_av d (baseW r) (baseNe d r hd) x hx, fun q ↦ ?_⟩
  simp only [tailS, pmTail, Circuit.support_seq, Finset.mem_union] at hx
  rcases hx with h | h
  · obtain ⟨i, rfl⟩ := (QRegister.mem_image _ _).1 h
    have hb : bP N M = idxC N M + 1 := rfl
    exact pwD_bank d r hd (2 * N + idxC N M) (by omega) q
  · obtain ⟨i, rfl⟩ := (QRegister.mem_image _ _).1 (Circuit.support_onRegister_subset _ _ h)
    induction i using Fin.addCases with
    | left j =>
      unfold QC14.PairProgram.cswReg
      rw [QRegister.concat_apply_left]
      exact pwD_bank d r hd (2 * N + j.val) (by have := j.isLt; omega) q
    | right j =>
      unfold QC14.PairProgram.cswReg
      rw [QRegister.concat_apply_right]
      have := j.isLt
      have := pmBase_le N M a
      have := psAncC N M a
      have := psCore_le N M a beth
      exact pwBase_bank r ⟨0 + (0 + (0 + j.val)), by omega⟩ q

theorem pwBaseZ (ζ : BitAssignment n) (hz : ∀ j, ζ (r j) = 0) :
    localIdx (baseW r) (bankFlip (psW d (baseW r) (baseNe d r hd)) (tableS thc D a) (bankW r) ζ) = 0 :=
  localIdx_eq_zero_of_forall _ _ fun j ↦ by
    rw [pwBankFlip_off _ _ _ ζ _ (fun ⟨q, h⟩ ↦ pwBase_bank r j q h.symm)]
    exact hz _

theorem pwDel_flip (ζ : BitAssignment n) :
    psDel thc D d (bankFlip (psW d (baseW r) (baseNe d r hd)) (tableS thc D a) (bankW r) ζ) =
      psDel thc D d ζ := by
  have e : localIdx (psSeed d)
      (bankFlip (psW d (baseW r) (baseNe d r hd)) (tableS thc D a) (bankW r) ζ) =
      localIdx (psSeed d) ζ := by
    show (basisBits _).symm (fun i ↦ bankFlip (psW d (baseW r) (baseNe d r hd)) (tableS thc D a)
        (bankW r) ζ (psSeed d i)) = (basisBits _).symm (fun i ↦ ζ (psSeed d i))
    congr 1; funext i
    exact pwBankFlip_off _ _ _ ζ _ (fun ⟨q, h⟩ ↦ hd _ _ h.symm)
  unfold psDel; rw [e]

/-! ### PREPARE and PREPARE† through the retained bank -/

theorem pwFwd {Var : Type} [DecidableEq Var] [NeZero (2 ^ n)] (v : Var) :
    ∃ F, LowerKraus (prepLegW thc D d r hd v false).compile F ∧
      ∀ η, localIdx r η = 0 → F *ᵥ ket η =
        (liveW thc D d r hd * (d.embedUnitary ((blkA (2 * N) (bP N M) (gP N M a)).embedUnitary
          (orientedPrep (spatialF thc D a)))).1) *ᵥ ket η := by
  obtain ⟨L, hL, hLk⟩ := stage_kraus v (psW d (baseW r) (baseNe d r hd)) (tableS thc D a)
    (psLk (baseW r)) (bankW r) (psHd1 d (baseW r) (baseNe d r hd)) (pwDb d r hd) (pwLb r)
  let dec := decodeS (psIdx d) (psSeed d) (psRaw (baseW r)) (psTmp (baseW r))
    (psDD d (baseW r) (baseNe d r hd))
  refine ⟨_, (lowerKraus_circuit (Var := Var) (amH d)).qSeq (hL.qSeq
    (lowerKraus_circuit (Var := Var) (Circuit.seq dec (tailS d (baseW r) (baseNe d r hd))))), ?_⟩
  intro η hη
  let B := blkA (2 * N) (bP N M) (gP N M a)
  let S := selectPauliUnitary (gP N M a) (bP N M) (2 ^ gP N M a)
    (PrepareImpl.tblOf (bP N M) (gP N M a) (spatialF thc D a))
  let H := (PrepareImpl.hPre (bP N M) (gP N M a) (gP N M a) le_rfl).eval
  let T := pmTailU N M a
  have hPU : orientedPrep (spatialF thc D a) = T * (S * H) := rfl
  have he : (amH d).eval = (psI d).embedUnitary H := Circuit.eval_onRegister _ _
  have key : ∀ ζ, localIdx r ζ = 0 →
      ((Circuit.seq dec (tailS d (baseW r) (baseNe d r hd))).eval.1 * L) *ᵥ ket ζ =
        (liveW thc D d r hd * ((d.embedUnitary (B.embedUnitary T)).1 *
          ((psI d).embedUnitary S).1)) *ᵥ ket ζ := by
    intro ζ hζ
    have hz : ∀ j, ζ (r j) = 0 := (QC14.localIdx_eq_zero_iff _ _).1 hζ
    have hzb : localIdx (baseW r) ζ = 0 := QC14.localIdx_slice_zero r _ _ _ ζ hζ
    have hδ : ∀ j, (ζ + psDel thc D d ζ) (r j) = 0 := fun j ↦ by
      rw [Pi.add_apply, hz, psDel_off thc D d ζ _ (fun q e ↦ hd _ _ e.symm), add_zero]
    have hζ' : localIdx (baseW r) (ζ + psDel thc D d ζ) = 0 :=
      QC14.localIdx_slice_zero r _ _ _ _ (localIdx_eq_zero_of_forall _ _ hδ)
    have hx := psDel_xw thc D d (baseW r) (baseNe d r hd) ζ
    simp only [← Matrix.mulVec_mulVec]
    rw [hLk ζ (QC14.localIdx_slice_zero (baseW r) _ _ _ ζ hzb) (QC14.localIdx_slice_zero r _ _ _ ζ hζ),
      seq_mulVec, show liveBits (psW d (baseW r) (baseNe d r hd)) (tableS thc D a) (bankW r) ζ =
        amFlip (psW d (baseW r) (baseNe d r hd)) (tableS thc D a)
          (bankFlip (psW d (baseW r) (baseNe d r hd)) (tableS thc D a) (bankW r) ζ) from rfl,
      psDec thc D d (baseW r) (baseNe d r hd) _ (pwBaseZ thc D d r hd ζ hz),
      pwDel_flip thc D d r hd ζ,
      psSel thc D d (baseW r) (baseNe d r hd) ζ (QC14.localIdx_slice_zero (baseW r) _ _ _ ζ hzb),
      ← psFlip_add (psW d (baseW r) (baseNe d r hd)) (tableS thc D a) _ _ hx,
      ← pwBankFlip_add (psW d (baseW r) (baseNe d r hd)) (tableS thc D a) (bankW r)
        (pwHsx d r hd) (pwHsa d r hd) ζ _ hx,
      show amFlip (psW d (baseW r) (baseNe d r hd)) (tableS thc D a)
          (bankFlip (psW d (baseW r) (baseNe d r hd)) (tableS thc D a) (bankW r)
            (ζ + psDel thc D d ζ)) =
        liveBits (psW d (baseW r) (baseNe d r hd)) (tableS thc D a) (bankW r)
          (ζ + psDel thc D d ζ) from rfl,
      ← PairProgramLR.plPM_ket (liveBits (psW d (baseW r) (baseNe d r hd)) (tableS thc D a)
        (bankW r)) (ζ + psDel thc D d ζ),
      pwX_vec (psW d (baseW r) (baseNe d r hd)) (tableS thc D a) (bankW r)
        (pwHsx d r hd) (pwHsa d r hd) _ (pwTail_av d r hd),
      psTail_ket d (baseW r) (baseNe d r hd) _ hζ']
  have hlin := PairProgramLR.plLinK (psI d) r (QRegister.disjoint_iff.2 (fun _ _ ↦ hd _ _))
    _ _ key H η hη
  have hR : (d.embedUnitary (B.embedUnitary (orientedPrep (spatialF thc D a)))).1 =
      (d.embedUnitary (B.embedUnitary T)).1 *
        (((psI d).embedUnitary S).1 * ((psI d).embedUnitary H).1) := by
    rw [hPU, QRegister.embedUnitary_mul, QRegister.embedUnitary_mul, QRegister.embedUnitary_mul,
      QRegister.embedUnitary_mul, ← QRegister.embedUnitary_compose d B S,
      ← QRegister.embedUnitary_compose d B H]
    rfl
  change (_ * L * (amH d).eval.1) *ᵥ ket η = _
  rw [he, hR]
  simp only [← Matrix.mulVec_mulVec] at hlin ⊢
  exact hlin

theorem pwInv {Var : Type} [DecidableEq Var] [NeZero (2 ^ n)] (v : Var) :
    ∃ I, LowerKraus (prepLegW thc D d r hd v true).compile I ∧
      ∀ η, localIdx r η = 0 → (I * liveW thc D d r hd) *ᵥ ket η =
        (d.embedUnitary (star ((blkA (2 * N) (bP N M) (gP N M a)).embedUnitary
          (orientedPrep (spatialF thc D a))))).1 *ᵥ ket η := by
  obtain ⟨U, hU, hUk⟩ := closeLookup_kraus v (psW d (baseW r) (baseNe d r hd)) (tableS thc D a)
    (psLk (baseW r)) (bankW r) (psHd1 d (baseW r) (baseNe d r hd)) (pwDb d r hd) (pwLb r)
  let dec := decodeS (psIdx d) (psSeed d) (psRaw (baseW r)) (psTmp (baseW r))
    (psDD d (baseW r) (baseNe d r hd))
  refine ⟨_, (lowerKraus_circuit (Var := Var)
      (Circuit.seq dec (tailS d (baseW r) (baseNe d r hd))).inverse).qSeq
      (hU.qSeq (lowerKraus_circuit (Var := Var) (amH d))), ?_⟩
  intro η hη
  let B := blkA (2 * N) (bP N M) (gP N M a)
  let S := selectPauliUnitary (gP N M a) (bP N M) (2 ^ gP N M a)
    (PrepareImpl.tblOf (bP N M) (gP N M a) (spatialF thc D a))
  let H := (PrepareImpl.hPre (bP N M) (gP N M a) (gP N M a) le_rfl).eval
  let T := pmTailU N M a
  have hPU : orientedPrep (spatialF thc D a) = T * (S * H) := rfl
  have he : (amH d).eval = (psI d).embedUnitary H := Circuit.eval_onRegister _ _
  have key : ∀ ζ, localIdx r ζ = 0 →
      ((amH d).eval.1 * U * dec.inverse.eval.1 * liveW thc D d r hd) *ᵥ ket ζ =
        (((psI d).embedUnitary H).1 * ((psI d).embedUnitary S).1) *ᵥ ket ζ := by
    intro ζ hζ
    have hz : ∀ j, ζ (r j) = 0 := (QC14.localIdx_eq_zero_iff _ _).1 hζ
    have hz' : ∀ j, (ζ + psDel thc D d ζ) (r j) = 0 := fun j ↦ by
      rw [Pi.add_apply, hz, psDel_off thc D d ζ _ (fun q e ↦ hd _ _ e.symm), add_zero]
    have hζ' : localIdx r (ζ + psDel thc D d ζ) = 0 := localIdx_eq_zero_of_forall _ _ hz'
    have hzb' : localIdx (baseW r) (ζ + psDel thc D d ζ) = 0 :=
      QC14.localIdx_slice_zero r _ _ _ _ hζ'
    have hx := psDel_xw thc D d (baseW r) (baseNe d r hd) ζ
    have hflip : liveBits (psW d (baseW r) (baseNe d r hd)) (tableS thc D a) (bankW r) ζ =
        amFlip (psW d (baseW r) (baseNe d r hd)) (tableS thc D a)
          (bankFlip (psW d (baseW r) (baseNe d r hd)) (tableS thc D a) (bankW r)
            (ζ + psDel thc D d ζ)) +
          psDel thc D d (bankFlip (psW d (baseW r) (baseNe d r hd)) (tableS thc D a) (bankW r)
            (ζ + psDel thc D d ζ)) := by
      show amFlip (psW d (baseW r) (baseNe d r hd)) (tableS thc D a)
        (bankFlip (psW d (baseW r) (baseNe d r hd)) (tableS thc D a) (bankW r) ζ) = _
      rw [pwDel_flip thc D d r hd, psDel_add thc D d ζ _ (psDel_seed thc D d ζ),
        pwBankFlip_add (psW d (baseW r) (baseNe d r hd)) (tableS thc D a) (bankW r)
          (pwHsx d r hd) (pwHsa d r hd) ζ _ hx,
        psFlip_add (psW d (baseW r) (baseNe d r hd)) (tableS thc D a) _ _ hx, psZ2]
    simp only [← Matrix.mulVec_mulVec]
    rw [PairProgramLR.plPM_ket, hflip,
      ← psDec thc D d (baseW r) (baseNe d r hd) _ (pwBaseZ thc D d r hd _ hz'),
      SelectPauliImpl.inv_mulVec,
      show amFlip (psW d (baseW r) (baseNe d r hd)) (tableS thc D a)
          (bankFlip (psW d (baseW r) (baseNe d r hd)) (tableS thc D a) (bankW r)
            (ζ + psDel thc D d ζ)) =
        liveBits (psW d (baseW r) (baseNe d r hd)) (tableS thc D a) (bankW r)
          (ζ + psDel thc D d ζ) from rfl,
      hUk _ (QC14.localIdx_slice_zero (baseW r) _ _ _ _ hzb') (QC14.localIdx_slice_zero r _ _ _ _ hζ'),
      he, psSel thc D d (baseW r) (baseNe d r hd) ζ
        (QC14.localIdx_slice_zero (baseW r) _ _ _ ζ (QC14.localIdx_slice_zero r _ _ _ ζ hζ))]
  have hlin := PairProgramLR.plLinK d r (QRegister.disjoint_iff.2 hd) _ _ key
    (star (B.embedUnitary T)) η hη
  have hSs : star (B.embedUnitary S) = B.embedUnitary S := by
    rw [← QC14.embedUnitary_star', QC14.star_selectPauliUnitary]
  have hHs : star (B.embedUnitary H) = B.embedUnitary H := by
    rw [← QC14.embedUnitary_star', amHStar]
  have hR : (d.embedUnitary (star (B.embedUnitary (orientedPrep (spatialF thc D a))))).1 =
      ((psI d).embedUnitary H).1 * ((psI d).embedUnitary S).1 *
        (d.embedUnitary (star (B.embedUnitary T))).1 := by
    rw [hPU, QRegister.embedUnitary_mul, QRegister.embedUnitary_mul, star_mul, star_mul, hSs, hHs,
      QRegister.embedUnitary_mul, QRegister.embedUnitary_mul,
      ← QRegister.embedUnitary_compose d B S, ← QRegister.embedUnitary_compose d B H]
    rfl
  have hTinv : ∀ x ∈ (tailS d (baseW r) (baseNe d r hd)).inverse.support,
      psAv (psW d (baseW r) (baseNe d r hd)) x ∧ ∀ q, x ≠ bankW r q := fun x hx ↦
    pwTail_av d r hd x (by rwa [Circuit.support_inverse] at hx)
  rw [hR]
  simp only [← Matrix.mulVec_mulVec] at hlin ⊢
  rw [← hlin]
  change (amH d).eval.1 *ᵥ (U *ᵥ ((Circuit.seq (tailS d (baseW r) (baseNe d r hd)).inverse
      dec.inverse).eval.1 *ᵥ (liveW thc D d r hd *ᵥ ket η))) = _
  rw [seq_mulVec, pwX_vec (psW d (baseW r) (baseNe d r hd)) (tableS thc D a) (bankW r)
      (pwHsx d r hd) (pwHsa d r hd) _ hTinv,
    psTailInv_ket d (baseW r) (baseNe d r hd) η (QC14.localIdx_slice_zero r _ _ _ η hη)]

-- CHECK: the quantifier includes arbitrary initial system, index, seed and exterior wires.
theorem prepLegW_kraus {Var : Type} [DecidableEq Var] [NeZero (2 ^ n)] (v : Var) :
    let A := (blkA (2*N) (bP N M) (gP N M a)).embedUnitary (orientedPrep (spatialF thc D a))
    let X := liveW thc D d r hd
    ∃ F I, LowerKraus (prepLegW thc D d r hd v false).compile F ∧
      LowerKraus (prepLegW thc D d r hd v true).compile I ∧
      ∀ β, localIdx r β = 0 →
        (F *ᵥ ket β = (X * (d.embedUnitary A).1) *ᵥ ket β) ∧
        ((I * X) *ᵥ ket β = (d.embedUnitary (star A)).1 *ᵥ ket β) := by
  intro A X
  obtain ⟨F, hF, hkF⟩ := pwFwd thc D d r hd v
  obtain ⟨I, hI, hkI⟩ := pwInv thc D d r hd v
  exact ⟨F, I, hF, hI, fun β hβ ↦ ⟨hkF β hβ, hkI β hβ⟩⟩

include hN in
-- CHECK: apply the restricted SELECT witness on a valid correlated catalyst ket.
theorem selLiveW {Var : Type} [DecidableEq Var] {P : QProg Var (2 ^ n)} (c : QRegister beth n)
    (hsc : r.DisjointWires c) (hdisj : d.DisjointWires (r.concat c hsc))
    (hs : (selSliceS (baseW r)).DisjointWires c) (S : Unitary (2 ^ (2 * N + bP N M)))
    (h : CatKet d (selSliceS (baseW r)) c hs P
      ((blkS (2 * N) (bP N M) (gP N M a)).embedUnitary S)) :
    ∃ R, LowerKraus P R ∧ ∀ γ, localIdx (r.concat c hsc) γ = 0 →
      (R * liveW thc D d r hd) *ᵥ catalystKet c γ =
        (liveW thc D d r hd *
          (d.embedUnitary ((blkS (2 * N) (bP N M) (gP N M a)).embedUnitary S)).1) *ᵥ
            catalystKet c γ := by
  obtain ⟨R, hR, hk⟩ := h
  refine ⟨R, hR, fun γ hγ ↦ ?_⟩
  obtain ⟨hTC, -⟩ := disjoint_cat d r c hsc hdisj
  have hX := pwHsx d r hd
  have hA := pwHsa d r hd
  have hcav : ∀ i, psAv (psW d (baseW r) (baseNe d r hd)) (c i) ∧ ∀ q, c i ≠ bankW r q :=
    fun i ↦ ⟨⟨fun j e ↦ by rw [psW_xw] at e; exact QRegister.disjoint_iff.1 hTC _ i e.symm,
      fun j e ↦ by rw [psW_sw] at e; exact QRegister.disjoint_iff.1 hsc _ i e.symm⟩,
      fun q e ↦ QRegister.disjoint_iff.1 hsc _ i e.symm⟩
  have hz := eq_zero_of_localIdx_eq_zero _ γ hγ
  have hzS : ∀ j, γ (r j) = 0 := fun j ↦ by
    have := hz (Fin.castAdd beth j); rwa [QRegister.concat_apply_left] at this
  have hzC : ∀ j, γ (c j) = 0 := fun j ↦ by
    have := hz (Fin.natAdd (workWidthW N M a beth) j); rwa [QRegister.concat_apply_right] at this
  have hav : ∀ i, psAv (psW d (baseW r) (baseNe d r hd)) (((selSliceS (baseW r)).concat c hs) i) ∧
      ∀ q, ((selSliceS (baseW r)).concat c hs) i ≠ bankW r q := by
    intro i
    induction i using Fin.addCases with
    | left j =>
      rw [QRegister.concat_apply_left]
      have := j.isLt
      exact ⟨psAv_r d (baseW r) (baseNe d r hd) (coreWorkS N M a + wordBitsS N M a + j.val)
        (by unfold scratchS; omega) (Or.inr (by omega)),
        fun q ↦ pwBase_bank r ⟨coreWorkS N M a + wordBitsS N M a + j.val,
          by unfold scratchS; omega⟩ q⟩
    | right j =>
      rw [QRegister.concat_apply_right]
      exact hcav j
  have hcl : localIdx ((selSliceS (baseW r)).concat c hs)
      (liveBits (psW d (baseW r) (baseNe d r hd)) (tableS thc D a) (bankW r) γ) = 0 := by
    rw [pwFlip_loc _ _ _ hX hA _ hav]
    refine localIdx_eq_zero_of_forall _ _ fun i ↦ ?_
    induction i using Fin.addCases with
    | left j => rw [QRegister.concat_apply_left]; exact hzS _
    | right j => rw [QRegister.concat_apply_right]; exact hzC j
  have hdav : ∀ i, psAv (psW d (baseW r) (baseNe d r hd))
      ((d.compose (blkS (2 * N) (bP N M) (gP N M a))) i) ∧
      ∀ q, (d.compose (blkS (2 * N) (bP N M) (gP N M a))) i ≠ bankW r q :=
    fun i ↦ ⟨psAv_d d (baseW r) (baseNe d r hd) (0 + i.val) (by have := i.isLt; omega),
      pwD_bank d r hd (0 + i.val) (by have := i.isLt; omega)⟩
  have hcomm : (d.embedUnitary ((blkS (2 * N) (bP N M) (gP N M a)).embedUnitary S)).1 *
      liveW thc D d r hd = liveW thc D d r hd *
        (d.embedUnitary ((blkS (2 * N) (bP N M) (gP N M a)).embedUnitary S)).1 := by
    rw [← QRegister.embedUnitary_compose]
    exact pwX_comm _ _ _ hX hA _ hdav S
  rw [← hcomm]
  simp only [← Matrix.mulVec_mulVec]
  rw [pwX_cat _ _ _ hX hA c hcav, hk _ hcl]

theorem prepLegW_count {Var : Type} (v : Var) (undo : Bool) :
    let m := slotBitsS N M
    let w := wordBitsS N M a
    let P := prepLegW thc D d r hd v undo
    P.count PrimitiveGate.TOFF = 0 ∧ P.count PrimitiveGate.T ≤
      (if undo then ssT m 1 (m / 2) else stageTW m w) + decodeTS N M a + 8 * bIC N M := by
  intro m w P
  have hT := PrepareImpl.count_hPre (bP N M) (gP N M a) (gP N M a) le_rfl PrimitiveGate.T (by simp)
  have hO := PrepareImpl.count_hPre (bP N M) (gP N M a) (gP N M a) le_rfl PrimitiveGate.TOFF
    (by simp)
  obtain ⟨hDO, hDT⟩ := decodeS_count (psIdx d) (psSeed d) (psRaw (baseW r)) (psTmp (baseW r))
    (psDD d (baseW r) (baseNe d r hd))
  obtain ⟨hTO, hTT⟩ := pmTail_count d (psAnc (baseW r)) (fun _ _ ↦ baseNe d r hd _ _)
  cases undo
  · obtain ⟨hLO, hLT⟩ := stage_count v (psW d (baseW r) (baseNe d r hd)) (tableS thc D a)
      (psLk (baseW r)) (bankW r)
    simp only [P, m, w, prepLegW, partsS, tailS, Bool.false_eq_true, ↓reduceIte, DynamicCircuit.count,
      amH, Circuit.count_onRegister, Circuit.count_seq]
    constructor <;> omega
  · obtain ⟨hUO, hUT⟩ := closeLookup_count v (psW d (baseW r) (baseNe d r hd)) (tableS thc D a)
      (psLk (baseW r)) (bankW r)
    simp only [P, m, w, prepLegW, partsS, tailS, ↓reduceIte, DynamicCircuit.count, amH,
      Circuit.count_onRegister, Circuit.count_seq,
      Circuit.count_inverse_of_ne PrimitiveGate.T (by simp) (by simp),
      Circuit.count_inverse_of_ne PrimitiveGate.TOFF (by simp) (by simp)]
    constructor <;> omega

end Legs

-- Only the prefix is used for SELECT; a disjoint outer placement induces this placement.
theorem selDisjW (d : DataS N M a n) (r : WorkW N M a beth n) (c : QRegister beth n)
    (hsc : r.DisjointWires c) (hd : d.DisjointWires (r.concat c hsc)) :
    ∃ h : (selSliceS (baseW r)).DisjointWires c,
      (d.compose (blkS (2*N) (bP N M) (gP N M a))).DisjointWires
        ((selSliceS (baseW r)).concat c h) := by
  have h0 : (baseW r).DisjointWires c := hsc.compose_left _
  apply selDisjS d (baseW r) c h0
  apply QRegister.disjoint_iff.2
  intro i j
  induction j using Fin.addCases with
  | left q => rw [QRegister.concat_apply_left]; exact (disjoint_cat d r c hsc hd).2.ne i _
  | right q => rw [QRegister.concat_apply_right]; exact (disjoint_cat d r c hsc hd).1.ne i q

noncomputable def pairProgramW {Var : Type} [NeZero N] (v : Var) (beth : ℕ)
    (thc : THCFactorization N M) (D : CData N M) (a : ℕ) (hbI : 1 ≤ bIC N M)
    (d : DataS N M a n) (r : WorkW N M a beth n) (c : QRegister beth n)
    (hsc : r.DisjointWires c) (hd : d.DisjointWires (r.concat c hsc)) : DynamicCircuit Var n :=
  let dr := fun i j ↦ (disjoint_cat d r c hsc hd).2.ne i j
  let sep := selDisjW d r c hsc hd
  .seq (prepLegW thc D d r dr v false)
    (.seq (pairSelProgramP v beth D hbI (d.compose (blkS (2*N) (bP N M) (gP N M a)))
      (selSliceS (baseW r)) c sep.1 sep.2) (prepLegW thc D d r dr v true))

theorem pair_catKetW {Var : Type} [DecidableEq Var] [NeZero (2 ^ n)] (v : Var)
    (beth : ℕ) (hb : 2 ≤ beth) [NeZero N] (thc : THCFactorization N M) (D : CData N M)
    (a : ℕ) (hbI : 1 ≤ bIC N M) (d : DataS N M a n) (r : WorkW N M a beth n)
    (c : QRegister beth n) (hsc : r.DisjointWires c) (hd : d.DisjointWires (r.concat c hsc)) :
    ∃ S : Unitary (2 ^ (2*N + bP N M)), S.1 = pairSelOp D beth ∧
      CatKet d r c hsc (pairProgramW v beth thc D a hbI d r c hsc hd).compile
        (lcuQ N (bP N M) (gP N M a) (orientedPrep (spatialF thc D a)) S) := by
  have hdR : ∀ i j, d i ≠ r j := fun i j ↦ (disjoint_cat d r c hsc hd).2.ne i j
  obtain ⟨hsc', hdisj'⟩ := selDisjW d r c hsc hd
  obtain ⟨S, hSval, hSel⟩ := pairSelP_catKet v beth hb D hbI
    (d.compose (blkS (2 * N) (bP N M) (gP N M a))) (selSliceS (baseW r)) c hsc' hdisj'
  obtain ⟨RS, hRS, hkS⟩ := selLiveW thc D d r hdR c hsc hd hsc' S (CatKet.compose _ hSel)
  obtain ⟨RP, RI, hRP, hRI, hk⟩ := prepLegW_kraus thc D d r hdR v
  refine ⟨S, hSval, ?_⟩
  unfold lcuQ CatKet
  simp only [pairProgramW, DynamicCircuit.compile_seq]
  refine ⟨_, hRP.qSeq (hRS.qSeq hRI), fun β hβ ↦ ?_⟩
  let A := (blkA (2 * N) (bP N M) (gP N M a)).embedUnitary (orientedPrep (spatialF thc D a))
  let Sb := (blkS (2 * N) (bP N M) (gP N M a)).embedUnitary S
  have hm : ∀ {k : ℕ} (U V : Unitary k), (U * V).1 = U.1 * V.1 := fun _ _ ↦ rfl
  have hP := PairProgramLR.plCat r c hsc _ _ (fun η hη ↦ (hk η hη).1) β hβ
  have hS := PairProgramLR.plLin d r c hsc hd _ _ hkS A β hβ
  have hI := PairProgramLR.plLin d r c hsc hd _ _
    (fun γ hγ ↦ PairProgramLR.plCat r c hsc _ _ (fun η hη ↦ (hk η hη).2) γ hγ) (Sb * A) β hβ
  simp only [QRegister.embedUnitary_mul, hm, ← Matrix.mulVec_mulVec] at hP hS hI ⊢
  rw [hP, hS, hI]

theorem pair_countW {Var : Type} (v : Var) (beth : ℕ) [NeZero N]
    (thc : THCFactorization N M) (D : CData N M) (a : ℕ) (hbI : 1 ≤ bIC N M)
    (d : DataS N M a n) (r : WorkW N M a beth n) (c : QRegister beth n)
    (hsc : r.DisjointWires c) (hd : d.DisjointWires (r.concat c hsc)) :
    let P := pairProgramW v beth thc D a hbI d r c hsc hd
    P.count PrimitiveGate.TOFF = 0 ∧ P.count PrimitiveGate.T ≤ pairTW N M a beth := by
  have dr : ∀ i j, d i ≠ r j := fun i j ↦ (disjoint_cat d r c hsc hd).2.ne i j
  have hp := prepLegW_count thc D d r dr v false
  have hi := prepLegW_count thc D d r dr v true
  have hs := pairSelP_count v beth D hbI (d.compose (blkS (2*N) (bP N M) (gP N M a)))
    (selSliceS (baseW r)) c (selDisjW d r c hsc hd).1 (selDisjW d r c hsc hd).2
  simp only [Bool.false_eq_true, ↓reduceIte] at hp hi
  simp only [pairProgramW, DynamicCircuit.count, pairTW, aliasTW]
  constructor <;> omega

end QC14.PairProgramW
