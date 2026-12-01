/-
Copyright 2026 QC14 contributors. Licensed under the Apache License, Version 2.0.
-/
module

public import THC.PairProgramW
public import THC.PrepPhase

/-! P4.8 pair program: P4.7's `pairProgramW` with the closing PREP leg's bank erase done by the
one-pass phase leaf (`PrepPhase.closePF`, live from `dC N M`). Forward leg, SELECT, registers and
`liveW` are P4.7's. FROZEN on lead approval: `pairTX`, `invLegX`, `pairProgramX` (bodies too) and
the statements of `invLegX_kraus`, `invLegX_count`, `pair_catKetX`, `pair_countX`.
Worker-defined: auxiliary lemmas (prefix `px`, never `private`). -/

@[expose] public section

namespace QC14.PairProgramX

open QuantumComputation QuantumComputation.Specs Matrix Finset Operator QProg
open QuantumComputation.Specs.ArcsinImpl
open QuantumComputation.Specs.SelectSwapImpl (ssT)
open QC14.Catalytic QC14.GivensPlane QC14.BlockLCU QC14.WeightsC
open QC14.PairPrep QC14.PairBlock QC14.SpatialAlias QC14.AliasCircuitM QC14.AliasCircuitS
open QC14.PairProgramS QC14.PairProgramP QC14.PrepRetain QC14.PairProgramM QC14.PairProgramW
open QC14.PrepPhase
open QC14 (blkA blkS)
open scoped Matrix

def pairTX (N M a beth : ℕ) : ℕ := aliasTX N M a + 16 * bIC N M + selTP N M beth

variable {N M a beth n : ℕ}

section Legs

variable [hN : NeZero N] (thc : THCFactorization N M) (D : CData N M)
  (d : DataS N M a n) (r : WorkW N M a beth n) (hd : ∀ i j, d i ≠ r j)

/-- `prepLegW … true` with `closePF … (dC N M)` in place of `closeLookup`. -/
noncomputable def invLegX {Var : Type} (v : Var) : DynamicCircuit Var n :=
  let d0 := baseNe d r hd
  let p := partsS d (baseW r) d0
  let gates := Circuit.seq (decodeS p.idx p.seed p.raw p.tmp p.dd) (tailS d (baseW r) d0)
  let tab := tableS thc D a
  .seq (.circuit gates.inverse)
    (.seq (closePF v p.wires tab p.lk (bankW r) (dC N M)) (.circuit (amH d)))

theorem invLegX_kraus {Var : Type} [DecidableEq Var] [NeZero (2 ^ n)] (v : Var) :
    ∃ I, LowerKraus (invLegX thc D d r hd v).compile I ∧
      ∀ η, localIdx r η = 0 → (I * liveW thc D d r hd) *ᵥ ket η =
        (d.embedUnitary (star ((blkA (2 * N) (bP N M) (gP N M a)).embedUnitary
          (orientedPrep (spatialF thc D a))))).1 *ᵥ ket η := by
  obtain ⟨U, hU, hUk⟩ := closePF_kraus v (psW d (baseW r) (baseNe d r hd)) (tableS thc D a)
    (psLk (baseW r)) (bankW r) (dC N M) (psHd1 d (baseW r) (baseNe d r hd)) (pwDb d r hd) (pwLb r)
    (tableS_zero thc D a)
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


theorem invLegX_count {Var : Type} (v : Var) :
    let m := slotBitsS N M
    let w := wordBitsS N M a
    let P := invLegX thc D d r hd v
    P.count PrimitiveGate.TOFF = 0 ∧ P.count PrimitiveGate.T ≤
      closeTPF m w (dC N M) + decodeTS N M a + 8 * bIC N M := by
  intro m w P
  have hT := PrepareImpl.count_hPre (bP N M) (gP N M a) (gP N M a) le_rfl PrimitiveGate.T (by simp)
  have hO := PrepareImpl.count_hPre (bP N M) (gP N M a) (gP N M a) le_rfl PrimitiveGate.TOFF
    (by simp)
  obtain ⟨hDO, hDT⟩ := decodeS_count (psIdx d) (psSeed d) (psRaw (baseW r)) (psTmp (baseW r))
    (psDD d (baseW r) (baseNe d r hd))
  obtain ⟨hTO, hTT⟩ := pmTail_count d (psAnc (baseW r)) (fun _ _ ↦ baseNe d r hd _ _)
  obtain ⟨hUO, hUT⟩ := closePF_count v (psW d (baseW r) (baseNe d r hd)) (tableS thc D a)
    (psLk (baseW r)) (bankW r) (dC N M)
  simp only [P, m, w, invLegX, partsS, tailS, DynamicCircuit.count, amH,
    Circuit.count_onRegister, Circuit.count_seq,
    Circuit.count_inverse_of_ne PrimitiveGate.T (by simp) (by simp),
    Circuit.count_inverse_of_ne PrimitiveGate.TOFF (by simp) (by simp)]
  constructor <;> omega

end Legs

noncomputable def pairProgramX {Var : Type} [NeZero N] (v : Var) (beth : ℕ)
    (thc : THCFactorization N M) (D : CData N M) (a : ℕ) (hbI : 1 ≤ bIC N M)
    (d : DataS N M a n) (r : WorkW N M a beth n) (c : QRegister beth n)
    (hsc : r.DisjointWires c) (hd : d.DisjointWires (r.concat c hsc)) : DynamicCircuit Var n :=
  let dr := fun i j ↦ (disjoint_cat d r c hsc hd).2.ne i j
  let sep := selDisjW d r c hsc hd
  .seq (prepLegW thc D d r dr v false)
    (.seq (pairSelProgramP v beth D hbI (d.compose (blkS (2*N) (bP N M) (gP N M a)))
      (selSliceS (baseW r)) c sep.1 sep.2) (invLegX thc D d r dr v))

theorem pair_catKetX {Var : Type} [DecidableEq Var] [NeZero (2 ^ n)] (v : Var)
    (beth : ℕ) (hb : 2 ≤ beth) [NeZero N] (thc : THCFactorization N M) (D : CData N M)
    (a : ℕ) (hbI : 1 ≤ bIC N M) (d : DataS N M a n) (r : WorkW N M a beth n)
    (c : QRegister beth n) (hsc : r.DisjointWires c) (hd : d.DisjointWires (r.concat c hsc)) :
    ∃ S : Unitary (2 ^ (2*N + bP N M)), S.1 = pairSelOp D beth ∧
      CatKet d r c hsc (pairProgramX v beth thc D a hbI d r c hsc hd).compile
        (lcuQ N (bP N M) (gP N M a) (orientedPrep (spatialF thc D a)) S) := by
  have hdR : ∀ i j, d i ≠ r j := fun i j ↦ (disjoint_cat d r c hsc hd).2.ne i j
  obtain ⟨hsc', hdisj'⟩ := selDisjW d r c hsc hd
  obtain ⟨S, hSval, hSel⟩ := pairSelP_catKet v beth hb D hbI
    (d.compose (blkS (2 * N) (bP N M) (gP N M a))) (selSliceS (baseW r)) c hsc' hdisj'
  obtain ⟨RS, hRS, hkS⟩ := selLiveW thc D d r hdR c hsc hd hsc' S (CatKet.compose _ hSel)
  obtain ⟨RP, _RI0, hRP, _hRI0, hk⟩ := prepLegW_kraus thc D d r hdR v
  obtain ⟨RI, hRI, hkI⟩ := invLegX_kraus thc D d r hdR v
  refine ⟨S, hSval, ?_⟩
  unfold lcuQ CatKet
  simp only [pairProgramX, DynamicCircuit.compile_seq]
  refine ⟨_, hRP.qSeq (hRS.qSeq hRI), fun β hβ ↦ ?_⟩
  let A := (blkA (2 * N) (bP N M) (gP N M a)).embedUnitary (orientedPrep (spatialF thc D a))
  let Sb := (blkS (2 * N) (bP N M) (gP N M a)).embedUnitary S
  have hm : ∀ {k : ℕ} (U V : Unitary k), (U * V).1 = U.1 * V.1 := fun _ _ ↦ rfl
  have hP := PairProgramLR.plCat r c hsc _ _ (fun η hη ↦ (hk η hη).1) β hβ
  have hS := PairProgramLR.plLin d r c hsc hd _ _ hkS A β hβ
  have hI := PairProgramLR.plLin d r c hsc hd _ _
    (fun γ hγ ↦ PairProgramLR.plCat r c hsc _ _ (fun η hη ↦ hkI η hη) γ hγ) (Sb * A) β hβ
  simp only [QRegister.embedUnitary_mul, hm, ← Matrix.mulVec_mulVec] at hP hS hI ⊢
  rw [hP, hS, hI]

theorem pair_countX {Var : Type} (v : Var) (beth : ℕ) [NeZero N]
    (thc : THCFactorization N M) (D : CData N M) (a : ℕ) (hbI : 1 ≤ bIC N M)
    (d : DataS N M a n) (r : WorkW N M a beth n) (c : QRegister beth n)
    (hsc : r.DisjointWires c) (hd : d.DisjointWires (r.concat c hsc)) :
    let P := pairProgramX v beth thc D a hbI d r c hsc hd
    P.count PrimitiveGate.TOFF = 0 ∧ P.count PrimitiveGate.T ≤ pairTX N M a beth := by
  have dr : ∀ i j, d i ≠ r j := fun i j ↦ (disjoint_cat d r c hsc hd).2.ne i j
  have hp := prepLegW_count thc D d r dr v false
  have hi := invLegX_count thc D d r dr v
  have hs := pairSelP_count v beth D hbI (d.compose (blkS (2*N) (bP N M) (gP N M a)))
    (selSliceS (baseW r)) c (selDisjW d r c hsc hd).1 (selDisjW d r c hsc hd).2
  simp only [Bool.false_eq_true, ↓reduceIte] at hp
  simp only [pairProgramX, DynamicCircuit.count, pairTX, aliasTX]
  constructor <;> omega

end QC14.PairProgramX
