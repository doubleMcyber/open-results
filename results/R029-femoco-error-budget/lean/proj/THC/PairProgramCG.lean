/-
Copyright 2026 QC14 contributors. Licensed under the Apache License, Version 2.0.
-/
module

public import THC.LiveCG

/-! P4.10d. PREP loads the compact record, runs the open half of the decoder into the dirty
index and runs the existing tail. The decoder work stays live through SELECT. The inverse leg
runs only the close half (index erase and measured uncompute) before the measured close. -/

@[expose] public section

namespace QC14.PairProgramCG

open QuantumComputation QuantumComputation.Specs Matrix Finset Operator QProg
open QuantumComputation.Specs.ArcsinImpl
open QC14.Catalytic QC14.GivensPlane QC14.BlockLCU QC14.WeightsC
open QC14.PairBlock QC14.PairPrep QC14.PairProgramM QC14.PairProgramS QC14.PairProgramT
open QC14.SpatialAlias QC14.AliasCircuitM QC14.AliasCircuitS QC14.PrepPruneY QC14.PairProgramY
open QC14.SelectT QC14.CompactWord QC14.DecodeC QC14.DecodeCS QC14.PartsCG QC14.LiveCG
open scoped Matrix

variable {N M a beth n : ℕ}

def aliasTCG (N M a : ℕ) : ℕ :=
  let m := slotBitsS N M
  let w := wordBitsC N M a
  stageTY m w (dC N M) + closeTY m w (dC N M) + decodeTC N M a

def pairTCG (N M a beth : ℕ) : ℕ := aliasTCG N M a + 16 * bIC N M + selTT N M beth

section Dec

variable [NeZero N] (thc : THCFactorization N M) (D : CData N M) (d : DataS N M a n)
  (s : BaseCG N M a beth n) (hs : ∀ i j, d i ≠ s j)

omit [NeZero N] in
theorem cgLoadedTmp (ζ : BitAssignment n) (hζ : localIdx s ζ = 0) :
    localIdx (cgTmp s) (amFlip (cgW d s hs) (tableC thc D a) ζ) = 0 := by
  rw [cgTmp_after_lookup]
  exact QC14.localIdx_slice_zero s _ _ _ ζ hζ

include hs in
theorem cgDel_raw (ζ : BitAssignment n) (i : Fin (wordBitsC N M a)) :
    psDel thc D d ζ (cgRaw s i) = 0 :=
  psDel_off thc D d ζ _ (fun _ e ↦ hs _ _ e.symm)

include hs in
/-- Witnesses for the open and the close half of the decoder. -/
theorem cgKrausO {Var : Type} [DecidableEq Var] [NeZero (2 ^ n)] (v : Var) :
    ∃ R, LowerKraus (TableLookupSteps.compileList v
        (decodeOpenSteps (psIdx d) (psSeed d) (cgRaw s) (cgTmp s))).compile R ∧
      ∀ β, localIdx (cgTmp s) β = 0 →
        R *ᵥ ket β = ket (dcFlip (psSeed d) (cgRaw s) (cgTmp s) β +
          DecodeC.dcDelta (psIdx d) (psSeed d) (cgRaw s) β) :=
  dcOpenKraus (psIdx d) (psSeed d) (cgRaw s) (cgTmp s) (cgDD d s hs) v

include hs in
theorem cgKrausC {Var : Type} [DecidableEq Var] [NeZero (2 ^ n)] (v : Var) :
    ∃ R, LowerKraus (TableLookupSteps.compileList v
        (decodeCloseSteps (psIdx d) (psSeed d) (cgRaw s) (cgTmp s))).compile R ∧
      ∀ β, localIdx (cgTmp s) β = 0 →
        R *ᵥ ket (dcFlip (psSeed d) (cgRaw s) (cgTmp s) β +
          DecodeC.dcDelta (psIdx d) (psSeed d) (cgRaw s) β) = ket β :=
  dcCloseKraus (psIdx d) (psSeed d) (cgRaw s) (cgTmp s) (cgDD d s hs) v

theorem cgDecF (R : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
    (hF : ∀ β, localIdx (cgTmp s) β = 0 →
      R *ᵥ ket β = ket (dcFlip (psSeed d) (cgRaw s) (cgTmp s) β +
        DecodeC.dcDelta (psIdx d) (psSeed d) (cgRaw s) β))
    (ζ : BitAssignment n) (hζ : localIdx s ζ = 0) :
    R *ᵥ ket (amFlip (cgW d s hs) (tableC thc D a) ζ) =
      ket (dcFlip (psSeed d) (cgRaw s) (cgTmp s) (amFlip (cgW d s hs) (tableC thc D a) ζ) +
        psDel thc D d ζ) := by
  rw [hF _ (cgLoadedTmp thc D d s hs ζ hζ),
    cgLoadedDelta thc D d s hs ζ (QC14.localIdx_slice_zero s _ _ _ ζ hζ)]

theorem cgDecI (R : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
    (hI : ∀ β, localIdx (cgTmp s) β = 0 →
      R *ᵥ ket (dcFlip (psSeed d) (cgRaw s) (cgTmp s) β +
        DecodeC.dcDelta (psIdx d) (psSeed d) (cgRaw s) β) = ket β)
    (ζ : BitAssignment n) (hζ : localIdx s ζ = 0) :
    R *ᵥ ket (dcFlip (psSeed d) (cgRaw s) (cgTmp s) (amFlip (cgW d s hs) (tableC thc D a) ζ) +
        psDel thc D d ζ) =
      ket (amFlip (cgW d s hs) (tableC thc D a) ζ) := by
  have ht := cgLoadedTmp thc D d s hs ζ hζ
  rw [← cgLoadedDelta thc D d s hs ζ (QC14.localIdx_slice_zero s _ _ _ ζ hζ)]
  exact hI _ ht

end Dec

section Legs

variable [hN : NeZero N] (thc : THCFactorization N M) (D : CData N M)
  (d : DataS N M a n) (r : WorkCG N M a beth n) (hd : ∀ i j, d i ≠ r j)

theorem cgBaseZ (ζ : BitAssignment n) (hz : ∀ j, ζ (r j) = 0) :
    localIdx (baseCG r) (bankFlipY (cgW d (baseCG r) (cgBaseNe d r hd)) (tableC thc D a) (bankCG r) ζ) = 0 :=
  localIdx_eq_zero_of_forall _ _ fun j ↦ by
    rw [pyFlip_off _ _ _ ζ _ (fun ⟨q, h⟩ ↦ cgBase_bank r j q h.symm)]
    exact hz _

theorem cgDel_flip (ζ : BitAssignment n) :
    psDel thc D d (bankFlipY (cgW d (baseCG r) (cgBaseNe d r hd)) (tableC thc D a) (bankCG r) ζ) =
      psDel thc D d ζ := by
  have e : localIdx (psSeed d)
      (bankFlipY (cgW d (baseCG r) (cgBaseNe d r hd)) (tableC thc D a) (bankCG r) ζ) =
      localIdx (psSeed d) ζ := by
    show (basisBits _).symm (fun i ↦ bankFlipY (cgW d (baseCG r) (cgBaseNe d r hd)) (tableC thc D a)
        (bankCG r) ζ (psSeed d i)) = (basisBits _).symm (fun i ↦ ζ (psSeed d i))
    congr 1; funext i
    exact pyFlip_off _ _ _ ζ _ (fun ⟨q, h⟩ ↦ hd _ _ h.symm)
  unfold psDel; rw [e]

noncomputable def cgFwdLeg {Var : Type} (v : Var) : DynamicCircuit Var n :=
  let d0 := cgBaseNe d r hd
  let p := partsCG d (baseCG r) d0
  let tab := tableC thc D a
  .seq (.circuit (amH d))
    (.seq (stageY v p.wires tab p.lk (bankCG r) (dC N M))
      (.seq (TableLookupSteps.compileList v (decodeOpenSteps p.idx p.seed p.raw p.tmp))
        (.circuit (tailCG d (baseCG r) d0))))

noncomputable def cgInvLeg {Var : Type} (v : Var) : DynamicCircuit Var n :=
  let d0 := cgBaseNe d r hd
  let p := partsCG d (baseCG r) d0
  let tab := tableC thc D a
  .seq (.circuit (tailCG d (baseCG r) d0).inverse)
    (.seq (TableLookupSteps.compileList v (decodeCloseSteps p.idx p.seed p.raw p.tmp))
      (.seq (closeY v p.wires tab p.lk (bankCG r) (dC N M)) (.circuit (amH d))))

theorem cgFwd {Var : Type} [DecidableEq Var] [NeZero (2 ^ n)] (v : Var) :
    ∃ F, LowerKraus (cgFwdLeg thc D d r hd v).compile F ∧
      ∀ η, localIdx r η = 0 → F *ᵥ ket η =
        (liveCG thc D d r hd * (d.embedUnitary ((blkA (2 * N) (bP N M) (gP N M a)).embedUnitary
          (orientedPrep (spatialF thc D a)))).1) *ᵥ ket η := by
  obtain ⟨L, hL, hLk⟩ := stageY_kraus v (cgW d (baseCG r) (cgBaseNe d r hd)) (tableC thc D a)
    (cgLk (baseCG r)) (bankCG r) (dC N M) (cgLookup_lk d (baseCG r) (cgBaseNe d r hd)) (cgLookup_bank d r hd) (cgLk_bank r)
    (dcTable_zero thc D a)
  obtain ⟨R, hR, hRF⟩ := cgKrausO d (baseCG r) (cgBaseNe d r hd) v
  refine ⟨_, (lowerKraus_circuit (Var := Var) (amH d)).qSeq (hL.qSeq
    (hR.qSeq (lowerKraus_circuit (Var := Var) (tailCG d (baseCG r) (cgBaseNe d r hd))))), ?_⟩
  intro η hη
  let B := blkA (2 * N) (bP N M) (gP N M a)
  let S := selectPauliUnitary (gP N M a) (bP N M) (2 ^ gP N M a)
    (PrepareImpl.tblOf (bP N M) (gP N M a) (spatialF thc D a))
  let H := (PrepareImpl.hPre (bP N M) (gP N M a) (gP N M a) le_rfl).eval
  let T := pmTailU N M a
  have hPU : orientedPrep (spatialF thc D a) = T * (S * H) := rfl
  have he : (amH d).eval = (psI d).embedUnitary H := Circuit.eval_onRegister _ _
  have key : ∀ ζ, localIdx r ζ = 0 →
      ((tailCG d (baseCG r) (cgBaseNe d r hd)).eval.1 * R * L) *ᵥ ket ζ =
        (liveCG thc D d r hd * ((d.embedUnitary (B.embedUnitary T)).1 *
          ((psI d).embedUnitary S).1)) *ᵥ ket ζ := by
    intro ζ hζ
    have hz : ∀ j, ζ (r j) = 0 := (QC14.localIdx_eq_zero_iff _ _).1 hζ
    have hzb : localIdx (baseCG r) ζ = 0 := QC14.localIdx_slice_zero r _ _ _ ζ hζ
    have hδ : ∀ j, (ζ + psDel thc D d ζ) (r j) = 0 := fun j ↦ by
      rw [Pi.add_apply, hz, psDel_off thc D d ζ _ (fun q e ↦ hd _ _ e.symm), add_zero]
    have hζ' : localIdx (baseCG r) (ζ + psDel thc D d ζ) = 0 :=
      QC14.localIdx_slice_zero r _ _ _ _ (localIdx_eq_zero_of_forall _ _ hδ)
    have hx := cgDel_xw thc D d (baseCG r) (cgBaseNe d r hd) ζ
    simp only [← Matrix.mulVec_mulVec]
    rw [hLk ζ (QC14.localIdx_slice_zero (baseCG r) _ _ _ ζ hzb) (QC14.localIdx_slice_zero r _ _ _ ζ hζ),
      show liveBitsY (cgW d (baseCG r) (cgBaseNe d r hd)) (tableC thc D a) (bankCG r) ζ =
        amFlip (cgW d (baseCG r) (cgBaseNe d r hd)) (tableC thc D a)
          (bankFlipY (cgW d (baseCG r) (cgBaseNe d r hd)) (tableC thc D a) (bankCG r) ζ) from rfl,
      cgDecF thc D d (baseCG r) (cgBaseNe d r hd) R hRF _ (cgBaseZ thc D d r hd ζ hz),
      cgDel_flip thc D d r hd ζ,
      cgSel_ket thc D d (baseCG r) (cgBaseNe d r hd) ζ (QC14.localIdx_slice_zero (baseCG r) _ _ _ ζ hzb),
      ← dcFlip_add (psSeed d) (cgRaw (baseCG r)) (cgTmp (baseCG r)) _ (psDel thc D d ζ)
        (psDel_seed thc D d ζ) (cgDel_raw thc D d (baseCG r) (cgBaseNe d r hd) ζ),
      ← psFlip_add (cgW d (baseCG r) (cgBaseNe d r hd)) (tableC thc D a) _ _ hx,
      ← pyyFlip_add (cgW d (baseCG r) (cgBaseNe d r hd)) (tableC thc D a) (bankCG r)
        (cgBank_xw d r hd) (cgBank_aw d r hd) ζ _ hx,
      show dcFlip (psSeed d) (cgRaw (baseCG r)) (cgTmp (baseCG r))
          (amFlip (cgW d (baseCG r) (cgBaseNe d r hd)) (tableC thc D a)
            (bankFlipY (cgW d (baseCG r) (cgBaseNe d r hd)) (tableC thc D a) (bankCG r)
              (ζ + psDel thc D d ζ))) =
        liveBitsCG thc D d r hd (ζ + psDel thc D d ζ) from rfl,
      ← PairProgramLR.plPM_ket (liveBitsCG thc D d r hd) (ζ + psDel thc D d ζ),
      liveCG_vec thc D d r hd _ (fun x hx ↦ ⟨cgTail_av d r hd x hx,
        cgWf_tail d (baseCG r) (cgBaseNe d r hd) x hx⟩),
      cgTail_ket d (baseCG r) (cgBaseNe d r hd) _ hζ']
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

theorem cgInv {Var : Type} [DecidableEq Var] [NeZero (2 ^ n)] (v : Var) :
    ∃ I, LowerKraus (cgInvLeg thc D d r hd v).compile I ∧
      ∀ η, localIdx r η = 0 → (I * liveCG thc D d r hd) *ᵥ ket η =
        (d.embedUnitary (star ((blkA (2 * N) (bP N M) (gP N M a)).embedUnitary
          (orientedPrep (spatialF thc D a))))).1 *ᵥ ket η := by
  obtain ⟨U, hU, hUk⟩ := closeY_kraus v (cgW d (baseCG r) (cgBaseNe d r hd)) (tableC thc D a)
    (cgLk (baseCG r)) (bankCG r) (dC N M) (cgLookup_lk d (baseCG r) (cgBaseNe d r hd)) (cgLookup_bank d r hd) (cgLk_bank r)
    (dcTable_zero thc D a)
  obtain ⟨R, hR, hRI⟩ := cgKrausC d (baseCG r) (cgBaseNe d r hd) v
  refine ⟨_, (lowerKraus_circuit (Var := Var) (tailCG d (baseCG r) (cgBaseNe d r hd)).inverse).qSeq
      (hR.qSeq (hU.qSeq (lowerKraus_circuit (Var := Var) (amH d)))), ?_⟩
  intro η hη
  let B := blkA (2 * N) (bP N M) (gP N M a)
  let S := selectPauliUnitary (gP N M a) (bP N M) (2 ^ gP N M a)
    (PrepareImpl.tblOf (bP N M) (gP N M a) (spatialF thc D a))
  let H := (PrepareImpl.hPre (bP N M) (gP N M a) (gP N M a) le_rfl).eval
  let T := pmTailU N M a
  have hPU : orientedPrep (spatialF thc D a) = T * (S * H) := rfl
  have he : (amH d).eval = (psI d).embedUnitary H := Circuit.eval_onRegister _ _
  have key : ∀ ζ, localIdx r ζ = 0 →
      ((amH d).eval.1 * U * R * liveCG thc D d r hd) *ᵥ ket ζ =
        (((psI d).embedUnitary H).1 * ((psI d).embedUnitary S).1) *ᵥ ket ζ := by
    intro ζ hζ
    have hz : ∀ j, ζ (r j) = 0 := (QC14.localIdx_eq_zero_iff _ _).1 hζ
    have hz' : ∀ j, (ζ + psDel thc D d ζ) (r j) = 0 := fun j ↦ by
      rw [Pi.add_apply, hz, psDel_off thc D d ζ _ (fun q e ↦ hd _ _ e.symm), add_zero]
    have hζ' : localIdx r (ζ + psDel thc D d ζ) = 0 := localIdx_eq_zero_of_forall _ _ hz'
    have hzb' : localIdx (baseCG r) (ζ + psDel thc D d ζ) = 0 :=
      QC14.localIdx_slice_zero r _ _ _ _ hζ'
    have hx := cgDel_xw thc D d (baseCG r) (cgBaseNe d r hd) ζ
    have hflip : liveBitsY (cgW d (baseCG r) (cgBaseNe d r hd)) (tableC thc D a) (bankCG r) ζ =
        amFlip (cgW d (baseCG r) (cgBaseNe d r hd)) (tableC thc D a)
          (bankFlipY (cgW d (baseCG r) (cgBaseNe d r hd)) (tableC thc D a) (bankCG r)
            (ζ + psDel thc D d ζ)) +
          psDel thc D d (bankFlipY (cgW d (baseCG r) (cgBaseNe d r hd)) (tableC thc D a) (bankCG r)
            (ζ + psDel thc D d ζ)) := by
      show amFlip (cgW d (baseCG r) (cgBaseNe d r hd)) (tableC thc D a)
        (bankFlipY (cgW d (baseCG r) (cgBaseNe d r hd)) (tableC thc D a) (bankCG r) ζ) = _
      rw [cgDel_flip thc D d r hd, psDel_add thc D d ζ _ (psDel_seed thc D d ζ),
        pyyFlip_add (cgW d (baseCG r) (cgBaseNe d r hd)) (tableC thc D a) (bankCG r)
          (cgBank_xw d r hd) (cgBank_aw d r hd) ζ _ hx,
        psFlip_add (cgW d (baseCG r) (cgBaseNe d r hd)) (tableC thc D a) _ _ hx, psZ2]
    simp only [← Matrix.mulVec_mulVec]
    rw [PairProgramLR.plPM_ket, liveBitsCG_apply, hflip,
      dcFlip_add (psSeed d) (cgRaw (baseCG r)) (cgTmp (baseCG r)) _ _ (psDel_seed thc D d _)
        (cgDel_raw thc D d (baseCG r) (cgBaseNe d r hd) _),
      cgDecI thc D d (baseCG r) (cgBaseNe d r hd) R hRI _ (cgBaseZ thc D d r hd _ hz'),
      show amFlip (cgW d (baseCG r) (cgBaseNe d r hd)) (tableC thc D a)
          (bankFlipY (cgW d (baseCG r) (cgBaseNe d r hd)) (tableC thc D a) (bankCG r)
            (ζ + psDel thc D d ζ)) =
        liveBitsY (cgW d (baseCG r) (cgBaseNe d r hd)) (tableC thc D a) (bankCG r)
          (ζ + psDel thc D d ζ) from rfl,
      hUk _ (QC14.localIdx_slice_zero (baseCG r) _ _ _ _ hzb') (QC14.localIdx_slice_zero r _ _ _ _ hζ'),
      he, cgSel_ket thc D d (baseCG r) (cgBaseNe d r hd) ζ
        (QC14.localIdx_slice_zero (baseCG r) _ _ _ ζ (QC14.localIdx_slice_zero r _ _ _ ζ hζ))]
  have hlin := PairProgramLR.plLinK d r (QRegister.disjoint_iff.2 hd) _ _ key
    (star (B.embedUnitary T)) η hη
  have hSs : star (B.embedUnitary S) = B.embedUnitary S := by
    rw [← QC14.embedUnitary_star', QC14.star_selectPauliUnitary]
  have hHs : star (B.embedUnitary H) = B.embedUnitary H := by
    rw [← QC14.embedUnitary_star', amHStar]
  have hR' : (d.embedUnitary (star (B.embedUnitary (orientedPrep (spatialF thc D a))))).1 =
      ((psI d).embedUnitary H).1 * ((psI d).embedUnitary S).1 *
        (d.embedUnitary (star (B.embedUnitary T))).1 := by
    rw [hPU, QRegister.embedUnitary_mul, QRegister.embedUnitary_mul, star_mul, star_mul, hSs, hHs,
      QRegister.embedUnitary_mul, QRegister.embedUnitary_mul,
      ← QRegister.embedUnitary_compose d B S, ← QRegister.embedUnitary_compose d B H]
    rfl
  have hTinv : ∀ x ∈ (tailCG d (baseCG r) (cgBaseNe d r hd)).inverse.support,
      (psAv (cgW d (baseCG r) (cgBaseNe d r hd)) x ∧ ∀ q, x ≠ bankCG r q) ∧
        cgWfAv d (baseCG r) x := fun x hx ↦
    ⟨cgTail_av d r hd x (by rwa [Circuit.support_inverse] at hx),
      cgWf_tail d (baseCG r) (cgBaseNe d r hd) x (by rwa [Circuit.support_inverse] at hx)⟩
  rw [hR']
  simp only [← Matrix.mulVec_mulVec] at hlin ⊢
  rw [← hlin]
  change (amH d).eval.1 *ᵥ (U *ᵥ (R *ᵥ ((tailCG d (baseCG r) (cgBaseNe d r hd)).inverse.eval.1 *ᵥ
      (liveCG thc D d r hd *ᵥ ket η)))) = _
  rw [liveCG_vec thc D d r hd _ hTinv,
    cgTailInv_ket d (baseCG r) (cgBaseNe d r hd) η (QC14.localIdx_slice_zero r _ _ _ η hη)]

theorem cgFwdLeg_count {Var : Type} (v : Var) :
    let P := cgFwdLeg thc D d r hd v
    P.count PrimitiveGate.TOFF = 0 ∧ P.count PrimitiveGate.T ≤
      stageTY (slotBitsS N M) (wordBitsC N M a) (dC N M) + decodeTC N M a + 8 * bIC N M := by
  intro P
  have hT := PrepareImpl.count_hPre (bP N M) (gP N M a) (gP N M a) le_rfl PrimitiveGate.T (by simp)
  have hO := PrepareImpl.count_hPre (bP N M) (gP N M a) (gP N M a) le_rfl PrimitiveGate.TOFF
    (by simp)
  have hDT := decodeOpen_count_T (psIdx d) (psSeed d) (cgRaw (baseCG r)) (cgTmp (baseCG r)) v
  have hDO := decodeOpen_count_TOFF (psIdx d) (psSeed d) (cgRaw (baseCG r)) (cgTmp (baseCG r)) v
  obtain ⟨hTO, hTT⟩ := pmTail_count d (cgAnc (baseCG r)) (fun _ _ ↦ cgBaseNe d r hd _ _)
  obtain ⟨hLO, hLT⟩ := stageY_count v (cgW d (baseCG r) (cgBaseNe d r hd)) (tableC thc D a)
    (cgLk (baseCG r)) (bankCG r) (dC N M)
  simp only [P, cgFwdLeg, partsCG, tailCG, DynamicCircuit.count, amH, Circuit.count_onRegister]
  constructor <;> omega

theorem cgInvLeg_count {Var : Type} (v : Var) :
    let P := cgInvLeg thc D d r hd v
    P.count PrimitiveGate.TOFF = 0 ∧ P.count PrimitiveGate.T ≤
      closeTY (slotBitsS N M) (wordBitsC N M a) (dC N M) + 8 * bIC N M := by
  intro P
  have hT := PrepareImpl.count_hPre (bP N M) (gP N M a) (gP N M a) le_rfl PrimitiveGate.T (by simp)
  have hO := PrepareImpl.count_hPre (bP N M) (gP N M a) (gP N M a) le_rfl PrimitiveGate.TOFF
    (by simp)
  have hDT := decodeClose_count_T (psIdx d) (psSeed d) (cgRaw (baseCG r)) (cgTmp (baseCG r)) v
  have hDO := decodeClose_count_TOFF (psIdx d) (psSeed d) (cgRaw (baseCG r)) (cgTmp (baseCG r)) v
  obtain ⟨hTO, hTT⟩ := pmTail_count d (cgAnc (baseCG r)) (fun _ _ ↦ cgBaseNe d r hd _ _)
  obtain ⟨hUO, hUT⟩ := closeY_count v (cgW d (baseCG r) (cgBaseNe d r hd)) (tableC thc D a)
    (cgLk (baseCG r)) (bankCG r) (dC N M)
  simp only [P, cgInvLeg, partsCG, tailCG, DynamicCircuit.count, amH,
    Circuit.count_onRegister,
    Circuit.count_inverse_of_ne PrimitiveGate.T (by simp) (by simp),
    Circuit.count_inverse_of_ne PrimitiveGate.TOFF (by simp) (by simp)]
  constructor <;> omega
end Legs

noncomputable def pairProgramCG {Var : Type} [NeZero N] (v : Var) (beth : ℕ)
    (thc : THCFactorization N M) (D : CData N M) (a : ℕ) (hbI : 1 ≤ bIC N M)
    (d : DataS N M a n) (r : WorkCG N M a beth n) (c : QRegister beth n)
    (hsc : r.DisjointWires c) (hd : d.DisjointWires (r.concat c hsc)) : DynamicCircuit Var n :=
  let dr := fun i j ↦ (disjoint_cat d r c hsc hd).2.ne i j
  let sep := selDisjCG d r c hsc hd
  .seq (cgFwdLeg thc D d r dr v)
    (.seq (pairSelProgramT v beth D hbI (d.compose (blkS (2*N) (bP N M) (gP N M a)))
      (selSliceCG (baseCG r)) c sep.1 sep.2) (cgInvLeg thc D d r dr v))

theorem pair_catKetCG {Var : Type} [DecidableEq Var] [NeZero (2 ^ n)] (v : Var)
    (beth : ℕ) (hb : 2 ≤ beth) [NeZero N] (thc : THCFactorization N M) (D : CData N M)
    (a : ℕ) (hbI : 1 ≤ bIC N M) (d : DataS N M a n) (r : WorkCG N M a beth n)
    (c : QRegister beth n) (hsc : r.DisjointWires c) (hd : d.DisjointWires (r.concat c hsc)) :
    ∃ S : Unitary (2 ^ (2*N + bP N M)), S.1 = pairSelOp D beth ∧
      CatKet d r c hsc (pairProgramCG v beth thc D a hbI d r c hsc hd).compile
        (lcuQ N (bP N M) (gP N M a) (orientedPrep (spatialF thc D a)) S) := by
  have hdR : ∀ i j, d i ≠ r j := fun i j ↦ (disjoint_cat d r c hsc hd).2.ne i j
  obtain ⟨hsc', hdisj'⟩ := selDisjCG d r c hsc hd
  obtain ⟨S, hSval, hSel⟩ := pairSelT_catKet v beth hb D hbI
    (d.compose (blkS (2 * N) (bP N M) (gP N M a))) (selSliceCG (baseCG r)) c hsc' hdisj'
  obtain ⟨RS, hRS, hkS⟩ := selLiveCG thc D d r hdR c hsc hd hsc' S (CatKet.compose _ hSel)
  obtain ⟨RP, hRP, hk⟩ := cgFwd thc D d r hdR v
  obtain ⟨RI, hRI, hkI⟩ := cgInv thc D d r hdR v
  refine ⟨S, hSval, ?_⟩
  unfold lcuQ CatKet
  simp only [pairProgramCG, DynamicCircuit.compile_seq]
  refine ⟨_, hRP.qSeq (hRS.qSeq hRI), fun β hβ ↦ ?_⟩
  let A := (blkA (2 * N) (bP N M) (gP N M a)).embedUnitary (orientedPrep (spatialF thc D a))
  let Sb := (blkS (2 * N) (bP N M) (gP N M a)).embedUnitary S
  have hm : ∀ {k : ℕ} (U V : Unitary k), (U * V).1 = U.1 * V.1 := fun _ _ ↦ rfl
  have hP := PairProgramLR.plCat r c hsc _ _ (fun η hη ↦ hk η hη) β hβ
  have hS := PairProgramLR.plLin d r c hsc hd _ _ hkS A β hβ
  have hI := PairProgramLR.plLin d r c hsc hd _ _
    (fun γ hγ ↦ PairProgramLR.plCat r c hsc _ _ (fun η hη ↦ hkI η hη) γ hγ) (Sb * A) β hβ
  simp only [QRegister.embedUnitary_mul, hm, ← Matrix.mulVec_mulVec] at hP hS hI ⊢
  rw [hP, hS, hI]

theorem pair_countCG {Var : Type} (v : Var) (beth : ℕ) [NeZero N]
    (thc : THCFactorization N M) (D : CData N M) (a : ℕ) (hbI : 1 ≤ bIC N M)
    (d : DataS N M a n) (r : WorkCG N M a beth n) (c : QRegister beth n)
    (hsc : r.DisjointWires c) (hd : d.DisjointWires (r.concat c hsc)) :
    let P := pairProgramCG v beth thc D a hbI d r c hsc hd
    P.count PrimitiveGate.TOFF = 0 ∧ P.count PrimitiveGate.T ≤ pairTCG N M a beth := by
  have dr : ∀ i j, d i ≠ r j := fun i j ↦ (disjoint_cat d r c hsc hd).2.ne i j
  have hp := cgFwdLeg_count thc D d r dr v
  have hi := cgInvLeg_count thc D d r dr v
  have hs := pairSelT_count v beth D hbI (d.compose (blkS (2*N) (bP N M) (gP N M a)))
    (selSliceCG (baseCG r)) c (selDisjCG d r c hsc hd).1 (selDisjCG d r c hsc hd).2
  simp only [pairProgramCG, DynamicCircuit.count, pairTCG, aliasTCG]
  constructor <;> omega

end QC14.PairProgramCG
