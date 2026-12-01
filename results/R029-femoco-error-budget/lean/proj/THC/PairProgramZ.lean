/-
Copyright 2026 QC14 contributors. Licensed under the Apache License, Version 2.0.
-/
module

public import THC.PairProgramU
public import THC.DecodeM
public import THC.PrepPrune

/-! P4.8d pair program (lead skeleton, sed copy of P4.8c `PairProgramV`): the forward PREP stage is
`PrepPrune.stageZ` (pruned high lookup at W's split) in place of `PrepRetain.stage`. FROZEN on lead
approval: `aliasTZ`, `pairTZ` (bodies), the signature of `pairProgramZ` and the statements of
`pair_catKetZ`, `pair_countZ`. Helpers prefix `pz`, never `private`. -/

@[expose] public section

namespace QC14.PairProgramZ

open QuantumComputation QuantumComputation.Specs Matrix Finset Operator QProg
open QuantumComputation.Specs.ArcsinImpl
open QuantumComputation.Specs.SelectSwapImpl (ssT)
open QC14.Catalytic QC14.GivensPlane QC14.BlockLCU QC14.WeightsC
open QC14.PairPrep QC14.PairBlock QC14.SpatialAlias QC14.AliasCircuitM QC14.AliasCircuitS
open QC14.PairProgramS QC14.PairProgramP QC14.PrepRetain QC14.PairProgramM QC14.PairProgramW
open QC14.PrepPhase
open QC14 (blkA blkS)
open scoped Matrix
open QC14.PairProgramX QC14.SelectU QC14.SelectH QC14.SelectP QC14.SelectR QC14.SelectQ
open QC14.PairProgramQ QC14.RowProgram QC14.SelectRows QC14.SelectL QC14.PairProgram QC14.AliasProgram Function

open QC14.PairProgramX QC14.PairProgramU QC14.SelectU QC14.DecodeM QC14.PrepPrune

variable {N M a beth n : ℕ}

def aliasTZ (N M a : ℕ) : ℕ :=
  let m := slotBitsS N M
  let w := wordBitsS N M a
  stageTZ m w (dC N M) + closeTPF m w (dC N M) + 2 * decodeTM N M a

def pairTZ (N M a beth : ℕ) : ℕ := aliasTZ N M a + 16 * bIC N M + selTU N M beth

/-! ### The measured decoder on the alias garbage -/

section Dec

variable [NeZero N] (thc : THCFactorization N M) (D : CData N M) (d : DataS N M a n)
  (s : WorkS N M a beth n) (hs : ∀ i j, d i ≠ s j)

omit [NeZero N] in
/-- The decoder work register is clean after the alias lookup (copy of `psDec`'s first step). -/
theorem pzTmp (ζ : BitAssignment n) (hζ : localIdx s ζ = 0) :
    localIdx (psTmp s) (amFlip (psW d s hs) (tableS thc D a) ζ) = 0 := by
  have hz : ∀ j, ζ (s j) = 0 := (QC14.localIdx_eq_zero_iff _ _).1 hζ
  exact localIdx_eq_zero_of_forall _ _ fun j ↦ by
    have := j.isLt; have := psTmpC N M a; have := psCore_le N M a beth
    change amFlip (psW d s hs) (tableS thc D a) ζ (s ⟨0 + j.val, by omega⟩) = 0
    rw [psFlip_off (psW d s hs) (tableS thc D a) ζ _
      (psAv_r d s hs (0 + j.val) (by omega) (Or.inl (by omega))).2]
    exact hz _

/-- One witness for the measured decoder, with its forward and its repeated action. -/
theorem pzKraus {Var : Type} [DecidableEq Var] [NeZero (2 ^ n)] (v : Var) :
    ∃ R, LowerKraus (TableLookupSteps.compileList v
        (decodeSteps (psIdx d) (psSeed d) (psRaw s) (psTmp s) (psDD d s hs))).compile R ∧
      (∀ β, localIdx (psTmp s) β = 0 →
        R *ᵥ ket β = ket (β + dmDelta (psIdx d) (psSeed d) (psRaw s) β)) ∧
      (∀ β, localIdx (psTmp s) β = 0 →
        R *ᵥ ket (β + dmDelta (psIdx d) (psSeed d) (psRaw s) β) = ket β) := by
  obtain ⟨R, hR, hrun, _⟩ := TableLookupSteps.exists_lowerKraus_compileList v
    (decodeSteps (psIdx d) (psSeed d) (psRaw s) (psTmp s) (psDD d s hs))
  exact ⟨R, hR,
    fun β hz ↦ hrun _ _ (runList_decodeSteps (psIdx d) (psSeed d) (psRaw s) (psTmp s) (psDD d s hs) β hz),
    fun β hz ↦ hrun _ _
      (runList_decodeSteps_inverse (psIdx d) (psSeed d) (psRaw s) (psTmp s) (psDD d s hs) β hz)⟩

theorem pzDecF (R : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
    (hF : ∀ β, localIdx (psTmp s) β = 0 →
      R *ᵥ ket β = ket (β + dmDelta (psIdx d) (psSeed d) (psRaw s) β))
    (ζ : BitAssignment n) (hζ : localIdx s ζ = 0) :
    R *ᵥ ket (amFlip (psW d s hs) (tableS thc D a) ζ) =
      ket (amFlip (psW d s hs) (tableS thc D a) ζ + psDel thc D d ζ) := by
  have ht := pzTmp thc D d s hs ζ hζ
  exact (hF _ ht).trans ((dmDelta_eq_decodeS (psIdx d) (psSeed d) (psRaw s) (psTmp s)
    (psDD d s hs) _ ht).symm.trans (psDec thc D d s hs ζ hζ))

theorem pzDecI (R : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
    (hI : ∀ β, localIdx (psTmp s) β = 0 →
      R *ᵥ ket (β + dmDelta (psIdx d) (psSeed d) (psRaw s) β) = ket β)
    (ζ : BitAssignment n) (hζ : localIdx s ζ = 0) :
    R *ᵥ ket (amFlip (psW d s hs) (tableS thc D a) ζ + psDel thc D d ζ) =
      ket (amFlip (psW d s hs) (tableS thc D a) ζ) := by
  have ht := pzTmp thc D d s hs ζ hζ
  have e : ket (amFlip (psW d s hs) (tableS thc D a) ζ + psDel thc D d ζ) =
      ket (amFlip (psW d s hs) (tableS thc D a) ζ +
        dmDelta (psIdx d) (psSeed d) (psRaw s) (amFlip (psW d s hs) (tableS thc D a) ζ)) :=
    (psDec thc D d s hs ζ hζ).symm.trans
      (dmDelta_eq_decodeS (psIdx d) (psSeed d) (psRaw s) (psTmp s) (psDD d s hs) _ ht)
  rw [e]
  exact hI _ ht

end Dec

/-! ### The two PREP legs with the measured decoder -/

section Legs

variable [hN : NeZero N] (thc : THCFactorization N M) (D : CData N M)
  (d : DataS N M a n) (r : WorkW N M a beth n) (hd : ∀ i j, d i ≠ r j)

noncomputable def pzFwdLeg {Var : Type} (v : Var) : DynamicCircuit Var n :=
  let d0 := baseNe d r hd
  let p := partsS d (baseW r) d0
  let tab := tableS thc D a
  .seq (.circuit (amH d))
    (.seq (stageZ v p.wires tab p.lk (bankW r) (dC N M))
      (.seq (TableLookupSteps.compileList v (decodeSteps p.idx p.seed p.raw p.tmp p.dd))
        (.circuit (tailS d (baseW r) d0))))

noncomputable def pzInvLeg {Var : Type} (v : Var) : DynamicCircuit Var n :=
  let d0 := baseNe d r hd
  let p := partsS d (baseW r) d0
  let tab := tableS thc D a
  .seq (.circuit (tailS d (baseW r) d0).inverse)
    (.seq (TableLookupSteps.compileList v (decodeSteps p.idx p.seed p.raw p.tmp p.dd))
      (.seq (closePF v p.wires tab p.lk (bankW r) (dC N M)) (.circuit (amH d))))

theorem pzFwd {Var : Type} [DecidableEq Var] [NeZero (2 ^ n)] (v : Var) :
    ∃ F, LowerKraus (pzFwdLeg thc D d r hd v).compile F ∧
      ∀ η, localIdx r η = 0 → F *ᵥ ket η =
        (liveW thc D d r hd * (d.embedUnitary ((blkA (2 * N) (bP N M) (gP N M a)).embedUnitary
          (orientedPrep (spatialF thc D a)))).1) *ᵥ ket η := by
  obtain ⟨L, hL, hLk⟩ := stageZ_kraus v (psW d (baseW r) (baseNe d r hd)) (tableS thc D a)
    (psLk (baseW r)) (bankW r) (dC N M) (psHd1 d (baseW r) (baseNe d r hd)) (pwDb d r hd) (pwLb r)
    (tableS_zero thc D a)
  obtain ⟨R, hR, hRF, -⟩ := pzKraus d (baseW r) (baseNe d r hd) v
  refine ⟨_, (lowerKraus_circuit (Var := Var) (amH d)).qSeq (hL.qSeq
    (hR.qSeq (lowerKraus_circuit (Var := Var) (tailS d (baseW r) (baseNe d r hd))))), ?_⟩
  intro η hη
  let B := blkA (2 * N) (bP N M) (gP N M a)
  let S := selectPauliUnitary (gP N M a) (bP N M) (2 ^ gP N M a)
    (PrepareImpl.tblOf (bP N M) (gP N M a) (spatialF thc D a))
  let H := (PrepareImpl.hPre (bP N M) (gP N M a) (gP N M a) le_rfl).eval
  let T := pmTailU N M a
  have hPU : orientedPrep (spatialF thc D a) = T * (S * H) := rfl
  have he : (amH d).eval = (psI d).embedUnitary H := Circuit.eval_onRegister _ _
  have key : ∀ ζ, localIdx r ζ = 0 →
      ((tailS d (baseW r) (baseNe d r hd)).eval.1 * R * L) *ᵥ ket ζ =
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
      show liveBits (psW d (baseW r) (baseNe d r hd)) (tableS thc D a) (bankW r) ζ =
        amFlip (psW d (baseW r) (baseNe d r hd)) (tableS thc D a)
          (bankFlip (psW d (baseW r) (baseNe d r hd)) (tableS thc D a) (bankW r) ζ) from rfl,
      pzDecF thc D d (baseW r) (baseNe d r hd) R hRF _ (pwBaseZ thc D d r hd ζ hz),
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

theorem pzInv {Var : Type} [DecidableEq Var] [NeZero (2 ^ n)] (v : Var) :
    ∃ I, LowerKraus (pzInvLeg thc D d r hd v).compile I ∧
      ∀ η, localIdx r η = 0 → (I * liveW thc D d r hd) *ᵥ ket η =
        (d.embedUnitary (star ((blkA (2 * N) (bP N M) (gP N M a)).embedUnitary
          (orientedPrep (spatialF thc D a))))).1 *ᵥ ket η := by
  obtain ⟨U, hU, hUk⟩ := closePF_kraus v (psW d (baseW r) (baseNe d r hd)) (tableS thc D a)
    (psLk (baseW r)) (bankW r) (dC N M) (psHd1 d (baseW r) (baseNe d r hd)) (pwDb d r hd) (pwLb r)
    (tableS_zero thc D a)
  obtain ⟨R, hR, -, hRI⟩ := pzKraus d (baseW r) (baseNe d r hd) v
  refine ⟨_, (lowerKraus_circuit (Var := Var) (tailS d (baseW r) (baseNe d r hd)).inverse).qSeq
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
      ((amH d).eval.1 * U * R * liveW thc D d r hd) *ᵥ ket ζ =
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
      pzDecI thc D d (baseW r) (baseNe d r hd) R hRI _ (pwBaseZ thc D d r hd _ hz'),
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
  have hR' : (d.embedUnitary (star (B.embedUnitary (orientedPrep (spatialF thc D a))))).1 =
      ((psI d).embedUnitary H).1 * ((psI d).embedUnitary S).1 *
        (d.embedUnitary (star (B.embedUnitary T))).1 := by
    rw [hPU, QRegister.embedUnitary_mul, QRegister.embedUnitary_mul, star_mul, star_mul, hSs, hHs,
      QRegister.embedUnitary_mul, QRegister.embedUnitary_mul,
      ← QRegister.embedUnitary_compose d B S, ← QRegister.embedUnitary_compose d B H]
    rfl
  have hTinv : ∀ x ∈ (tailS d (baseW r) (baseNe d r hd)).inverse.support,
      psAv (psW d (baseW r) (baseNe d r hd)) x ∧ ∀ q, x ≠ bankW r q := fun x hx ↦
    pwTail_av d r hd x (by rwa [Circuit.support_inverse] at hx)
  rw [hR']
  simp only [← Matrix.mulVec_mulVec] at hlin ⊢
  rw [← hlin]
  change (amH d).eval.1 *ᵥ (U *ᵥ (R *ᵥ ((tailS d (baseW r) (baseNe d r hd)).inverse.eval.1 *ᵥ
      (liveW thc D d r hd *ᵥ ket η)))) = _
  rw [pwX_vec (psW d (baseW r) (baseNe d r hd)) (tableS thc D a) (bankW r)
      (pwHsx d r hd) (pwHsa d r hd) _ hTinv,
    psTailInv_ket d (baseW r) (baseNe d r hd) η (QC14.localIdx_slice_zero r _ _ _ η hη)]

theorem pzFwdLeg_count {Var : Type} (v : Var) :
    let P := pzFwdLeg thc D d r hd v
    P.count PrimitiveGate.TOFF = 0 ∧ P.count PrimitiveGate.T ≤
      stageTZ (slotBitsS N M) (wordBitsS N M a) (dC N M) + decodeTM N M a + 8 * bIC N M := by
  intro P
  have hT := PrepareImpl.count_hPre (bP N M) (gP N M a) (gP N M a) le_rfl PrimitiveGate.T (by simp)
  have hO := PrepareImpl.count_hPre (bP N M) (gP N M a) (gP N M a) le_rfl PrimitiveGate.TOFF
    (by simp)
  have hDT := decodeSteps_count_T (psIdx d) (psSeed d) (psRaw (baseW r)) (psTmp (baseW r))
    (psDD d (baseW r) (baseNe d r hd)) v
  have hDO := decodeSteps_count_TOFF (psIdx d) (psSeed d) (psRaw (baseW r)) (psTmp (baseW r))
    (psDD d (baseW r) (baseNe d r hd)) v
  obtain ⟨hTO, hTT⟩ := pmTail_count d (psAnc (baseW r)) (fun _ _ ↦ baseNe d r hd _ _)
  obtain ⟨hLO, hLT⟩ := stageZ_count v (psW d (baseW r) (baseNe d r hd)) (tableS thc D a)
    (psLk (baseW r)) (bankW r) (dC N M)
  simp only [P, pzFwdLeg, partsS, tailS, DynamicCircuit.count, amH, Circuit.count_onRegister]
  constructor <;> omega

theorem pzInvLeg_count {Var : Type} (v : Var) :
    let P := pzInvLeg thc D d r hd v
    P.count PrimitiveGate.TOFF = 0 ∧ P.count PrimitiveGate.T ≤
      closeTPF (slotBitsS N M) (wordBitsS N M a) (dC N M) + decodeTM N M a + 8 * bIC N M := by
  intro P
  have hT := PrepareImpl.count_hPre (bP N M) (gP N M a) (gP N M a) le_rfl PrimitiveGate.T (by simp)
  have hO := PrepareImpl.count_hPre (bP N M) (gP N M a) (gP N M a) le_rfl PrimitiveGate.TOFF
    (by simp)
  have hDT := decodeSteps_count_T (psIdx d) (psSeed d) (psRaw (baseW r)) (psTmp (baseW r))
    (psDD d (baseW r) (baseNe d r hd)) v
  have hDO := decodeSteps_count_TOFF (psIdx d) (psSeed d) (psRaw (baseW r)) (psTmp (baseW r))
    (psDD d (baseW r) (baseNe d r hd)) v
  obtain ⟨hTO, hTT⟩ := pmTail_count d (psAnc (baseW r)) (fun _ _ ↦ baseNe d r hd _ _)
  obtain ⟨hUO, hUT⟩ := closePF_count v (psW d (baseW r) (baseNe d r hd)) (tableS thc D a)
    (psLk (baseW r)) (bankW r) (dC N M)
  simp only [P, pzInvLeg, partsS, tailS, DynamicCircuit.count, amH,
    Circuit.count_onRegister,
    Circuit.count_inverse_of_ne PrimitiveGate.T (by simp) (by simp),
    Circuit.count_inverse_of_ne PrimitiveGate.TOFF (by simp) (by simp)]
  constructor <;> omega

end Legs

noncomputable def pairProgramZ {Var : Type} [NeZero N] (v : Var) (beth : ℕ)
    (thc : THCFactorization N M) (D : CData N M) (a : ℕ) (hbI : 1 ≤ bIC N M)
    (d : DataS N M a n) (r : WorkW N M a beth n) (c : QRegister beth n)
    (hsc : r.DisjointWires c) (hd : d.DisjointWires (r.concat c hsc)) : DynamicCircuit Var n :=
  let dr := fun i j ↦ (disjoint_cat d r c hsc hd).2.ne i j
  let sep := selDisjW d r c hsc hd
  .seq (pzFwdLeg thc D d r dr v)
    (.seq (pairSelProgramU v beth D hbI (d.compose (blkS (2*N) (bP N M) (gP N M a)))
      (selSliceS (baseW r)) c sep.1 sep.2) (pzInvLeg thc D d r dr v))

theorem pair_catKetZ {Var : Type} [DecidableEq Var] [NeZero (2 ^ n)] (v : Var)
    (beth : ℕ) (hb : 2 ≤ beth) [NeZero N] (thc : THCFactorization N M) (D : CData N M)
    (a : ℕ) (hbI : 1 ≤ bIC N M) (d : DataS N M a n) (r : WorkW N M a beth n)
    (c : QRegister beth n) (hsc : r.DisjointWires c) (hd : d.DisjointWires (r.concat c hsc)) :
    ∃ S : Unitary (2 ^ (2*N + bP N M)), S.1 = pairSelOp D beth ∧
      CatKet d r c hsc (pairProgramZ v beth thc D a hbI d r c hsc hd).compile
        (lcuQ N (bP N M) (gP N M a) (orientedPrep (spatialF thc D a)) S) := by
  have hdR : ∀ i j, d i ≠ r j := fun i j ↦ (disjoint_cat d r c hsc hd).2.ne i j
  obtain ⟨hsc', hdisj'⟩ := selDisjW d r c hsc hd
  obtain ⟨S, hSval, hSel⟩ := pairSelU_catKet v beth hb D hbI
    (d.compose (blkS (2 * N) (bP N M) (gP N M a))) (selSliceS (baseW r)) c hsc' hdisj'
  obtain ⟨RS, hRS, hkS⟩ := selLiveW thc D d r hdR c hsc hd hsc' S (CatKet.compose _ hSel)
  obtain ⟨RP, hRP, hk⟩ := pzFwd thc D d r hdR v
  obtain ⟨RI, hRI, hkI⟩ := pzInv thc D d r hdR v
  refine ⟨S, hSval, ?_⟩
  unfold lcuQ CatKet
  simp only [pairProgramZ, DynamicCircuit.compile_seq]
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

theorem pair_countZ {Var : Type} (v : Var) (beth : ℕ) [NeZero N]
    (thc : THCFactorization N M) (D : CData N M) (a : ℕ) (hbI : 1 ≤ bIC N M)
    (d : DataS N M a n) (r : WorkW N M a beth n) (c : QRegister beth n)
    (hsc : r.DisjointWires c) (hd : d.DisjointWires (r.concat c hsc)) :
    let P := pairProgramZ v beth thc D a hbI d r c hsc hd
    P.count PrimitiveGate.TOFF = 0 ∧ P.count PrimitiveGate.T ≤ pairTZ N M a beth := by
  have dr : ∀ i j, d i ≠ r j := fun i j ↦ (disjoint_cat d r c hsc hd).2.ne i j
  have hp := pzFwdLeg_count thc D d r dr v
  have hi := pzInvLeg_count thc D d r dr v
  have hs := pairSelU_count v beth D hbI (d.compose (blkS (2*N) (bP N M) (gP N M a)))
    (selSliceS (baseW r)) c (selDisjW d r c hsc hd).1 (selDisjW d r c hsc hd).2
  simp only [pairProgramZ, DynamicCircuit.count, pairTZ, aliasTZ]
  constructor <;> omega

end QC14.PairProgramZ
