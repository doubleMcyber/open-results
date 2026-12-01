/-
Copyright 2026 QC14 contributors. Licensed under the Apache License, Version 2.0.
-/
module

public import THC.PairProgramT
public import THC.PrepPruneY

/-! P4.8f pair program (lead skeleton): P4.8e's `pairProgramT` with the forward PREP stage
`PrepPruneY.stageY` and the close `PrepPruneY.closeY` (split `splitY m w`, inside W's bank and `lk`)
in place of `PrepPrune.stageZ` / `PrepPhase.closePF`; same registers (`WorkW`), same decoder,
tail and pair SELECT (`PairProgramT.pairSelProgramT`). FROZEN on lead approval: `aliasTY`,
`pairTY` (bodies), the signature of `pairProgramY` and the statements of `pair_catKetY`,
`pair_countY`. The body of `pairProgramY` and all other declarations are worker-defined (prefix
`pyy`, never `private`). Suggested route: copy `PairProgramZ` 107-310 (`pzFwdLeg`, `pzInvLeg`,
`pzFwd`, `pzInv`, counts) with `stageY`/`closeY`/`liveBitsY`, a `liveWY := plPM (liveBitsY ..)`,
and copies of the `PairProgramW` bank lemmas it needs (`selLiveW`, `pwBankFlip_add`, `pwDel_flip`,
`pwX_vec`, `pwBank_eq` ...) for `bankFlipY`; then `PairProgramT` 91-142. -/

@[expose] public section

namespace QC14.PairProgramY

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
open QC14.PairProgramX QC14.PairProgramU QC14.SelectU QC14.DecodeM QC14.PrepPrune QC14.PairProgramZ QC14.SelectT QC14.PairProgramT QC14.PrepPruneY

variable {N M a beth n : ℕ}

def aliasTY (N M a : ℕ) : ℕ :=
  let m := slotBitsS N M
  let w := wordBitsS N M a
  stageTY m w (dC N M) + closeTY m w (dC N M) + 2 * decodeTM N M a

def pairTY (N M a beth : ℕ) : ℕ := aliasTY N M a + 16 * bIC N M + selTT N M beth

section Bank

open PairProgramLR

variable {m w : ℕ} (W : SelectPauliImpl.Wires m w n) (tab : Fin (2 ^ m) → BitAssignment w)
  (bank : QRegister (bankWidth m w) n)
  (hsx : ∀ q i, bank q ≠ W.xw i) (hsa : ∀ q k, bank q ≠ W.aw k)

theorem pyyBank_eq : bankFlipY W tab bank = amFlip (pwWb W bank hsx hsa) (bankBitsY tab) := by
  funext β q
  by_cases hq : q ∈ Set.range bank.wires
  · obtain ⟨j, rfl⟩ := hq
    exact (pyFlip_bank W tab bank β j).trans
      (pwAmFlip_sw (pwWb W bank hsx hsa) (bankBitsY tab) β j).symm
  · rw [pyFlip_off W tab bank β q hq]
    exact (pwAmFlip_off (pwWb W bank hsx hsa) (bankBitsY tab) β q
      (fun i h ↦ hq ⟨i, h.symm⟩)).symm

include hsx hsa in
theorem pyyFlip_add (η δ : BitAssignment n) (hδ : ∀ i, δ (W.xw i) = 0) :
    bankFlipY W tab bank (η + δ) = bankFlipY W tab bank η + δ := by
  rw [pyyBank_eq W tab bank hsx hsa]
  exact psFlip_add _ _ η δ hδ

include hsx hsa in
theorem pyyLive_eq : plPM (liveBitsY W tab bank) =
    plPM (amFlip W tab) * plPM (amFlip (pwWb W bank hsx hsa) (bankBitsY tab)) := by
  show plPM (amFlip W tab ∘ bankFlipY W tab bank) = _
  rw [pyyBank_eq W tab bank hsx hsa, pwPM_comp]

include hsx hsa in
theorem pyyX_comm {k : ℕ} (rr : QRegister k n) (hr : ∀ i, psAv W (rr i) ∧ ∀ j, rr i ≠ bank j)
    (U : Unitary (2 ^ k)) :
    (rr.embedUnitary U).1 * plPM (liveBitsY W tab bank) =
      plPM (liveBitsY W tab bank) * (rr.embedUnitary U).1 := by
  rw [pyyLive_eq W tab bank hsx hsa]
  exact Commute.mul_right (psX_comm W tab rr (fun i ↦ (hr i).1) U)
    (psX_comm (pwWb W bank hsx hsa) (bankBitsY tab) rr (fun i ↦ ⟨(hr i).1.1, (hr i).2⟩) U)

include hsx hsa in
theorem pyyX_circ (c : Circuit n) (hc : ∀ x ∈ c.support, psAv W x ∧ ∀ j, x ≠ bank j) :
    c.eval.1 * plPM (liveBitsY W tab bank) = plPM (liveBitsY W tab bank) * c.eval.1 := by
  rw [pyyLive_eq W tab bank hsx hsa]
  exact Commute.mul_right (psX_circ W tab c (fun x hx ↦ (hc x hx).1))
    (psX_circ (pwWb W bank hsx hsa) (bankBitsY tab) c (fun x hx ↦ ⟨(hc x hx).1.1, (hc x hx).2⟩))

include hsx hsa in
theorem pyyX_vec (c : Circuit n) (hc : ∀ x ∈ c.support, psAv W x ∧ ∀ j, x ≠ bank j)
    (u : Fin (2 ^ n) → ℂ) :
    c.eval.1 *ᵥ (plPM (liveBitsY W tab bank) *ᵥ u) =
      plPM (liveBitsY W tab bank) *ᵥ (c.eval.1 *ᵥ u) := by
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, pyyX_circ W tab bank hsx hsa c hc]

include hsx hsa in
theorem pyyX_cat {b : ℕ} (rCat : QRegister b n) (hr : ∀ i, psAv W (rCat i) ∧ ∀ j, rCat i ≠ bank j)
    (γ : BitAssignment n) :
    plPM (liveBitsY W tab bank) *ᵥ catalystKet rCat γ =
      catalystKet rCat (liveBitsY W tab bank γ) := by
  show _ = catalystKet rCat (amFlip W tab (bankFlipY W tab bank γ))
  rw [pyyLive_eq W tab bank hsx hsa, ← Matrix.mulVec_mulVec,
    psX_cat (pwWb W bank hsx hsa) (bankBitsY tab) rCat (fun i ↦ ⟨(hr i).1.1, (hr i).2⟩),
    psX_cat W tab rCat (fun i ↦ (hr i).1), ← pyyBank_eq W tab bank hsx hsa]

include hsx hsa in
theorem pyyFlip_loc {k : ℕ} (rr : QRegister k n) (hr : ∀ i, psAv W (rr i) ∧ ∀ j, rr i ≠ bank j)
    (η : BitAssignment n) : localIdx rr (liveBitsY W tab bank η) = localIdx rr η := by
  show localIdx rr (amFlip W tab (bankFlipY W tab bank η)) = _
  rw [psFlip_loc W tab rr (fun i ↦ (hr i).1), pyyBank_eq W tab bank hsx hsa,
    psFlip_loc (pwWb W bank hsx hsa) (bankBitsY tab) rr (fun i ↦ ⟨(hr i).1.1, (hr i).2⟩)]

end Bank

section Legs

variable [hN : NeZero N] (thc : THCFactorization N M) (D : CData N M)
  (d : DataS N M a n) (r : WorkW N M a beth n) (hd : ∀ i j, d i ≠ r j)

noncomputable abbrev liveWY := PairProgramLR.plPM
  (liveBitsY (psW d (baseW r) (baseNe d r hd)) (tableS thc D a) (bankW r))

theorem pyyBaseZ (ζ : BitAssignment n) (hz : ∀ j, ζ (r j) = 0) :
    localIdx (baseW r) (bankFlipY (psW d (baseW r) (baseNe d r hd)) (tableS thc D a) (bankW r) ζ) = 0 :=
  localIdx_eq_zero_of_forall _ _ fun j ↦ by
    rw [pyFlip_off _ _ _ ζ _ (fun ⟨q, h⟩ ↦ pwBase_bank r j q h.symm)]
    exact hz _

theorem pyyDel_flip (ζ : BitAssignment n) :
    psDel thc D d (bankFlipY (psW d (baseW r) (baseNe d r hd)) (tableS thc D a) (bankW r) ζ) =
      psDel thc D d ζ := by
  have e : localIdx (psSeed d)
      (bankFlipY (psW d (baseW r) (baseNe d r hd)) (tableS thc D a) (bankW r) ζ) =
      localIdx (psSeed d) ζ := by
    show (basisBits _).symm (fun i ↦ bankFlipY (psW d (baseW r) (baseNe d r hd)) (tableS thc D a)
        (bankW r) ζ (psSeed d i)) = (basisBits _).symm (fun i ↦ ζ (psSeed d i))
    congr 1; funext i
    exact pyFlip_off _ _ _ ζ _ (fun ⟨q, h⟩ ↦ hd _ _ h.symm)
  unfold psDel; rw [e]

theorem selLiveY {Var : Type} [DecidableEq Var] {P : QProg Var (2 ^ n)} (c : QRegister beth n)
    (hsc : r.DisjointWires c) (hdisj : d.DisjointWires (r.concat c hsc))
    (hs : (selSliceS (baseW r)).DisjointWires c) (S : Unitary (2 ^ (2 * N + bP N M)))
    (h : CatKet d (selSliceS (baseW r)) c hs P
      ((blkS (2 * N) (bP N M) (gP N M a)).embedUnitary S)) :
    ∃ R, LowerKraus P R ∧ ∀ γ, localIdx (r.concat c hsc) γ = 0 →
      (R * liveWY thc D d r hd) *ᵥ catalystKet c γ =
        (liveWY thc D d r hd *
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
      (liveBitsY (psW d (baseW r) (baseNe d r hd)) (tableS thc D a) (bankW r) γ) = 0 := by
    rw [pyyFlip_loc _ _ _ hX hA _ hav]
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
      liveWY thc D d r hd = liveWY thc D d r hd *
        (d.embedUnitary ((blkS (2 * N) (bP N M) (gP N M a)).embedUnitary S)).1 := by
    rw [← QRegister.embedUnitary_compose]
    exact pyyX_comm _ _ _ hX hA _ hdav S
  rw [← hcomm]
  simp only [← Matrix.mulVec_mulVec]
  rw [pyyX_cat _ _ _ hX hA c hcav, hk _ hcl]

noncomputable def pyyFwdLeg {Var : Type} (v : Var) : DynamicCircuit Var n :=
  let d0 := baseNe d r hd
  let p := partsS d (baseW r) d0
  let tab := tableS thc D a
  .seq (.circuit (amH d))
    (.seq (stageY v p.wires tab p.lk (bankW r) (dC N M))
      (.seq (TableLookupSteps.compileList v (decodeSteps p.idx p.seed p.raw p.tmp p.dd))
        (.circuit (tailS d (baseW r) d0))))

noncomputable def pyyInvLeg {Var : Type} (v : Var) : DynamicCircuit Var n :=
  let d0 := baseNe d r hd
  let p := partsS d (baseW r) d0
  let tab := tableS thc D a
  .seq (.circuit (tailS d (baseW r) d0).inverse)
    (.seq (TableLookupSteps.compileList v (decodeSteps p.idx p.seed p.raw p.tmp p.dd))
      (.seq (closeY v p.wires tab p.lk (bankW r) (dC N M)) (.circuit (amH d))))

theorem pyyFwd {Var : Type} [DecidableEq Var] [NeZero (2 ^ n)] (v : Var) :
    ∃ F, LowerKraus (pyyFwdLeg thc D d r hd v).compile F ∧
      ∀ η, localIdx r η = 0 → F *ᵥ ket η =
        (liveWY thc D d r hd * (d.embedUnitary ((blkA (2 * N) (bP N M) (gP N M a)).embedUnitary
          (orientedPrep (spatialF thc D a)))).1) *ᵥ ket η := by
  obtain ⟨L, hL, hLk⟩ := stageY_kraus v (psW d (baseW r) (baseNe d r hd)) (tableS thc D a)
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
        (liveWY thc D d r hd * ((d.embedUnitary (B.embedUnitary T)).1 *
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
      show liveBitsY (psW d (baseW r) (baseNe d r hd)) (tableS thc D a) (bankW r) ζ =
        amFlip (psW d (baseW r) (baseNe d r hd)) (tableS thc D a)
          (bankFlipY (psW d (baseW r) (baseNe d r hd)) (tableS thc D a) (bankW r) ζ) from rfl,
      pzDecF thc D d (baseW r) (baseNe d r hd) R hRF _ (pyyBaseZ thc D d r hd ζ hz),
      pyyDel_flip thc D d r hd ζ,
      psSel thc D d (baseW r) (baseNe d r hd) ζ (QC14.localIdx_slice_zero (baseW r) _ _ _ ζ hzb),
      ← psFlip_add (psW d (baseW r) (baseNe d r hd)) (tableS thc D a) _ _ hx,
      ← pyyFlip_add (psW d (baseW r) (baseNe d r hd)) (tableS thc D a) (bankW r)
        (pwHsx d r hd) (pwHsa d r hd) ζ _ hx,
      show amFlip (psW d (baseW r) (baseNe d r hd)) (tableS thc D a)
          (bankFlipY (psW d (baseW r) (baseNe d r hd)) (tableS thc D a) (bankW r)
            (ζ + psDel thc D d ζ)) =
        liveBitsY (psW d (baseW r) (baseNe d r hd)) (tableS thc D a) (bankW r)
          (ζ + psDel thc D d ζ) from rfl,
      ← PairProgramLR.plPM_ket (liveBitsY (psW d (baseW r) (baseNe d r hd)) (tableS thc D a)
        (bankW r)) (ζ + psDel thc D d ζ),
      pyyX_vec (psW d (baseW r) (baseNe d r hd)) (tableS thc D a) (bankW r)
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

theorem pyyInv {Var : Type} [DecidableEq Var] [NeZero (2 ^ n)] (v : Var) :
    ∃ I, LowerKraus (pyyInvLeg thc D d r hd v).compile I ∧
      ∀ η, localIdx r η = 0 → (I * liveWY thc D d r hd) *ᵥ ket η =
        (d.embedUnitary (star ((blkA (2 * N) (bP N M) (gP N M a)).embedUnitary
          (orientedPrep (spatialF thc D a))))).1 *ᵥ ket η := by
  obtain ⟨U, hU, hUk⟩ := closeY_kraus v (psW d (baseW r) (baseNe d r hd)) (tableS thc D a)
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
      ((amH d).eval.1 * U * R * liveWY thc D d r hd) *ᵥ ket ζ =
        (((psI d).embedUnitary H).1 * ((psI d).embedUnitary S).1) *ᵥ ket ζ := by
    intro ζ hζ
    have hz : ∀ j, ζ (r j) = 0 := (QC14.localIdx_eq_zero_iff _ _).1 hζ
    have hz' : ∀ j, (ζ + psDel thc D d ζ) (r j) = 0 := fun j ↦ by
      rw [Pi.add_apply, hz, psDel_off thc D d ζ _ (fun q e ↦ hd _ _ e.symm), add_zero]
    have hζ' : localIdx r (ζ + psDel thc D d ζ) = 0 := localIdx_eq_zero_of_forall _ _ hz'
    have hzb' : localIdx (baseW r) (ζ + psDel thc D d ζ) = 0 :=
      QC14.localIdx_slice_zero r _ _ _ _ hζ'
    have hx := psDel_xw thc D d (baseW r) (baseNe d r hd) ζ
    have hflip : liveBitsY (psW d (baseW r) (baseNe d r hd)) (tableS thc D a) (bankW r) ζ =
        amFlip (psW d (baseW r) (baseNe d r hd)) (tableS thc D a)
          (bankFlipY (psW d (baseW r) (baseNe d r hd)) (tableS thc D a) (bankW r)
            (ζ + psDel thc D d ζ)) +
          psDel thc D d (bankFlipY (psW d (baseW r) (baseNe d r hd)) (tableS thc D a) (bankW r)
            (ζ + psDel thc D d ζ)) := by
      show amFlip (psW d (baseW r) (baseNe d r hd)) (tableS thc D a)
        (bankFlipY (psW d (baseW r) (baseNe d r hd)) (tableS thc D a) (bankW r) ζ) = _
      rw [pyyDel_flip thc D d r hd, psDel_add thc D d ζ _ (psDel_seed thc D d ζ),
        pyyFlip_add (psW d (baseW r) (baseNe d r hd)) (tableS thc D a) (bankW r)
          (pwHsx d r hd) (pwHsa d r hd) ζ _ hx,
        psFlip_add (psW d (baseW r) (baseNe d r hd)) (tableS thc D a) _ _ hx, psZ2]
    simp only [← Matrix.mulVec_mulVec]
    rw [PairProgramLR.plPM_ket, hflip,
      pzDecI thc D d (baseW r) (baseNe d r hd) R hRI _ (pyyBaseZ thc D d r hd _ hz'),
      show amFlip (psW d (baseW r) (baseNe d r hd)) (tableS thc D a)
          (bankFlipY (psW d (baseW r) (baseNe d r hd)) (tableS thc D a) (bankW r)
            (ζ + psDel thc D d ζ)) =
        liveBitsY (psW d (baseW r) (baseNe d r hd)) (tableS thc D a) (bankW r)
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
      (liveWY thc D d r hd *ᵥ ket η)))) = _
  rw [pyyX_vec (psW d (baseW r) (baseNe d r hd)) (tableS thc D a) (bankW r)
      (pwHsx d r hd) (pwHsa d r hd) _ hTinv,
    psTailInv_ket d (baseW r) (baseNe d r hd) η (QC14.localIdx_slice_zero r _ _ _ η hη)]

theorem pyyFwdLeg_count {Var : Type} (v : Var) :
    let P := pyyFwdLeg thc D d r hd v
    P.count PrimitiveGate.TOFF = 0 ∧ P.count PrimitiveGate.T ≤
      stageTY (slotBitsS N M) (wordBitsS N M a) (dC N M) + decodeTM N M a + 8 * bIC N M := by
  intro P
  have hT := PrepareImpl.count_hPre (bP N M) (gP N M a) (gP N M a) le_rfl PrimitiveGate.T (by simp)
  have hO := PrepareImpl.count_hPre (bP N M) (gP N M a) (gP N M a) le_rfl PrimitiveGate.TOFF
    (by simp)
  have hDT := decodeSteps_count_T (psIdx d) (psSeed d) (psRaw (baseW r)) (psTmp (baseW r))
    (psDD d (baseW r) (baseNe d r hd)) v
  have hDO := decodeSteps_count_TOFF (psIdx d) (psSeed d) (psRaw (baseW r)) (psTmp (baseW r))
    (psDD d (baseW r) (baseNe d r hd)) v
  obtain ⟨hTO, hTT⟩ := pmTail_count d (psAnc (baseW r)) (fun _ _ ↦ baseNe d r hd _ _)
  obtain ⟨hLO, hLT⟩ := stageY_count v (psW d (baseW r) (baseNe d r hd)) (tableS thc D a)
    (psLk (baseW r)) (bankW r) (dC N M)
  simp only [P, pyyFwdLeg, partsS, tailS, DynamicCircuit.count, amH, Circuit.count_onRegister]
  constructor <;> omega

theorem pyyInvLeg_count {Var : Type} (v : Var) :
    let P := pyyInvLeg thc D d r hd v
    P.count PrimitiveGate.TOFF = 0 ∧ P.count PrimitiveGate.T ≤
      closeTY (slotBitsS N M) (wordBitsS N M a) (dC N M) + decodeTM N M a + 8 * bIC N M := by
  intro P
  have hT := PrepareImpl.count_hPre (bP N M) (gP N M a) (gP N M a) le_rfl PrimitiveGate.T (by simp)
  have hO := PrepareImpl.count_hPre (bP N M) (gP N M a) (gP N M a) le_rfl PrimitiveGate.TOFF
    (by simp)
  have hDT := decodeSteps_count_T (psIdx d) (psSeed d) (psRaw (baseW r)) (psTmp (baseW r))
    (psDD d (baseW r) (baseNe d r hd)) v
  have hDO := decodeSteps_count_TOFF (psIdx d) (psSeed d) (psRaw (baseW r)) (psTmp (baseW r))
    (psDD d (baseW r) (baseNe d r hd)) v
  obtain ⟨hTO, hTT⟩ := pmTail_count d (psAnc (baseW r)) (fun _ _ ↦ baseNe d r hd _ _)
  obtain ⟨hUO, hUT⟩ := closeY_count v (psW d (baseW r) (baseNe d r hd)) (tableS thc D a)
    (psLk (baseW r)) (bankW r) (dC N M)
  simp only [P, pyyInvLeg, partsS, tailS, DynamicCircuit.count, amH,
    Circuit.count_onRegister,
    Circuit.count_inverse_of_ne PrimitiveGate.T (by simp) (by simp),
    Circuit.count_inverse_of_ne PrimitiveGate.TOFF (by simp) (by simp)]
  constructor <;> omega
end Legs

noncomputable def pairProgramY {Var : Type} [NeZero N] (v : Var) (beth : ℕ)
    (thc : THCFactorization N M) (D : CData N M) (a : ℕ) (hbI : 1 ≤ bIC N M)
    (d : DataS N M a n) (r : WorkW N M a beth n) (c : QRegister beth n)
    (hsc : r.DisjointWires c) (hd : d.DisjointWires (r.concat c hsc)) : DynamicCircuit Var n :=
  let dr := fun i j ↦ (disjoint_cat d r c hsc hd).2.ne i j
  let sep := selDisjW d r c hsc hd
  .seq (pyyFwdLeg thc D d r dr v)
    (.seq (pairSelProgramT v beth D hbI (d.compose (blkS (2*N) (bP N M) (gP N M a)))
      (selSliceS (baseW r)) c sep.1 sep.2) (pyyInvLeg thc D d r dr v))

theorem pair_catKetY {Var : Type} [DecidableEq Var] [NeZero (2 ^ n)] (v : Var)
    (beth : ℕ) (hb : 2 ≤ beth) [NeZero N] (thc : THCFactorization N M) (D : CData N M)
    (a : ℕ) (hbI : 1 ≤ bIC N M) (d : DataS N M a n) (r : WorkW N M a beth n)
    (c : QRegister beth n) (hsc : r.DisjointWires c) (hd : d.DisjointWires (r.concat c hsc)) :
    ∃ S : Unitary (2 ^ (2*N + bP N M)), S.1 = pairSelOp D beth ∧
      CatKet d r c hsc (pairProgramY v beth thc D a hbI d r c hsc hd).compile
        (lcuQ N (bP N M) (gP N M a) (orientedPrep (spatialF thc D a)) S) := by
  have hdR : ∀ i j, d i ≠ r j := fun i j ↦ (disjoint_cat d r c hsc hd).2.ne i j
  obtain ⟨hsc', hdisj'⟩ := selDisjW d r c hsc hd
  obtain ⟨S, hSval, hSel⟩ := pairSelT_catKet v beth hb D hbI
    (d.compose (blkS (2 * N) (bP N M) (gP N M a))) (selSliceS (baseW r)) c hsc' hdisj'
  obtain ⟨RS, hRS, hkS⟩ := selLiveY thc D d r hdR c hsc hd hsc' S (CatKet.compose _ hSel)
  obtain ⟨RP, hRP, hk⟩ := pyyFwd thc D d r hdR v
  obtain ⟨RI, hRI, hkI⟩ := pyyInv thc D d r hdR v
  refine ⟨S, hSval, ?_⟩
  unfold lcuQ CatKet
  simp only [pairProgramY, DynamicCircuit.compile_seq]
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

theorem pair_countY {Var : Type} (v : Var) (beth : ℕ) [NeZero N]
    (thc : THCFactorization N M) (D : CData N M) (a : ℕ) (hbI : 1 ≤ bIC N M)
    (d : DataS N M a n) (r : WorkW N M a beth n) (c : QRegister beth n)
    (hsc : r.DisjointWires c) (hd : d.DisjointWires (r.concat c hsc)) :
    let P := pairProgramY v beth thc D a hbI d r c hsc hd
    P.count PrimitiveGate.TOFF = 0 ∧ P.count PrimitiveGate.T ≤ pairTY N M a beth := by
  have dr : ∀ i j, d i ≠ r j := fun i j ↦ (disjoint_cat d r c hsc hd).2.ne i j
  have hp := pyyFwdLeg_count thc D d r dr v
  have hi := pyyInvLeg_count thc D d r dr v
  have hs := pairSelT_count v beth D hbI (d.compose (blkS (2*N) (bP N M) (gP N M a)))
    (selSliceS (baseW r)) c (selDisjW d r c hsc hd).1 (selDisjW d r c hsc hd).2
  simp only [pairProgramY, DynamicCircuit.count, pairTY, aliasTY]
  constructor <;> omega


end QC14.PairProgramY
