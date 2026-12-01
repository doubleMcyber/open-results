/-
Copyright 2026 QC14 contributors. Licensed under the Apache License, Version 2.0.
-/
module

public import THC.RegKickT

/-! SELECT with the phase-carry cascade in both directions. -/

@[expose] public section

namespace QC14.SelectT

open QuantumComputation QuantumComputation.Specs Matrix Finset
open QuantumComputation.Specs.ArcsinImpl
open Operator QProg Function
open QC14.Catalytic QC14.GivensPlane QC14.SpinBlock QC14.RowProgram QC14.SelectRows
open QC14.SelectL QC14.RegCascade QC14.RegKickS QC14.SelectQ QC14.SelectR QC14.SelectH
open QC14.LookupKraus QC14.SelectP QC14.PhaseLeaf
open QC14.RegKickT QC14.SelectU
open scoped Matrix

variable {n : ℕ}

def rktRowT (N L bI beth : ℕ) : ℕ :=
  16 * (N - 1) * (beth - 2) + 8 * N +
    (4 * PrunedLookup.prunedAnds (bI - 1) (min L (2 ^ (bI - 1))) + unloadTU L bI)

/-- Two row SELECTs per pair SELECT, as in PairProgramP.selTP. -/
def selTT (N M beth : ℕ) : ℕ := 2 * rktRowT N (N + M) (WeightsC.bIC N M) beth

theorem rktG_cat {Var : Type} [DecidableEq Var] [NeZero (2 ^ n)] (v : Var) (beth : ℕ)
    (hb : 2 ≤ beth) {N bI : ℕ} (hN : 0 < N) (rTI : QRegister (2 * N + bI) n)
    (rS : QRegister (selQScr N bI beth) n) (rCat : QRegister beth n)
    (hsc : rS.DisjointWires rCat) (hdisj : rTI.DisjointWires (rS.concat rCat hsc)) :
    CatKet (rTI.concat (sqRX rS) (sqTX hdisj)) (sqRest rS) rCat (sqHR hsc)
      (regCascadeTProgram v beth (rTI.compose (sqSys0 N bI)) (sqWords (sqRX rS))
          (sqTA rTI rS rCat hsc hdisj) (sqRK rS) rCat (N - 1) (by omega)).compile
      (blockDiag (sqWG N bI beth hN)) := by
  have h1 := regCascadeT_catKet v beth hb (rTI.compose (sqSys0 N bI)) (sqWords (sqRX rS))
    (sqTA rTI rS rCat hsc hdisj) (sqRK rS) rCat (sqHK hsc) (sqCascDisj hdisj) (N - 1)
    (by omega)
  have h2 := sqCatKet_sub (rS' := sqRest rS) (hsc' := sqHR hsc)
    (fun i ↦ ⟨⟨i.val, by omega⟩, by rw [sqRK_apply, sqRest_apply]⟩) h1
  have h3 : CatKet ((rTI.concat (sqRX rS) (sqTX hdisj)).compose
      (lrReg (sqSys0 N bI) (sqQ N beth))) (sqRest rS) rCat (sqHR hsc)
      (regCascadeTProgram v beth (rTI.compose (sqSys0 N bI)) (sqWords (sqRX rS))
          (sqTA rTI rS rCat hsc hdisj) (sqRK rS) rCat (N - 1) (by omega)).compile
      (blockDiag (sqGW N beth hN)) := by
    rw [concat_compose_lrReg]
    exact h2
  have h4 := CatKet.compose (lrReg (sqSys0 N bI) (sqQ N beth)) h3
  rw [embedUnitary_lrReg_blockDiag] at h4
  exact h4

theorem rktGi_cat {Var : Type} [DecidableEq Var] [NeZero (2 ^ n)] (v : Var) (beth : ℕ)
    (hb : 2 ≤ beth) {N bI : ℕ} (hN : 0 < N) (rTI : QRegister (2 * N + bI) n)
    (rS : QRegister (selQScr N bI beth) n) (rCat : QRegister beth n)
    (hsc : rS.DisjointWires rCat) (hdisj : rTI.DisjointWires (rS.concat rCat hsc)) :
    CatKet (rTI.concat (sqRX rS) (sqTX hdisj)) (sqRest rS) rCat (sqHR hsc)
      (regCascadeInvTProgram v beth (rTI.compose (sqSys0 N bI)) (sqWords (sqRX rS))
          (sqTA rTI rS rCat hsc hdisj) (sqRK rS) rCat (N - 1) (by omega)).compile
      (blockDiag (sqWGi N bI beth hN)) := by
  have h1 := regCascadeInvT_catKet v beth hb (rTI.compose (sqSys0 N bI)) (sqWords (sqRX rS))
    (sqTA rTI rS rCat hsc hdisj) (sqRK rS) rCat (sqHK hsc) (sqCascDisj hdisj) (N - 1)
    (by omega)
  have h2 := sqCatKet_sub (rS' := sqRest rS) (hsc' := sqHR hsc)
    (fun i ↦ ⟨⟨i.val, by omega⟩, by rw [sqRK_apply, sqRest_apply]⟩) h1
  have h3 : CatKet ((rTI.concat (sqRX rS) (sqTX hdisj)).compose
      (lrReg (sqSys0 N bI) (sqQ N beth))) (sqRest rS) rCat (sqHR hsc)
      (regCascadeInvTProgram v beth (rTI.compose (sqSys0 N bI)) (sqWords (sqRX rS))
          (sqTA rTI rS rCat hsc hdisj) (sqRK rS) rCat (N - 1) (by omega)).compile
      (blockDiag fun x ↦ (sqGW N beth hN x)⁻¹) := by
    rw [concat_compose_lrReg]
    exact h2
  have h4 := CatKet.compose (lrReg (sqSys0 N bI) (sqQ N beth)) h3
  rw [embedUnitary_lrReg_blockDiag] at h4
  exact h4

noncomputable def rktMid {Var : Type} (v : Var) (beth : ℕ) {N bI : ℕ} (hbI : 1 ≤ bI)
    (rTI : QRegister (2 * N + bI) n) (rS : QRegister (selQScr N bI beth) n)
    (rCat : QRegister beth n) (hsc : rS.DisjointWires rCat)
    (hdisj : rTI.DisjointWires (rS.concat rCat hsc)) (hN : 0 < N) : DynamicCircuit Var n :=
  .seq (.circuit (sqPF rTI))
    (.seq (spinSwap v hbI rTI rS rCat hsc hdisj)
      (.seq (regCascadeTProgram v beth (rTI.compose (sqSys0 N bI)) (sqWords (sqRX rS))
          (sqTA rTI rS rCat hsc hdisj) (sqRK rS) rCat (N - 1) (by omega))
        (.seq (.circuit (sqCZ hbI rTI rS))
          (.seq (regCascadeInvTProgram v beth (rTI.compose (sqSys0 N bI)) (sqWords (sqRX rS))
              (sqTA rTI rS rCat hsc hdisj) (sqRK rS) rCat (N - 1) (by omega))
            (.seq (spinSwap v hbI rTI rS rCat hsc hdisj)
              (.seq (.circuit (sqPF rTI)) (.circuit (sqZ rS))))))))

theorem rktMid_cat {Var : Type} [DecidableEq Var] [NeZero (2 ^ n)] (v : Var) (beth : ℕ)
    (hb : 2 ≤ beth) {N bI : ℕ} (hbI : 1 ≤ bI) (hN : 0 < N) (rTI : QRegister (2 * N + bI) n)
    (rS : QRegister (selQScr N bI beth) n) (rCat : QRegister beth n)
    (hsc : rS.DisjointWires rCat) (hdisj : rTI.DisjointWires (rS.concat rCat hsc)) :
    CatKet (rTI.concat (sqRX rS) (sqTX hdisj)) (sqRest rS) rCat (sqHR hsc)
      (rktMid v beth hbI rTI rS rCat hsc hdisj hN).compile
      (blockDiag (sqMidW N bI beth hbI hN)) := by
  have hd := sqMidDisj hdisj
  have h := CatKet.seq hd (sqPF_cat (Var := Var) rTI rS rCat hsc hdisj)
    (CatKet.seq hd (shSwap_cat v hbI rTI rS rCat hsc hdisj)
      (CatKet.seq hd (rktG_cat v beth hb hN rTI rS rCat hsc hdisj)
        (CatKet.seq hd (sqCZ_cat (Var := Var) hbI hN rTI rS rCat hsc hdisj)
          (CatKet.seq hd (rktGi_cat v beth hb hN rTI rS rCat hsc hdisj)
            (CatKet.seq hd (shSwap_cat v hbI rTI rS rCat hsc hdisj)
              (CatKet.seq hd (sqPF_cat (Var := Var) rTI rS rCat hsc hdisj)
                (sqZ_cat (Var := Var) rTI rS rCat hsc hdisj)))))))
  simp only [blockDiag_mul] at h
  simp only [rktMid, DynamicCircuit.compile_seq]
  exact h

noncomputable def selectT {Var : Type} (v : Var) (beth : ℕ) {N L bI : ℕ} (hbI : 1 ≤ bI)
    (k : Fin L → Fin N → ℤ) (s : Fin L → Bool) (rTI : QRegister (2 * N + bI) n)
    (rS : QRegister (selRScr N bI beth) n) (rCat : QRegister beth n)
    (hsc : rS.DisjointWires rCat) (hdisj : rTI.DisjointWires (rS.concat rCat hsc)) :
    DynamicCircuit Var n := by
  exact if hN : 0 < N then
    .seq (angleLoadP v beth hbI k s rTI rS rCat hsc hdisj)
      (.seq (rktMid v beth hbI rTI (srQ rS) rCat (srHsc hsc) (srHdisj hdisj) hN)
        (suUnload v beth hbI k s rTI rS rCat hsc hdisj))
  else .circuit .identity

set_option maxHeartbeats 800000 in
theorem selectT_catKet {Var : Type} [DecidableEq Var] [NeZero (2 ^ n)] (v : Var) (beth : ℕ)
    (hb : 2 ≤ beth) {N L bI : ℕ} [NeZero N] (hbI : 1 ≤ bI) (k : Fin L → Fin N → ℤ)
    (s : Fin L → Bool) (h2L : 2 * L ≤ 2 ^ bI) (rTI : QRegister (2 * N + bI) n)
    (rS : QRegister (selRScr N bI beth) n) (rCat : QRegister beth n)
    (hsc : rS.DisjointWires rCat) (hdisj : rTI.DisjointWires (rS.concat rCat hsc)) :
    ∃ U : Unitary (2 ^ (2 * N + bI)),
      U.1 = selectOpL N L bI beth k s h2L ∧
      CatKet rTI rS rCat hsc (selectT v beth hbI k s rTI rS rCat hsc hdisj).compile U := by
  have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  refine ⟨⟨selectOpL N L bI beth k s h2L, selectOpL_mem N L bI beth k s h2L⟩, rfl, ?_⟩
  simp only [selectT, dif_pos hN, DynamicCircuit.compile_seq]
  obtain ⟨Rm, hRm, hkm⟩ := rktMid_cat v beth hb hbI hN rTI (srQ rS) rCat (srHsc hsc)
    (srHdisj hdisj)
  obtain ⟨R1, hR1, hk1⟩ := angleLoadP_kraus v beth hbI k s rTI rS rCat hsc hdisj
  obtain ⟨R3, hR3, hk3⟩ := suUnload_ket v beth hbI k s rTI rS rCat hsc hdisj
  refine ⟨_, hR1.qSeq (hRm.qSeq hR3), fun β hβ ↦ ?_⟩
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  have hz := eq_zero_of_localIdx_eq_zero rS β (localIdx_concat_zero rS rCat hsc β hβ).1
  have hC0 := eq_zero_of_localIdx_eq_zero rCat β (localIdx_concat_zero rS rCat hsc β hβ).2
  have hX0 : ∀ q, β (sqRX (srQ rS) q) = 0 := fun q ↦ by rw [sqRX_apply, srQ_apply]; exact hz _
  have hL0 : ∀ c, β (srL rS c) = 0 := fun c ↦ by rw [srL_apply]; exact hz _
  have hR0 : ∀ c, β (sqRest (srQ rS) c) = 0 := fun c ↦ by
    rw [sqRest_apply, srQ_apply]; exact hz _
  obtain ⟨hTC, hTS⟩ := disjoint_cat rTI rS rCat hsc hdisj
  have hCT := QRegister.disjoint_comm.mp hTC
  have hLnC : ∀ c, srL rS c ∉ Set.range rCat.wires := fun c ⟨i, hi⟩ ↦
    QRegister.disjoint_iff.1 hsc _ i ((srL_apply rS c).symm.trans hi.symm)
  have hLnT : ∀ c, srL rS c ∉ Set.range rTI.wires := fun c ⟨i, hi⟩ ↦
    srRTI_ne hdisj i _ (hi.trans (srL_apply rS c))
  have hXnC : ∀ q, sqRX (srQ rS) q ∉ Set.range rCat.wires := fun q ⟨i, hi⟩ ↦
    QRegister.disjoint_iff.1 hsc _ i (((sqRX_apply _ q).trans (srQ_apply rS _)).symm.trans hi.symm)
  have hXnT : ∀ q, sqRX (srQ rS) q ∉ Set.range rTI.wires := fun q ⟨i, hi⟩ ↦
    srRTI_ne hdisj i _ (hi.trans ((sqRX_apply _ q).trans (srQ_apply rS _)))
  obtain ⟨x, hx⟩ : ∃ x, localIdx rTI β = x := ⟨_, rfl⟩
  obtain ⟨δ, hδdef⟩ : ∃ δ, δ = QC14.UnaryLookup.tabAdd (srW hbI rTI rS rCat hsc hdisj)
      (sqTab beth bI k s ⟨(bdHi x).val / 2, sqA_lt hbI (bdHi x)⟩) := ⟨_, rfl⟩
  have hδT : ∀ i, δ (rTI i) = 0 := fun i ↦ by
    rw [hδdef]; exact srTabAdd_T hbI rTI rS rCat hsc hdisj _ i
  have hδL : ∀ c, δ (srL rS c) = 0 := fun c ↦ by
    rw [hδdef]; exact srTabAdd_L hbI rTI rS rCat hsc hdisj _ c
  have hδC : ∀ i, δ (rCat i) = 0 := by
    intro i
    rw [hδdef]
    exact sqTabAdd_off _ _ _ fun q h ↦
      QRegister.disjoint_iff.1 hsc _ i (((sqRX_apply _ q).trans (srQ_apply rS _)).symm.trans h.symm)
  have hδR : ∀ c, δ (sqRest (srQ rS) c) = 0 := by
    intro c
    rw [hδdef]
    apply sqTabAdd_off
    intro q h
    have h' : sqRest (srQ rS) c = sqRX (srQ rS) q := h
    rw [sqRest_apply, sqRX_apply] at h'
    have h1 : N * beth + 2 + c.val = q.val := congrArg Fin.val (sqRS_inj (srQ rS) _ _ h')
    have := q.isLt
    omega
  have hδX : ∀ q, δ (sqRX (srQ rS) q) =
      sqTab beth bI k s ⟨(bdHi x).val / 2, sqA_lt hbI (bdHi x)⟩ q := by
    intro q
    rw [hδdef]
    exact sqTabAdd_sw _ _ q
  have hstep1 : R1 *ᵥ catalystKet rCat β = catalystKet rCat (β + δ) := by
    apply sqCatMap
    intro z
    have hj : bdHi (k := 2 * N) (j := bI) (localIdx rTI (writeReg β rCat (basisBits beth z))) =
        bdHi x := by
      rw [localIdx_writeReg_of_disjoint β rCat rTI hCT, hx]
    have hL : localIdx (srL rS) (writeReg β rCat (basisBits beth z)) = 0 := by
      apply localIdx_eq_zero_of_forall
      intro c
      rw [writeReg_apply_of_not_mem _ _ _ _ (hLnC c)]
      exact hL0 c
    rw [hk1 _ hL, srFlip hbI k s rTI rS rCat hsc hdisj _ (bdHi x) hj, ← hδdef,
      sqWrite_add β δ rCat _ hδC]
  have hcl : localIdx ((sqRest (srQ rS)).concat rCat (sqHR (srHsc hsc))) (β + δ) = 0 := by
    apply localIdx_eq_zero_of_forall
    intro i
    induction i using Fin.addCases with
    | left c => rw [QRegister.concat_apply_left, Pi.add_apply, hR0 c, hδR c, add_zero]
    | right c => rw [QRegister.concat_apply_right, Pi.add_apply, hC0 c, hδC c, add_zero]
  have hRC : (rTI.concat (sqRX (srQ rS)) (sqTX (srHdisj hdisj))).DisjointWires rCat := by
    have h := (sqMidDisj (srHdisj hdisj)).compose_right
      (QRegister.block (2 * beth + bI) beth le_rfl)
    rwa [sqConcat_hi] at h
  rw [hstep1, hkm (β + δ) hcl, sqBD_cat _ rCat hRC, rcConcat_lo, sqConcat_hi]
  have hy : ∀ q, basisBits (N * beth + 2) (localIdx (sqRX (srQ rS)) (β + δ)) q =
      sqTab beth bI k s ⟨(bdHi x).val / 2, sqA_lt hbI (bdHi x)⟩ q := by
    intro q
    rw [show basisBits (N * beth + 2) (localIdx (sqRX (srQ rS)) (β + δ)) q =
        (β + δ) (sqRX (srQ rS) q) from
      congrFun ((basisBits (N * beth + 2)).apply_symm_apply _) q, Pi.add_apply, hX0 q, hδX q,
      zero_add]
  have hcol : ∀ l, (sqMidW N bI beth hbI hN (localIdx (sqRX (srQ rS)) (β + δ))).1 l x =
      selectOpL N L bI beth k s h2L l x := by
    intro l
    rw [sqMidW_eq, blockDiag_val]
    simp only [blockDiagMat]
    rw [sqMid2_eq bI beth hbI hN k s _ (bdHi x) hy, sqSel_apply]
  rw [embed_catalystKet rTI rCat hTC, embed_catalystKet rTI rCat hTC, Matrix.mulVec_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [Matrix.mulVec_smul, sqLocal_add rTI β δ hδT, hx, hcol l]
  show selectOpL N L bI beth k s h2L l x • _ = selectOpL N L bI beth k s h2L l x • _
  by_cases hH : bdHi l = bdHi x
  · rw [sqCatMap rCat (writeReg (β + δ) rTI (basisBits (2 * N + bI) l))
      (writeReg β rTI (basisBits (2 * N + bI) l)) R3 ?_]
    intro z
    have hj : bdHi (k := 2 * N) (j := bI) (localIdx rTI (writeReg (writeReg (β + δ) rTI
        (basisBits (2 * N + bI) l)) rCat (basisBits beth z))) = bdHi x := by
      rw [localIdx_writeReg_of_disjoint _ rCat rTI hCT, sqLocal_write, hH]
    have hL : localIdx (srL rS) (writeReg (writeReg (β + δ) rTI (basisBits (2 * N + bI) l)) rCat
        (basisBits beth z)) = 0 := by
      apply localIdx_eq_zero_of_forall
      intro c
      rw [writeReg_apply_of_not_mem _ _ _ _ (hLnC c), writeReg_apply_of_not_mem _ _ _ _ (hLnT c),
        Pi.add_apply, hL0 c, hδL c, add_zero]
    have hW : ∀ q, writeReg (writeReg (β + δ) rTI (basisBits (2 * N + bI) l)) rCat
        (basisBits beth z) (sqRX (srQ rS) q) =
          sqTab beth bI k s ⟨(bdHi x).val / 2, sqA_lt hbI (bdHi x)⟩ q := by
      intro q
      rw [writeReg_apply_of_not_mem _ _ _ _ (hXnC q), writeReg_apply_of_not_mem _ _ _ _ (hXnT q),
        Pi.add_apply, hX0 q, hδX q, zero_add]
    rw [hk3 _ (bdHi x) hj hL hW, ← hδdef]
    refine congrArg ket ?_
    rw [← sqWrite_add β δ rTI _ hδT, ← sqWrite_add _ δ rCat _ hδC, add_assoc]
    have h2 : ∀ t : ZMod 2, t + t = 0 := by decide
    rw [show δ + δ = 0 from funext fun w ↦ h2 (δ w), add_zero]
  · rw [sqSel_apply, if_neg hH, zero_smul, zero_smul]

theorem selectT_count {Var : Type} (v : Var) (beth : ℕ) {N L bI : ℕ} [NeZero N] (hbI : 1 ≤ bI)
    (k : Fin L → Fin N → ℤ) (s : Fin L → Bool) (rTI : QRegister (2 * N + bI) n)
    (rS : QRegister (selRScr N bI beth) n) (rCat : QRegister beth n)
    (hsc : rS.DisjointWires rCat) (hdisj : rTI.DisjointWires (rS.concat rCat hsc)) :
    (selectT v beth hbI k s rTI rS rCat hsc hdisj).count PrimitiveGate.TOFF = 0 ∧
      (selectT v beth hbI k s rTI rS rCat hsc hdisj).count PrimitiveGate.T ≤
        rktRowT N L bI beth := by
  have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  obtain ⟨a1, a2⟩ := angleLoadP_count v beth hbI k s rTI rS rCat hsc hdisj
  obtain ⟨b1, b2⟩ := suUnload_count v beth hbI k s rTI rS rCat hsc hdisj
  obtain ⟨w1, w2⟩ := spinSwap_count v hbI rTI (srQ rS) rCat (srHsc hsc) (srHdisj hdisj)
  obtain ⟨c1, c2⟩ := regCascadeT_count v beth (rTI.compose (sqSys0 N bI))
    (sqWords (sqRX (srQ rS))) (sqTA rTI (srQ rS) rCat (srHsc hsc) (srHdisj hdisj)) (sqRK (srQ rS))
    rCat (N - 1) (by omega)
  obtain ⟨d1, d2⟩ := regCascadeInvT_count v beth (rTI.compose (sqSys0 N bI))
    (sqWords (sqRX (srQ rS))) (sqTA rTI (srQ rS) rCat (srHsc hsc) (srHdisj hdisj)) (sqRK (srQ rS))
    rCat (N - 1) (by omega)
  obtain ⟨p1, p2, z1, z2, g1, g2⟩ := sqClifford_count hbI rTI (srQ rS)
  simp only [selectT, dif_pos hN, rktMid, DynamicCircuit.count]
  simp only [rktRowT]
  refine ⟨by omega, ?_⟩
  have e1 : 8 * (N - 1) * (beth - 2) = 8 * ((N - 1) * (beth - 2)) := by ring
  have e2 : 16 * (N - 1) * (beth - 2) = 16 * ((N - 1) * (beth - 2)) := by ring
  rw [e1] at c2 d2
  rw [e2]
  omega

end QC14.SelectT
