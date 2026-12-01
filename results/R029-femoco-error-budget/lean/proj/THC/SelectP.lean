/-
Copyright 2026 QC14 contributors. Licensed under the Apache License, Version 2.0.
-/
module

public import THC.SelectH
public import THC.PrunedLookup

/-! P4.7a SELECT (2026-11-26): `selectH` with the forward angle load replaced by the prefix-pruned
unary lookup `QC14.PrunedLookup.lookupStepListP` over the `min L (2^(bI-1))` live rows (design
`workers_codex/cx_p47a`). FROZEN (statement or definition text before `:=` kept exactly): `angleTP`,
`rowTP`, the signature of `selectP`, the statements of `selectP_catKet` and `selectP_count`.
Helpers are prefixed `sp`, never `private`. -/

@[expose] public section

namespace QC14.SelectP

open QuantumComputation QuantumComputation.Specs Matrix Finset
open QuantumComputation.Specs.ArcsinImpl
open QuantumComputation.Specs.SelectSwapImpl (ssT)
open Operator QProg Function
open QC14.Catalytic QC14.GivensPlane QC14.SpinBlock QC14.RowProgram QC14.SelectRows
open QC14.SelectL QC14.RegCascade QC14.RegKickS QC14.SelectQ QC14.SelectR QC14.SelectH
open QC14.LookupKraus
open scoped Matrix

variable {n : ℕ}

def angleTP (L bI : ℕ) : ℕ :=
  let m := bI - 1
  4 * QC14.PrunedLookup.prunedAnds m (min L (2 ^ m)) + ssT m 1 (m / 2)

def rowTP (N L bI beth : ℕ) : ℕ :=
  16 * (N - 1) * (beth - 1) + 8 * N + angleTP L bI

/-! ## The pruned angle load -/

/-- Lookup parameters with only the `min L (2^(bI-1))` live rows. -/
abbrev spP (N L bI beth : ℕ) : LookupParams := ⟨min L (2 ^ (bI - 1)), bI - 1, N * beth + 2⟩

/-- The live prefix of `srTab`. -/
noncomputable def spTab {N L : ℕ} (beth bI : ℕ) (k : Fin L → Fin N → ℤ) (s : Fin L → Bool) :
    LookupTable (spP N L bI beth) :=
  fun x ↦ srTab beth bI k s ⟨x.val, lt_of_lt_of_le x.isLt (min_le_right _ _)⟩

theorem spTab_extend {N L : ℕ} (beth bI : ℕ) (k : Fin L → Fin N → ℤ) (s : Fin L → Bool) :
    (spTab beth bI k s).extend = (srTab beth bI k s).extend := by
  funext x
  unfold LookupTable.extend
  have hx : x.val < (srP N bI beth).L := x.isLt
  rw [dif_pos hx]
  by_cases h : x.val < (spP N L bI beth).L
  · rw [dif_pos h]; rfl
  · rw [dif_neg h]
    have hL : ¬ x.val < L := fun h' ↦ h (lt_min h' x.isLt)
    have h0 : sqTab beth bI k s ⟨x.val, x.isLt⟩ = 0 := by
      funext q; simp only [sqTab, dif_neg hL]; rfl
    change (0 : Fin (2 ^ (N * beth + 2))) = (basisBits (N * beth + 2)).symm (sqTab beth bI k s ⟨x.val, x.isLt⟩)
    rw [h0, basisBits_symm_zero]

noncomputable def angleLoadP {Var : Type} (v : Var) (beth : ℕ) {N L bI : ℕ} (hbI : 1 ≤ bI)
    (k : Fin L → Fin N → ℤ) (s : Fin L → Bool) (rTI : QRegister (2 * N + bI) n)
    (rS : QRegister (selRScr N bI beth) n) (rCat : QRegister beth n)
    (hsc : rS.DisjointWires rCat) (hdisj : rTI.DisjointWires (rS.concat rCat hsc)) :
    DynamicCircuit Var n :=
  TableLookupSteps.compileList v (QC14.PrunedLookup.lookupStepListP (spP N L bI beth) (spTab beth bI k s)
    (QC14.AliasCircuitM.amReg (srW hbI rTI rS rCat hsc hdisj)) (shLA rS))

theorem angleLoadP_kraus {Var : Type} [DecidableEq Var] [NeZero (2 ^ n)] (v : Var) (beth : ℕ)
    {N L bI : ℕ} (hbI : 1 ≤ bI)
    (k : Fin L → Fin N → ℤ) (s : Fin L → Bool) (rTI : QRegister (2 * N + bI) n)
    (rS : QRegister (selRScr N bI beth) n) (rCat : QRegister beth n)
    (hsc : rS.DisjointWires rCat) (hdisj : rTI.DisjointWires (rS.concat rCat hsc)) :
    ∃ R, LowerKraus (angleLoadP v beth hbI k s rTI rS rCat hsc hdisj).compile R ∧
      ∀ γ, localIdx (srL rS) γ = 0 →
        R *ᵥ ket γ = ket (QC14.AliasCircuitM.amFlip (srW hbI rTI rS rCat hsc hdisj) (sqTab beth bI k s) γ) := by
  obtain ⟨R, hR, h, -⟩ := TableLookupSteps.exists_lowerKraus_compileList v
    (QC14.PrunedLookup.lookupStepListP (spP N L bI beth) (spTab beth bI k s)
      (QC14.AliasCircuitM.amReg (srW hbI rTI rS rCat hsc hdisj)) (shLA rS))
  refine ⟨R, hR, fun γ hz ↦ ?_⟩
  have hrun := QC14.PrunedLookup.runList_lookupStepListP (spP N L bI beth) (spTab beth bI k s)
      (QC14.AliasCircuitM.amReg (srW hbI rTI rS rCat hsc hdisj)) (shLA rS)
      (shD hbI rTI rS rCat hsc hdisj) γ (shLA_zero rS γ hz)
  rw [spTab_extend] at hrun
  exact (h γ _ hrun).trans (congrArg ket (QC14.AliasCircuitM.amWrite _ (sqTab beth bI k s) γ))

theorem angleLoadP_count {Var : Type} (v : Var) (beth : ℕ) {N L bI : ℕ} (hbI : 1 ≤ bI)
    (k : Fin L → Fin N → ℤ) (s : Fin L → Bool) (rTI : QRegister (2 * N + bI) n)
    (rS : QRegister (selRScr N bI beth) n) (rCat : QRegister beth n)
    (hsc : rS.DisjointWires rCat) (hd : rTI.DisjointWires (rS.concat rCat hsc)) :
    (angleLoadP v beth hbI k s rTI rS rCat hsc hd).count PrimitiveGate.TOFF = 0 ∧
      (angleLoadP v beth hbI k s rTI rS rCat hsc hd).count PrimitiveGate.T ≤
        4 * QC14.PrunedLookup.prunedAnds (bI - 1) (min L (2 ^ (bI - 1))) := by
  classical
  exact ⟨QC14.PrunedLookup.lookupP_count_TOFF v (spP N L bI beth) (spTab beth bI k s)
      (QC14.AliasCircuitM.amReg (srW hbI rTI rS rCat hsc hd)) (shLA rS),
    QC14.PrunedLookup.lookupP_count_T v (spP N L bI beth) (spTab beth bI k s)
      (QC14.AliasCircuitM.amReg (srW hbI rTI rS rCat hsc hd)) (shLA rS)⟩

/-! ## SELECT -/

noncomputable def selectP {Var : Type} (v : Var) (beth : ℕ) {N L bI : ℕ} (hbI : 1 ≤ bI)
    (k : Fin L → Fin N → ℤ) (s : Fin L → Bool) (rTI : QRegister (2 * N + bI) n)
    (rS : QRegister (selRScr N bI beth) n) (rCat : QRegister beth n)
    (hsc : rS.DisjointWires rCat) (hdisj : rTI.DisjointWires (rS.concat rCat hsc)) :
    DynamicCircuit Var n := by
  exact if hN : 0 < N then
    .seq (angleLoadP v beth hbI k s rTI rS rCat hsc hdisj)
      (.seq (midH v beth hbI rTI (srQ rS) rCat (srHsc hsc) (srHdisj hdisj) hN)
        (srUnload v beth hbI k s rTI rS rCat hsc hdisj))
  else .circuit .identity

set_option maxHeartbeats 800000 in
theorem selectP_catKet {Var : Type} [DecidableEq Var] [NeZero (2 ^ n)] (v : Var) (beth : ℕ)
    (hb : 2 ≤ beth) {N L bI : ℕ} [NeZero N] (hbI : 1 ≤ bI) (k : Fin L → Fin N → ℤ)
    (s : Fin L → Bool) (h2L : 2 * L ≤ 2 ^ bI) (rTI : QRegister (2 * N + bI) n)
    (rS : QRegister (selRScr N bI beth) n) (rCat : QRegister beth n)
    (hsc : rS.DisjointWires rCat) (hdisj : rTI.DisjointWires (rS.concat rCat hsc)) :
    ∃ U : Unitary (2 ^ (2 * N + bI)),
      U.1 = selectOpL N L bI beth k s h2L ∧
      CatKet rTI rS rCat hsc (selectP v beth hbI k s rTI rS rCat hsc hdisj).compile U := by
  have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  refine ⟨⟨selectOpL N L bI beth k s h2L, selectOpL_mem N L bI beth k s h2L⟩, rfl, ?_⟩
  simp only [selectP, dif_pos hN, DynamicCircuit.compile_seq]
  obtain ⟨Rm, hRm, hkm⟩ := midH_cat v beth hb hbI hN rTI (srQ rS) rCat (srHsc hsc)
    (srHdisj hdisj)
  obtain ⟨R1, hR1, hk1⟩ := angleLoadP_kraus v beth hbI k s rTI rS rCat hsc hdisj
  obtain ⟨R3, hR3, hk3⟩ := srUnload_ket v beth hbI k s rTI rS rCat hsc hdisj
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

theorem selectP_count {Var : Type} (v : Var) (beth : ℕ) {N L bI : ℕ} [NeZero N] (hbI : 1 ≤ bI)
    (k : Fin L → Fin N → ℤ) (s : Fin L → Bool) (rTI : QRegister (2 * N + bI) n)
    (rS : QRegister (selRScr N bI beth) n) (rCat : QRegister beth n)
    (hsc : rS.DisjointWires rCat) (hdisj : rTI.DisjointWires (rS.concat rCat hsc)) :
    (selectP v beth hbI k s rTI rS rCat hsc hdisj).count PrimitiveGate.TOFF = 0 ∧
      (selectP v beth hbI k s rTI rS rCat hsc hdisj).count PrimitiveGate.T ≤
        rowTP N L bI beth := by
  have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  obtain ⟨a1, a2⟩ := angleLoadP_count v beth hbI k s rTI rS rCat hsc hdisj
  obtain ⟨b1, b2⟩ := lkMbuProg_count v (srP N bI beth) ((bI - 1) / 2) (Nat.div_le_self _ _)
    (srTab beth bI k s) (QC14.AliasCircuitM.amReg (srW hbI rTI rS rCat hsc hdisj)) (srL rS)
    (srHN2 N bI beth)
  have b1' : (srUnload v beth hbI k s rTI rS rCat hsc hdisj).count PrimitiveGate.TOFF = 0 := b1
  have b2' : (srUnload v beth hbI k s rTI rS rCat hsc hdisj).count PrimitiveGate.T ≤
      ssT (bI - 1) 1 ((bI - 1) / 2) := b2
  obtain ⟨w1, w2⟩ := spinSwap_count v hbI rTI (srQ rS) rCat (srHsc hsc) (srHdisj hdisj)
  obtain ⟨c1, c2⟩ := regCascadeS_count v beth (rTI.compose (sqSys0 N bI))
    (sqWords (sqRX (srQ rS))) (sqTA rTI (srQ rS) rCat (srHsc hsc) (srHdisj hdisj)) (sqRK (srQ rS))
    rCat (N - 1) (by omega)
  obtain ⟨d1, d2⟩ := regCascadeInvS_count v beth (rTI.compose (sqSys0 N bI))
    (sqWords (sqRX (srQ rS))) (sqTA rTI (srQ rS) rCat (srHsc hsc) (srHdisj hdisj)) (sqRK (srQ rS))
    rCat (N - 1) (by omega)
  obtain ⟨p1, p2, z1, z2, g1, g2⟩ := sqClifford_count hbI rTI (srQ rS)
  simp only [selectP, dif_pos hN, midH, DynamicCircuit.count]
  simp only [rowTP, angleTP]
  refine ⟨by omega, ?_⟩
  have e1 : 8 * (N - 1) * (beth - 1) = 8 * ((N - 1) * (beth - 1)) := by ring
  have e2 : 16 * (N - 1) * (beth - 1) = 16 * ((N - 1) * (beth - 1)) := by ring
  rw [e1] at c2 d2
  rw [e2]
  omega

end QC14.SelectP
