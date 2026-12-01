/-
Copyright 2026 QC14 contributors. Licensed under the Apache License, Version 2.0.
-/
module

public import THC.PairProgramX
public import THC.SelectU

/-! P4.8b pair program: P4.8's `pairProgramX` with the row SELECT `SelectU.selectU` (measured
angle unload by the one-pass phase leaf) in place of `selectP`. The PREP legs are P4.8's
(`prepLegW`, `PairProgramX.invLegX`). Lead-written copies of `PairProgramP` (pair SELECT) and
`PairProgramX` (pair program). -/

@[expose] public section

namespace QC14.PairProgramU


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

variable {N M a beth n : ℕ}

def pairTU (N M a beth : ℕ) : ℕ := aliasTX N M a + 16 * bIC N M + selTU N M beth

noncomputable def pairSelProgramU {Var : Type} (v : Var) (beth : ℕ) {N M : ℕ} (D : CData N M)
    (hbI : 1 ≤ bIC N M) (rSI : QRegister (2 * N + bP N M) n)
    (rS : QRegister (selRScr N (bIC N M) beth) n) (rCat : QRegister beth n)
    (hsc : rS.DisjointWires rCat) (hdisj : rSI.DisjointWires (rS.concat rCat hsc)) :
    DynamicCircuit Var n := by
  exact .seq (selectU v beth hbI (kAll D) (fun _ ↦ false) (rSI.compose (regSA N M)) rS rCat hsc
      (hdisj.compose_left _))
    (.seq (.circuit ((swapXLoc N M).onRegister (rSI.compose (idxReg N (bP N M)))))
      (.seq (selectU v beth hbI (kAll D) (fun _ ↦ false) (rSI.compose (regSA N M)) rS rCat hsc
          (hdisj.compose_left _))
        (.circuit ((zLoc N M).onRegister (rSI.compose (idxReg N (bP N M)))))))

theorem pairSelU_catKet {Var : Type} [DecidableEq Var] [NeZero (2 ^ n)] (v : Var) (beth : ℕ)
    (hb : 2 ≤ beth) {N M : ℕ} [NeZero N] (D : CData N M) (hbI : 1 ≤ bIC N M)
    (rSI : QRegister (2 * N + bP N M) n) (rS : QRegister (selRScr N (bIC N M) beth) n)
    (rCat : QRegister beth n) (hsc : rS.DisjointWires rCat)
    (hdisj : rSI.DisjointWires (rS.concat rCat hsc)) :
    ∃ S : Unitary (2 ^ (2 * N + bP N M)),
      S.1 = pairSelOp D beth ∧
      CatKet rSI rS rCat hsc (pairSelProgramU v beth D hbI rSI rS rCat hsc hdisj).compile S := by
  have h2L : 2 * (N + M) ≤ 2 ^ bIC N M := by have := rows_le_bIC N M; omega
  obtain ⟨U, hUval, hSel⟩ := selectU_catKet v beth hb hbI (kAll D) (fun _ ↦ false) h2L
    (rSI.compose (regSA N M)) rS rCat hsc (hdisj.compose_left _)
  have hS1 := CatKet.compose (outer := rSI) (regSA N M) hSel
  have hX := CatKet.compose (outer := rSI) (idxReg N (bP N M))
    (CatKet.circuit (Var := Var) (rSI.compose (idxReg N (bP N M))) rS rCat hsc (swapXLoc N M))
  have hZ := CatKet.compose (outer := rSI) (idxReg N (bP N M))
    (CatKet.circuit (Var := Var) (rSI.compose (idxReg N (bP N M))) rS rCat hsc (zLoc N M))
  have h := CatKet.seq hdisj hS1 (CatKet.seq hdisj hX (CatKet.seq hdisj hS1 hZ))
  refine ⟨(idxReg N (bP N M)).embedUnitary (zLoc N M).eval * (regSA N M).embedUnitary U *
    (idxReg N (bP N M)).embedUnitary (swapXLoc N M).eval * (regSA N M).embedUnitary U, ?_, ?_⟩
  · rw [pairSelOp_factor]
    change ((idxReg N (bP N M)).embedUnitary (zLoc N M).eval).1 *
      ((regSA N M).embedUnitary U).1 * ((idxReg N (bP N M)).embedUnitary (swapXLoc N M).eval).1 *
      ((regSA N M).embedUnitary U).1 = _
    simp only [QRegister.embedUnitary_val]
    rw [swapXLoc_eval, zLoc_eval, hUval]
    simp only [selA]
  · simp only [pairSelProgramU, DynamicCircuit.compile_seq, DynamicCircuit.compile_circuit]
    exact h

theorem pairSelU_count {Var : Type} (v : Var) (beth : ℕ) {N M : ℕ} [NeZero N] (D : CData N M)
    (hbI : 1 ≤ bIC N M) (rSI : QRegister (2 * N + bP N M) n)
    (rS : QRegister (selRScr N (bIC N M) beth) n) (rCat : QRegister beth n)
    (hsc : rS.DisjointWires rCat) (hdisj : rSI.DisjointWires (rS.concat rCat hsc)) :
    (pairSelProgramU v beth D hbI rSI rS rCat hsc hdisj).count PrimitiveGate.TOFF = 0 ∧
      (pairSelProgramU v beth D hbI rSI rS rCat hsc hdisj).count PrimitiveGate.T ≤
        selTU N M beth := by
  have hs := selectU_count v beth hbI (kAll D) (fun _ ↦ false) (rSI.compose (regSA N M)) rS rCat
    hsc (hdisj.compose_left _)
  obtain ⟨hx1, hx2⟩ := pqSwapXLoc_count N M
  obtain ⟨hz1, hz2⟩ := pqZLoc_count N M
  simp only [pairSelProgramU, DynamicCircuit.count, Circuit.count_onRegister, selTU]
  omega

noncomputable def pairProgramU {Var : Type} [NeZero N] (v : Var) (beth : ℕ)
    (thc : THCFactorization N M) (D : CData N M) (a : ℕ) (hbI : 1 ≤ bIC N M)
    (d : DataS N M a n) (r : WorkW N M a beth n) (c : QRegister beth n)
    (hsc : r.DisjointWires c) (hd : d.DisjointWires (r.concat c hsc)) : DynamicCircuit Var n :=
  let dr := fun i j ↦ (disjoint_cat d r c hsc hd).2.ne i j
  let sep := selDisjW d r c hsc hd
  .seq (prepLegW thc D d r dr v false)
    (.seq (pairSelProgramU v beth D hbI (d.compose (blkS (2*N) (bP N M) (gP N M a)))
      (selSliceS (baseW r)) c sep.1 sep.2) (invLegX thc D d r dr v))

theorem pair_catKetU {Var : Type} [DecidableEq Var] [NeZero (2 ^ n)] (v : Var)
    (beth : ℕ) (hb : 2 ≤ beth) [NeZero N] (thc : THCFactorization N M) (D : CData N M)
    (a : ℕ) (hbI : 1 ≤ bIC N M) (d : DataS N M a n) (r : WorkW N M a beth n)
    (c : QRegister beth n) (hsc : r.DisjointWires c) (hd : d.DisjointWires (r.concat c hsc)) :
    ∃ S : Unitary (2 ^ (2*N + bP N M)), S.1 = pairSelOp D beth ∧
      CatKet d r c hsc (pairProgramU v beth thc D a hbI d r c hsc hd).compile
        (lcuQ N (bP N M) (gP N M a) (orientedPrep (spatialF thc D a)) S) := by
  have hdR : ∀ i j, d i ≠ r j := fun i j ↦ (disjoint_cat d r c hsc hd).2.ne i j
  obtain ⟨hsc', hdisj'⟩ := selDisjW d r c hsc hd
  obtain ⟨S, hSval, hSel⟩ := pairSelU_catKet v beth hb D hbI
    (d.compose (blkS (2 * N) (bP N M) (gP N M a))) (selSliceS (baseW r)) c hsc' hdisj'
  obtain ⟨RS, hRS, hkS⟩ := selLiveW thc D d r hdR c hsc hd hsc' S (CatKet.compose _ hSel)
  obtain ⟨RP, _RI0, hRP, _hRI0, hk⟩ := prepLegW_kraus thc D d r hdR v
  obtain ⟨RI, hRI, hkI⟩ := invLegX_kraus thc D d r hdR v
  refine ⟨S, hSval, ?_⟩
  unfold lcuQ CatKet
  simp only [pairProgramU, DynamicCircuit.compile_seq]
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

theorem pair_countU {Var : Type} (v : Var) (beth : ℕ) [NeZero N]
    (thc : THCFactorization N M) (D : CData N M) (a : ℕ) (hbI : 1 ≤ bIC N M)
    (d : DataS N M a n) (r : WorkW N M a beth n) (c : QRegister beth n)
    (hsc : r.DisjointWires c) (hd : d.DisjointWires (r.concat c hsc)) :
    let P := pairProgramU v beth thc D a hbI d r c hsc hd
    P.count PrimitiveGate.TOFF = 0 ∧ P.count PrimitiveGate.T ≤ pairTU N M a beth := by
  have dr : ∀ i j, d i ≠ r j := fun i j ↦ (disjoint_cat d r c hsc hd).2.ne i j
  have hp := prepLegW_count thc D d r dr v false
  have hi := invLegX_count thc D d r dr v
  have hs := pairSelU_count v beth D hbI (d.compose (blkS (2*N) (bP N M) (gP N M a)))
    (selSliceS (baseW r)) c (selDisjW d r c hsc hd).1 (selDisjW d r c hsc hd).2
  simp only [Bool.false_eq_true, ↓reduceIte] at hp
  simp only [pairProgramU, DynamicCircuit.count, pairTU, aliasTX]
  constructor <;> omega


end QC14.PairProgramU
