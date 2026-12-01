/-
Copyright 2026 QC14 contributors. Licensed under the Apache License, Version 2.0.
-/
module

public import THC.PairProgramS
public import THC.SelectH

/-! P4.6 pair program (skeleton 2026-11-26). FROZEN: `selTH`, `pairTH`, the signatures of `pairSelProgramH`
and `pairProgramH` (bodies worker-defined), the statements of `pairSelH_catKet`, `pairSelH_count`, `pair_catKetH`,
`pair_countH`. `pairProgramH` is `pairProgramS` with `pairSelProgramH` in place of `pairSelProgramR`; reuse the
PREP legs of `PairProgramS` (`psFwd`, `psInv`, `psSelX`, ...). New helpers prefixed `ph`, never `private`. -/

@[expose] public section

namespace QC14.PairProgramH

open QuantumComputation QuantumComputation.Specs Matrix Finset
open QuantumComputation.Specs.ArcsinImpl
open Operator QProg Function
open QC14.Catalytic QC14.GivensPlane QC14.RowProgram QC14.SelectRows QC14.SelectL QC14.BlockLCU QC14.WeightsC
open QC14.PairBlock QC14.PairPrep QC14.PairProgram QC14.AliasProgram QC14.SelectQ QC14.SelectR
open QC14.PairProgramQ QC14.PairProgramS QC14.SpatialAlias QC14.AliasCircuitS QC14.SelectH
open QC14.PairProgramM QC14.AliasCircuitM
open QC14 (blkA blkS blkSys prepU sA sA_le_gC)
open scoped Matrix

variable {n N M a beth : ℕ}

def selTH (N M b : ℕ) : ℕ := 2 * rowT N (bIC N M) b

def pairTH (N M a b : ℕ) : ℕ := aliasTS N M a + 16 * bIC N M + selTH N M b

noncomputable def pairSelProgramH {Var : Type} (v : Var) (beth : ℕ) {N M : ℕ} (D : CData N M)
    (hbI : 1 ≤ bIC N M) (rSI : QRegister (2 * N + bP N M) n)
    (rS : QRegister (selRScr N (bIC N M) beth) n) (rCat : QRegister beth n)
    (hsc : rS.DisjointWires rCat) (hdisj : rSI.DisjointWires (rS.concat rCat hsc)) :
    DynamicCircuit Var n := by
  exact .seq (selectH v beth hbI (kAll D) (fun _ ↦ false) (rSI.compose (regSA N M)) rS rCat hsc
      (hdisj.compose_left _))
    (.seq (.circuit ((swapXLoc N M).onRegister (rSI.compose (idxReg N (bP N M)))))
      (.seq (selectH v beth hbI (kAll D) (fun _ ↦ false) (rSI.compose (regSA N M)) rS rCat hsc
          (hdisj.compose_left _))
        (.circuit ((zLoc N M).onRegister (rSI.compose (idxReg N (bP N M)))))))

theorem pairSelH_catKet {Var : Type} [DecidableEq Var] [NeZero (2 ^ n)] (v : Var) (beth : ℕ)
    (hb : 2 ≤ beth) {N M : ℕ} [NeZero N] (D : CData N M) (hbI : 1 ≤ bIC N M)
    (rSI : QRegister (2 * N + bP N M) n) (rS : QRegister (selRScr N (bIC N M) beth) n)
    (rCat : QRegister beth n) (hsc : rS.DisjointWires rCat)
    (hdisj : rSI.DisjointWires (rS.concat rCat hsc)) :
    ∃ S : Unitary (2 ^ (2 * N + bP N M)),
      S.1 = pairSelOp D beth ∧
      CatKet rSI rS rCat hsc (pairSelProgramH v beth D hbI rSI rS rCat hsc hdisj).compile S := by
  have h2L : 2 * (N + M) ≤ 2 ^ bIC N M := by have := rows_le_bIC N M; omega
  obtain ⟨U, hUval, hSel⟩ := selectH_catKet v beth hb hbI (kAll D) (fun _ ↦ false) h2L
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
  · simp only [pairSelProgramH, DynamicCircuit.compile_seq, DynamicCircuit.compile_circuit]
    exact h

theorem pairSelH_count {Var : Type} (v : Var) (beth : ℕ) {N M : ℕ} [NeZero N] (D : CData N M)
    (hbI : 1 ≤ bIC N M) (rSI : QRegister (2 * N + bP N M) n)
    (rS : QRegister (selRScr N (bIC N M) beth) n) (rCat : QRegister beth n)
    (hsc : rS.DisjointWires rCat) (hdisj : rSI.DisjointWires (rS.concat rCat hsc)) :
    (pairSelProgramH v beth D hbI rSI rS rCat hsc hdisj).count PrimitiveGate.TOFF = 0 ∧
      (pairSelProgramH v beth D hbI rSI rS rCat hsc hdisj).count PrimitiveGate.T ≤
        selTH N M beth := by
  have hs := selectH_count v beth hbI (kAll D) (fun _ ↦ false) (rSI.compose (regSA N M)) rS rCat
    hsc (hdisj.compose_left _)
  obtain ⟨hx1, hx2⟩ := pqSwapXLoc_count N M
  obtain ⟨hz1, hz2⟩ := pqZLoc_count N M
  simp only [pairSelProgramH, DynamicCircuit.count, Circuit.count_onRegister, selTH]
  omega

noncomputable def pairProgramH {Var : Type} [NeZero N] (v : Var) (beth : ℕ)
    (thc : THCFactorization N M) (D : CData N M) (a : ℕ) (hbI : 1 ≤ bIC N M)
    (d : DataS N M a n) (r : WorkS N M a beth n) (c : QRegister beth n)
    (hsc : r.DisjointWires c) (hd : d.DisjointWires (r.concat c hsc)) : DynamicCircuit Var n := by
  let dr := fun i j ↦ (disj_of_concat_left hd).ne i j
  let sep := selDisjS d r c hsc hd
  exact .seq (prepLegS v false thc D d r dr)
    (.seq (pairSelProgramH v beth D hbI (d.compose (blkS (2*N) (bP N M) (gP N M a)))
        (selSliceS r) c sep.1 sep.2)
      (prepLegS v true thc D d r dr))

theorem pair_catKetH {Var : Type} [DecidableEq Var] [NeZero (2 ^ n)] (v : Var)
    (beth : ℕ) (hb : 2 ≤ beth) [NeZero N] (thc : THCFactorization N M) (D : CData N M)
    (a : ℕ) (hbI : 1 ≤ bIC N M) (d : DataS N M a n) (r : WorkS N M a beth n)
    (c : QRegister beth n) (hsc : r.DisjointWires c) (hd : d.DisjointWires (r.concat c hsc)) :
    ∃ S : Unitary (2 ^ (2*N + bP N M)), S.1 = pairSelOp D beth ∧
      CatKet d r c hsc (pairProgramH v beth thc D a hbI d r c hsc hd).compile
        (lcuQ N (bP N M) (gP N M a) (orientedPrep (spatialF thc D a)) S) := by
  have hdR : ∀ i j, d i ≠ r j := fun i j ↦ (disj_of_concat_left hd).ne i j
  obtain ⟨hsc', hdisj'⟩ := selDisjS d r c hsc hd
  obtain ⟨S, hSval, hSel⟩ := pairSelH_catKet v beth hb D hbI
    (d.compose (blkS (2 * N) (bP N M) (gP N M a))) (selSliceS r) c hsc' hdisj'
  obtain ⟨RS, hRS, hkS⟩ := psSelX thc D d r hdR c hsc hd hsc' S (CatKet.compose _ hSel)
  obtain ⟨RP, RI, hRP, hRI, hk⟩ := prepLegS_kraus v thc D d r hdR
  refine ⟨S, hSval, ?_⟩
  unfold lcuQ CatKet
  simp only [pairProgramH, DynamicCircuit.compile_seq]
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

theorem pair_countH {Var : Type} (v : Var) (beth : ℕ) [NeZero N]
    (thc : THCFactorization N M) (D : CData N M) (a : ℕ) (hbI : 1 ≤ bIC N M)
    (d : DataS N M a n) (r : WorkS N M a beth n) (c : QRegister beth n)
    (hsc : r.DisjointWires c) (hd : d.DisjointWires (r.concat c hsc)) :
    let P := pairProgramH v beth thc D a hbI d r c hsc hd
    P.count PrimitiveGate.TOFF = 0 ∧ P.count PrimitiveGate.T ≤ pairTH N M a beth := by
  have hp := psFwd_count v thc D d r (fun i j ↦ (disj_of_concat_left hd).ne i j)
  have hi := psInv_count v thc D d r (fun i j ↦ (disj_of_concat_left hd).ne i j)
  have hs := pairSelH_count v beth D hbI (d.compose (blkS (2*N) (bP N M) (gP N M a)))
    (selSliceS r) c (selDisjS d r c hsc hd).1 (selDisjS d r c hsc hd).2
  simp only [pairProgramH, DynamicCircuit.count, pairTH, aliasTS]
  constructor <;> omega

end QC14.PairProgramH
