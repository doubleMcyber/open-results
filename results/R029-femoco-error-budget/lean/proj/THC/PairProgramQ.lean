/-
Copyright 2026 QC14 contributors. Licensed under the Apache License, Version 2.0.
-/
module

public import THC.AliasProgram
public import THC.SelectQ

/-!
# The pair program with the lookup SELECT (QC14, E1.3d)

`AliasProgram.pairProgramA` with both `selectL` calls of the pair SELECT replaced by
`SelectQ.selectQ` (same operator `selectOpL`, `T ≤ 16 (N − 1)(beth − 1) + 16 N + 8 · 2^bIC` each, P4.2).
Scratch `ancP + selQScr N bIC beth`: the PREPARE chain on the first `ancP` wires, the SELECT
scratch on the rest.
-/

@[expose] public section

namespace QC14.PairProgramQ

open QuantumComputation QuantumComputation.Specs Matrix Finset
open QuantumComputation.Specs.ArcsinImpl
open Operator QProg Function
open QC14.Catalytic QC14.GivensPlane QC14.RowProgram QC14.SelectRows QC14.SelectL QC14.BlockLCU QC14.WeightsC
open QC14.PairBlock QC14.PairPrep QC14.PairProgram QC14.AliasProgram QC14.SelectQ
open QC14 (blkA blkS blkSys prepU sA sA_le_gC)
open scoped Matrix

variable {n : ℕ}

/-! ## Register glue -/

/-- A scratch register whose wires are all wires of a larger one: `CatKet` transfers. -/
theorem pqCatKet_sub {Var : Type} [DecidableEq Var] {k m m' b : ℕ}
    {rT : QRegister k n} {rS : QRegister m n} {rS' : QRegister m' n} {rCat : QRegister b n}
    {hsc : rS.DisjointWires rCat} {hsc' : rS'.DisjointWires rCat} {P : QProg Var (2 ^ n)}
    {U : Unitary (2 ^ k)} (hw : ∀ i, ∃ j, rS i = rS' j)
    (h : CatKet rT rS rCat hsc P U) : CatKet rT rS' rCat hsc' P U := by
  refine catKet_mono_scratch (fun β h0 ↦ ?_) h
  have hz := eq_zero_of_localIdx_eq_zero _ β h0
  apply localIdx_eq_zero_of_forall
  intro i
  induction i using Fin.addCases with
  | left a =>
      rw [QRegister.concat_apply_left]
      obtain ⟨j, hj⟩ := hw a
      rw [hj]
      have := hz (Fin.castAdd b j)
      rwa [QRegister.concat_apply_left] at this
  | right c =>
      rw [QRegister.concat_apply_right]
      have := hz (Fin.natAdd m' c)
      rwa [QRegister.concat_apply_right] at this

/-- Disjointness transfers to a register whose wires are wires of the first. -/
theorem pqDisj_sub {k m m' : ℕ} {rS : QRegister m n} {rS' : QRegister m' n} {X : QRegister k n}
    (hw : ∀ i, ∃ j, rS i = rS' j) (h : rS'.DisjointWires X) : rS.DisjointWires X := by
  rw [QRegister.disjoint_iff] at h ⊢
  intro i j
  obtain ⟨i', hi'⟩ := hw i
  rw [hi']
  exact h i' j

theorem pqConcat_wires {a b c : ℕ} {r : QRegister a n} {s : QRegister b n} {t : QRegister c n}
    {h : r.DisjointWires s} (hr : ∀ i, ∃ j, r i = t j) (hs : ∀ i, ∃ j, s i = t j) :
    ∀ i, ∃ j, r.concat s h i = t j := by
  intro i
  induction i using Fin.addCases with
  | left x => rw [QRegister.concat_apply_left]; exact hr x
  | right x => rw [QRegister.concat_apply_right]; exact hs x

theorem pqSlice_wires {k : ℕ} (r : QRegister k n) (o w : ℕ) (h : o + w ≤ k) :
    ∀ i, ∃ j, r.slice o w h i = r j :=
  fun i ↦ ⟨_, QRegister.slice_apply r o w h i⟩

/-- `1 ≤ bIC` for `N ≠ 0`. -/
theorem pqBIC_pos {N M : ℕ} (hN : N ≠ 0) : 1 ≤ bIC N M := by
  have h := rows_le_bIC N M
  by_contra h0
  have h1 : bIC N M = 0 := by omega
  rw [h1] at h
  simp at h
  omega

/-! ## The pair SELECT -/

/-- `selectQ` on system ++ `A`, `SWAP(A, B) X_o`, `selectQ`, `Z_z`. -/
noncomputable def pairSelProgramQ {Var : Type} (v : Var) (beth : ℕ) {N M : ℕ} (D : CData N M)
    (hbI : 1 ≤ bIC N M) (rSI : QRegister (2 * N + bP N M) n)
    (rS : QRegister (selQScr N (bIC N M) beth) n) (rCat : QRegister beth n)
    (hsc : rS.DisjointWires rCat) (hdisj : rSI.DisjointWires (rS.concat rCat hsc)) :
    DynamicCircuit Var n :=
  .seq (selectQ v beth hbI (kAll D) (fun _ ↦ false) (rSI.compose (regSA N M)) rS rCat hsc
      (hdisj.compose_left _))
    (.seq (.circuit ((swapXLoc N M).onRegister (rSI.compose (idxReg N (bP N M)))))
      (.seq (selectQ v beth hbI (kAll D) (fun _ ↦ false) (rSI.compose (regSA N M)) rS rCat hsc
          (hdisj.compose_left _))
        (.circuit ((zLoc N M).onRegister (rSI.compose (idxReg N (bP N M)))))))

theorem pairSelQ_catKet {Var : Type} [DecidableEq Var] [NeZero (2 ^ n)] (v : Var) (beth : ℕ)
    (hb : 2 ≤ beth) {N M : ℕ} [NeZero N] (D : CData N M) (hbI : 1 ≤ bIC N M)
    (rSI : QRegister (2 * N + bP N M) n) (rS : QRegister (selQScr N (bIC N M) beth) n)
    (rCat : QRegister beth n) (hsc : rS.DisjointWires rCat)
    (hdisj : rSI.DisjointWires (rS.concat rCat hsc)) :
    ∃ S : Unitary (2 ^ (2 * N + bP N M)),
      S.1 = pairSelOp D beth ∧
      CatKet rSI rS rCat hsc (pairSelProgramQ v beth D hbI rSI rS rCat hsc hdisj).compile S := by
  have h2L : 2 * (N + M) ≤ 2 ^ bIC N M := by have := rows_le_bIC N M; omega
  obtain ⟨U, hUval, hSel⟩ := selectQ_catKet v beth hb hbI (kAll D) (fun _ ↦ false) h2L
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
  · simp only [pairSelProgramQ, DynamicCircuit.compile_seq, DynamicCircuit.compile_circuit]
    exact h

/-- Copies of the private counts in `PairProgram`. -/
theorem pqSwapLoc_count (N M : ℕ) (m : ℕ) (h : m ≤ bIC N M) :
    (swapLoc N M m h).count PrimitiveGate.TOFF = 0 ∧ (swapLoc N M m h).count PrimitiveGate.T = 0 := by
  induction m with
  | zero => simp [swapLoc]
  | succ m ih =>
    obtain ⟨h1, h2⟩ := ih (by omega)
    simp [swapLoc, h1, h2]

theorem pqSwapXLoc_count (N M : ℕ) :
    (swapXLoc N M).count PrimitiveGate.TOFF = 0 ∧ (swapXLoc N M).count PrimitiveGate.T = 0 := by
  obtain ⟨h1, h2⟩ := pqSwapLoc_count N M (bIC N M) le_rfl
  simp [swapXLoc, h1, h2]

theorem pqZLoc_count (N M : ℕ) :
    (zLoc N M).count PrimitiveGate.TOFF = 0 ∧ (zLoc N M).count PrimitiveGate.T = 0 := by
  simp [zLoc]

/-- Per pair SELECT: `2 (16 (N − 1)(beth − 1) + 16 N + 8 · 2^bIC)` (P4.2 signed kicks). -/
abbrev selTQ (N M beth : ℕ) : ℕ := 2 * (16 * (N - 1) * (beth - 1) + 16 * N + 8 * 2 ^ bIC N M)

theorem pairSelQ_count {Var : Type} (v : Var) (beth : ℕ) {N M : ℕ} [NeZero N] (D : CData N M)
    (hbI : 1 ≤ bIC N M) (rSI : QRegister (2 * N + bP N M) n)
    (rS : QRegister (selQScr N (bIC N M) beth) n) (rCat : QRegister beth n)
    (hsc : rS.DisjointWires rCat) (hdisj : rSI.DisjointWires (rS.concat rCat hsc)) :
    (pairSelProgramQ v beth D hbI rSI rS rCat hsc hdisj).count PrimitiveGate.TOFF = 0 ∧
      (pairSelProgramQ v beth D hbI rSI rS rCat hsc hdisj).count PrimitiveGate.T ≤
        selTQ N M beth := by
  have hs := selectQ_count v beth hbI (kAll D) (fun _ ↦ false) (rSI.compose (regSA N M)) rS rCat
    hsc (hdisj.compose_left _)
  obtain ⟨hx1, hx2⟩ := pqSwapXLoc_count N M
  obtain ⟨hz1, hz2⟩ := pqZLoc_count N M
  simp only [pairSelProgramQ, DynamicCircuit.count, Circuit.count_onRegister, selTQ]
  omega

/-! ## The whole program -/

/-- Scratch: the PREPARE chain, then the SELECT scratch. -/
abbrev scratchQ (N M aleph beth : ℕ) : ℕ := ancP N M aleph + selQScr N (bIC N M) beth

theorem pqAnc_le (N M aleph beth : ℕ) : 0 + ancP N M aleph ≤ scratchQ N M aleph beth := by
  unfold scratchQ; omega

/-- Disjointness facts of the SELECT call, from those of the whole program. -/
theorem pqSel_disj {N M aleph beth : ℕ}
    (rData : QRegister (2 * N + (bP N M + gP N M aleph)) n)
    (rS : QRegister (scratchQ N M aleph beth) n) (rCat : QRegister beth n)
    (hsc : rS.DisjointWires rCat) (hdisj : rData.DisjointWires (rS.concat rCat hsc)) :
    ∃ hsc' : (rS.slice (ancP N M aleph) (selQScr N (bIC N M) beth) le_rfl).DisjointWires rCat,
      (rData.compose (blkS (2 * N) (bP N M) (gP N M aleph))).DisjointWires
        ((rS.slice (ancP N M aleph) (selQScr N (bIC N M) beth) le_rfl).concat rCat hsc') := by
  refine ⟨pqDisj_sub (pqSlice_wires rS _ _ _) hsc, ?_⟩
  apply QRegister.DisjointWires.compose_left
  have hr : ∀ i, ∃ j, rS.slice (ancP N M aleph) (selQScr N (bIC N M) beth) le_rfl i =
      (rS.concat rCat hsc) j :=
    fun i ↦ ⟨Fin.castAdd beth ⟨ancP N M aleph + i.val, by unfold scratchQ; omega⟩,
      by rw [QRegister.concat_apply_left]; rfl⟩
  have hs : ∀ i, ∃ j, rCat i = (rS.concat rCat hsc) j :=
    fun i ↦ ⟨Fin.natAdd (scratchQ N M aleph beth) i, by rw [QRegister.concat_apply_right]⟩
  exact QRegister.disjoint_comm.mp
    (pqDisj_sub (pqConcat_wires hr hs) (QRegister.disjoint_comm.mp hdisj))

/-- `PREPARE; SELECT; PREPARE†` with the lookup SELECT. -/
noncomputable def pairProgramQ {Var : Type} (v : Var) (beth : ℕ) {N M : ℕ}
    (thc : THCFactorization N M) (D : CData N M) (aleph : ℕ) (hbI : 1 ≤ bIC N M)
    (rData : QRegister (2 * N + (bP N M + gP N M aleph)) n)
    (rS : QRegister (scratchQ N M aleph beth) n) (rCat : QRegister beth n)
    (hsc : rS.DisjointWires rCat) (hdisj : rData.DisjointWires (rS.concat rCat hsc)) :
    DynamicCircuit Var n :=
  have hd : ∀ i j, rData i ≠ rS.slice 0 (ancP N M aleph) (pqAnc_le N M aleph beth) j :=
    fun i _ ↦ QRegister.disjoint_iff.1 (disjoint_cat rData rS rCat hsc hdisj).2 i _
  .seq (.circuit (pairPrepA thc D aleph rData _ hd))
    (.seq (pairSelProgramQ v beth D hbI (rData.compose (blkS (2 * N) (bP N M) (gP N M aleph)))
        (rS.slice (ancP N M aleph) (selQScr N (bIC N M) beth) le_rfl) rCat
        (pqSel_disj rData rS rCat hsc hdisj).1 (pqSel_disj rData rS rCat hsc hdisj).2)
      (.circuit (pairPrepA thc D aleph rData _ hd).inverse))

theorem pair_catKetQ {Var : Type} [DecidableEq Var] [NeZero (2 ^ n)] (v : Var) (beth : ℕ)
    (hb : 2 ≤ beth) {N M : ℕ} [NeZero N] (thc : THCFactorization N M) (D : CData N M)
    (aleph : ℕ) (hbI : 1 ≤ bIC N M) (rData : QRegister (2 * N + (bP N M + gP N M aleph)) n)
    (rS : QRegister (scratchQ N M aleph beth) n) (rCat : QRegister beth n)
    (hsc : rS.DisjointWires rCat) (hdisj : rData.DisjointWires (rS.concat rCat hsc)) :
    ∃ S : Unitary (2 ^ (2 * N + bP N M)),
      S.1 = pairSelOp D beth ∧
      CatKet rData rS rCat hsc
        (pairProgramQ v beth thc D aleph hbI rData rS rCat hsc hdisj).compile
        (lcuQ N (bP N M) (gP N M aleph) (pairPrepU thc D aleph) S) := by
  have hd : ∀ i j, rData i ≠ rS.slice 0 (ancP N M aleph) (pqAnc_le N M aleph beth) j :=
    fun i _ ↦ QRegister.disjoint_iff.1 (disjoint_cat rData rS rCat hsc hdisj).2 i _
  obtain ⟨hsc', hdisj'⟩ := pqSel_disj rData rS rCat hsc hdisj
  obtain ⟨S, hSval, hSel⟩ := pairSelQ_catKet v beth hb D hbI
    (rData.compose (blkS (2 * N) (bP N M) (gP N M aleph)))
    (rS.slice (ancP N M aleph) (selQScr N (bIC N M) beth) le_rfl) rCat hsc' hdisj'
  have hSel2 := CatKet.compose (blkS (2 * N) (bP N M) (gP N M aleph)) hSel
  have hSel3 : CatKet rData rS rCat hsc _ _ := pqCatKet_sub (pqSlice_wires rS _ _ _) hSel2
  have hz : ∀ β, localIdx rS β = 0 →
      localIdx (rS.slice 0 (ancP N M aleph) (pqAnc_le N M aleph beth)) β = 0 := by
    intro β h0
    apply localIdx_eq_zero_of_forall
    intro i
    rw [QRegister.slice_apply]
    exact eq_zero_of_localIdx_eq_zero _ β h0 _
  have hPrep := catKet_circuit_ket (Var := Var) rData rS rCat hsc
    (pairPrepA thc D aleph rData _ hd)
    ((blkA (2 * N) (bP N M) (gP N M aleph)).embedUnitary (pairPrepU thc D aleph))
    (fun β h0 ↦ pairPrepA_ket thc D aleph rData _ hd β (hz β h0))
  have hInvK := catKet_circuit_ket (Var := Var) rData rS rCat hsc
    (pairPrepA thc D aleph rData _ hd).inverse
    (star ((blkA (2 * N) (bP N M) (gP N M aleph)).embedUnitary (pairPrepU thc D aleph)))
    (fun β h0 ↦ pairPrepAinv_ket thc D aleph rData _ hd β (hz β h0))
  refine ⟨S, hSval, ?_⟩
  unfold lcuQ
  simp only [pairProgramQ, DynamicCircuit.compile_seq]
  exact CatKet.seq hdisj hPrep (CatKet.seq hdisj hSel3 hInvK)

theorem pair_countQ {Var : Type} (v : Var) (beth : ℕ) {N M : ℕ} [NeZero N]
    (thc : THCFactorization N M) (D : CData N M) (aleph : ℕ) (hbI : 1 ≤ bIC N M)
    (rData : QRegister (2 * N + (bP N M + gP N M aleph)) n)
    (rS : QRegister (scratchQ N M aleph beth) n) (rCat : QRegister beth n)
    (hsc : rS.DisjointWires rCat) (hdisj : rData.DisjointWires (rS.concat rCat hsc)) :
    (pairProgramQ v beth thc D aleph hbI rData rS rCat hsc hdisj).count PrimitiveGate.TOFF = 0 ∧
      (pairProgramQ v beth thc D aleph hbI rData rS rCat hsc hdisj).count PrimitiveGate.T ≤
        2 * prepTA N M aleph + selTQ N M beth := by
  have hd : ∀ i j, rData i ≠ rS.slice 0 (ancP N M aleph) (pqAnc_le N M aleph beth) j :=
    fun i _ ↦ QRegister.disjoint_iff.1 (disjoint_cat rData rS rCat hsc hdisj).2 i _
  have hp := pairPrepA_count thc D aleph rData _ hd
  have hs := pairSelQ_count v beth D hbI (rData.compose (blkS (2 * N) (bP N M) (gP N M aleph)))
    (rS.slice (ancP N M aleph) (selQScr N (bIC N M) beth) le_rfl) rCat
    (pqSel_disj rData rS rCat hsc hdisj).1 (pqSel_disj rData rS rCat hsc hdisj).2
  have hiT : ∀ c : Circuit n, c.inverse.count PrimitiveGate.T = c.count PrimitiveGate.T :=
    fun c ↦ Circuit.count_inverse_of_ne _ (by simp) (by simp) c
  have hiO : ∀ c : Circuit n, c.inverse.count PrimitiveGate.TOFF = c.count PrimitiveGate.TOFF :=
    fun c ↦ Circuit.count_inverse_of_ne _ (by simp) (by simp) c
  simp only [pairProgramQ, DynamicCircuit.count, hiT, hiO]
  omega

end QC14.PairProgramQ
