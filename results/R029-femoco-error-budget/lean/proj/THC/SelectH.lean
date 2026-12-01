/-
Copyright 2026 QC14 contributors. Licensed under the Apache License, Version 2.0.
-/
module

public import THC.SelectR

/-! P4.6 SELECT (skeleton 2026-11-26, design `workers_codex/cx_p46/DESIGN.md`): forward angle load by the owner's direct unary
lookup (`TableLookupImpl.lookupStepList`) and the four spin-exchange layers by measured Fredkins (`cswapSteps`).
FROZEN (statement or definition text before `:=` kept exactly): `angleT`, `rowT`, the signature of `selectH`
(body worker-defined), the statements of `selectH_catKet` and `selectH_count`. Worker-defined or free to change:
`angleLoad`, `angleLoad_kraus`, `angleLoad_count`, `spinSwap`, `spinSwap_count`, `spinSwap_kraus`, `midH`, `midH_cat`
(suggested route, not frozen); new helpers are prefixed `sh`, never `private`. -/

@[expose] public section

namespace QC14.SelectH

open QuantumComputation QuantumComputation.Specs Matrix Finset
open QuantumComputation.Specs.ArcsinImpl
open QuantumComputation.Specs.SelectSwapImpl (ssT)
open Operator QProg Function
open QC14.Catalytic QC14.GivensPlane QC14.SpinBlock QC14.RowProgram QC14.SelectRows
open QC14.SelectL QC14.RegCascade QC14.RegKickS QC14.SelectQ QC14.SelectR
open QC14.LookupKraus
open scoped Matrix

variable {n : ℕ}

def angleT (bI : ℕ) : ℕ :=
  let m := bI - 1
  4 * (2 ^ m - 1) + ssT m 1 (m / 2)

def rowT (N bI beth : ℕ) : ℕ :=
  16 * (N - 1) * (beth - 1) + 8 * N + angleT bI

/-! ## The direct angle load -/

/-- The first `bI − 1` wires of the lookup ancilla: the unary-iteration AND ladder. -/
theorem shLA_le (N bI beth : ℕ) : 0 + (bI - 1) ≤ selLkScr N bI beth := by
  unfold selLkScr
  have : 0 < 2 ^ ((bI - 1) / 2) := by positivity
  omega

def shLA {N bI beth : ℕ} (rS : QRegister (selRScr N bI beth) n) : QRegister (bI - 1) n :=
  (srL rS).slice 0 (bI - 1) (shLA_le N bI beth)

theorem shLA_apply {N bI beth : ℕ} (rS : QRegister (selRScr N bI beth) n) (c : Fin (bI - 1)) :
    shLA rS c = srL rS ⟨c.val, by have := shLA_le N bI beth; omega⟩ := by
  rw [shLA, QRegister.slice_apply]; congr 1; exact Fin.ext (Nat.zero_add _)

theorem shLA_zero {N bI beth : ℕ} (rS : QRegister (selRScr N bI beth) n) (γ : BitAssignment n)
    (hz : localIdx (srL rS) γ = 0) : localIdx (shLA rS) γ = 0 :=
  localIdx_eq_zero_of_forall _ _ fun c ↦ by
    rw [shLA_apply]; exact eq_zero_of_localIdx_eq_zero _ γ hz _

theorem shD {N bI beth : ℕ} (hbI : 1 ≤ bI) (rTI : QRegister (2 * N + bI) n)
    (rS : QRegister (selRScr N bI beth) n) (rCat : QRegister beth n)
    (hsc : rS.DisjointWires rCat) (hdisj : rTI.DisjointWires (rS.concat rCat hsc)) :
    (QC14.AliasCircuitM.amReg (srW hbI rTI rS rCat hsc hdisj)).DisjointWires (shLA rS) :=
  (srD hbI rTI rS rCat hsc hdisj).compose_right _

/-- The owner's direct unary lookup, XORing `sqTab` into the angle word. -/
noncomputable def angleLoad {Var : Type} (v : Var) (beth : ℕ) {N L bI : ℕ} (hbI : 1 ≤ bI)
    (k : Fin L → Fin N → ℤ) (s : Fin L → Bool) (rTI : QRegister (2 * N + bI) n)
    (rS : QRegister (selRScr N bI beth) n) (rCat : QRegister beth n)
    (hsc : rS.DisjointWires rCat) (hdisj : rTI.DisjointWires (rS.concat rCat hsc)) :
    DynamicCircuit Var n :=
  TableLookupSteps.compileList v (TableLookupImpl.lookupStepList (srP N bI beth) (srTab beth bI k s)
    (QC14.AliasCircuitM.amReg (srW hbI rTI rS rCat hsc hdisj)) (shLA rS))

theorem angleLoad_kraus {Var : Type} [DecidableEq Var] [NeZero (2 ^ n)] (v : Var) (beth : ℕ)
    {N L bI : ℕ} (hbI : 1 ≤ bI)
    (k : Fin L → Fin N → ℤ) (s : Fin L → Bool) (rTI : QRegister (2 * N + bI) n)
    (rS : QRegister (selRScr N bI beth) n) (rCat : QRegister beth n)
    (hsc : rS.DisjointWires rCat) (hdisj : rTI.DisjointWires (rS.concat rCat hsc)) :
    ∃ R, LowerKraus (angleLoad v beth hbI k s rTI rS rCat hsc hdisj).compile R ∧
      ∀ γ, localIdx (srL rS) γ = 0 →
        R *ᵥ ket γ = ket (QC14.AliasCircuitM.amFlip (srW hbI rTI rS rCat hsc hdisj) (sqTab beth bI k s) γ) := by
  obtain ⟨R, hR, h, -⟩ := TableLookupSteps.exists_lowerKraus_compileList v
    (TableLookupImpl.lookupStepList (srP N bI beth) (srTab beth bI k s)
      (QC14.AliasCircuitM.amReg (srW hbI rTI rS rCat hsc hdisj)) (shLA rS))
  refine ⟨R, hR, fun γ hz ↦ ?_⟩
  exact (h γ _ (TableLookupImpl.runList_lookupStepList (srP N bI beth) (srTab beth bI k s)
      (QC14.AliasCircuitM.amReg (srW hbI rTI rS rCat hsc hdisj)) (shLA rS)
      (shD hbI rTI rS rCat hsc hdisj) γ (shLA_zero rS γ hz))).trans
    (congrArg ket (QC14.AliasCircuitM.amWrite _ (sqTab beth bI k s) γ))

theorem angleLoad_count {Var : Type} (v : Var) (beth : ℕ) {N L bI : ℕ} (hbI : 1 ≤ bI)
    (k : Fin L → Fin N → ℤ) (s : Fin L → Bool) (rTI : QRegister (2 * N + bI) n)
    (rS : QRegister (selRScr N bI beth) n) (rCat : QRegister beth n)
    (hsc : rS.DisjointWires rCat) (hd : rTI.DisjointWires (rS.concat rCat hsc)) :
    (angleLoad v beth hbI k s rTI rS rCat hsc hd).count PrimitiveGate.TOFF = 0 ∧
      (angleLoad v beth hbI k s rTI rS rCat hsc hd).count PrimitiveGate.T ≤
        4 * (2 ^ (bI - 1) - 1) := by
  classical
  exact ⟨TableLookupImpl.lookup_count_TOFF v (srP N bI beth) (srTab beth bI k s)
      (QC14.AliasCircuitM.amReg (srW hbI rTI rS rCat hsc hd)) (shLA rS),
    TableLookupImpl.lookup_count_T v (srP N bI beth) (srTab beth bI k s)
      (QC14.AliasCircuitM.amReg (srW hbI rTI rS rCat hsc hd)) (shLA rS)⟩

/-! ## The measured spin exchange -/

/-- The spin-`σ` system wires `rTI[2q + σ]`. -/
def shSp {N bI : ℕ} (rTI : QRegister (2 * N + bI) n) (σ : ℕ) (hσ : σ < 2) : QRegister N n where
  wires := ⟨fun q ↦ rTI ⟨2 * q.val + σ, by omega⟩, fun p q h ↦ by
    have := rTI.wires.injective h
    simp only [Fin.mk.injEq] at this
    exact Fin.ext (by omega)⟩

theorem shSp_apply {N bI : ℕ} (rTI : QRegister (2 * N + bI) n) (σ : ℕ) (hσ : σ < 2) (q : Fin N) :
    shSp rTI σ hσ q = rTI ⟨2 * q.val + σ, by omega⟩ := rfl

theorem shTI_inj {N bI : ℕ} (rTI : QRegister (2 * N + bI) n) {i j : ℕ}
    (hi : i < 2 * N + bI) (hj : j < 2 * N + bI) (h : rTI ⟨i, hi⟩ = rTI ⟨j, hj⟩) : i = j := by
  have := rTI.wires.injective h
  simpa using this

theorem shSp_disj {N bI : ℕ} (rTI : QRegister (2 * N + bI) n) :
    (shSp rTI 0 (by omega)).DisjointWires (shSp rTI 1 (by omega)) :=
  QRegister.disjoint_iff.2 fun i j h ↦ by
    rw [shSp_apply, shSp_apply] at h
    have := shTI_inj rTI _ _ h
    omega

theorem shC_nmem {N bI : ℕ} (hbI : 1 ≤ bI) (rTI : QRegister (2 * N + bI) n) (σ : ℕ) (hσ : σ < 2) :
    rTI ⟨2 * N, by omega⟩ ∉ Set.range (shSp rTI σ hσ).wires := by
  rintro ⟨q, hq⟩
  have h : rTI ⟨2 * q.val + σ, by omega⟩ = rTI ⟨2 * N, by omega⟩ := hq
  have := shTI_inj rTI _ _ h
  have := q.isLt
  omega

theorem shW_nmem {N bI beth : ℕ} (hbI : 1 ≤ bI) {rTI : QRegister (2 * N + bI) n}
    {rS : QRegister (selQScr N bI beth) n} {rCat : QRegister beth n}
    {hsc : rS.DisjointWires rCat} (hdisj : rTI.DisjointWires (rS.concat rCat hsc))
    (σ : ℕ) (hσ : σ < 2) :
    sqRA rS ⟨0, by omega⟩ ∉ Set.range (shSp rTI σ hσ).wires := by
  rintro ⟨q, hq⟩
  have h : rTI ⟨2 * q.val + σ, by omega⟩ = sqRA rS ⟨0, by omega⟩ := hq
  rw [sqRA_apply] at h
  exact sqRTI_ne_rS hdisj _ _ h

/-- The owner's measured controlled register swap (`4 T` per bit) of the two spin halves,
control `rTI[2N]`, clean wire `sqRA rS 0`. -/
noncomputable def spinSwap {Var : Type} (v : Var) {N bI beth : ℕ} (hbI : 1 ≤ bI) (rTI : QRegister (2 * N + bI) n)
    (rS : QRegister (selQScr N bI beth) n) (rCat : QRegister beth n)
    (hsc : rS.DisjointWires rCat) (hdisj : rTI.DisjointWires (rS.concat rCat hsc)) : DynamicCircuit Var n :=
  TableLookupSteps.compileList v (TableLookupSteps.cswapSteps (rTI ⟨2 * N, by omega⟩)
    (sqRA rS ⟨0, by omega⟩) N (shSp rTI 0 (by omega)) (shSp rTI 1 (by omega)))

theorem spinSwap_count {Var : Type} (v : Var) {N bI beth : ℕ} (hbI : 1 ≤ bI)
    (rTI : QRegister (2 * N + bI) n) (rS : QRegister (selQScr N bI beth) n)
    (rCat : QRegister beth n) (hsc : rS.DisjointWires rCat)
    (hd : rTI.DisjointWires (rS.concat rCat hsc)) :
    (spinSwap v hbI rTI rS rCat hsc hd).count PrimitiveGate.TOFF = 0 ∧
      (spinSwap v hbI rTI rS rCat hsc hd).count PrimitiveGate.T ≤ 4 * N := by
  have h := SelectSwapImpl.ac_cswapSteps (rTI ⟨2 * N, by omega⟩) (sqRA rS ⟨0, by omega⟩) N
    (shSp rTI 0 (by omega)) (shSp rTI 1 (by omega))
  simp only [SelectSwapImpl.ac] at h
  have h2 := TableLookupSteps.count_T_compileList v (TableLookupSteps.cswapSteps
    (rTI ⟨2 * N, by omega⟩) (sqRA rS ⟨0, by omega⟩) N (shSp rTI 0 (by omega)) (shSp rTI 1 (by omega)))
  rw [h] at h2
  exact ⟨TableLookupSteps.count_TOFF_compileList v _, h2⟩

theorem spinSwap_kraus {Var : Type} [DecidableEq Var] [NeZero (2 ^ n)] (v : Var)
    {N bI beth : ℕ} (hbI : 1 ≤ bI) (rTI : QRegister (2 * N + bI) n)
    (rS : QRegister (selQScr N bI beth) n) (rCat : QRegister beth n)
    (hsc : rS.DisjointWires rCat) (hd : rTI.DisjointWires (rS.concat rCat hsc)) :
    ∃ R, LowerKraus (spinSwap v hbI rTI rS rCat hsc hd).compile R ∧
      ∀ β : BitAssignment n, β (sqRA rS ⟨0, by omega⟩) = 0 →
        R *ᵥ ket β = (rTI.embedUnitary (sqWsw N bI hbI)).1 *ᵥ ket β := by
  obtain ⟨R, hR, h, -⟩ := TableLookupSteps.exists_lowerKraus_compileList v
    (TableLookupSteps.cswapSteps (rTI ⟨2 * N, by omega⟩) (sqRA rS ⟨0, by omega⟩) N
      (shSp rTI 0 (by omega)) (shSp rTI 1 (by omega)))
  refine ⟨R, hR, fun β hw ↦ ?_⟩
  have hcw : rTI ⟨2 * N, by omega⟩ ≠ sqRA rS ⟨0, by omega⟩ := by
    rw [sqRA_apply]; exact sqRTI_ne_rS hd _ _
  obtain ⟨β', hrun, hoff, hA, hB⟩ := TableLookupSteps.runList_cswapSteps (rTI ⟨2 * N, by omega⟩)
    (sqRA rS ⟨0, by omega⟩) N (shSp rTI 0 (by omega)) (shSp rTI 1 (by omega)) (shSp_disj rTI)
    (shC_nmem hbI rTI 0 (by omega)) (shC_nmem hbI rTI 1 (by omega)) hcw
    (shW_nmem hbI hd 0 (by omega)) (shW_nmem hbI hd 1 (by omega)) β hw
  rw [h β β' hrun, ← sqCsw_ket hbI rTI rS rCat hsc hd β hw, sqCsw,
    sqCswP_ket hbI rTI rS rCat hsc hd β hw N le_rfl]
  refine congrArg ket ?_
  have hS := sqS_apply (N := N) (bI := bI) rTI
  have hz2 : ∀ t : ZMod 2, t ≠ 1 → t = 0 := by decide
  funext w
  by_cases hw' : w ∈ Set.range (rTI.compose (sysReg N bI)).wires
  · obtain ⟨i, rfl⟩ := hw'
    have hi := i.isLt
    rcases Nat.mod_two_eq_zero_or_one i.val with h0 | h1
    · have e : (rTI.compose (sysReg N bI)) i = shSp rTI 0 (by omega) ⟨i.val / 2, by omega⟩ := by
        rw [hS, shSp_apply]; congr 1; exact Fin.ext (by simp only; omega)
      have e' : (rTI.compose (sysReg N bI)) (sqTau N N i) =
          shSp rTI 1 (by omega) ⟨i.val / 2, by omega⟩ := by
        rw [hS, shSp_apply]; congr 1; apply Fin.ext; simp only [sqTau_val]; split_ifs <;> omega
      split_ifs with hc
      · rw [writeReg_apply_reg, e', e, hA, hc]
        exact (by decide : ∀ a b : ZMod 2, a + 1 * (a + b) = b) _ _
      · rw [e, hA, hz2 _ hc, zero_mul, add_zero]
    · have e : (rTI.compose (sysReg N bI)) i = shSp rTI 1 (by omega) ⟨i.val / 2, by omega⟩ := by
        rw [hS, shSp_apply]; congr 1; exact Fin.ext (by simp only; omega)
      have e' : (rTI.compose (sysReg N bI)) (sqTau N N i) =
          shSp rTI 0 (by omega) ⟨i.val / 2, by omega⟩ := by
        rw [hS, shSp_apply]; congr 1; apply Fin.ext; simp only [sqTau_val]; split_ifs <;> omega
      split_ifs with hc
      · rw [writeReg_apply_reg, e', e, hB, hc]
        exact (by decide : ∀ a b : ZMod 2, b + 1 * (a + b) = a) _ _
      · rw [e, hB, hz2 _ hc, zero_mul, add_zero]
  · have hA' : w ∉ Set.range (shSp rTI 0 (by omega)).wires := by
      rintro ⟨q, hq⟩
      refine hw' ⟨⟨2 * q.val + 0, by omega⟩, ?_⟩
      rw [hS]; exact hq
    have hB' : w ∉ Set.range (shSp rTI 1 (by omega)).wires := by
      rintro ⟨q, hq⟩
      refine hw' ⟨⟨2 * q.val + 1, by omega⟩, ?_⟩
      rw [hS]; exact hq
    rw [hoff w hA' hB']
    split_ifs
    · rw [writeReg_apply_of_not_mem _ _ _ _ hw']
    · rfl

theorem shSwap_cat {Var : Type} [DecidableEq Var] [NeZero (2 ^ n)] (v : Var) {N bI beth : ℕ}
    (hbI : 1 ≤ bI) (rTI : QRegister (2 * N + bI) n) (rS : QRegister (selQScr N bI beth) n)
    (rCat : QRegister beth n) (hsc : rS.DisjointWires rCat)
    (hdisj : rTI.DisjointWires (rS.concat rCat hsc)) :
    CatKet (rTI.concat (sqRX rS) (sqTX hdisj)) (sqRest rS) rCat (sqHR hsc)
      (spinSwap v hbI rTI rS rCat hsc hdisj).compile
      (blockDiag fun _ : Fin (2 ^ (N * beth + 2)) ↦ sqWsw N bI hbI) := by
  obtain ⟨R, hR, h⟩ := spinSwap_kraus v hbI rTI rS rCat hsc hdisj
  refine lkCatKet_of_kraus _ (sqRest rS) rCat (sqHR hsc) _ hR fun β hβ ↦ ?_
  rw [blockDiag_const, ← QRegister.embedUnitary_compose, rcConcat_lo]
  exact h β (by
    have h := eq_zero_of_localIdx_eq_zero _ β hβ ⟨2 * beth, by omega⟩
    rw [sqRest_apply] at h
    rw [sqRA_apply]
    exact h)

/-- `sqMid` with the measured spin exchange. -/
noncomputable def midH {Var : Type} (v : Var) (beth : ℕ) {N bI : ℕ} (hbI : 1 ≤ bI)
    (rTI : QRegister (2 * N + bI) n) (rS : QRegister (selQScr N bI beth) n)
    (rCat : QRegister beth n) (hsc : rS.DisjointWires rCat)
    (hdisj : rTI.DisjointWires (rS.concat rCat hsc)) (hN : 0 < N) : DynamicCircuit Var n :=
  .seq (.circuit (sqPF rTI))
    (.seq (spinSwap v hbI rTI rS rCat hsc hdisj)
      (.seq (regCascadeSProgram v beth (rTI.compose (sqSys0 N bI)) (sqWords (sqRX rS))
          (sqTA rTI rS rCat hsc hdisj) (sqRK rS) rCat (N - 1) (by omega))
        (.seq (.circuit (sqCZ hbI rTI rS))
          (.seq (regCascadeInvSProgram v beth (rTI.compose (sqSys0 N bI)) (sqWords (sqRX rS))
              (sqTA rTI rS rCat hsc hdisj) (sqRK rS) rCat (N - 1) (by omega))
            (.seq (spinSwap v hbI rTI rS rCat hsc hdisj)
              (.seq (.circuit (sqPF rTI)) (.circuit (sqZ rS))))))))

theorem midH_cat {Var : Type} [DecidableEq Var] [NeZero (2 ^ n)] (v : Var) (beth : ℕ)
    (hb : 2 ≤ beth) {N bI : ℕ} (hbI : 1 ≤ bI) (hN : 0 < N) (rTI : QRegister (2 * N + bI) n)
    (rS : QRegister (selQScr N bI beth) n) (rCat : QRegister beth n)
    (hsc : rS.DisjointWires rCat) (hdisj : rTI.DisjointWires (rS.concat rCat hsc)) :
    CatKet (rTI.concat (sqRX rS) (sqTX hdisj)) (sqRest rS) rCat (sqHR hsc)
      (midH v beth hbI rTI rS rCat hsc hdisj hN).compile
      (blockDiag (sqMidW N bI beth hbI hN)) := by
  have hd := sqMidDisj hdisj
  have h := CatKet.seq hd (sqPF_cat (Var := Var) rTI rS rCat hsc hdisj)
    (CatKet.seq hd (shSwap_cat v hbI rTI rS rCat hsc hdisj)
      (CatKet.seq hd (sqG_cat v beth hb hN rTI rS rCat hsc hdisj)
        (CatKet.seq hd (sqCZ_cat (Var := Var) hbI hN rTI rS rCat hsc hdisj)
          (CatKet.seq hd (sqGi_cat v beth hb hN rTI rS rCat hsc hdisj)
            (CatKet.seq hd (shSwap_cat v hbI rTI rS rCat hsc hdisj)
              (CatKet.seq hd (sqPF_cat (Var := Var) rTI rS rCat hsc hdisj)
                (sqZ_cat (Var := Var) rTI rS rCat hsc hdisj)))))))
  simp only [blockDiag_mul] at h
  simp only [midH, DynamicCircuit.compile_seq]
  exact h

noncomputable def selectH {Var : Type} (v : Var) (beth : ℕ) {N L bI : ℕ} (hbI : 1 ≤ bI)
    (k : Fin L → Fin N → ℤ) (s : Fin L → Bool) (rTI : QRegister (2 * N + bI) n)
    (rS : QRegister (selRScr N bI beth) n) (rCat : QRegister beth n)
    (hsc : rS.DisjointWires rCat) (hdisj : rTI.DisjointWires (rS.concat rCat hsc)) :
    DynamicCircuit Var n := by
  exact if hN : 0 < N then
    .seq (angleLoad v beth hbI k s rTI rS rCat hsc hdisj)
      (.seq (midH v beth hbI rTI (srQ rS) rCat (srHsc hsc) (srHdisj hdisj) hN)
        (srUnload v beth hbI k s rTI rS rCat hsc hdisj))
  else .circuit .identity

set_option maxHeartbeats 800000 in
theorem selectH_catKet {Var : Type} [DecidableEq Var] [NeZero (2 ^ n)] (v : Var) (beth : ℕ)
    (hb : 2 ≤ beth) {N L bI : ℕ} [NeZero N] (hbI : 1 ≤ bI) (k : Fin L → Fin N → ℤ)
    (s : Fin L → Bool) (h2L : 2 * L ≤ 2 ^ bI) (rTI : QRegister (2 * N + bI) n)
    (rS : QRegister (selRScr N bI beth) n) (rCat : QRegister beth n)
    (hsc : rS.DisjointWires rCat) (hdisj : rTI.DisjointWires (rS.concat rCat hsc)) :
    ∃ U : Unitary (2 ^ (2 * N + bI)),
      U.1 = selectOpL N L bI beth k s h2L ∧
      CatKet rTI rS rCat hsc (selectH v beth hbI k s rTI rS rCat hsc hdisj).compile U := by
  have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  refine ⟨⟨selectOpL N L bI beth k s h2L, selectOpL_mem N L bI beth k s h2L⟩, rfl, ?_⟩
  simp only [selectH, dif_pos hN, DynamicCircuit.compile_seq]
  obtain ⟨Rm, hRm, hkm⟩ := midH_cat v beth hb hbI hN rTI (srQ rS) rCat (srHsc hsc)
    (srHdisj hdisj)
  obtain ⟨R1, hR1, hk1⟩ := angleLoad_kraus v beth hbI k s rTI rS rCat hsc hdisj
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

theorem selectH_count {Var : Type} (v : Var) (beth : ℕ) {N L bI : ℕ} [NeZero N] (hbI : 1 ≤ bI)
    (k : Fin L → Fin N → ℤ) (s : Fin L → Bool) (rTI : QRegister (2 * N + bI) n)
    (rS : QRegister (selRScr N bI beth) n) (rCat : QRegister beth n)
    (hsc : rS.DisjointWires rCat) (hdisj : rTI.DisjointWires (rS.concat rCat hsc)) :
    (selectH v beth hbI k s rTI rS rCat hsc hdisj).count PrimitiveGate.TOFF = 0 ∧
      (selectH v beth hbI k s rTI rS rCat hsc hdisj).count PrimitiveGate.T ≤
        rowT N bI beth := by
  have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  obtain ⟨a1, a2⟩ := angleLoad_count v beth hbI k s rTI rS rCat hsc hdisj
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
  simp only [selectH, dif_pos hN, midH, DynamicCircuit.count]
  simp only [rowT, angleT]
  refine ⟨by omega, ?_⟩
  have e1 : 8 * (N - 1) * (beth - 1) = 8 * ((N - 1) * (beth - 1)) := by ring
  have e2 : 16 * (N - 1) * (beth - 1) = 16 * ((N - 1) * (beth - 1)) := by ring
  rw [e1] at c2 d2
  rw [e2]
  omega

end QC14.SelectH
