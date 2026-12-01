/-
Copyright 2026 QC14 contributors. Licensed under the Apache License, Version 2.0.
-/
module

public import THC.SelectP
public import THC.PhaseLeaf

/-! SELECT measures the loaded angle word. Each outcome mask defines a parity
of that word, whose support lies in the same live prefix as the angle table.
The split is half the address width, so the leaf uses the existing scratch. -/

-- CHECK: this worker draft has not been elaborated. Further markers name the new proof obligations.
@[expose] public section

namespace QC14.SelectU

open QuantumComputation QuantumComputation.Specs Matrix Finset
open QuantumComputation.Specs.ArcsinImpl
open Operator QProg Function
open QC14.Catalytic QC14.GivensPlane QC14.SpinBlock QC14.RowProgram QC14.SelectRows
open QC14.SelectL QC14.RegCascade QC14.RegKickS QC14.SelectQ QC14.SelectR QC14.SelectH
open QC14.LookupKraus QC14.SelectP QC14.PhaseLeaf
open scoped Matrix

variable {n : ℕ}

/-- Per-call phase correction for one measured angle word. -/
def unloadTU (L bI : ℕ) : ℕ :=
  let h := bI - 1
  pfT h (h / 2) (min L (2 ^ h))

theorem suUnload_reiher : unloadTU 404 10 = 160 := by decide -- CHECK
theorem suUnload_li : unloadTU 526 11 = 196 := by decide -- CHECK

def suRowT (N L bI beth : ℕ) : ℕ :=
  16 * (N - 1) * (beth - 1) + 8 * N +
    (4 * PrunedLookup.prunedAnds (bI - 1) (min L (2 ^ (bI - 1))) + unloadTU L bI)

/-- Two row SELECTs per pair SELECT, as in PairProgramP.selTP. -/
def selTU (N M beth : ℕ) : ℕ := 2 * suRowT N (N + M) (WeightsC.bIC N M) beth

/-- Past the live prefix every raw-angle parity is zero, for each measurement mask. -/
theorem suMask_zero {N L : ℕ} (beth bI : ℕ) (k : Fin L → Fin N → ℤ) (s : Fin L → Bool)
    (r : Fin (N * beth + 2) → ZMod 2) (x : ℕ) (hx : min L (2 ^ (bI - 1)) ≤ x) :
    TableLookupSteps.tableBits 1 (MbuImpl.maskTab (srP N bI beth) (srTab beth bI k s) r) x 0 = 0 := by
  rw [MbuImpl.maskTab_bit]
  have hw : TableLookupImpl.lookupWords (srTab beth bI k s) x = 0 := by
    by_cases ha : x < 2 ^ (bI - 1)
    · have he : (spTab beth bI k s).extend ⟨x, ha⟩ = 0 := by
        unfold LookupTable.extend
        rw [dif_neg (Nat.not_lt.mpr hx)] -- CHECK: the live length is definitionally spP.L.
      rw [TableLookupImpl.lookupWords, dif_pos ha, ← spTab_extend beth bI k s, he, basisBits_zero] -- CHECK
    · rw [TableLookupImpl.lookupWords, dif_neg ha] -- CHECK
  simp only [hw, Pi.zero_apply, mul_zero, Finset.sum_const_zero]

noncomputable def suMbuProg {Var : Type} (v : Var) (p : LookupParams) (s live : ℕ) (hs : s ≤ p.m)
    (data : LookupTable p) (rData : QRegister (p.m + p.w) n) {N : ℕ} (rAnc : QRegister N n)
    (hN : 2 ^ s * 1 + (p.m - s) + 1 ≤ N) : DynamicCircuit Var n :=
  lkMbuTree v (fun i ↦ TableLookupImpl.targetReg p rData i)
    (fun r ↦ pfLeafCirc v p.m s live (MbuImpl.maskTab p data r) (rData.slice p.w s (by omega))
      (rData.slice (p.w + s) (p.m - s) (by omega))
      (rAnc.slice (2 ^ s * 1) (p.m - s) (by omega)) (rAnc.slice 0 (2 ^ s * 1) (by omega))
      (rAnc ⟨2 ^ s * 1 + (p.m - s), by omega⟩))
    (List.finRange p.w) (fun _ ↦ 0)

theorem suMbuProg_kraus {Var : Type} [DecidableEq Var] [NeZero (2 ^ n)] (v : Var)
    (p : LookupParams) (s live : ℕ) (hs : s ≤ p.m) (data : LookupTable p)
    (rData : QRegister (p.m + p.w) n) {N : ℕ} (rAnc : QRegister N n)
    (hN : 2 ^ s * 1 + (p.m - s) + 1 ≤ N) (hd : rData.DisjointWires rAnc)
    (hf : ∀ (r : Fin p.w → ZMod 2) (x : ℕ), live ≤ x →
      TableLookupSteps.tableBits 1 (MbuImpl.maskTab p data r) x 0 = 0) :
    ∃ R : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ,
      ArcsinImpl.LowerKraus (suMbuProg v p s live hs data rData rAnc hN).compile R ∧
      ∀ β, localIdx rAnc β = 0 → localIdx rData β ∈ unlookupValidInputs data →
        R *ᵥ ket β = ket (writeReg β rData
          (basisBits (p.m + p.w) (tableXorPerm data.extend (localIdx rData β)))) := by
  change ∃ R : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ,
    TableLookupSteps.LowerKraus (suMbuProg v p s live hs data rData rAnc hN).compile R ∧
    ∀ β, TableLookupSteps.localIdx rAnc β = 0 →
      TableLookupSteps.localIdx rData β ∈ unlookupValidInputs data →
      R *ᵥ TableLookupSteps.ket β = TableLookupSteps.ket (TableLookupSteps.writeReg β rData
        (basisBits (p.m + p.w) (tableXorPerm data.extend (TableLookupSteps.localIdx rData β))))
  have hDA : ∀ {a b : ℕ} (r : QRegister a (p.m + p.w)) (r' : QRegister b N),
      (rAnc.compose r').DisjointWires (rData.compose r) := fun _ _ ↦
    QRegister.disjoint_comm.mp ((hd.compose_left _).compose_right _)
  have hTA : (TableLookupImpl.targetReg p rData).DisjointWires rAnc := hd.compose_left _
  have hYX : (TableLookupImpl.targetReg p rData).DisjointWires (TableLookupImpl.addrReg p rData) :=
    rData.slice_disjoint_of_le 0 p.w p.w p.m _ _ (by omega)
  have hx : ∀ γ : BitAssignment n, (TableLookupSteps.localIdx (TableLookupImpl.addrReg p rData) γ : ℕ) =
      (TableLookupSteps.localIdx (rData.slice p.w s (by omega)) γ : ℕ) +
        2 ^ s * (TableLookupSteps.localIdx (rData.slice (p.w + s) (p.m - s) (by omega)) γ : ℕ) := fun γ ↦ by
    rw [TableLookupSteps.localIdx_val_split (TableLookupImpl.addrReg p rData) s (p.m - s) (by omega)]
    simp only [TableLookupSteps.localIdx_slice_slice, add_zero]
  obtain ⟨R, hK, hR⟩ := lkMbuTree_kraus v (fun i ↦ TableLookupImpl.targetReg p rData i)
    (fun r ↦ pfLeafCirc v p.m s live (MbuImpl.maskTab p data r) (rData.slice p.w s (by omega))
      (rData.slice (p.w + s) (p.m - s) (by omega))
      (rAnc.slice (2 ^ s * 1) (p.m - s) (by omega)) (rAnc.slice 0 (2 ^ s * 1) (by omega))
      (rAnc ⟨2 ^ s * 1 + (p.m - s), by omega⟩))
    (fun i γ ↦ TableLookupImpl.lookupWords data (TableLookupSteps.localIdx (TableLookupImpl.addrReg p rData) γ) i)
    (fun γ ↦ TableLookupSteps.localIdx rAnc γ = 0)
    (fun i j h ↦ (TableLookupImpl.targetReg p rData).wires.injective h)
    (fun γ i a h ↦ by
      rw [TableLookupSteps.localIdx_update_of_not_mem rAnc γ (TableLookupSteps.not_mem_of_disjoint hTA i) a]
      exact h)
    (fun γ i j a ↦ by
      simp only [TableLookupSteps.localIdx_update_of_not_mem (TableLookupImpl.addrReg p rData) γ
        (TableLookupSteps.not_mem_of_disjoint hYX i) a])
    (fun r ↦ by
      obtain ⟨L, hL, hLk⟩ := pfLeafCirc_kraus v p.m s live (MbuImpl.maskTab p data r) (hf r) -- CHECK
        (rData.slice p.w s (by omega)) (rData.slice (p.w + s) (p.m - s) (by omega))
        (rAnc.slice (2 ^ s * 1) (p.m - s) (by omega)) (rAnc.slice 0 (2 ^ s * 1) (by omega))
        (rAnc ⟨2 ^ s * 1 + (p.m - s), by omega⟩)
        (hDA _ _) (hDA _ _)
        (QRegister.slice_disjoint_of_le rAnc _ _ _ _ (by omega) (by omega) (by omega))
        (QRegister.disjoint_comm.mp (hDA _ _))
        (TableLookupSteps.apply_not_mem_slice rAnc _ 0 _ (by omega) (Or.inr (by simp)))
        (fun ⟨_, h⟩ ↦ hd.ne _ _ h)
      refine ⟨L, hL, fun γ hγ ↦ ?_⟩
      have hcl := TableLookupSteps.eq_zero_of_localIdx_eq_zero rAnc γ hγ
      rw [hLk γ (fun _ ↦ hcl _) (fun _ ↦ hcl _) (hcl _), ← hx γ, MbuImpl.maskTab_bit])
    (List.finRange p.w) (List.nodup_finRange _) (fun _ ↦ 0)
  refine ⟨R, hK, fun β h0 hmem ↦ ?_⟩ -- CHECK
  rw [hR β h0, if_pos (fun i _ ↦ MbuImpl.target_eq_of_valid data rData β hmem i)]
  simp only [zero_mul, Finset.sum_const_zero, TableLookupSteps.bitSign, if_true, one_smul]
  rw [MbuImpl.zeroL_finRange, ← SelectSwapImpl.target_xor_eq data rData β]
  congr 2
  funext i
  rw [MbuImpl.target_eq_of_valid data rData β hmem i, CharTwo.add_self_eq_zero]

theorem suMbuProg_count {Var : Type} (v : Var) (p : LookupParams) (s live : ℕ) (hs : s ≤ p.m)
    (data : LookupTable p) (rData : QRegister (p.m + p.w) n) {N : ℕ} (rAnc : QRegister N n)
    (hN : 2 ^ s * 1 + (p.m - s) + 1 ≤ N) :
    (suMbuProg v p s live hs data rData rAnc hN).count PrimitiveGate.TOFF = 0 ∧
      (suMbuProg v p s live hs data rData rAnc hN).count PrimitiveGate.T ≤ pfT p.m s live := by
  unfold suMbuProg
  constructor
  · apply Nat.le_zero.mp
    exact lkMbuTree_count v _ _ PrimitiveGate.TOFF 0 (fun q ↦ by simp) (fun q ↦ by simp)
      (fun r ↦ (pfLeafCirc_count_TOFF v p.m s live (MbuImpl.maskTab p data r) _ _ _ _ _).le) _ _ -- CHECK
  · exact lkMbuTree_count v _ _ PrimitiveGate.T (pfT p.m s live) (fun q ↦ by simp) (fun q ↦ by simp)
      (fun r ↦ pfLeafCirc_count_T v p.m s live hs (MbuImpl.maskTab p data r) _ _ _ _ _) _ _ -- CHECK

noncomputable def suUnload {Var : Type} (v : Var) (beth : ℕ) {N L bI : ℕ} (hbI : 1 ≤ bI)
    (k : Fin L → Fin N → ℤ) (s : Fin L → Bool) (rTI : QRegister (2 * N + bI) n)
    (rS : QRegister (selRScr N bI beth) n) (rCat : QRegister beth n)
    (hsc : rS.DisjointWires rCat) (hdisj : rTI.DisjointWires (rS.concat rCat hsc)) :
    DynamicCircuit Var n :=
  suMbuProg v (srP N bI beth) ((bI - 1) / 2) (min L (2 ^ (bI - 1))) (Nat.div_le_self _ _)
    (srTab beth bI k s) (QC14.AliasCircuitM.amReg (srW hbI rTI rS rCat hsc hdisj)) (srL rS)
    (srHN2 N bI beth)

theorem suUnload_kraus {Var : Type} [DecidableEq Var] [NeZero (2 ^ n)] (v : Var) (beth : ℕ)
    {N L bI : ℕ} (hbI : 1 ≤ bI)
    (k : Fin L → Fin N → ℤ) (s : Fin L → Bool) (rTI : QRegister (2 * N + bI) n)
    (rS : QRegister (selRScr N bI beth) n) (rCat : QRegister beth n)
    (hsc : rS.DisjointWires rCat) (hdisj : rTI.DisjointWires (rS.concat rCat hsc)) :
    ∃ R, LowerKraus (suUnload v beth hbI k s rTI rS rCat hsc hdisj).compile R ∧
      ∀ γ, localIdx (srL rS) γ = 0 → (∀ i, γ ((srW hbI rTI rS rCat hsc hdisj).sw i) = 0) →
        R *ᵥ ket (QC14.AliasCircuitM.amFlip (srW hbI rTI rS rCat hsc hdisj) (sqTab beth bI k s) γ) = ket γ := by
  obtain ⟨R, hR, h⟩ := suMbuProg_kraus v (srP N bI beth) ((bI - 1) / 2) (min L (2 ^ (bI - 1))) (Nat.div_le_self _ _)
    (srTab beth bI k s) (QC14.AliasCircuitM.amReg (srW hbI rTI rS rCat hsc hdisj)) (srL rS)
    (srHN2 N bI beth) (srD hbI rTI rS rCat hsc hdisj) (suMask_zero beth bI k s) -- CHECK
  refine ⟨R, hR, ?_⟩
  intro γ hz ht
  have hc : localIdx (srL rS) (QC14.AliasCircuitM.amFlip (srW hbI rTI rS rCat hsc hdisj) (sqTab beth bI k s) γ) = 0 := by
    apply (QC14.localIdx_eq_zero_iff _ _).2
    intro j
    change γ (srL rS j) + (srW hbI rTI rS rCat hsc hdisj).sysAdd _ (srL rS j) = 0
    have htDisj : (TableLookupImpl.targetReg (srP N bI beth)
        (QC14.AliasCircuitM.amReg (srW hbI rTI rS rCat hsc hdisj))).DisjointWires (srL rS) := (srD hbI rTI rS rCat hsc hdisj).compose_left _
    have hneq (i : Fin (N * beth + 2)) : srL rS j ≠ (srW hbI rTI rS rCat hsc hdisj).sw i :=
      fun e ↦ htDisj.ne i j ((QC14.AliasCircuitM.amTarget _ i).trans e.symm)
    rw [(srW hbI rTI rS rCat hsc hdisj).sysAdd_other _ _ hneq, add_zero]
    exact (QC14.localIdx_eq_zero_iff _ γ).1 hz j
  exact (h _ hc (QC14.AliasCircuitM.amValid _ _ γ ht)).trans
    (congrArg ket ((QC14.AliasCircuitM.amWrite _ _ _).trans
      (QC14.AliasCircuitM.amFlip_flip _ _ γ)))

theorem suUnload_count {Var : Type} (v : Var) (beth : ℕ) {N L bI : ℕ} (hbI : 1 ≤ bI)
    (k : Fin L → Fin N → ℤ) (s : Fin L → Bool) (rTI : QRegister (2 * N + bI) n)
    (rS : QRegister (selRScr N bI beth) n) (rCat : QRegister beth n)
    (hsc : rS.DisjointWires rCat) (hdisj : rTI.DisjointWires (rS.concat rCat hsc)) :
    (suUnload v beth hbI k s rTI rS rCat hsc hdisj).count PrimitiveGate.TOFF = 0 ∧
      (suUnload v beth hbI k s rTI rS rCat hsc hdisj).count PrimitiveGate.T ≤ unloadTU L bI := by
  exact suMbuProg_count v (srP N bI beth) ((bI - 1) / 2) (min L (2 ^ (bI - 1)))
    (Nat.div_le_self _ _) (srTab beth bI k s) (QC14.AliasCircuitM.amReg (srW hbI rTI rS rCat hsc hdisj))
    (srL rS) (srHN2 N bI beth) -- CHECK

theorem suUnload_ket {Var : Type} [DecidableEq Var] [NeZero (2 ^ n)] (v : Var) (beth : ℕ)
    {N L bI : ℕ} (hbI : 1 ≤ bI)
    (k : Fin L → Fin N → ℤ) (s : Fin L → Bool) (rTI : QRegister (2 * N + bI) n)
    (rS : QRegister (selRScr N bI beth) n) (rCat : QRegister beth n)
    (hsc : rS.DisjointWires rCat) (hdisj : rTI.DisjointWires (rS.concat rCat hsc)) :
    ∃ R, LowerKraus (suUnload v beth hbI k s rTI rS rCat hsc hdisj).compile R ∧
      ∀ γ (j : Fin (2 ^ bI)), bdHi (k := 2 * N) (j := bI) (localIdx rTI γ) = j →
        localIdx (srL rS) γ = 0 →
        (∀ q, γ (sqRX (srQ rS) q) = sqTab beth bI k s ⟨j.val / 2, sqA_lt hbI j⟩ q) →
        R *ᵥ ket γ = ket (γ + QC14.UnaryLookup.tabAdd (srW hbI rTI rS rCat hsc hdisj)
          (sqTab beth bI k s ⟨j.val / 2, sqA_lt hbI j⟩)) := by
  obtain ⟨R, hR, h⟩ := suUnload_kraus v beth hbI k s rTI rS rCat hsc hdisj
  refine ⟨R, hR, fun γ j hj hL hW ↦ ?_⟩
  obtain ⟨D, hD⟩ : ∃ D, D = QC14.UnaryLookup.tabAdd (srW hbI rTI rS rCat hsc hdisj)
      (sqTab beth bI k s ⟨j.val / 2, sqA_lt hbI j⟩) := ⟨_, rfl⟩
  rw [← hD]
  have hDT : ∀ i, D (rTI i) = 0 := fun i ↦ by rw [hD]; exact srTabAdd_T hbI rTI rS rCat hsc hdisj _ i
  have hj0 : bdHi (k := 2 * N) (j := bI) (localIdx rTI (γ + D)) = j := by
    rw [sqLocal_add rTI γ D hDT, hj]
  have hL0 : localIdx (srL rS) (γ + D) = 0 := by
    apply localIdx_eq_zero_of_forall
    intro c
    rw [Pi.add_apply, eq_zero_of_localIdx_eq_zero _ γ hL c, hD, srTabAdd_L hbI rTI rS rCat hsc hdisj, add_zero]
  have hW0 : ∀ i, (γ + D) ((srW hbI rTI rS rCat hsc hdisj).sw i) = 0 := by
    intro i
    rw [Pi.add_apply, hD, sqTabAdd_sw]
    change γ (sqRX (srQ rS) i) + _ = 0
    rw [hW i]
    exact (by decide : ∀ t : ZMod 2, t + t = 0) _
  have key := h (γ + D) hL0 hW0
  rw [srFlip hbI k s rTI rS rCat hsc hdisj _ j hj0, ← hD, add_assoc,
    show D + D = 0 from funext fun w ↦ (by decide : ∀ t : ZMod 2, t + t = 0) (D w), add_zero] at key
  exact key

noncomputable def selectU {Var : Type} (v : Var) (beth : ℕ) {N L bI : ℕ} (hbI : 1 ≤ bI)
    (k : Fin L → Fin N → ℤ) (s : Fin L → Bool) (rTI : QRegister (2 * N + bI) n)
    (rS : QRegister (selRScr N bI beth) n) (rCat : QRegister beth n)
    (hsc : rS.DisjointWires rCat) (hdisj : rTI.DisjointWires (rS.concat rCat hsc)) :
    DynamicCircuit Var n := by
  exact if hN : 0 < N then
    .seq (angleLoadP v beth hbI k s rTI rS rCat hsc hdisj)
      (.seq (midH v beth hbI rTI (srQ rS) rCat (srHsc hsc) (srHdisj hdisj) hN)
        (suUnload v beth hbI k s rTI rS rCat hsc hdisj))
  else .circuit .identity

set_option maxHeartbeats 800000 in
theorem selectU_catKet {Var : Type} [DecidableEq Var] [NeZero (2 ^ n)] (v : Var) (beth : ℕ)
    (hb : 2 ≤ beth) {N L bI : ℕ} [NeZero N] (hbI : 1 ≤ bI) (k : Fin L → Fin N → ℤ)
    (s : Fin L → Bool) (h2L : 2 * L ≤ 2 ^ bI) (rTI : QRegister (2 * N + bI) n)
    (rS : QRegister (selRScr N bI beth) n) (rCat : QRegister beth n)
    (hsc : rS.DisjointWires rCat) (hdisj : rTI.DisjointWires (rS.concat rCat hsc)) :
    ∃ U : Unitary (2 ^ (2 * N + bI)),
      U.1 = selectOpL N L bI beth k s h2L ∧
      CatKet rTI rS rCat hsc (selectU v beth hbI k s rTI rS rCat hsc hdisj).compile U := by
  have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  refine ⟨⟨selectOpL N L bI beth k s h2L, selectOpL_mem N L bI beth k s h2L⟩, rfl, ?_⟩
  simp only [selectU, dif_pos hN, DynamicCircuit.compile_seq]
  obtain ⟨Rm, hRm, hkm⟩ := midH_cat v beth hb hbI hN rTI (srQ rS) rCat (srHsc hsc)
    (srHdisj hdisj)
  obtain ⟨R1, hR1, hk1⟩ := angleLoadP_kraus v beth hbI k s rTI rS rCat hsc hdisj
  obtain ⟨R3, hR3, hk3⟩ := suUnload_ket v beth hbI k s rTI rS rCat hsc hdisj -- CHECK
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

theorem selectU_count {Var : Type} (v : Var) (beth : ℕ) {N L bI : ℕ} [NeZero N] (hbI : 1 ≤ bI)
    (k : Fin L → Fin N → ℤ) (s : Fin L → Bool) (rTI : QRegister (2 * N + bI) n)
    (rS : QRegister (selRScr N bI beth) n) (rCat : QRegister beth n)
    (hsc : rS.DisjointWires rCat) (hdisj : rTI.DisjointWires (rS.concat rCat hsc)) :
    (selectU v beth hbI k s rTI rS rCat hsc hdisj).count PrimitiveGate.TOFF = 0 ∧
      (selectU v beth hbI k s rTI rS rCat hsc hdisj).count PrimitiveGate.T ≤
        suRowT N L bI beth := by
  have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  obtain ⟨a1, a2⟩ := angleLoadP_count v beth hbI k s rTI rS rCat hsc hdisj
  obtain ⟨b1, b2⟩ := suUnload_count v beth hbI k s rTI rS rCat hsc hdisj -- CHECK
  obtain ⟨w1, w2⟩ := spinSwap_count v hbI rTI (srQ rS) rCat (srHsc hsc) (srHdisj hdisj)
  obtain ⟨c1, c2⟩ := regCascadeS_count v beth (rTI.compose (sqSys0 N bI))
    (sqWords (sqRX (srQ rS))) (sqTA rTI (srQ rS) rCat (srHsc hsc) (srHdisj hdisj)) (sqRK (srQ rS))
    rCat (N - 1) (by omega)
  obtain ⟨d1, d2⟩ := regCascadeInvS_count v beth (rTI.compose (sqSys0 N bI))
    (sqWords (sqRX (srQ rS))) (sqTA rTI (srQ rS) rCat (srHsc hsc) (srHdisj hdisj)) (sqRK (srQ rS))
    rCat (N - 1) (by omega)
  obtain ⟨p1, p2, z1, z2, g1, g2⟩ := sqClifford_count hbI rTI (srQ rS)
  simp only [selectU, dif_pos hN, midH, DynamicCircuit.count]
  simp only [suRowT]
  refine ⟨by omega, ?_⟩
  have e1 : 8 * (N - 1) * (beth - 1) = 8 * ((N - 1) * (beth - 1)) := by ring
  have e2 : 16 * (N - 1) * (beth - 1) = 16 * ((N - 1) * (beth - 1)) := by ring
  rw [e1] at c2 d2
  rw [e2]
  omega -- CHECK

end QC14.SelectU
