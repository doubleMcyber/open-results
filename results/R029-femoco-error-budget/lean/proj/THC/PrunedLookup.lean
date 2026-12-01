/-
Parts of the register-state induction below are adapted from the Apache-2.0
TableLookupSteps.runList_lookupSteps proof in QuantumSolutions.Lookup.TableLookup
(Copyright 2026 Google LLC and QC14 contributors).
-/
module

public import QuantumSolutions.Lookup.TableLookup
public import Mathlib.Data.Nat.ModEq

/-! MSB-first unary iteration over the live address prefix. -/

@[expose] public section

namespace QC14.PrunedLookup

open QuantumComputation QuantumComputation.Specs
open Operator Function TableLookupSteps TableLookupImpl

def prunedAnds (m L : ℕ) : ℕ :=
  (∑ j ∈ Finset.range m, (L + 2 ^ (j + 1) - 1) / 2 ^ (j + 1)) - 1

variable {n : ℕ}

abbrev plLow {m : ℕ} (r : QRegister (m + 1) n) : QRegister m n :=
  r.slice 0 m (by omega)

/-- The live interval starts at local address zero. The right child's table
    is translated by half the capacity. An empty child contributes no steps. -/
def plSteps (w : ℕ) (rY : QRegister w n) :
    (m : ℕ) → Option (Wire n) → QRegister m n → QRegister m n →
    (ℕ → BitAssignment w) → ℕ → List (Step n)
  | 0, c, _, _, T, B =>
      if B = 0 then [] else xorSteps c w rY (T 0)
  | m + 1, c, rX, rW, T, B =>
      if B = 0 then [] else
        andNotSteps c (rX (Fin.last m)) (rW 0) ++
        plSteps w rY m (some (rW 0)) (plLow rX) (regTail rW) T (min B (2 ^ m)) ++
        [ctrlFlip c (rW 0)] ++
        plSteps w rY m (some (rW 0)) (plLow rX) (regTail rW)
          (fun j ↦ T (j + 2 ^ m)) (B - 2 ^ m) ++
        unAndSteps c (rX (Fin.last m)) (rW 0)

def lookupStepListP {n : ℕ} (p : LookupParams) (data : LookupTable p)
    (rData : QRegister (p.m + p.w) n) (rAnc : QRegister p.m n) : List (Step n) :=
  plSteps p.w (targetReg p rData) p.m none (addrReg p rData) rAnc (lookupWords data) p.L

theorem plIdxLast {m : ℕ} (r : QRegister (m + 1) n) (β : BitAssignment n) :
    (localIdx r β : ℕ) = (localIdx (plLow r) β : ℕ) + 2 ^ m * (β (r (Fin.last m))).val := by
  have hlast : (localIdx (r.slice m 1 (by omega)) β : ℕ) = (β (r (Fin.last m))).val := by
    rw [localIdx_val, Fin.sum_univ_one, QRegister.slice_apply]
    simp only [Fin.val_zero, pow_zero, mul_one, add_zero] <;> rfl
  rw [localIdx_val_split r m 1 rfl β, hlast]

theorem plSteps_empty (w : ℕ) (rY : QRegister w n) (m : ℕ) (c : Option (Wire n))
    (rX rW : QRegister m n) (T : ℕ → BitAssignment w) :
    plSteps w rY m c rX rW T 0 = [] := by
  cases m <;> simp [plSteps]

theorem plRunEmpty (w : ℕ) (rY : QRegister w n) (m : ℕ) (c : Option (Wire n))
    (rX rW : QRegister m n) (T : ℕ → BitAssignment w) (β : BitAssignment n)
    (hz : T (localIdx rX β) = 0) :
    runList (plSteps w rY m c rX rW T 0) β =
      some (writeReg β rY (fun i ↦ β (rY i) + ctrlVal c β * T (localIdx rX β) i)) := by
  simp only [plSteps_empty, runList_nil, hz, Pi.zero_apply, mul_zero, add_zero, writeReg_self]

/-- No condition on inaccessible table entries, or on the size of B. -/
theorem plRun (w : ℕ) (rY : QRegister w n) (m : ℕ) (c : Option (Wire n))
    (rX rW : QRegister m n) (T : ℕ → BitAssignment w) (B : ℕ)
    (hz : ∀ j, j < 2 ^ m → B ≤ j → T j = 0)
    (hXW : rX.DisjointWires rW) (hXY : rX.DisjointWires rY) (hWY : rW.DisjointWires rY)
    (hcX : ∀ i, CtrlNe c (rX i)) (hcW : ∀ i, CtrlNe c (rW i)) (hcY : ∀ i, CtrlNe c (rY i))
    (β : BitAssignment n) (hclean : ∀ i, β (rW i) = 0) :
    runList (plSteps w rY m c rX rW T B) β =
      some (writeReg β rY (fun i ↦ β (rY i) + ctrlVal c β * T (localIdx rX β) i)) := by
  induction m generalizing c T B β with
  | zero =>
    by_cases hB : B = 0
    · subst B
      exact plRunEmpty _ _ _ _ _ _ _ _ (hz _ (localIdx rX β).isLt (Nat.zero_le _))
    · have h0 : (localIdx rX β : ℕ) = 0 := Nat.lt_one_iff.mp (by simp)
      rw [plSteps, if_neg hB, runList_xorSteps c w rY _ hcY, h0]
  | succ m ih =>
    by_cases hB : B = 0
    · subst B
      exact plRunEmpty _ _ _ _ _ _ _ _ (hz _ (localIdx rX β).isLt (Nat.zero_le _))
    have htc : rX (Fin.last m) ≠ rW 0 := hXW.ne _ 0
    have hcY' : rW 0 ∉ Set.range rY.wires := not_mem_of_disjoint hWY 0
    have htY : rX (Fin.last m) ∉ Set.range rY.wires := not_mem_of_disjoint hXY _
    have hcX' : rW 0 ∉ Set.range (plLow rX).wires :=
      not_mem_slice (not_mem_of_disjoint (QRegister.disjoint_comm.mp hXW) 0) 0 m (by omega)
    have hXY' : (plLow rX).DisjointWires rY := hXY.compose_left _
    have hWY' : (regTail rW).DisjointWires rY := hWY.compose_left _
    have hpow : 2 ^ (m + 1) = 2 ^ m * 2 := pow_succ _ _
    have hzL : ∀ j, j < 2 ^ m → min B (2 ^ m) ≤ j → T j = 0 := by
      intro j hj hmin
      exact hz j (by omega) (by omega)
    have hzR : ∀ j, j < 2 ^ m → B - 2 ^ m ≤ j → T (j + 2 ^ m) = 0 := by
      intro j hj hjB
      exact hz _ (by omega) (by omega)
    -- CHECK A: specialize the induction hypothesis under a target write and control update.
    have hstep : ∀ (F : BitAssignment w) (a : ZMod 2) (T' : ℕ → BitAssignment w) (B' : ℕ),
        (∀ j, j < 2 ^ m → B' ≤ j → T' j = 0) →
        runList (plSteps w rY m (some (rW 0)) (plLow rX) (regTail rW) T' B')
          (update (writeReg β rY F) (rW 0) a) =
        some (update (writeReg β rY (fun i ↦ F i + a * T' (localIdx (plLow rX) β) i))
          (rW 0) a) := by
      intro F a T' B' hz'
      rw [ih (some (rW 0)) (plLow rX) (regTail rW) T' B' hz'
        ((hXW.compose_left _).compose_right _) hXY' hWY'
        (fun i ↦ CtrlNe.some fun h ↦ hcX' ⟨i, h.symm⟩)
        (fun i ↦ CtrlNe.some (regTail_ne_zero rW i).symm) (fun i ↦ CtrlNe.some (hWY.ne 0 i)) _
        (fun i ↦ by rw [update_of_ne (regTail_ne_zero rW i), writeReg_apply_of_not_mem _ _ _ _
          (not_mem_of_disjoint hWY' i), regTail_apply, hclean]),
        localIdx_update_of_not_mem _ _ hcX',
        localIdx_writeReg_of_disjoint _ _ _ (QRegister.disjoint_comm.mp hXY'),
        writeReg_update_of_not_mem _ _ _ hcY', writeReg_writeReg]
      simp only [ctrlVal, update_self]
      congr 3
      funext i
      rw [update_of_ne (hWY.ne 0 i).symm, writeReg_apply_reg]
    have hβ : update β (rW 0) (ctrlVal c β * (β (rX (Fin.last m)) + 1)) =
        update (writeReg β rY (fun i ↦ β (rY i))) (rW 0)
          (ctrlVal c β * (β (rX (Fin.last m)) + 1)) := by rw [writeReg_self]
    -- CHECK B: match the four concatenations and the MSB-first output index.
    rw [plSteps, if_neg hB, runList_append, runList_append, runList_append, runList_append,
      runList_andNotSteps c _ _ htc (hcX _) (hcW 0) β (hclean 0), Option.bind_some, hβ,
      hstep _ _ T (min B (2 ^ m)) hzL, Option.bind_some, runList_cons, run_ctrlFlip (hcW 0),
      Option.bind_some, runList_nil, Option.bind_some, update_self, ctrlVal_update (hcW 0),
      ctrlVal_writeReg hcY, update_idem, hstep _ _ (fun j ↦ T (j + 2 ^ m)) (B - 2 ^ m) hzR,
      Option.bind_some,
      runList_unAndSteps c _ _ htc (hcX _) (hcW 0), update_idem,
      update_eq_self_iff.mpr (by rw [writeReg_apply_of_not_mem _ _ _ _ hcY', hclean])]
    · congr 2
      funext i
      rw [plIdxLast rX β]
      rcases bit_cases (β (rX (Fin.last m))) with hb | hb
      · simp only [hb, ZMod.val_zero, mul_zero, add_zero, zero_add, mul_one,
          CharTwo.add_self_eq_zero, zero_mul]
      · simp only [hb, ZMod.val_one, mul_one, one_add_one_zmod2, mul_zero, zero_mul,
          add_zero, zero_add]
    · rw [update_self, ctrlVal_update (hcW 0), ctrlVal_writeReg hcY, update_of_ne htc,
        writeReg_apply_of_not_mem _ _ _ _ htY, mul_add, mul_one, add_assoc,
        CharTwo.add_self_eq_zero, add_zero]

theorem runList_lookupStepListP {n : ℕ} (p : LookupParams) (data : LookupTable p)
    (rData : QRegister (p.m + p.w) n) (rAnc : QRegister p.m n) (hd : rData.DisjointWires rAnc)
    (β : BitAssignment n) (h0 : localIdx rAnc β = 0) :
    runList (lookupStepListP p data rData rAnc) β =
      some (writeReg β rData
        (basisBits (p.m + p.w) (tableXorPerm data.extend (localIdx rData β)))) := by
  have hXW : (addrReg p rData).DisjointWires rAnc := hd.compose_left _
  have hYX : (targetReg p rData).DisjointWires (addrReg p rData) :=
    rData.slice_disjoint_of_le 0 p.w p.w p.m _ _ (by omega)
  have hXY : (addrReg p rData).DisjointWires (targetReg p rData) :=
    QRegister.disjoint_comm.mp hYX
  have hWY : rAnc.DisjointWires (targetReg p rData) :=
    QRegister.disjoint_comm.mp (hd.compose_left _)
  have hz : ∀ j, j < 2 ^ p.m → p.L ≤ j → lookupWords data j = 0 := by
    intro j hj hjL
    simp [lookupWords, hj, LookupTable.extend, Nat.not_lt.mpr hjL]
  have hclean := bits_zero_of_localIdx_eq_zero rAnc β h0
  have hnone : ∀ (w : Wire n), CtrlNe none w := fun _ _ h ↦ by cases h
  -- Reuse the vendor's index-identity proof through its public theorem.
  calc
    _ = runList (lookupStepList p data rData rAnc) β := by
      rw [lookupStepListP, plRun _ _ _ _ _ _ _ _ hz hXW hXY hWY
        (fun _ ↦ hnone _) (fun _ ↦ hnone _) (fun _ ↦ hnone _) β hclean,
        lookupStepList, runList_lookupSteps _ _ _ _ _ _ _ hXW hXY hWY
        (fun _ ↦ hnone _) (fun _ ↦ hnone _) (fun _ ↦ hnone _) β hclean]
    _ = _ := runList_lookupStepList p data rData rAnc hd β h0

theorem lookupP_count_TOFF {n : ℕ} {Var : Type} [DecidableEq Var] (v : Var) (p : LookupParams)
    (data : LookupTable p) (rData : QRegister (p.m + p.w) n) (rAnc : QRegister p.m n) :
    (compileList v (lookupStepListP p data rData rAnc)).count PrimitiveGate.TOFF = 0 :=
  count_TOFF_compileList v _

def plCeil (L d : ℕ) : ℕ := (L + d - 1) / d

/-- Sum over internal levels before removing the free root. -/
def plNodes (m L : ℕ) : ℕ := ∑ j ∈ Finset.range m, plCeil L (2 ^ (j + 1))

theorem plNodes_succ (m L : ℕ) :
    plNodes (m + 1) L = plNodes m L + plCeil L (2 ^ (m + 1)) :=
  Finset.sum_range_succ (fun j ↦ plCeil L (2 ^ (j + 1))) m

theorem plCeil_zero (d : ℕ) (hd : 0 < d) : plCeil 0 d = 0 := by
  change (0 + d - 1) / d = 0
  exact Nat.div_eq_of_lt (by omega)

theorem plCeil_add (k r d : ℕ) (hd : 0 < d) (hk : d ∣ k) :
    plCeil (k + r) d = k / d + plCeil r d := by
  change (k + r + d - 1) / d = k / d + (r + d - 1) / d
  rw [show k + r + d - 1 = k + (r + d - 1) by omega, Nat.add_div_of_dvd_right hk]

theorem plCeil_split (L k d : ℕ) (hd : 0 < d) (hk : d ∣ k) :
    plCeil (min L k) d + plCeil (L - k) d = plCeil L d := by
  by_cases h : L ≤ k
  · rw [min_eq_left h, Nat.sub_eq_zero_of_le h, plCeil_zero d hd, add_zero]
  · have hfull : plCeil k d = k / d := by
      simpa only [Nat.add_zero, plCeil_zero d hd] using plCeil_add k 0 d hd hk
    rw [min_eq_right (by omega : k ≤ L), hfull, ← plCeil_add k (L - k) d hd hk,
      show k + (L - k) = L by omega]

/-- At heights at most m, all block widths divide the midpoint. -/
theorem plNodes_split (m L : ℕ) :
    plNodes m (min L (2 ^ m)) + plNodes m (L - 2 ^ m) = plNodes m L := by
  unfold plNodes
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro j hj
  exact plCeil_split L (2 ^ m) (2 ^ (j + 1)) (by positivity)
    (pow_dvd_pow 2 (Finset.mem_range.mp hj))

theorem plCeil_pos (L d : ℕ) (hL : 0 < L) (hd : 0 < d) : 0 < plCeil L d := by
  exact Nat.div_pos (by omega : d ≤ L + d - 1) hd

theorem plCeil_le_one (L d : ℕ) (h : L ≤ d) (hd : 0 < d) : plCeil L d ≤ 1 := by
  have hlt : (L + d - 1) / d < 2 := (Nat.div_lt_iff_lt_mul hd).mpr (by omega)
  exact Nat.le_of_lt_succ hlt

/-- A controlled subtree may charge every occupied node. At the top level
    andNotSteps is Clifford, so subtract one from the allowance there. -/
def plAllowance : Option (Wire n) → ℕ → ℕ
  | none, k => k - 1
  | some _, k => k

theorem plAndCount (w : ℕ) (rY : QRegister w n) (m : ℕ) (c : Option (Wire n))
    (rX rW : QRegister m n) (T : ℕ → BitAssignment w) (B : ℕ) :
    ((plSteps w rY m c rX rW T B).map Step.andCount).sum ≤ plAllowance c (plNodes m B) := by
  induction m generalizing c T B with
  | zero =>
    by_cases hB : B = 0 <;> simp [plSteps, hB, andCount_xorSteps]
  | succ m ih =>
    by_cases hB : B = 0
    · simp [plSteps, hB]
    have hL := ih (some (rW 0)) (plLow rX) (regTail rW) T (min B (2 ^ m))
    have hR := ih (some (rW 0)) (plLow rX) (regTail rW) (fun j ↦ T (j + 2 ^ m)) (B - 2 ^ m)
    simp only [plAllowance] at hL hR
    have hsum := plNodes_split m B
    have hroot := plCeil_pos B (2 ^ (m + 1)) (Nat.pos_of_ne_zero hB) (by positivity)
    -- CHECK C: reduce the optional-control counts before natural subtraction at the root.
    rw [plSteps, if_neg hB]
    simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero, andCount_ctrlFlip, andCount_unAndSteps]
    cases c with
    | none =>
      have hfree : ((andNotSteps none (rX (Fin.last m)) (rW 0)).map Step.andCount).sum = 0 := rfl
      rw [hfree, plAllowance, plNodes_succ]
      omega
    | some c =>
      have hcost := andCount_andNotSteps (some c) (rX (Fin.last m)) (rW 0)
      rw [plAllowance, plNodes_succ]
      omega

theorem lookupP_count_T {n : ℕ} {Var : Type} [DecidableEq Var] (v : Var) (p : LookupParams)
    (data : LookupTable p) (rData : QRegister (p.m + p.w) n) (rAnc : QRegister p.m n) :
    (compileList v (lookupStepListP p data rData rAnc)).count PrimitiveGate.T ≤ 4 * prunedAnds p.m p.L := by
  apply (count_T_compileList v _).trans
  exact Nat.mul_le_mul_left 4
    (plAndCount p.w (targetReg p rData) p.m none (addrReg p rData) rAnc (lookupWords data) p.L)

theorem prunedAnds_reiher : prunedAnds 9 404 = 406 := by decide
theorem prunedAnds_li : prunedAnds 10 526 = 530 := by decide

theorem plNodes_le (m L : ℕ) (h : L ≤ 2 ^ m) : plNodes m L ≤ 2 ^ m - 1 := by
  induction m generalizing L with
  | zero => simp [plNodes]
  | succ m ih =>
    have hp : 2 ^ (m + 1) = 2 ^ m * 2 := pow_succ _ _
    have hp0 : 0 < 2 ^ m := by positivity
    have hL := ih (min L (2 ^ m)) (min_le_right _ _)
    have hR := ih (L - 2 ^ m) (by omega)
    have htop := plCeil_le_one L (2 ^ (m + 1)) h (by positivity)
    have hsum := plNodes_split m L
    rw [plNodes_succ]
    omega

theorem prunedAnds_le (m L : ℕ) (h : L ≤ 2 ^ m) : prunedAnds m L ≤ 2 ^ m - 1 := by
  change plNodes m L - 1 ≤ 2 ^ m - 1
  exact (Nat.sub_le _ _).trans (plNodes_le m L h)

end QC14.PrunedLookup
