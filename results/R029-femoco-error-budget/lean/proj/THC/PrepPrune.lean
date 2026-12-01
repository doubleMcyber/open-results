/-
Copyright 2026 QC14 contributors. Licensed under the Apache License, Version 2.0.
-/
module

public import THC.PrepPhase

/-! P4.8d (lead skeleton): the retained PREP stage of `THC.PrepRetain.stage` with its high-address
lookup pruned to the live blocks `pfBlocks s d` (`PrunedLookup.plSteps`), at W's own split
`s = lkSplit m w`, so the bank layout, `lk` offsets and the stage image `liveBits` are unchanged
(DESIGN rank 2 without the split change; draft `workers_codex/cx_p48d/PrepWideY.lean`).
FROZEN on lead approval: `stageTZ` (body), the signature of `stageZ` and the statements of
`stageZ_count`, `stageZ_kraus`. The body of `stageZ` and every other declaration are
worker-defined (prefix `pz`, never `private`). The body is `pzSteps` (worker p48z). -/

@[expose] public section

namespace QC14.PrepPrune

open QuantumComputation QuantumComputation.Specs Matrix Finset Operator QProg
open QuantumComputation.Specs.ArcsinImpl
open QuantumComputation.Specs.SelectSwapImpl QuantumComputation.Specs.Mbl2Impl
open QC14.AliasCircuitM QC14.AliasCircuitS QC14.LookupKraus QC14.WeightsC QC14.PrunedLookup
open QC14.PrepRetain QC14.PrepPhase
open scoped Matrix

def stageTZ (m w d : ℕ) : ℕ :=
  let s := lkSplit m w
  4 * (prunedAnds (m - s) (PhaseLeaf.pfBlocks s d) + (2 ^ s - 1) * w)

variable {n m w : ℕ}

/-- Bitwise extension, including natural addresses outside the Fin table. -/
theorem pzRow_zero (tab : Fin (2 ^ m) → BitAssignment w) (d : ℕ)
    (hz : ∀ x : Fin (2 ^ m), d ≤ x.val → tab x = 0) (x : ℕ) (hx : d ≤ x) :
    TableLookupSteps.tableBits w (fTab (amTable tab)) x = 0 := by
  by_cases h : x < 2 ^ m
  · exact (hbits (amTable tab) x h).trans ((amWords tab ⟨x, h⟩).trans (hz ⟨x, h⟩ hx))
  · funext i
    simp [TableLookupSteps.tableBits, fTab, h]

/-- Applies to the zero lanes of the last partially occupied word as well. -/
theorem pzWideBit_zero (s d : ℕ) (tab : Fin (2 ^ m) → BitAssignment w)
    (hz : ∀ x : Fin (2 ^ m), d ≤ x.val → tab x = 0) (j : ℕ) (q : Fin (2 ^ s * w))
    (hq : d ≤ q.val / w + 2 ^ s * j) : wideTab s w (fTab (amTable tab)) j q = 0 := by
  unfold wideTab
  exact congrFun (pzRow_zero tab d hz _ hq) _

theorem pzCeil_cover (s d : ℕ) : d ≤ 2 ^ s * PhaseLeaf.pfBlocks s d := by
  unfold PhaseLeaf.pfBlocks
  have hp := Nat.two_pow_pos s
  have hdiv := Nat.div_add_mod (d + 2 ^ s - 1) (2 ^ s)
  have hmod := Nat.mod_lt (d + 2 ^ s - 1) hp
  omega

theorem pzWide_zero (s d : ℕ) (tab : Fin (2 ^ m) → BitAssignment w)
    (hz : ∀ x : Fin (2 ^ m), d ≤ x.val → tab x = 0) (j : ℕ)
    (hj : PhaseLeaf.pfBlocks s d ≤ j) : wideTab s w (fTab (amTable tab)) j = 0 := by
  funext q
  exact pzWideBit_zero s d tab hz j q
    ((pzCeil_cover s d).trans ((Nat.mul_le_mul_left (2 ^ s) hj).trans (Nat.le_add_left _ _)))

/-- `mbl2Stage1` with its high lookup pruned to the first `pfBlocks s d` blocks. -/
def pzSteps (p : LookupParams) (s : ℕ) (hs : s ≤ p.m) (d : ℕ) (f : ℕ → ℕ)
    (rData : QRegister (p.m + p.w) n) (bank : QRegister (2 ^ s * p.w) n)
    (rW : QRegister (p.m - s) n) (ci : Wire n) : List (TableLookupSteps.Step n) :=
  plSteps (2 ^ s * p.w) bank (p.m - s) none (rData.slice (p.w + s) (p.m - s) (by omega))
      rW (wideTab s p.w f) (PhaseLeaf.pfBlocks s d) ++
    TableLookupSteps.swapTree ci p.w (TableLookupSteps.dataBlock s p.w bank) s
      (rData.slice p.w s (by omega)) ++
    copySteps p.w (TableLookupSteps.dataBlock s p.w bank 0) (rData.slice 0 p.w (by omega))

/-- A clean high work register suffices for the prefix substitution. -/
theorem pzRun_eq (p : LookupParams) (s : ℕ) (hs : s ≤ p.m) (d : ℕ) (f : ℕ → ℕ)
    (rData : QRegister (p.m + p.w) n) (bank : QRegister (2 ^ s * p.w) n)
    (rW : QRegister (p.m - s) n) (ci : Wire n)
    (hz : ∀ j, j < 2 ^ (p.m - s) → PhaseLeaf.pfBlocks s d ≤ j → wideTab s p.w f j = 0)
    (hXW : (rData.slice (p.w + s) (p.m - s) (by omega)).DisjointWires rW)
    (hXB : (rData.slice (p.w + s) (p.m - s) (by omega)).DisjointWires bank)
    (hWB : rW.DisjointWires bank) (β : BitAssignment n) (hW : ∀ i, β (rW i) = 0) :
    TableLookupSteps.runList (pzSteps p s hs d f rData bank rW ci) β =
      TableLookupSteps.runList (mbl2Stage1 p s hs f rData bank rW ci) β := by
  simp only [pzSteps, mbl2Stage1, TableLookupSteps.runList_append]
  rw [plRun _ _ _ _ _ _ _ _ hz hXW hXB hWB (fun _ ↦ TableLookupSteps.ctrlNe_none _)
      (fun _ ↦ TableLookupSteps.ctrlNe_none _) (fun _ ↦ TableLookupSteps.ctrlNe_none _) β hW,
    TableLookupSteps.runList_lookupSteps _ _ _ _ _ _ _ hXW hXB hWB
      (fun _ ↦ TableLookupSteps.ctrlNe_none _) (fun _ ↦ TableLookupSteps.ctrlNe_none _)
      (fun _ ↦ TableLookupSteps.ctrlNe_none _) β hW]

theorem pzSteps_ac (p : LookupParams) (s : ℕ) (hs : s ≤ p.m) (d : ℕ) (f : ℕ → ℕ)
    (rData : QRegister (p.m + p.w) n) (bank : QRegister (2 ^ s * p.w) n)
    (rW : QRegister (p.m - s) n) (ci : Wire n) :
    ac (pzSteps p s hs d f rData bank rW ci) + p.w ≤
      prunedAnds (p.m - s) (PhaseLeaf.pfBlocks s d) + 2 ^ s * p.w := by
  have hP : ac (plSteps (2 ^ s * p.w) bank (p.m - s) none
      (rData.slice (p.w + s) (p.m - s) (by omega)) rW (wideTab s p.w f)
      (PhaseLeaf.pfBlocks s d)) ≤ prunedAnds (p.m - s) (PhaseLeaf.pfBlocks s d) :=
    plAndCount _ _ _ _ _ _ _ _
  have hS := ac_swapTree ci p.w (TableLookupSteps.dataBlock s p.w bank) s
    (rData.slice p.w s (by omega))
  have hC := ac_copySteps p.w (TableLookupSteps.dataBlock s p.w bank 0)
    (rData.slice 0 p.w (by omega))
  simp only [pzSteps, ac_append]
  omega

section Contracts

variable {Var : Type} (v : Var) (W : SelectPauliImpl.Wires m w n)
  (tab : Fin (2 ^ m) → BitAssignment w) (lk : QRegister (amWork m w) n)
  (bank : QRegister (bankWidth m w) n) (d : ℕ)

noncomputable def stageZ : DynamicCircuit Var n :=
  TableLookupSteps.compileList v (pzSteps (amParams m w) (lkSplit m w)
    (by change lkSplit m w ≤ m; unfold lkSplit; omega) d (fTab (amTable tab)) (amReg W) bank
    (lk.slice (bankWidth m w) (m - lkSplit m w) (by dsimp [amWork, bankWidth]; omega))
    (lk ⟨bankWidth m w + (m - lkSplit m w), by dsimp [amWork, bankWidth]; omega⟩))

theorem stageZ_count : (stageZ v W tab lk bank d).count PrimitiveGate.TOFF = 0 ∧
    (stageZ v W tab lk bank d).count PrimitiveGate.T ≤ stageTZ m w d := by
  refine ⟨TableLookupSteps.count_TOFF_compileList _ _, ?_⟩
  unfold stageZ stageTZ
  have h1 := TableLookupSteps.count_T_compileList v (pzSteps (amParams m w) (lkSplit m w)
    (by change lkSplit m w ≤ m; unfold lkSplit; omega) d (fTab (amTable tab)) (amReg W) bank
    (lk.slice (bankWidth m w) (m - lkSplit m w) (by dsimp [amWork, bankWidth]; omega))
    (lk ⟨bankWidth m w + (m - lkSplit m w), by dsimp [amWork, bankWidth]; omega⟩))
  have h2 := pzSteps_ac (amParams m w) (lkSplit m w)
    (by change lkSplit m w ≤ m; unfold lkSplit; omega) d (fTab (amTable tab)) (amReg W) bank
    (lk.slice (bankWidth m w) (m - lkSplit m w) (by dsimp [amWork, bankWidth]; omega))
    (lk ⟨bankWidth m w + (m - lkSplit m w), by dsimp [amWork, bankWidth]; omega⟩)
  change _ ≤ 4 * ac _ at h1
  change ac _ + w ≤ prunedAnds (m - lkSplit m w) (PhaseLeaf.pfBlocks (lkSplit m w) d) +
    2 ^ lkSplit m w * w at h2
  have h4 : (2 ^ lkSplit m w - 1) * w + w = 2 ^ lkSplit m w * w := by
    obtain ⟨k, hk⟩ : ∃ k, 2 ^ lkSplit m w = k + 1 :=
      ⟨2 ^ lkSplit m w - 1, by have := @Nat.one_le_two_pow (lkSplit m w); omega⟩
    rw [hk, Nat.add_sub_cancel]
    ring
  dsimp only
  omega

variable [DecidableEq Var] [NeZero (2 ^ n)]
  (hDl : (amReg W).DisjointWires lk) (hDb : (amReg W).DisjointWires bank)
  (hlb : lk.DisjointWires bank)

include hDl hDb hlb in
theorem stageZ_kraus (hz : ∀ x : Fin (2 ^ m), d ≤ x.val → tab x = 0) :
    ∃ R, LowerKraus (stageZ v W tab lk bank d).compile R ∧
    ∀ β, localIdx lk β = 0 → localIdx bank β = 0 →
      R *ᵥ ket β = ket (liveBits W tab bank β) := by
  have hs : lkSplit m w ≤ (amParams m w).m := by change lkSplit m w ≤ m; unfold lkSplit; omega
  have hs' : lkSplit m w ≤ m := hs
  obtain ⟨R1, hK1, hR1, -⟩ := TableLookupSteps.exists_lowerKraus_compileList v
    (pzSteps (amParams m w) (lkSplit m w) hs d (fTab (amTable tab)) (amReg W) bank
      (lk.slice (bankWidth m w) (m - lkSplit m w) (by dsimp [amWork, bankWidth]; omega))
      (lk ⟨bankWidth m w + (m - lkSplit m w), by dsimp [amWork, bankWidth]; omega⟩))
  refine ⟨R1, hK1, fun β hl hb ↦ ?_⟩
  have hl0 := (QC14.localIdx_eq_zero_iff lk β).1 hl
  have hb0 := (QC14.localIdx_eq_zero_iff bank β).1 hb
  have hBA : bank.DisjointWires (amReg W) := QRegister.disjoint_comm.mp hDb
  have hlYs : ((amReg W).slice w (lkSplit m w) (by unfold lkSplit; omega)).DisjointWires
      ((amReg W).slice 0 w (by omega)) :=
    QRegister.disjoint_comm.mp
      (QRegister.slice_disjoint_of_le (amReg W) _ _ _ _ (by omega) (by omega) (by omega))
  obtain ⟨β1, hrun, hfr, hY, hDc⟩ := runList_mbl2Stage1 (amParams m w) (lkSplit m w) hs
    (fTab (amTable tab)) (amReg W) bank
    (lk.slice (bankWidth m w) (m - lkSplit m w) (by dsimp [amWork, bankWidth]; omega))
    (lk ⟨bankWidth m w + (m - lkSplit m w), by dsimp [amWork, bankWidth]; omega⟩)
    (hBA.compose_right _) (hBA.compose_right _) ((QRegister.disjoint_comm.mp hlb).compose_right _)
    (hBA.compose_right _) hlYs ((hDl.compose_left _).compose_right _)
    (fun ⟨j, h⟩ ↦ hlb.ne _ j h.symm) (fun ⟨i, h⟩ ↦ hDl.ne _ _ h)
    β hb0 (fun _ ↦ hl0 _) (hl0 _)
  have heq := pzRun_eq (amParams m w) (lkSplit m w) hs d (fTab (amTable tab)) (amReg W) bank
    (lk.slice (bankWidth m w) (m - lkSplit m w) (by dsimp [amWork, bankWidth]; omega))
    (lk ⟨bankWidth m w + (m - lkSplit m w), by dsimp [amWork, bankWidth]; omega⟩)
    (fun j _ hj ↦ pzWide_zero (lkSplit m w) d tab hz j hj)
    ((hDl.compose_left _).compose_right _) (hDb.compose_left _) (hlb.compose_left _)
    β (fun _ ↦ hl0 _)
  show _ = TableLookupSteps.ket (liveBits W tab bank β)
  refine (hR1 β β1 (heq.trans hrun)).trans ?_
  congr 1
  obtain ⟨hm, hdv⟩ := split_mod_div _ (TableLookupSteps.localIdx ((amReg W).slice (w + lkSplit m w)
    (m - lkSplit m w) (by unfold lkSplit; omega)) β : ℕ) (lkSplit m w)
    (TableLookupSteps.localIdx ((amReg W).slice w (lkSplit m w) (by unfold lkSplit; omega)) β).isLt
  have hrow := pwRow_split W β
  funext q
  unfold liveBits
  by_cases hqD : q ∈ Set.range bank.wires
  · obtain ⟨j, rfl⟩ := hqD
    refine (hDc j).trans ?_
    have hne : ∀ i, bank.wires j ≠ W.sw i := fun i h ↦ pwSw_bank W bank hDb i j h.symm
    rw [pwAmFlip_off W tab _ _ hne]
    refine Eq.trans ?_ (pwBankFlip_bank W tab bank β j).symm
    rw [hb0 j, zero_add]
    unfold bankBits
    dsimp only
    rw [hrow, hm, hdv]
  · by_cases hqY : q ∈ Set.range ((amReg W).slice 0 w (by omega)).wires
    · obtain ⟨i, rfl⟩ := hqY
      refine (hY i).trans ?_
      have ht : ((amReg W).slice 0 w (by omega)).wires i = W.sw i := amTarget W i
      rw [ht, pwAmFlip_sw, pwBankFlip_off W tab bank β (W.sw i) (fun ⟨j, h⟩ ↦ pwSw_bank W bank hDb i j h.symm),
        pwAmRow_bankFlip W tab bank hDb]
      congr 1
      rw [← hrow]
      exact congrFun (hbits (amTable tab) _ (amRow W β).isLt) i |>.trans
        (congrFun (amWords tab (amRow W β)) i)
    · refine (hfr q hqD hqY).trans ?_
      have hne : ∀ i, q ≠ W.sw i := fun i h ↦ hqY ⟨i, (amTarget W i).trans h.symm⟩
      rw [pwAmFlip_off W tab _ _ hne, pwBankFlip_off W tab bank β _ hqD]

end Contracts

end QC14.PrepPrune
