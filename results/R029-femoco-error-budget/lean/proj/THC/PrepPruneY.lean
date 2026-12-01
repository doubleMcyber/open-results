/-
Copyright 2026 QC14 contributors. Licensed under the Apache License, Version 2.0.
-/
module

public import THC.PrepPrune

/-! P4.8f (lead skeleton): the retained PREP stage and its close at the narrower split
`splitY m w = lkSplit m (2 * w)` (5 at both FeMoco pins; W's `lkSplit m w` is 5 / 6), run
INSIDE W's registers: the stage bank is the prefix `[0, 2 ^ splitY m w * w)` of W's bank
(`bankWidth m w = 2 ^ lkSplit m w * w` wires), the rest of the bank stays zero; the stage and
close helpers live in W's `lk : QRegister (amWork m w) n` (worker chooses the offsets; the
unused front `[0, bankWidth m w)` of `lk` and the phase-leaf region are available).
Design: DESIGN rank 2 (`workers_codex/cx_p48/DESIGN.md`), draft `workers_codex/cx_p48d/`.
FROZEN on lead approval: `splitY`, `stageTY`, `bankLiveY`, `closeTY`, `bankBitsY`, `bankFlipY`,
`liveBitsY` (bodies), the signatures of `stageY`, `closeY` and the statements of
`stageY_count`, `stageY_kraus`, `closeY_count`, `closeY_kraus`. The bodies of `stageY`,
`closeY` and every other declaration are worker-defined (prefix `py`, never `private`).
Suggested bodies: `stageY` = `PrepPrune.pzSteps` at split `splitY m w` on `bank.slice 0 _`;
`closeY` = `PrepPhase.closePF`'s copy plus `lkMbuTree` over the first `2 ^ splitY m w * w`
bank wires with `PrepPhase.pfMbl2Leaf` at split `splitY m w`, live `bankLiveY m w d`. -/

@[expose] public section

namespace QC14.PrepPruneY

open QuantumComputation QuantumComputation.Specs Matrix Finset Operator QProg
open QuantumComputation.Specs.ArcsinImpl
open QuantumComputation.Specs.SelectSwapImpl QuantumComputation.Specs.Mbl2Impl
open QC14.AliasCircuitM QC14.AliasCircuitS QC14.LookupKraus QC14.WeightsC QC14.PrunedLookup
open QC14.PrepRetain QC14.PrepPhase QC14.PrepPrune
open scoped Matrix

/-- The narrower forward split: `lkSplit` at twice the word width. -/
def splitY (m w : ℕ) : ℕ := lkSplit m (2 * w)

def stageTY (m w d : ℕ) : ℕ :=
  let s := splitY m w
  4 * (prunedAnds (m - s) (PhaseLeaf.pfBlocks s d) + (2 ^ s - 1) * w)

/-- Live bank addresses at the split `splitY m w`. -/
def bankLiveY (m w d : ℕ) : ℕ := 2 ^ splitY m w * PhaseLeaf.pfBlocks (splitY m w) d

def closeTY (m w d : ℕ) : ℕ := PhaseLeaf.pfT m (m / 2) (bankLiveY m w d)

variable {n m w : ℕ}

/-- The bank image at split `splitY m w`, zero-extended to W's bank width. -/
noncomputable def bankBitsY (tab : Fin (2 ^ m) → BitAssignment w) (addr : Fin (2 ^ m)) :
    BitAssignment (bankWidth m w) := fun j ↦
  let s := splitY m w
  if h : j.val < 2 ^ s * w then
    swTab s w (fTab (amTable tab)) (addr.val % 2 ^ s) (addr.val / 2 ^ s) ⟨j.val, h⟩
  else 0

noncomputable def bankFlipY (W : SelectPauliImpl.Wires m w n) (tab : Fin (2 ^ m) → BitAssignment w)
    (bank : QRegister (bankWidth m w) n) (β : BitAssignment n) : BitAssignment n :=
  writeReg β bank (fun j ↦ β (bank j) + bankBitsY tab (amRow W β) j)

noncomputable def liveBitsY (W : SelectPauliImpl.Wires m w n) (tab : Fin (2 ^ m) → BitAssignment w)
    (bank : QRegister (bankWidth m w) n) (β : BitAssignment n) : BitAssignment n :=
  amFlip W tab (bankFlipY W tab bank β)

theorem py_split_le (m w : ℕ) : splitY m w ≤ lkSplit m w ∧ lkSplit m w ≤ splitY m w + 1 := by
  unfold splitY lkSplit
  rcases Nat.eq_zero_or_pos w with rfl | hw
  · simp
  · rw [mul_comm, Nat.log_mul_base (by norm_num) (by omega)]
    omega

theorem py_m (m w : ℕ) : splitY m w ≤ m := by unfold splitY lkSplit; omega

theorem py_bank (m w : ℕ) : 0 + 2 ^ splitY m w * w ≤ bankWidth m w := by
  rw [zero_add]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) (py_split_le m w).1)

theorem py_work (m w : ℕ) : m - splitY m w + 1 ≤ amWork m w := by
  have := py_split_le m w
  dsimp only [amWork]
  omega

theorem py_leaf (m w : ℕ) : 2 ^ splitY m w * w + (m - splitY m w) + 1 +
    (2 ^ (m / 2) * 1 + (m - m / 2) + 1) ≤ amWork m w := by
  have h := py_split_le m w
  have hk : lkSplit m w ≤ m := by unfold lkSplit; omega
  dsimp only [amWork]
  rcases Nat.eq_zero_or_pos w with rfl | hw
  · have he : splitY m 0 = lkSplit m 0 := by simp [splitY]
    rw [he]
  · rcases (show lkSplit m w = splitY m w ∨ lkSplit m w = splitY m w + 1 by omega) with he | he
    · rw [he]
    · have hp : 2 ^ lkSplit m w * w = 2 * (2 ^ splitY m w * w) := by rw [he, pow_succ]; ring
      have h1 : 1 ≤ 2 ^ splitY m w * w := Nat.one_le_iff_ne_zero.mpr (by positivity)
      omega

/-- The stage bank: the first `2 ^ splitY m w * w` wires of W's bank. -/
abbrev pyBank (bank : QRegister (bankWidth m w) n) : QRegister (2 ^ splitY m w * w) n :=
  bank.slice 0 (2 ^ splitY m w * w) (py_bank m w)

/-- The stage high work register: the front of `lk`. -/
abbrev pyW (lk : QRegister (amWork m w) n) : QRegister (m - splitY m w) n :=
  lk.slice 0 (m - splitY m w) (by have := py_work m w; omega)

abbrev pyCi (lk : QRegister (amWork m w) n) : Wire n :=
  lk ⟨m - splitY m w, by have := py_work m w; omega⟩

/-- The stage bank image (the live part of `bankBitsY`). -/
noncomputable def pyBits (tab : Fin (2 ^ m) → BitAssignment w) (addr : Fin (2 ^ m)) :
    BitAssignment (2 ^ splitY m w * w) :=
  swTab (splitY m w) w (fTab (amTable tab)) (addr.val % 2 ^ splitY m w) (addr.val / 2 ^ splitY m w)

section Pointwise

variable (W : SelectPauliImpl.Wires m w n) (tab : Fin (2 ^ m) → BitAssignment w)
  (bank : QRegister (bankWidth m w) n)

theorem pyBank_apply (j : Fin (2 ^ splitY m w * w)) :
    (pyBank bank).wires j = bank.wires ⟨j.val, by have := py_bank m w; omega⟩ :=
  (QRegister.slice_apply bank 0 _ (py_bank m w) j).trans
    (congrArg (fun x ↦ bank x) (Fin.ext (Nat.zero_add _)))

theorem pyBankBits_lt (x : Fin (2 ^ m)) (j : Fin (2 ^ splitY m w * w))
    (hj : j.val < bankWidth m w) : bankBitsY tab x ⟨j.val, hj⟩ = pyBits tab x j := by
  unfold bankBitsY
  dsimp only
  split_ifs with h
  · rfl
  · exact absurd j.isLt h

theorem pyBankBits_ge (x : Fin (2 ^ m)) (j : Fin (bankWidth m w))
    (hj : 2 ^ splitY m w * w ≤ j.val) : bankBitsY tab x j = 0 := by
  unfold bankBitsY
  dsimp only
  rw [dif_neg (not_lt.mpr hj)]

theorem pyFlip_bank (β : BitAssignment n) (j : Fin (bankWidth m w)) :
    bankFlipY W tab bank β (bank j) = β (bank j) + bankBitsY tab (amRow W β) j :=
  TableLookupSteps.writeReg_apply_reg _ _ _ j

theorem pyFlip_off (β : BitAssignment n) (q : Wire n) (hq : q ∉ Set.range bank.wires) :
    bankFlipY W tab bank β q = β q :=
  TableLookupSteps.writeReg_apply_of_not_mem _ _ _ _ hq

theorem pyAmRow_flip (hDb : (amReg W).DisjointWires bank) (β : BitAssignment n) :
    amRow W (bankFlipY W tab bank β) = amRow W β := by
  unfold amRow
  apply congrArg (basisBits m).symm
  funext i
  exact pyFlip_off W tab bank β _ (fun ⟨j, hj⟩ ↦ pwXw_bank W bank hDb i j hj.symm)

/-- The packed address read by the stage at split `splitY m w`. -/
theorem pyRow_split (β : BitAssignment n) :
    ((amRow W β : Fin (2 ^ m)) : ℕ) =
      (TableLookupSteps.localIdx ((amReg W).slice w (splitY m w)
        (by have := py_m m w; omega)) β : ℕ) +
        2 ^ splitY m w * (TableLookupSteps.localIdx ((amReg W).slice (w + splitY m w)
          (m - splitY m w) (by have := py_m m w; omega)) β : ℕ) := by
  rw [← amAddrRow W β]
  rw [TableLookupSteps.localIdx_val_split (TableLookupImpl.addrReg (amParams m w) (amReg W))
    (splitY m w) (m - splitY m w)
    (by have : (amParams m w).m = m := rfl; have := py_m m w; omega)]
  simp only [TableLookupSteps.localIdx_slice_slice, add_zero]

theorem pyLt (i : Fin w) : i.val < 2 ^ splitY m w * w := by
  have := @Nat.one_le_two_pow (splitY m w)
  have := i.isLt
  nlinarith

theorem pyBits0 (x : Fin (2 ^ m)) (i : Fin w) :
    pyBits tab x ⟨i.val, pyLt i⟩ = tab x i := by
  have h1 : (i : ℕ) / w = 0 := Nat.div_eq_of_lt i.isLt
  have h2 : (i : ℕ) % w = i := Nat.mod_eq_of_lt i.isLt
  unfold pyBits swTab
  simp only [h1, h2, Fin.eta]
  rw [swapSrc_zero _ _ (Nat.mod_lt _ (by positivity)), Nat.mod_add_div]
  exact (congrFun (hbits (amTable tab) _ x.isLt) i).trans (congrFun (amWords tab x) i)

theorem pyBlock_eq (i : Fin w) :
    TableLookupSteps.dataBlock (splitY m w) w (pyBank bank) 0 i =
      bank ⟨i.val, pwLt i⟩ := by
  unfold TableLookupSteps.dataBlock
  rw [QRegister.slice_apply, QRegister.slice_apply]
  congr 1
  ext
  simp

end Pointwise

section Contracts

variable {Var : Type} (v : Var) (W : SelectPauliImpl.Wires m w n)
  (tab : Fin (2 ^ m) → BitAssignment w) (lk : QRegister (amWork m w) n)
  (bank : QRegister (bankWidth m w) n) (d : ℕ)

noncomputable def stageY : DynamicCircuit Var n :=
  TableLookupSteps.compileList v (pzSteps (amParams m w) (splitY m w) (py_m m w) d
    (fTab (amTable tab)) (amReg W) (pyBank bank) (pyW lk) (pyCi lk))

/-- The phase-leaf erase of the stage bank at split `splitY m w`, live `bankLiveY m w d`. -/
noncomputable def pyErase : DynamicCircuit Var n :=
  lkMbuTree v (fun j ↦ pyBank bank j)
    (pfMbl2Leaf v (amParams m w) (splitY m w) (m / 2) (bankLiveY m w d) (py_m m w)
      (by change m / 2 ≤ m; omega) (amTable tab) (amReg W) lk (py_leaf m w))
    (List.finRange (2 ^ splitY m w * w)) (fun _ ↦ 0)

noncomputable def closeY : DynamicCircuit Var n :=
  .seq (TableLookupSteps.compileList v (copySteps w
    (TableLookupSteps.dataBlock (splitY m w) w (pyBank bank) 0)
    (TableLookupImpl.targetReg (amParams m w) (amReg W)))) (pyErase v W tab lk bank d)

theorem stageY_count : (stageY v W tab lk bank d).count PrimitiveGate.TOFF = 0 ∧
    (stageY v W tab lk bank d).count PrimitiveGate.T ≤ stageTY m w d := by
  refine ⟨TableLookupSteps.count_TOFF_compileList _ _, ?_⟩
  unfold stageY stageTY
  have h1 := TableLookupSteps.count_T_compileList v (pzSteps (amParams m w) (splitY m w)
    (py_m m w) d (fTab (amTable tab)) (amReg W) (pyBank bank) (pyW lk) (pyCi lk))
  have h2 := pzSteps_ac (amParams m w) (splitY m w) (py_m m w) d (fTab (amTable tab)) (amReg W)
    (pyBank bank) (pyW lk) (pyCi lk)
  change _ ≤ 4 * ac _ at h1
  change ac _ + w ≤ prunedAnds (m - splitY m w) (PhaseLeaf.pfBlocks (splitY m w) d) +
    2 ^ splitY m w * w at h2
  have h4 : (2 ^ splitY m w - 1) * w + w = 2 ^ splitY m w * w := by
    obtain ⟨k, hk⟩ : ∃ k, 2 ^ splitY m w = k + 1 :=
      ⟨2 ^ splitY m w - 1, by have := @Nat.one_le_two_pow (splitY m w); omega⟩
    rw [hk, Nat.add_sub_cancel]
    ring
  dsimp only
  omega

theorem closeY_count : (closeY v W tab lk bank d).count PrimitiveGate.TOFF = 0 ∧
    (closeY v W tab lk bank d).count PrimitiveGate.T ≤ closeTY m w d := by
  constructor
  · have h3 := lkMbuTree_count v (fun j ↦ pyBank bank j)
        (pfMbl2Leaf v (amParams m w) (splitY m w) (m / 2) (bankLiveY m w d) (py_m m w)
          (by change m / 2 ≤ m; omega) (amTable tab) (amReg W) lk (py_leaf m w))
        PrimitiveGate.TOFF 0
        (fun q ↦ by simp) (fun q ↦ by simp)
        (fun r ↦ (PhaseLeaf.pfLeafCirc_count_TOFF v _ _ _ _ _ _ _ _ _).le)
        (List.finRange (2 ^ splitY m w * w)) (fun _ ↦ 0)
    unfold closeY pyErase
    simp only [DynamicCircuit.count, TableLookupSteps.count_TOFF_compileList]
    omega
  · have h3 : (pyErase v W tab lk bank d).count PrimitiveGate.T ≤ closeTY m w d :=
      lkMbuTree_count v _ _ _ _ (fun q ↦ by simp) (fun q ↦ by simp)
        (fun r ↦ PhaseLeaf.pfLeafCirc_count_T v _ _ _ (by change m / 2 ≤ m; omega) _ _ _ _ _ _)
        _ _
    have h1 := TableLookupSteps.count_T_compileList v (copySteps w
      (TableLookupSteps.dataBlock (splitY m w) w (pyBank bank) 0)
      (TableLookupImpl.targetReg (amParams m w) (amReg W)))
    have h2 := ac_copySteps w (TableLookupSteps.dataBlock (splitY m w) w (pyBank bank) 0)
      (TableLookupImpl.targetReg (amParams m w) (amReg W))
    change _ ≤ 4 * ac _ at h1
    unfold closeY
    simp only [DynamicCircuit.count]
    omega

/-- The bank parity at split `splitY m w` vanishes from `bankLiveY m w d` on. -/
theorem pyBank_zero (hz : ∀ x : Fin (2 ^ m), d ≤ x.val → tab x = 0)
    (r : Fin (2 ^ splitY m w * w) → ZMod 2) :
    ∀ x, bankLiveY m w d ≤ x →
      tableBits 1 (gTab2 (amParams m w) (splitY m w) (fTab (amTable tab)) r) x 0 = 0 := by
  intro x hx
  have hP : 0 < 2 ^ splitY m w := Nat.two_pow_pos _
  have h1 : d ≤ 2 ^ splitY m w * PhaseLeaf.pfBlocks (splitY m w) d := by
    unfold PhaseLeaf.pfBlocks
    have := Nat.div_add_mod (d + 2 ^ splitY m w - 1) (2 ^ splitY m w)
    have := Nat.mod_lt (d + 2 ^ splitY m w - 1) hP
    omega
  have h2 : 2 ^ splitY m w * PhaseLeaf.pfBlocks (splitY m w) d ≤
      2 ^ splitY m w * (x / 2 ^ splitY m w) :=
    Nat.mul_le_mul_left _ ((Nat.le_div_iff_mul_le hP).2 (by
      rw [mul_comm]; exact hx))
  have hzero : ∀ y, d ≤ y → ∀ i,
      TableLookupSteps.tableBits w (fTab (amTable tab)) y i = 0 := by
    intro y hy i
    have hf0 : fTab (amTable tab) y = 0 := by
      unfold fTab
      split_ifs with h
      · change ((amTable tab).extend ⟨y, h⟩ : ℕ) = 0
        rw [amExtend tab ⟨y, h⟩, hz ⟨y, h⟩ hy,
          (basisBits w).symm_apply_eq.2 (basisBits_zero w).symm]
        simp
      · rfl
    simp [TableLookupSteps.tableBits, hf0]
  show TableLookupSteps.tableBits 1 _ x 0 = 0
  rw [gTab2_bit]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  unfold swTab
  exact mul_eq_zero_of_right _ (hzero _ (by omega) _)

variable [DecidableEq Var] [NeZero (2 ^ n)]
  (hDl : (amReg W).DisjointWires lk) (hDb : (amReg W).DisjointWires bank)
  (hlb : lk.DisjointWires bank)

include hDl hDb hlb in
theorem stageY_kraus (hz : ∀ x : Fin (2 ^ m), d ≤ x.val → tab x = 0) :
    ∃ R, LowerKraus (stageY v W tab lk bank d).compile R ∧
    ∀ β, localIdx lk β = 0 → localIdx bank β = 0 →
      R *ᵥ ket β = ket (liveBitsY W tab bank β) := by
  have hs : splitY m w ≤ (amParams m w).m := py_m m w
  have hs' : splitY m w ≤ m := hs
  obtain ⟨R1, hK1, hR1, -⟩ := TableLookupSteps.exists_lowerKraus_compileList v
    (pzSteps (amParams m w) (splitY m w) hs d (fTab (amTable tab)) (amReg W) (pyBank bank)
      (pyW lk) (pyCi lk))
  refine ⟨R1, hK1, fun β hl hb ↦ ?_⟩
  have hl0 := (QC14.localIdx_eq_zero_iff lk β).1 hl
  have hb0 := (QC14.localIdx_eq_zero_iff bank β).1 hb
  have hBA : (pyBank bank).DisjointWires (amReg W) :=
    (QRegister.disjoint_comm.mp hDb).compose_left _
  have hlB : lk.DisjointWires (pyBank bank) := hlb.compose_right _
  have hlYs : ((amReg W).slice w (splitY m w) (by omega)).DisjointWires
      ((amReg W).slice 0 w (by omega)) :=
    QRegister.disjoint_comm.mp
      (QRegister.slice_disjoint_of_le (amReg W) _ _ _ _ (by omega) (by omega) (by omega))
  obtain ⟨β1, hrun, hfr, hY, hDc⟩ := runList_mbl2Stage1 (amParams m w) (splitY m w) hs
    (fTab (amTable tab)) (amReg W) (pyBank bank) (pyW lk) (pyCi lk)
    (hBA.compose_right _) (hBA.compose_right _)
    ((QRegister.disjoint_comm.mp hlB).compose_right _)
    (hBA.compose_right _) hlYs ((hDl.compose_left _).compose_right _)
    (fun ⟨j, h⟩ ↦ hlB.ne _ j h.symm) (fun ⟨i, h⟩ ↦ hDl.ne _ _ h)
    β (fun _ ↦ hb0 _) (fun _ ↦ hl0 _) (hl0 _)
  have heq := pzRun_eq (amParams m w) (splitY m w) hs d (fTab (amTable tab)) (amReg W)
    (pyBank bank) (pyW lk) (pyCi lk)
    (fun j _ hj ↦ pzWide_zero (splitY m w) d tab hz j hj)
    ((hDl.compose_left _).compose_right _) ((hDb.compose_left _).compose_right _)
    ((hlb.compose_left _).compose_right _)
    β (fun _ ↦ hl0 _)
  show _ = TableLookupSteps.ket (liveBitsY W tab bank β)
  refine (hR1 β β1 (heq.trans hrun)).trans ?_
  congr 1
  obtain ⟨hm, hdv⟩ := split_mod_div _ (TableLookupSteps.localIdx ((amReg W).slice
    (w + splitY m w) (m - splitY m w) (by omega)) β : ℕ) (splitY m w)
    (TableLookupSteps.localIdx ((amReg W).slice w (splitY m w) (by omega)) β).isLt
  have hrow := pyRow_split W β
  funext q
  unfold liveBitsY
  by_cases hqD : q ∈ Set.range bank.wires
  · obtain ⟨j, rfl⟩ := hqD
    have hne : ∀ i, bank.wires j ≠ W.sw i := fun i h ↦ pwSw_bank W bank hDb i j h.symm
    rw [pwAmFlip_off W tab _ _ hne, pyFlip_bank W tab bank β j, hb0 j, zero_add]
    by_cases hj : j.val < 2 ^ splitY m w * w
    · have hq := pyBank_apply bank ⟨j.val, hj⟩
      refine (congrArg β1 hq).symm.trans ((hDc ⟨j.val, hj⟩).trans ?_)
      unfold bankBitsY
      dsimp only
      rw [dif_pos hj, hrow, hm, hdv]
    · have hn1 : bank.wires j ∉ Set.range (pyBank bank).wires :=
        TableLookupSteps.apply_not_mem_slice bank j 0 _ _ (Or.inr (by omega))
      have hn2 : bank.wires j ∉ Set.range ((amReg W).slice 0 w (by omega)).wires :=
        fun ⟨i, h⟩ ↦ pwSw_bank W bank hDb i j ((amTarget W i).symm.trans h)
      rw [hfr _ hn1 hn2, hb0 j, pyBankBits_ge tab _ j (by omega)]
  · by_cases hqY : q ∈ Set.range ((amReg W).slice 0 w (by omega)).wires
    · obtain ⟨i, rfl⟩ := hqY
      refine (hY i).trans ?_
      have ht : ((amReg W).slice 0 w (by omega)).wires i = W.sw i := amTarget W i
      rw [ht, pwAmFlip_sw, pyFlip_off W tab bank β (W.sw i)
          (fun ⟨j, h⟩ ↦ pwSw_bank W bank hDb i j h.symm),
        pyAmRow_flip W tab bank hDb]
      congr 1
      rw [← hrow]
      exact congrFun (hbits (amTable tab) _ (amRow W β).isLt) i |>.trans
        (congrFun (amWords tab (amRow W β)) i)
    · refine (hfr q (TableLookupSteps.not_mem_slice hqD _ _ _) hqY).trans ?_
      have hne : ∀ i, q ≠ W.sw i := fun i h ↦ hqY ⟨i, (amTarget W i).trans h.symm⟩
      rw [pwAmFlip_off W tab _ _ hne, pyFlip_off W tab bank β _ hqD]

include hDl hDb hlb in
theorem pyErase_kraus (hz : ∀ x : Fin (2 ^ m), d ≤ x.val → tab x = 0) :
    ∃ R, LowerKraus (pyErase v W tab lk bank d).compile R ∧
    ∀ γ, localIdx lk γ = 0 → (∀ j, γ (pyBank bank j) = pyBits tab (amRow W γ) j) →
      R *ᵥ ket γ = ket (writeReg γ (pyBank bank) (fun _ ↦ 0)) := by
  change ∃ R : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ,
    TableLookupSteps.LowerKraus (pyErase v W tab lk bank d).compile R ∧
    ∀ γ, TableLookupSteps.localIdx lk γ = 0 →
      (∀ j, γ (pyBank bank j) = pyBits tab (amRow W γ) j) →
      R *ᵥ TableLookupSteps.ket γ =
        TableLookupSteps.ket (TableLookupSteps.writeReg γ (pyBank bank) (fun _ ↦ 0))
  have hN := py_leaf m w
  have hlB : lk.DisjointWires (pyBank bank) := hlb.compose_right _
  have hXA : ∀ {a b : ℕ} (r : QRegister a m) (r' : QRegister b (amWork m w)),
      (lk.compose r').DisjointWires (((amReg W).slice w m (by omega)).compose r) :=
    fun r r' ↦ QRegister.disjoint_comm.mp
      (((hDl.compose_left (QRegister.block w m (by omega))).compose_left r).compose_right r')
  have hxh : ∀ γ : BitAssignment n,
      (TableLookupSteps.localIdx (((amReg W).slice w m (by omega)).slice 0 (m / 2) (by omega)) γ : ℕ) +
        2 ^ (m / 2) * (TableLookupSteps.localIdx (((amReg W).slice w m (by omega)).slice (m / 2)
          (m - m / 2) (by omega)) γ : ℕ) =
        (TableLookupSteps.localIdx ((amReg W).slice w m (by omega)) γ : ℕ) := fun γ ↦
    (TableLookupSteps.localIdx_val_split ((amReg W).slice w m (by omega)) (m / 2) (m - m / 2)
      (by omega) γ).symm
  obtain ⟨R2, hK2, hR2⟩ := lkMbuTree_kraus v (fun j ↦ pyBank bank j)
    (pfMbl2Leaf v (amParams m w) (splitY m w) (m / 2) (bankLiveY m w d) (py_m m w)
      (by change m / 2 ≤ m; omega) (amTable tab) (amReg W) lk (py_leaf m w))
    (fun j γ ↦ pyBits tab (amRow W γ) j) (fun γ ↦ ∀ k, γ (lk k) = 0)
    (fun i j h ↦ (pyBank bank).wires.injective h)
    (fun γ i a h k ↦ (Function.update_of_ne (hlB.ne k i) _ _).trans (h k))
    (fun γ i j a ↦ by
      show pyBits tab (amRow W (Function.update γ (pyBank bank i) a)) j = pyBits tab (amRow W γ) j
      unfold amRow
      congr 3
      funext k
      exact Function.update_of_ne (pwXw_bank W bank hDb k
        ⟨0 + i.val, by have := py_bank m w; omega⟩) _ _)
    (fun r ↦ by
      obtain ⟨L, hL, hLk⟩ := PhaseLeaf.pfLeafCirc_kraus v m (m / 2) (bankLiveY m w d)
        (gTab2 (amParams m w) (splitY m w) (fTab (amTable tab)) r) (pyBank_zero tab d hz r)
        (((amReg W).slice w m (by omega)).slice 0 (m / 2) (by omega))
        (((amReg W).slice w m (by omega)).slice (m / 2) (m - m / 2) (by omega))
        (lk.slice (2 ^ splitY m w * w + (m - splitY m w) + 1 + 2 ^ (m / 2) * 1) (m - m / 2)
          (by omega))
        (lk.slice (2 ^ splitY m w * w + (m - splitY m w) + 1) (2 ^ (m / 2) * 1) (by omega))
        (lk ⟨2 ^ splitY m w * w + (m - splitY m w) + 1 + 2 ^ (m / 2) * 1 + (m - m / 2),
          by omega⟩)
        (hXA _ _) (hXA _ _)
        (QRegister.slice_disjoint_of_le lk _ _ _ _ (by omega) (by omega) (by omega))
        (QRegister.disjoint_comm.mp (hXA _ _))
        (TableLookupSteps.apply_not_mem_slice lk _ (2 ^ splitY m w * w + (m - splitY m w) + 1) _
          (by omega) (Or.inr (by simp)))
        (fun ⟨i, h⟩ ↦ ((hDl.compose_left (QRegister.block w m (by omega))).compose_left
          (QRegister.block 0 (m / 2) (by omega))).ne i _ h)
      refine ⟨L, hL, fun γ hγ ↦ ?_⟩
      show L.mulVec (TableLookupSteps.ket γ) = TableLookupSteps.bitSign
        (∑ j, r j * pyBits tab (amRow W γ) j) • TableLookupSteps.ket γ
      rw [hLk γ (fun _ ↦ hγ _) (fun _ ↦ hγ _) (hγ _), hxh γ, gTab2_bit]
      unfold pyBits
      rw [← amAddrRow W γ]
      try rfl)
    (List.finRange (2 ^ splitY m w * w)) (List.nodup_finRange _) (fun _ ↦ 0)
  refine ⟨R2, hK2, fun γ hl hγ ↦ ?_⟩
  rw [hR2 γ ((QC14.localIdx_eq_zero_iff lk γ).1 hl), if_pos (fun i _ ↦ hγ i)]
  simp only [zero_mul, Finset.sum_const_zero, TableLookupSteps.bitSign, if_true, one_smul]
  rw [MblImpl.zeroL_finRange']

include hDl hDb hlb in
theorem closeY_kraus (hz : ∀ x : Fin (2 ^ m), d ≤ x.val → tab x = 0) :
    ∃ R, LowerKraus (closeY v W tab lk bank d).compile R ∧
    ∀ β, localIdx lk β = 0 → localIdx bank β = 0 →
      R *ᵥ ket (liveBitsY W tab bank β) = ket β := by
  change ∃ R : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ,
    TableLookupSteps.LowerKraus (closeY v W tab lk bank d).compile R ∧
    ∀ β, TableLookupSteps.localIdx lk β = 0 → TableLookupSteps.localIdx bank β = 0 →
      R *ᵥ TableLookupSteps.ket (liveBitsY W tab bank β) = TableLookupSteps.ket β
  set T := TableLookupImpl.targetReg (amParams m w) (amReg W) with hT
  set Bk := TableLookupSteps.dataBlock (splitY m w) w (pyBank bank) 0 with hBk
  obtain ⟨R1, hK1, hR1, -⟩ := TableLookupSteps.exists_lowerKraus_compileList v (copySteps w Bk T)
  obtain ⟨R2, hK2, hR2⟩ := pyErase_kraus v W tab lk bank d hDl hDb hlb hz
  have hR2' : ∀ γ, TableLookupSteps.localIdx lk γ = 0 →
      (∀ j, γ (pyBank bank j) = pyBits tab (amRow W γ) j) →
      R2 *ᵥ TableLookupSteps.ket γ =
        TableLookupSteps.ket (TableLookupSteps.writeReg γ (pyBank bank) (fun _ ↦ 0)) :=
    hR2
  refine ⟨R2 * R1, hK1.qSeq hK2, fun β hl hb ↦ ?_⟩
  have hl0 := (QC14.localIdx_eq_zero_iff lk β).1 hl
  have hb0 := (QC14.localIdx_eq_zero_iff bank β).1 hb
  have hBT : Bk.DisjointWires T :=
    QRegister.disjoint_comm.mp (((hDb.compose_left _).compose_right _).compose_right _)
  have hTi : ∀ i, T i = W.sw i := fun i ↦ amTarget W i
  have hBi : ∀ i, Bk i = bank ⟨i.val, pwLt i⟩ := fun i ↦ pyBlock_eq bank i
  have hsw : ∀ i (j : Fin (bankWidth m w)), bank j ≠ W.sw i :=
    fun i j h ↦ pwSw_bank W bank hDb i j h.symm
  have hb0' : ∀ (x : Fin (2 ^ m)) (i : Fin w), bankBitsY tab x ⟨i.val, pwLt i⟩ = tab x i :=
    fun x i ↦ (pyBankBits_lt tab x ⟨i.val, pyLt i⟩ (pwLt i)).trans (pyBits0 tab x i)
  have hγ : TableLookupSteps.writeReg (liveBitsY W tab bank β) T
      (fun i ↦ liveBitsY W tab bank β (T i) + liveBitsY W tab bank β (Bk i)) =
      bankFlipY W tab bank β := by
    funext q
    by_cases hq : q ∈ Set.range T.wires
    · obtain ⟨i, rfl⟩ := hq
      rw [TableLookupSteps.writeReg_apply_reg]
      unfold liveBitsY
      rw [hBi i, pwAmFlip_off W tab _ (bank ⟨i.val, pwLt i⟩) (fun i' ↦ hsw i' _), pyFlip_bank,
        hb0, zero_add, hb0', hTi i, pwAmFlip_sw, pyAmRow_flip W tab bank hDb,
        pyFlip_off W tab bank β (W.sw i) (fun ⟨j, h⟩ ↦ hsw i j h)]
      exact (by decide : ∀ a c : ZMod 2, a + c + c = a) _ _
    · rw [TableLookupSteps.writeReg_apply_of_not_mem _ _ _ _ hq]
      unfold liveBitsY
      exact pwAmFlip_off W tab _ _ (fun i h ↦ hq ⟨i, (hTi i).trans h.symm⟩)
  have hlγ : TableLookupSteps.localIdx lk (bankFlipY W tab bank β) = 0 := by
    apply (QC14.localIdx_eq_zero_iff _ _).2
    intro j
    rw [pyFlip_off W tab bank β (lk j) (fun ⟨i, h⟩ ↦ hlb.ne j i h.symm)]
    exact hl0 j
  have hbγ : ∀ j, bankFlipY W tab bank β (pyBank bank j) =
      pyBits tab (amRow W (bankFlipY W tab bank β)) j := by
    intro j
    rw [pyBank_apply bank j, pyFlip_bank, pyAmRow_flip W tab bank hDb, hb0, zero_add,
      pyBankBits_lt]
  rw [← Matrix.mulVec_mulVec, hR1 _ _ (runList_copySteps w Bk T hBT _), hγ, hR2' _ hlγ hbγ]
  congr 1
  funext q
  by_cases hq : q ∈ Set.range bank.wires
  · obtain ⟨j, rfl⟩ := hq
    by_cases hj : j.val < 2 ^ splitY m w * w
    · have hq := pyBank_apply bank ⟨j.val, hj⟩
      rw [← hq, TableLookupSteps.writeReg_apply_reg, hq]
      exact (hb0 j).symm
    · rw [TableLookupSteps.writeReg_apply_of_not_mem _ _ _ _
        (TableLookupSteps.apply_not_mem_slice bank j 0 _ _ (Or.inr (by omega))),
        pyFlip_bank, pyBankBits_ge tab _ j (by omega), add_zero]
  · rw [TableLookupSteps.writeReg_apply_of_not_mem _ _ _ _
      (TableLookupSteps.not_mem_slice hq _ _ _), pyFlip_off W tab bank β _ hq]

end Contracts

end QC14.PrepPruneY
