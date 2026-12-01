/-
Copyright 2026 QC14 contributors. Licensed under the Apache License, Version 2.0.
-/
module

public import THC.PairProgramS

/-! Retained spatial lookup, P4.7 proposal. FROZEN on lead approval: `bankWidth`,
`aliasTW`, the stage, copy and tree order, and the clean-input / valid-image contracts.
Worker-defined: layout arithmetic and auxiliary lemmas. Each TODO marks an open proof. -/

@[expose] public section

namespace QC14.PrepRetain

open QuantumComputation QuantumComputation.Specs Matrix Finset Operator QProg
open QuantumComputation.Specs.ArcsinImpl
open QuantumComputation.Specs.SelectSwapImpl QuantumComputation.Specs.Mbl2Impl
open QC14.AliasCircuitM QC14.AliasCircuitS QC14.LookupKraus
open scoped Matrix

abbrev bankWidth (m w : ℕ) := 2 ^ lkSplit m w * w

def stageTW (m w : ℕ) : ℕ :=
  let s := lkSplit m w
  4 * (2 ^ (m - s) - 1) + 4 * (2 ^ s - 1) * w

def aliasTW (N M a : ℕ) : ℕ :=
  let m := slotBitsS N M
  let w := wordBitsS N M a
  stageTW m w + ssT m 1 (m / 2) + 2 * decodeTS N M a

variable {n m w : ℕ}

noncomputable def bankBits (tab : Fin (2 ^ m) → BitAssignment w) (addr : Fin (2 ^ m)) :
    BitAssignment (bankWidth m w) :=
  let s := lkSplit m w
  swTab s w (fTab (amTable tab)) (addr.val % 2 ^ s) (addr.val / 2 ^ s)

noncomputable def bankFlip (W : SelectPauliImpl.Wires m w n) (tab : Fin (2 ^ m) → BitAssignment w)
    (bank : QRegister (bankWidth m w) n) (β : BitAssignment n) : BitAssignment n :=
  writeReg β bank (fun j ↦ β (bank j) + bankBits tab (amRow W β) j)

noncomputable def liveBits (W : SelectPauliImpl.Wires m w n) (tab : Fin (2 ^ m) → BitAssignment w)
    (bank : QRegister (bankWidth m w) n) (β : BitAssignment n) : BitAssignment n :=
  amFlip W tab (bankFlip W tab bank β)

/-- `mbl2Stage1` includes the forward copy. Only its wide data register moves. -/
noncomputable def stage {Var : Type} (v : Var) (W : SelectPauliImpl.Wires m w n)
    (tab : Fin (2 ^ m) → BitAssignment w) (lk : QRegister (amWork m w) n)
    (bank : QRegister (bankWidth m w) n) : DynamicCircuit Var n :=
  let s := lkSplit m w
  TableLookupSteps.compileList v (mbl2Stage1 (amParams m w) s
    (by change lkSplit m w ≤ m; unfold lkSplit; omega) (fTab (amTable tab)) (amReg W) bank
    (lk.slice (bankWidth m w) (m - s) (by dsimp [amWork, bankWidth, s]; omega))
    (lk ⟨bankWidth m w + (m - s), by dsimp [amWork, bankWidth, s]; omega⟩))

/-- The leaf reads the full address via `amReg W`, and uses only its original work suffix. -/
noncomputable def erase {Var : Type} (v : Var) (W : SelectPauliImpl.Wires m w n)
    (tab : Fin (2 ^ m) → BitAssignment w) (lk : QRegister (amWork m w) n)
    (bank : QRegister (bankWidth m w) n) : DynamicCircuit Var n :=
  lkMbuTree v (fun j ↦ bank j)
    (lkMbl2Leaf v (amParams m w) (lkSplit m w) (m / 2)
      (by change lkSplit m w ≤ m; unfold lkSplit; omega) (by change m / 2 ≤ m; omega)
      (amTable tab) (amReg W) lk le_rfl) (List.finRange (bankWidth m w)) (fun _ ↦ 0)

noncomputable def closeLookup {Var : Type} (v : Var) (W : SelectPauliImpl.Wires m w n)
    (tab : Fin (2 ^ m) → BitAssignment w) (lk : QRegister (amWork m w) n)
    (bank : QRegister (bankWidth m w) n) : DynamicCircuit Var n :=
  .seq (TableLookupSteps.compileList v (copySteps w (TableLookupSteps.dataBlock (lkSplit m w) w bank 0)
    (TableLookupImpl.targetReg (amParams m w) (amReg W)))) (erase v W tab lk bank)

section Pointwise

variable (W : SelectPauliImpl.Wires m w n) (tab : Fin (2 ^ m) → BitAssignment w)
  (bank : QRegister (bankWidth m w) n)

theorem pwBankFlip_bank (β : BitAssignment n) (j : Fin (bankWidth m w)) :
    bankFlip W tab bank β (bank j) = β (bank j) + bankBits tab (amRow W β) j :=
  TableLookupSteps.writeReg_apply_reg _ _ _ j

theorem pwBankFlip_off (β : BitAssignment n) (q : Wire n) (hq : q ∉ Set.range bank.wires) :
    bankFlip W tab bank β q = β q :=
  TableLookupSteps.writeReg_apply_of_not_mem _ _ _ _ hq

theorem pwAmFlip_sw (β : BitAssignment n) (i : Fin w) :
    amFlip W tab β (W.sw i) = β (W.sw i) + tab (amRow W β) i := by
  change β (W.sw i) + W.sysAdd _ (W.sw i) = _
  rw [QC14.AliasCircuit.lookup_sysAdd_sw]

theorem pwAmFlip_off (β : BitAssignment n) (q : Wire n) (hq : ∀ i, q ≠ W.sw i) :
    amFlip W tab β q = β q := by
  change β q + W.sysAdd _ q = _
  rw [W.sysAdd_other _ _ hq, add_zero]

theorem pwXw_bank (hDb : (amReg W).DisjointWires bank) (i : Fin m) (j : Fin (bankWidth m w)) :
    W.xw i ≠ bank j := fun h ↦ by
  have hA : (TableLookupImpl.addrReg (amParams m w) (amReg W)).DisjointWires bank :=
    hDb.compose_left _
  exact hA.ne i j ((amAddress W i).trans h)

theorem pwSw_bank (hDb : (amReg W).DisjointWires bank) (i : Fin w) (j : Fin (bankWidth m w)) :
    W.sw i ≠ bank j := fun h ↦ by
  have hA : (TableLookupImpl.targetReg (amParams m w) (amReg W)).DisjointWires bank :=
    hDb.compose_left _
  exact hA.ne i j ((amTarget W i).trans h)

theorem pwAmRow_bankFlip (hDb : (amReg W).DisjointWires bank) (β : BitAssignment n) :
    amRow W (bankFlip W tab bank β) = amRow W β := by
  unfold amRow
  apply congrArg (basisBits m).symm
  funext i
  exact pwBankFlip_off W tab bank β _ (fun ⟨j, hj⟩ ↦ pwXw_bank W bank hDb i j hj.symm)

/-- The packed address read by the stage is the alias row. -/
theorem pwRow_split (β : BitAssignment n) :
    ((amRow W β : Fin (2 ^ m)) : ℕ) =
      (TableLookupSteps.localIdx ((amReg W).slice w (lkSplit m w) (by unfold lkSplit; omega)) β : ℕ) +
        2 ^ lkSplit m w * (TableLookupSteps.localIdx ((amReg W).slice (w + lkSplit m w)
          (m - lkSplit m w) (by unfold lkSplit; omega)) β : ℕ) := by
  rw [← amAddrRow W β]
  rw [TableLookupSteps.localIdx_val_split (TableLookupImpl.addrReg (amParams m w) (amReg W))
    (lkSplit m w) (m - lkSplit m w)
    (by have : (amParams m w).m = m := rfl; unfold lkSplit; omega)]
  simp only [TableLookupSteps.localIdx_slice_slice, add_zero]

theorem pwBankBits0 (x : Fin (2 ^ m)) (i : Fin w) (hk : i.val < bankWidth m w) :
    bankBits tab x ⟨i.val, hk⟩ = tab x i := by
  have h1 : (i : ℕ) / w = 0 := Nat.div_eq_of_lt i.isLt
  have h2 : (i : ℕ) % w = i := Nat.mod_eq_of_lt i.isLt
  unfold bankBits swTab
  simp only [h1, h2, Fin.eta]
  rw [swapSrc_zero _ _ (Nat.mod_lt _ (by positivity)), Nat.mod_add_div]
  exact (congrFun (hbits (amTable tab) _ x.isLt) i).trans (congrFun (amWords tab x) i)

theorem pwLt (i : Fin w) : i.val < bankWidth m w := by
  have := @Nat.one_le_two_pow (lkSplit m w)
  have := i.isLt
  unfold bankWidth
  nlinarith

theorem pwBlock_eq (i : Fin w) :
    TableLookupSteps.dataBlock (lkSplit m w) w bank 0 i = bank ⟨i.val, pwLt i⟩ := by
  unfold TableLookupSteps.dataBlock
  rw [QRegister.slice_apply]
  congr 1
  ext
  simp

end Pointwise

section Contracts

variable {Var : Type} (v : Var) (W : SelectPauliImpl.Wires m w n)
  (tab : Fin (2 ^ m) → BitAssignment w) (lk : QRegister (amWork m w) n)
  (bank : QRegister (bankWidth m w) n)

theorem stage_count : (stage v W tab lk bank).count PrimitiveGate.TOFF = 0 ∧
    (stage v W tab lk bank).count PrimitiveGate.T ≤ stageTW m w := by
  refine ⟨TableLookupSteps.count_TOFF_compileList _ _, ?_⟩
  unfold stage stageTW
  have h1 := TableLookupSteps.count_T_compileList v (mbl2Stage1 (amParams m w) (lkSplit m w)
    (by change lkSplit m w ≤ m; unfold lkSplit; omega) (fTab (amTable tab)) (amReg W) bank
    (lk.slice (bankWidth m w) (m - lkSplit m w) (by dsimp [amWork, bankWidth]; omega))
    (lk ⟨bankWidth m w + (m - lkSplit m w), by dsimp [amWork, bankWidth]; omega⟩))
  have h2 := mbl2Stage1_ac (amParams m w) (lkSplit m w)
    (by change lkSplit m w ≤ m; unfold lkSplit; omega) (fTab (amTable tab)) (amReg W) bank
    (lk.slice (bankWidth m w) (m - lkSplit m w) (by dsimp [amWork, bankWidth]; omega))
    (lk ⟨bankWidth m w + (m - lkSplit m w), by dsimp [amWork, bankWidth]; omega⟩)
  change _ ≤ 4 * ac _ at h1
  change ac _ + w ≤ (2 ^ (m - lkSplit m w) - 1) + 2 ^ lkSplit m w * w at h2
  have h4 : 4 * (2 ^ lkSplit m w - 1) * w + 4 * w = 4 * (2 ^ lkSplit m w * w) := by
    obtain ⟨k, hk⟩ : ∃ k, 2 ^ lkSplit m w = k + 1 :=
      ⟨2 ^ lkSplit m w - 1, by have := @Nat.one_le_two_pow (lkSplit m w); omega⟩
    rw [hk, Nat.add_sub_cancel]
    ring
  dsimp only
  omega

theorem closeLookup_count : (closeLookup v W tab lk bank).count PrimitiveGate.TOFF = 0 ∧
    (closeLookup v W tab lk bank).count PrimitiveGate.T ≤ ssT m 1 (m / 2) := by
  constructor
  · have h3 := lkMbuTree_count v (fun j ↦ bank j)
        (lkMbl2Leaf v (amParams m w) (lkSplit m w) (m / 2)
          (by change lkSplit m w ≤ m; unfold lkSplit; omega) (by change m / 2 ≤ m; omega)
          (amTable tab) (amReg W) lk le_rfl) PrimitiveGate.TOFF 0
        (fun q ↦ by simp) (fun q ↦ by simp)
        (fun r ↦ (lkLeafCirc_count_TOFF v _ _ _ _ _ _ _ _).le) (List.finRange (bankWidth m w))
        (fun _ ↦ 0)
    unfold closeLookup erase
    simp only [DynamicCircuit.count, TableLookupSteps.count_TOFF_compileList]
    omega
  · have h3 : (erase v W tab lk bank).count PrimitiveGate.T ≤ ssT m 1 (m / 2) :=
      lkMbuTree_count v _ _ _ _ (fun q ↦ by simp) (fun q ↦ by simp)
        (fun r ↦ lkLeafCirc_count_T v _ _ (by change m / 2 ≤ m; omega) _ _ _ _ _ _) _ _
    have h1 := TableLookupSteps.count_T_compileList v (copySteps w
      (TableLookupSteps.dataBlock (lkSplit m w) w bank 0)
      (TableLookupImpl.targetReg (amParams m w) (amReg W)))
    have h2 := ac_copySteps w (TableLookupSteps.dataBlock (lkSplit m w) w bank 0)
      (TableLookupImpl.targetReg (amParams m w) (amReg W))
    change _ ≤ 4 * ac _ at h1
    unfold closeLookup
    simp only [DynamicCircuit.count]
    omega

variable [DecidableEq Var] [NeZero (2 ^ n)]
  (hDl : (amReg W).DisjointWires lk) (hDb : (amReg W).DisjointWires bank)
  (hlb : lk.DisjointWires bank)

include hDl hDb hlb in
-- CHECK: dirty raw input is allowed; the stage returns every non-bank, non-raw wire.
theorem stage_kraus : ∃ R, LowerKraus (stage v W tab lk bank).compile R ∧
    ∀ β, localIdx lk β = 0 → localIdx bank β = 0 →
      R *ᵥ ket β = ket (liveBits W tab bank β) := by
  have hs : lkSplit m w ≤ (amParams m w).m := by change lkSplit m w ≤ m; unfold lkSplit; omega
  have hs' : lkSplit m w ≤ m := hs
  obtain ⟨R1, hK1, hR1, -⟩ := TableLookupSteps.exists_lowerKraus_compileList v
    (mbl2Stage1 (amParams m w) (lkSplit m w) hs (fTab (amTable tab)) (amReg W) bank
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
  show _ = TableLookupSteps.ket (liveBits W tab bank β)
  refine (hR1 β β1 hrun).trans ?_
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

include hDl hDb hlb in
-- CHECK: one fixed witness works on all correctly correlated basis inputs.
theorem erase_kraus : ∃ R, LowerKraus (erase v W tab lk bank).compile R ∧
    ∀ γ, localIdx lk γ = 0 → (∀ j, γ (bank j) = bankBits tab (amRow W γ) j) →
      R *ᵥ ket γ = ket (writeReg γ bank (fun _ ↦ 0)) := by
  change ∃ R : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ,
    TableLookupSteps.LowerKraus (erase v W tab lk bank).compile R ∧
    ∀ γ, TableLookupSteps.localIdx lk γ = 0 → (∀ j, γ (bank j) = bankBits tab (amRow W γ) j) →
      R *ᵥ TableLookupSteps.ket γ = TableLookupSteps.ket (TableLookupSteps.writeReg γ bank (fun _ ↦ 0))
  have hN : 2 ^ lkSplit m w * w + (m - lkSplit m w) + 1 + (2 ^ (m / 2) * 1 + (m - m / 2) + 1) ≤
      amWork m w := le_rfl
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
  obtain ⟨R2, hK2, hR2⟩ := lkMbuTree_kraus v (fun j ↦ bank j)
    (lkMbl2Leaf v (amParams m w) (lkSplit m w) (m / 2)
      (by change lkSplit m w ≤ m; unfold lkSplit; omega) (by change m / 2 ≤ m; omega)
      (amTable tab) (amReg W) lk le_rfl)
    (fun j γ ↦ bankBits tab (amRow W γ) j) (fun γ ↦ ∀ k, γ (lk k) = 0)
    (fun i j h ↦ bank.wires.injective h)
    (fun γ i a h k ↦ (Function.update_of_ne (hlb.ne k i) _ _).trans (h k))
    (fun γ i j a ↦ by
      show bankBits tab (amRow W (Function.update γ (bank i) a)) j = bankBits tab (amRow W γ) j
      unfold amRow
      congr 3
      funext k
      exact Function.update_of_ne (pwXw_bank W bank hDb k i) _ _)
    (fun r ↦ by
      obtain ⟨L, hL, hLk⟩ := lkLeafCirc_kraus v m (m / 2)
        (gTab2 (amParams m w) (lkSplit m w) (fTab (amTable tab)) r)
        (((amReg W).slice w m (by omega)).slice 0 (m / 2) (by omega))
        (((amReg W).slice w m (by omega)).slice (m / 2) (m - m / 2) (by omega))
        (lk.slice (2 ^ lkSplit m w * w + (m - lkSplit m w) + 1 + 2 ^ (m / 2) * 1) (m - m / 2)
          (by omega))
        (lk.slice (2 ^ lkSplit m w * w + (m - lkSplit m w) + 1) (2 ^ (m / 2) * 1) (by omega))
        (lk ⟨2 ^ lkSplit m w * w + (m - lkSplit m w) + 1 + 2 ^ (m / 2) * 1 + (m - m / 2),
          by omega⟩)
        (hXA _ _) (hXA _ _)
        (QRegister.slice_disjoint_of_le lk _ _ _ _ (by omega) (by omega) (by omega))
        (QRegister.disjoint_comm.mp (hXA _ _))
        (TableLookupSteps.apply_not_mem_slice lk _ (2 ^ lkSplit m w * w + (m - lkSplit m w) + 1) _
          (by omega) (Or.inr (by simp)))
        (fun ⟨i, h⟩ ↦ ((hDl.compose_left (QRegister.block w m (by omega))).compose_left
          (QRegister.block 0 (m / 2) (by omega))).ne i _ h)
      refine ⟨L, hL, fun γ hγ ↦ ?_⟩
      show L.mulVec (TableLookupSteps.ket γ) = TableLookupSteps.bitSign
        (∑ j, r j * bankBits tab (amRow W γ) j) • TableLookupSteps.ket γ
      rw [hLk γ (fun _ ↦ hγ _) (fun _ ↦ hγ _) (hγ _), hxh γ, gTab2_bit]
      unfold bankBits
      dsimp only
      rw [← amAddrRow W γ]
      try rfl)
    (List.finRange (bankWidth m w)) (List.nodup_finRange _) (fun _ ↦ 0)
  refine ⟨R2, hK2, fun γ hl hγ ↦ ?_⟩
  rw [hR2 γ ((QC14.localIdx_eq_zero_iff lk γ).1 hl), if_pos (fun i _ ↦ hγ i)]
  simp only [zero_mul, Finset.sum_const_zero, TableLookupSteps.bitSign, if_true, one_smul]
  rw [MblImpl.zeroL_finRange']

include hDl hDb hlb in
-- CHECK: only the image of clean-bank input is inverted. Raw can start dirty.
theorem closeLookup_kraus : ∃ R, LowerKraus (closeLookup v W tab lk bank).compile R ∧
    ∀ β, localIdx lk β = 0 → localIdx bank β = 0 →
      R *ᵥ ket (liveBits W tab bank β) = ket β := by
  change ∃ R : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ,
    TableLookupSteps.LowerKraus (closeLookup v W tab lk bank).compile R ∧
    ∀ β, TableLookupSteps.localIdx lk β = 0 → TableLookupSteps.localIdx bank β = 0 →
      R *ᵥ TableLookupSteps.ket (liveBits W tab bank β) = TableLookupSteps.ket β
  set T := TableLookupImpl.targetReg (amParams m w) (amReg W) with hT
  set Bk := TableLookupSteps.dataBlock (lkSplit m w) w bank 0 with hBk
  obtain ⟨R1, hK1, hR1, -⟩ := TableLookupSteps.exists_lowerKraus_compileList v (copySteps w Bk T)
  obtain ⟨R2, hK2, hR2⟩ := erase_kraus v W tab lk bank hDl hDb hlb
  have hR2' : ∀ γ, TableLookupSteps.localIdx lk γ = 0 →
      (∀ j, γ (bank j) = bankBits tab (amRow W γ) j) →
      R2 *ᵥ TableLookupSteps.ket γ = TableLookupSteps.ket (TableLookupSteps.writeReg γ bank (fun _ ↦ 0)) :=
    hR2
  refine ⟨R2 * R1, hK1.qSeq hK2, fun β hl hb ↦ ?_⟩
  have hl0 := (QC14.localIdx_eq_zero_iff lk β).1 hl
  have hb0 := (QC14.localIdx_eq_zero_iff bank β).1 hb
  have hBT : Bk.DisjointWires T :=
    QRegister.disjoint_comm.mp ((hDb.compose_left _).compose_right _)
  have hTi : ∀ i, T i = W.sw i := fun i ↦ amTarget W i
  have hBi : ∀ i, Bk i = bank ⟨i.val, pwLt i⟩ := fun i ↦ pwBlock_eq bank i
  have hsw : ∀ i (j : Fin (bankWidth m w)), bank j ≠ W.sw i := fun i j h ↦ pwSw_bank W bank hDb i j h.symm
  have hγ : TableLookupSteps.writeReg (liveBits W tab bank β) T
      (fun i ↦ liveBits W tab bank β (T i) + liveBits W tab bank β (Bk i)) =
      bankFlip W tab bank β := by
    funext q
    by_cases hq : q ∈ Set.range T.wires
    · obtain ⟨i, rfl⟩ := hq
      rw [TableLookupSteps.writeReg_apply_reg]
      unfold liveBits
      rw [hBi i, pwAmFlip_off W tab _ (bank ⟨i.val, pwLt i⟩) (fun i' ↦ hsw i' _), pwBankFlip_bank, hb0, zero_add,
        pwBankBits0, hTi i, pwAmFlip_sw, pwAmRow_bankFlip W tab bank hDb,
        pwBankFlip_off W tab bank β (W.sw i) (fun ⟨j, h⟩ ↦ hsw i j h)]
      exact (by decide : ∀ a c : ZMod 2, a + c + c = a) _ _
    · rw [TableLookupSteps.writeReg_apply_of_not_mem _ _ _ _ hq]
      unfold liveBits
      exact pwAmFlip_off W tab _ _ (fun i h ↦ hq ⟨i, (hTi i).trans h.symm⟩)
  have hlγ : TableLookupSteps.localIdx lk (bankFlip W tab bank β) = 0 := by
    apply (QC14.localIdx_eq_zero_iff _ _).2
    intro j
    rw [pwBankFlip_off W tab bank β (lk j) (fun ⟨i, h⟩ ↦ hlb.ne j i h.symm)]
    exact hl0 j
  have hbγ : ∀ j, bankFlip W tab bank β (bank j) = bankBits tab (amRow W (bankFlip W tab bank β)) j := by
    intro j
    rw [pwBankFlip_bank, pwAmRow_bankFlip W tab bank hDb, hb0, zero_add]
  rw [← Matrix.mulVec_mulVec, hR1 _ _ (runList_copySteps w Bk T hBT _), hγ, hR2' _ hlγ hbγ]
  congr 1
  funext q
  by_cases hq : q ∈ Set.range bank.wires
  · obtain ⟨j, rfl⟩ := hq
    rw [TableLookupSteps.writeReg_apply_reg]
    exact (hb0 j).symm
  · rw [TableLookupSteps.writeReg_apply_of_not_mem _ _ _ _ hq, pwBankFlip_off W tab bank β _ hq]

end Contracts
end QC14.PrepRetain
