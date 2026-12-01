/-
Copyright 2026 QC14 contributors. Licensed under the Apache License, Version 2.0.
-/
module

public import THC.PrepRetain
public import THC.PhaseLeaf

/-! P4.8 (design `workers_codex/cx_p48/DESIGN.md`, rank 1): the retained-bank erase of P4.7
(`PrepRetain.erase`, `closeLookup`) with the two-pass phase leaf `lkLeafCirc` replaced by the
one-pass leaf `PhaseLeaf.pfLeafCirc` on the same registers and phase split `m / 2`.

The leaf is cheaper when the bank parity vanishes from some address on. The bank at address `x`
holds the words of rows `2^s * (x / 2^s) + j`, `j < 2^s` (`swTab`, `s = lkSplit m w`), so if the
table is zero from row `d` on, every parity vanishes from `bankLive m w d = 2^s * ceil(d / 2^s)`
on. It need NOT vanish on `d ≤ x < bankLive` (design counterexample d = 3, s = 1).

FROZEN on lead approval: `bankLive`, `closeTPF`, `aliasTX`, `pfMbl2Leaf`, `erasePF`, `closePF`
(bodies too) and the statements of `closePF_count`, `closePF_kraus`, `tableS_zero`.
Worker-defined: auxiliary lemmas (prefix `pp`, never `private`). -/

@[expose] public section

namespace QC14.PrepPhase

open QuantumComputation QuantumComputation.Specs Matrix Finset Operator QProg
open QuantumComputation.Specs.ArcsinImpl
open QuantumComputation.Specs.SelectSwapImpl QuantumComputation.Specs.Mbl2Impl
open QC14.AliasCircuitM QC14.AliasCircuitS QC14.LookupKraus QC14.PrepRetain QC14.WeightsC
open scoped Matrix

/-- Live bank addresses: `2^s * ceil(d / 2^s)` with the forward split `s`. -/
def bankLive (m w d : ℕ) : ℕ := 2 ^ lkSplit m w * PhaseLeaf.pfBlocks (lkSplit m w) d

/-- T bound of the closing lookup with the one-pass leaf at phase split `m / 2`. -/
def closeTPF (m w d : ℕ) : ℕ := PhaseLeaf.pfT m (m / 2) (bankLive m w d)

def aliasTX (N M a : ℕ) : ℕ :=
  let m := slotBitsS N M
  let w := wordBitsS N M a
  stageTW m w + closeTPF m w (dC N M) + 2 * decodeTS N M a

variable {n m w : ℕ}

/-- `lkMbl2Leaf` with `pfLeafCirc` in place of `lkLeafCirc` (same registers). -/
def pfMbl2Leaf {Var : Type} (v : Var) (p : LookupParams) (s s2 live : ℕ)
    (hs : s ≤ p.m) (hs2 : s2 ≤ p.m)
    (data : LookupTable p) (rData : QRegister (p.m + p.w) n) {N : ℕ}
    (rAnc : QRegister N n)
    (hN : 2 ^ s * p.w + (p.m - s) + 1 + (2 ^ s2 * 1 + (p.m - s2) + 1) ≤ N)
    (r : Fin (2 ^ s * p.w) → ZMod 2) : DynamicCircuit Var n :=
  PhaseLeaf.pfLeafCirc v p.m s2 live (gTab2 p s (fTab data) r)
    ((rData.slice p.w p.m (by omega)).slice 0 s2 (by omega))
    ((rData.slice p.w p.m (by omega)).slice s2 (p.m - s2) (by omega))
    (rAnc.slice (2 ^ s * p.w + (p.m - s) + 1 + 2 ^ s2 * 1) (p.m - s2) (by omega))
    (rAnc.slice (2 ^ s * p.w + (p.m - s) + 1) (2 ^ s2 * 1) (by omega))
    (rAnc ⟨2 ^ s * p.w + (p.m - s) + 1 + 2 ^ s2 * 1 + (p.m - s2), by omega⟩)

/-- `PrepRetain.erase` with the one-pass leaf, live from `bankLive m w d`. -/
noncomputable def erasePF {Var : Type} (v : Var) (W : SelectPauliImpl.Wires m w n)
    (tab : Fin (2 ^ m) → BitAssignment w) (lk : QRegister (amWork m w) n)
    (bank : QRegister (bankWidth m w) n) (d : ℕ) : DynamicCircuit Var n :=
  lkMbuTree v (fun j ↦ bank j)
    (pfMbl2Leaf v (amParams m w) (lkSplit m w) (m / 2) (bankLive m w d)
      (by change lkSplit m w ≤ m; unfold lkSplit; omega) (by change m / 2 ≤ m; omega)
      (amTable tab) (amReg W) lk le_rfl) (List.finRange (bankWidth m w)) (fun _ ↦ 0)

/-- `PrepRetain.closeLookup` with `erasePF`. -/
noncomputable def closePF {Var : Type} (v : Var) (W : SelectPauliImpl.Wires m w n)
    (tab : Fin (2 ^ m) → BitAssignment w) (lk : QRegister (amWork m w) n)
    (bank : QRegister (bankWidth m w) n) (d : ℕ) : DynamicCircuit Var n :=
  .seq (TableLookupSteps.compileList v (copySteps w (TableLookupSteps.dataBlock (lkSplit m w) w bank 0)
    (TableLookupImpl.targetReg (amParams m w) (amReg W)))) (erasePF v W tab lk bank d)

section Contracts

variable {Var : Type} (v : Var) (W : SelectPauliImpl.Wires m w n)
  (tab : Fin (2 ^ m) → BitAssignment w) (lk : QRegister (amWork m w) n)
  (bank : QRegister (bankWidth m w) n) (d : ℕ)

theorem closePF_count : (closePF v W tab lk bank d).count PrimitiveGate.TOFF = 0 ∧
    (closePF v W tab lk bank d).count PrimitiveGate.T ≤ closeTPF m w d := by
  constructor
  · have h3 := lkMbuTree_count v (fun j ↦ bank j)
        (pfMbl2Leaf v (amParams m w) (lkSplit m w) (m / 2) (bankLive m w d)
          (by change lkSplit m w ≤ m; unfold lkSplit; omega) (by change m / 2 ≤ m; omega)
          (amTable tab) (amReg W) lk le_rfl) PrimitiveGate.TOFF 0
        (fun q ↦ by simp) (fun q ↦ by simp)
        (fun r ↦ (PhaseLeaf.pfLeafCirc_count_TOFF v _ _ _ _ _ _ _ _ _).le)
        (List.finRange (bankWidth m w)) (fun _ ↦ 0)
    unfold closePF erasePF
    simp only [DynamicCircuit.count, TableLookupSteps.count_TOFF_compileList]
    omega
  · have h3 : (erasePF v W tab lk bank d).count PrimitiveGate.T ≤ closeTPF m w d :=
      lkMbuTree_count v _ _ _ _ (fun q ↦ by simp) (fun q ↦ by simp)
        (fun r ↦ PhaseLeaf.pfLeafCirc_count_T v _ _ _ (by change m / 2 ≤ m; omega) _ _ _ _ _ _)
        _ _
    have h1 := TableLookupSteps.count_T_compileList v (copySteps w
      (TableLookupSteps.dataBlock (lkSplit m w) w bank 0)
      (TableLookupImpl.targetReg (amParams m w) (amReg W)))
    have h2 := ac_copySteps w (TableLookupSteps.dataBlock (lkSplit m w) w bank 0)
      (TableLookupImpl.targetReg (amParams m w) (amReg W))
    change _ ≤ 4 * ac _ at h1
    unfold closePF
    simp only [DynamicCircuit.count]
    omega

/-- The bank parity vanishes from `bankLive m w d` on when the table is zero from row `d` on. -/
theorem ppBank_zero (hz : ∀ x : Fin (2 ^ m), d ≤ x.val → tab x = 0)
    (r : Fin (2 ^ lkSplit m w * w) → ZMod 2) :
    ∀ x, bankLive m w d ≤ x →
      tableBits 1 (gTab2 (amParams m w) (lkSplit m w) (fTab (amTable tab)) r) x 0 = 0 := by
  intro x hx
  have hP : 0 < 2 ^ lkSplit m w := Nat.two_pow_pos _
  have h1 : d ≤ 2 ^ lkSplit m w * PhaseLeaf.pfBlocks (lkSplit m w) d := by
    unfold PhaseLeaf.pfBlocks
    have := Nat.div_add_mod (d + 2 ^ lkSplit m w - 1) (2 ^ lkSplit m w)
    have := Nat.mod_lt (d + 2 ^ lkSplit m w - 1) hP
    omega
  have h2 : 2 ^ lkSplit m w * PhaseLeaf.pfBlocks (lkSplit m w) d ≤
      2 ^ lkSplit m w * (x / 2 ^ lkSplit m w) :=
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
-- CHECK: one fixed witness works on all correctly correlated basis inputs.
theorem ppErase_kraus (hz : ∀ x : Fin (2 ^ m), d ≤ x.val → tab x = 0) :
    ∃ R, LowerKraus (erasePF v W tab lk bank d).compile R ∧
    ∀ γ, localIdx lk γ = 0 → (∀ j, γ (bank j) = bankBits tab (amRow W γ) j) →
      R *ᵥ ket γ = ket (writeReg γ bank (fun _ ↦ 0)) := by
  change ∃ R : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ,
    TableLookupSteps.LowerKraus (erasePF v W tab lk bank d).compile R ∧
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
    (pfMbl2Leaf v (amParams m w) (lkSplit m w) (m / 2) (bankLive m w d)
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
      obtain ⟨L, hL, hLk⟩ := PhaseLeaf.pfLeafCirc_kraus v m (m / 2) (bankLive m w d)
        (gTab2 (amParams m w) (lkSplit m w) (fTab (amTable tab)) r) (ppBank_zero tab d hz r)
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
/-- Same contract as `closeLookup_kraus`, for a table that is zero from row `d` on. -/
theorem closePF_kraus (hz : ∀ x : Fin (2 ^ m), d ≤ x.val → tab x = 0) :
    ∃ R, LowerKraus (closePF v W tab lk bank d).compile R ∧
    ∀ β, localIdx lk β = 0 → localIdx bank β = 0 →
      R *ᵥ ket (liveBits W tab bank β) = ket β := by
  change ∃ R : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ,
    TableLookupSteps.LowerKraus (closePF v W tab lk bank d).compile R ∧
    ∀ β, TableLookupSteps.localIdx lk β = 0 → TableLookupSteps.localIdx bank β = 0 →
      R *ᵥ TableLookupSteps.ket (liveBits W tab bank β) = TableLookupSteps.ket β
  set T := TableLookupImpl.targetReg (amParams m w) (amReg W) with hT
  set Bk := TableLookupSteps.dataBlock (lkSplit m w) w bank 0 with hBk
  obtain ⟨R1, hK1, hR1, -⟩ := TableLookupSteps.exists_lowerKraus_compileList v (copySteps w Bk T)
  obtain ⟨R2, hK2, hR2⟩ := ppErase_kraus v W tab lk bank d hDl hDb hlb hz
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

/-- The alias table is zero past the `dC N M` live slots. -/
theorem tableS_zero {N M : ℕ} (thc : THCFactorization N M) (D : CData N M) (a : ℕ) :
    ∀ x : Fin (2 ^ slotBitsS N M), dC N M ≤ x.val → tableS thc D a x = 0 := by
  intro x hx
  have h0 : rowWordS thc D a x = 0 := by
    unfold rowWordS
    rw [if_neg (fun h ↦ absurd h.2 (by omega))]
  funext j
  show AliasCircuit.bitN (rowWordS thc D a x) j.val = 0
  simp [h0, AliasCircuit.bitN]

end QC14.PrepPhase
