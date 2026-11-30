/-
QC14 route A, unit U6 phase 4: the Li inner phase leaf (1,408 T).
-/
module

public import THC.RouteA.Prep.Inner.Plane.Char
public import THC.RouteA.Prep.Inner.Plane.Sweep
public import THC.RouteA.Prep.Inner.Plane.Store
public import THC.RouteA.Prep.Inner.Plane.Place

/-!
# Li inner PREP, phase 4: phase leaf

For an outcome `m`, the leaf computes the row and column class rails, applies `CZ(row x, col b)`
where the outcome character of the entry `(x, b)` is one, and erases both banks. On the rails the
CZ grid is one-hot, so the phase is `(-1)^{char_m(T(idx))}`; padding rows and columns carry the
zero entry, whose character is trivial.
-/

@[expose] public section

namespace QC14.RouteA.Prep.Inner
open QuantumComputationSpecs QuantumComputationSpecs.Algorithms
  QuantumComputationSpecs.Algorithms.P450GroundEnergy
  QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution
open QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution.SelectSwapQROM hiding czCircuit
open QC14.RouteA.Select.Prefix (ketPredProj ketMapOp SubspaceStepU mul_ketMapOp ketMapOp_congr
  ketMapOp_mulVec_ket)
open Operator Matrix QProg
open scoped Matrix ComplexOrder MatrixOrder Circuit.Notation

local instance (priority := 1000000) instNeZeroTwoPowP12U6DLeaf (k : ℕ) : NeZero (2 ^ k) :=
  ⟨(Nat.two_pow_pos k).ne'⟩

/-! ## Context helpers -/

/-- The clean scratch projector as a context operator. -/
theorem P0_eq_ketMap {N s : ℕ} (rScr : QRegister s N) :
    rScr.basisOutcomeProjector 0 =
      ketMapOp (fun β ↦ ∀ w ∈ rScr.image, β w = 0)
        (fun β ↦ (1 : ℂ) • XMeasCircuit.ket β) := by
  classical
  refine XMeasCircuit.matrix_ext_ket fun β ↦ ?_
  rw [XMeasCircuit.basisOutcomeProjector_zero_eq_cleanFinsetProj, XMeasCircuit.ket_cleanFinsetProj,
    ketMapOp_mulVec_ket]
  by_cases h : ∀ w ∈ rScr.image, β w = 0 <;> simp [h]

/-- A diagonal phase on the address applied to the clean scratch projector. -/
theorem embedDiag_P0 {N s nIdx : ℕ} (rIdx : QRegister nIdx N) (rScr : QRegister s N) (L : ℕ)
    (P : ℕ → Bool) :
    (rIdx.embedUnitary (diagPhaseUnitary nIdx L P)).1 * rScr.basisOutcomeProjector 0 =
      ketMapOp (fun β ↦ ∀ w ∈ rScr.image, β w = 0)
        (fun β ↦ (if ((basisBits nIdx).symm fun i ↦ β (rIdx i)).val < L ∧
            P ((basisBits nIdx).symm fun i ↦ β (rIdx i)).val then (-1 : ℂ) else 1) •
          XMeasCircuit.ket β) := by
  rw [P0_eq_ketMap, mul_ketMapOp]
  exact ketMapOp_congr fun β _ ↦ by
    rw [one_smul]
    exact embed_diagPhaseUnitary_mulVec_ket (L := L) rIdx P β

/-- A phase-flip circuit multiplies the context phase. -/
theorem phase_ctx {Var : Type} [Fintype Var] [DecidableEq Var] {n : ℕ}
    (Q : BitAssignment n → Prop) (φ : BitAssignment n → ℂ) (g : BitAssignment n → BitAssignment n)
    (c : Circuit n) (f : BitAssignment n → ZMod 2) (hc : c.eval = XMeasCircuit.phaseFlipUnitary f) :
    SubspaceStepU (Var := Var) (ketMapOp Q (fun β ↦ φ β • XMeasCircuit.ket (g β)))
      (ketMapOp Q (fun β ↦ (XMeasCircuit.bitSign (f (g β)) * φ β) • XMeasCircuit.ket (g β)))
      (.circuit c) :=
  Select.Prefix.SubspaceStepU.of_circuit c (by
    rw [mul_ketMapOp]
    exact ketMapOp_congr fun β _ ↦ by
      rw [hc, Matrix.mulVec_smul, XMeasCircuit.phaseFlipUnitary_mulVec_ket, smul_smul, mul_comm])

theorem liRowBank_rail_lt : ∀ r, r < 287 → liRowBank.rail r < 593 := by
  decide +kernel

theorem liColBank_rail_lt : ∀ c, c < 59 → liColBank.rail c < 119 := by
  decide +kernel

/-! ## Phase leaf -/

/-- Leaf predicate at row class `r`, column class `c`: the outcome character of the entry. -/
def liLeafP (m : Fin (2 ^ 14)) (r c : ℕ) : Bool :=
  parityPhaseTable 14 liInnerFlatP m (c + 64 * r)

/-- Outcome-`m` phase leaf on an address register and a scratch register (`712 ≤ s`). -/
def liInnerLeafG {Var : Type} {N s : ℕ} (v : Var) (rIdx : QRegister 15 N)
    (rScr : QRegister s N) (hs : 712 ≤ s) (m : Fin (2 ^ 14)) : DynamicCircuit Var N :=
  .seq (liRowEnc (liRowA rIdx) (liSlot rScr (by omega)))
    (.seq (liColEnc (liColA rIdx) (liSlot rScr (by omega)))
      (.seq (.circuit (czGridC (liLeafP m) (liRowRail (liSlot rScr (by omega)))
          (liColRail (liSlot rScr (by omega))) 58 285))
        (.seq (liColDec v (liColA rIdx) (liSlot rScr (by omega)))
          (liRowDec v (liRowA rIdx) (liSlot rScr (by omega))))))

theorem liInnerLeafG_count {Var : Type} {N s : ℕ} (v : Var) (rIdx : QRegister 15 N)
    (rScr : QRegister s N) (hs : 712 ≤ s) (hdisj : rIdx.DisjointWires rScr)
    (m : Fin (2 ^ 14)) :
    (liInnerLeafG v rIdx rScr hs m).count .T = 1408 ∧
      (liInnerLeafG v rIdx rScr hs m).count .TOFF = 0 := by
  have hR := liRowEnc_count (Var := Var) _ _ (liRow_placed rIdx rScr hs hdisj)
  have hC := liColEnc_count (Var := Var) _ _ (liCol_placed rIdx rScr hs hdisj)
  have hRd := liRowDec_count v (liRowA rIdx) (liSlot rScr (by omega))
  have hCd := liColDec_count v (liColA rIdx) (liSlot rScr (by omega))
  have hG := czGridC_count (liLeafP m) (liRowRail (liSlot rScr (by omega)))
    (liColRail (liSlot rScr (by omega))) 285 58
  simp only [liInnerLeafG, DynamicCircuit.count, hR.1, hR.2, hC.1, hC.2, hRd.1, hRd.2, hCd.1,
    hCd.2, hG.1, hG.2]
  exact ⟨trivial, trivial⟩

/-- The grid phase on the bank output is the outcome character of the addressed entry. -/
theorem leaf_phase {N s : ℕ} (rIdx : QRegister 15 N) (rScr : QRegister s N) (hs : 712 ≤ s)
    (hdisj : rIdx.DisjointWires rScr) (m : Fin (2 ^ 14)) (β : BitAssignment N) :
    XMeasCircuit.bitSign (gridF (liLeafP m) (liRowRail (liSlot rScr (by omega)))
        (liColRail (liSlot rScr (by omega))) 285 58
        (liColBank.out (liColA rIdx) (liColS (liSlot rScr (by omega)))
          (liRowBank.out (liRowA rIdx) (liSlot rScr (by omega)) β))) * 1 =
      if ((basisBits 15).symm fun i ↦ β (rIdx i)).val < 32768 ∧
          parityPhaseTable 14 liInnerFlatP m ((basisBits 15).symm fun i ↦ β (rIdx i)).val
        then (-1 : ℂ) else 1 := by
  have hs0 : 0 < s := by omega
  have hPR := liRow_placed rIdx rScr hs hdisj
  have hPC := liCol_placed rIdx rScr hs hdisj
  have hRn := liRowBank_shape.2.2.1
  have hCn := liColBank_shape.2.2.1
  set S := liSlot rScr hs0 with hS
  set γ := liRowBank.out (liRowA rIdx) S β with hγ
  have hcolA : addrNum (liColA rIdx) γ = addrNum (liColA rIdx) β := by
    unfold addrNum
    exact ClassBank.topVal_congr _ (fun i ↦ ClassBank.out_off _ _ _ _ _
      (fun k _ ↦ (QRegister.disjoint_iff.1 hdisj _ _).symm)) _
  have hab : ∀ r < 285, ∀ c < 58, liRowRail S r ≠ liColRail S c := fun r hr c hc ↦ by
    have h1 := liRowBank_rail_lt r (by omega)
    have h2 := liColBank_rail_lt c (by omega)
    exact liSlot_ne rScr hs0 (by omega) (by omega) (by omega)
  have ha : ∀ r < 285, liColBank.out (liColA rIdx) (liColS S) γ (liRowRail S r) =
      if r = liRowClass (addrNum (liRowA rIdx) β) then 1 else 0 := fun r hr ↦ by
    have h1 := liRowBank_rail_lt r (by omega)
    refine (ClassBank.out_off liColBank (liColA rIdx) (liColS S) γ _ (fun k hk ↦ by
      rw [hCn] at hk
      exact liSlot_ne rScr hs0 (by omega) (by omega) (by omega))).trans ?_
    rw [hγ, liRowRail, liRow_out_rail _ _ hPR β r (by omega)]
    by_cases h : r = liRowClass (addrNum (liRowA rIdx) β)
    · rw [if_pos h.symm, if_pos h]
    · rw [if_neg (Ne.symm h), if_neg h]
  have hb : ∀ c < 58, liColBank.out (liColA rIdx) (liColS S) γ (liColRail S c) =
      if c = liColClass (addrNum (liColA rIdx) β) then 1 else 0 := fun c hc ↦ by
    rw [liColRail, liCol_out_rail _ _ hPC γ c (by omega), hcolA]
    by_cases h : c = liColClass (addrNum (liColA rIdx) β)
    · rw [if_pos h.symm, if_pos h]
    · rw [if_neg (Ne.symm h), if_neg h]
  rw [gridF_oneHot _ _ _ 285 58 _ _ _ hab ha hb, liRowA_addrNum, liColA_addrNum]
  generalize hJ : ((basisBits 15).symm fun i ↦ β (rIdx i)) = J
  have hj : J.val < 32768 := J.isLt
  have h1 : liRowClass (J.val / 64 % 512) < 285 ↔ J.val / 64 % 512 < 285 := by
    unfold liRowClass; split_ifs <;> omega
  have h2 : liColClass (J.val % 64) < 58 ↔ J.val % 64 < 58 := by
    unfold liColClass; omega
  by_cases hin : J.val / 64 % 512 < 285 ∧ J.val % 64 < 58
  · have hr : liRowClass (J.val / 64 % 512) = J.val / 64 % 512 := by
      unfold liRowClass; rw [if_pos hin.1]
    have hc : liColClass (J.val % 64) = J.val % 64 := by
      unfold liColClass; omega
    have hidx : J.val % 64 + 64 * (J.val / 64 % 512) = J.val := by omega
    rw [hr, hc, liLeafP, hidx]
    cases parityPhaseTable 14 liInnerFlatP m J.val <;> simp [hin, hj]
  · have hfalse : parityPhaseTable 14 liInnerFlatP m J.val = false :=
      parityPhaseTable_of_false 14 _ m _ fun k ↦ by
        rw [liInnerFlatP_eq_liF]
        exact liF_zero _ _ k (by omega) (by omega) (by omega)
    rw [if_neg (fun h ↦ hin ⟨h1.1 h.1, h2.1 h.2.1⟩), hfalse]
    simp

theorem liInnerLeafG_clean {Var : Type} [Fintype Var] [DecidableEq Var] {N s : ℕ} (v : Var)
    (rIdx : QRegister 15 N) (rScr : QRegister s N) (hs : 712 ≤ s)
    (hdisj : rIdx.DisjointWires rScr) (m : Fin (2 ^ 14)) :
    Solution.CleanDyn.CleanRealizes v rIdx rScr
      (diagPhaseUnitary 15 32768 (parityPhaseTable 14 liInnerFlatP m))
      (liInnerLeafG v rIdx rScr hs m) := by
  have hs0 : 0 < s := by omega
  have hPR := liRow_placed rIdx rScr hs hdisj
  have hPC := liCol_placed rIdx rScr hs hdisj
  have hRn := liRowBank_shape.2.2.1
  have hCn := liColBank_shape.2.2.1
  have hQR : ∀ β : BitAssignment N, (∀ w ∈ rScr.image, β w = 0) →
      liRowBank.clean (liSlot rScr hs0) β := fun β hβ k _ ↦ hβ _ (liSlot_mem rScr hs0 k)
  have hQC : ∀ β : BitAssignment N, (∀ w ∈ rScr.image, β w = 0) →
      liColBank.clean (liColS (liSlot rScr hs0))
        (liRowBank.out (liRowA rIdx) (liSlot rScr hs0) β) := fun β hβ k hk ↦ by
    rw [hCn] at hk
    rw [liColS]
    refine (ClassBank.out_off liRowBank (liRowA rIdx) (liSlot rScr hs0) β _ (fun k' hk' ↦ by
      rw [hRn] at hk'
      exact liSlot_ne rScr hs0 (by omega) (by omega) (by omega))).trans ?_
    exact hβ _ (liSlot_mem rScr hs0 _)
  refine cleanRealizes_of_step v rIdx rScr hdisj _ _
    (liInnerLeafG_count v rIdx rScr hs hdisj m).2
    (StoreFree.seq (StoreFree.encDyn v _ _ _) (StoreFree.seq (StoreFree.encDyn v _ _ _)
      (StoreFree.seq (StoreFree.circuit v _)
        (StoreFree.seq (StoreFree.decDyn v _ _ _) (StoreFree.decDyn v _ _ _))))) ?_
  refine Select.Prefix.SubspaceStepU.congr (P0_eq_ketMap rScr).symm
    (embedDiag_P0 rIdx rScr 32768 _).symm ?_
  refine Select.Prefix.SubspaceStepU.seq (ClassBank.encDyn_ctx liRowBank (liRowA rIdx)
    (liSlot rScr hs0) liRowBank_ok hPR _ (fun β ↦ β) (fun _ ↦ 1) hQR) ?_
  refine Select.Prefix.SubspaceStepU.seq (ClassBank.encDyn_ctx liColBank (liColA rIdx)
    (liColS (liSlot rScr hs0)) liColBank_ok hPC _
    (fun β ↦ liRowBank.out (liRowA rIdx) (liSlot rScr hs0) β) (fun _ ↦ 1) hQC) ?_
  refine Select.Prefix.SubspaceStepU.seq (phase_ctx _ (fun _ ↦ 1) _ _ _
    (czGridC_eval _ _ _ 285 58)) ?_
  refine Select.Prefix.SubspaceStepU.seq (ClassBank.decDyn_ctx v liColBank (liColA rIdx)
    (liColS (liSlot rScr hs0)) liColBank_ok hPC _
    (fun β ↦ liRowBank.out (liRowA rIdx) (liSlot rScr hs0) β) _ hQC) ?_
  refine Select.Prefix.SubspaceStepU.congr rfl ?_ (ClassBank.decDyn_ctx v liRowBank (liRowA rIdx)
    (liSlot rScr hs0) liRowBank_ok hPR _ (fun β ↦ β) _ hQR)
  exact ketMapOp_congr fun β _ ↦ by rw [leaf_phase rIdx rScr hs hdisj m β]

/-- Phase leaf on `783` wires: address `0..14`, scratch `15..782`. -/
def liInnerLeaf {Var : Type} (v : Var) (m : Fin (2 ^ 14)) : DynamicCircuit Var 783 :=
  liInnerLeafG v (QRegister.block 0 15 (by decide)) (QRegister.block 15 768 (by decide))
    (by decide) m

theorem liLeaf783_disj : (QRegister.block 0 15 (by decide) : QRegister 15 783).DisjointWires
    (QRegister.block 15 768 (by decide) : QRegister 768 783) :=
  QRegister.block_disjoint_of_le 0 15 15 768 (by decide) (by decide) le_rfl

theorem liInnerLeaf_clean {Var : Type} [Fintype Var] [DecidableEq Var] (v : Var)
    (m : Fin (2 ^ 14)) : Solution.CleanDyn.CleanRealizes v
      (QRegister.block 0 15 (by decide) : QRegister 15 783)
      (QRegister.block 15 768 (by decide) : QRegister 768 783)
      (diagPhaseUnitary 15 32768 (parityPhaseTable 14 liInnerFlatP m))
      (liInnerLeaf v m) := by
  exact liInnerLeafG_clean v _ _ (by decide) liLeaf783_disj m

theorem liInnerLeaf_count {Var : Type} (v : Var) (m : Fin (2 ^ 14)) :
    (liInnerLeaf v m).count .T = 1408 := by
  exact (liInnerLeafG_count v _ _ (by decide) liLeaf783_disj m).1

end QC14.RouteA.Prep.Inner
