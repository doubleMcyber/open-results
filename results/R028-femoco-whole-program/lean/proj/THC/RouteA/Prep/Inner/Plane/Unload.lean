/-
QC14 route A, unit U6 phase 4: the Li inner table unload (1,408 T).
-/
module

public import THC.RouteA.Prep.Inner.Plane.Leaf
public import THC.RouteA.Prep.Inner.Layout
public import THC.RouteA.Engine.AliasPrep
public import THC.RouteA.Prep.Route.FramePerm

/-!
# Li inner PREP, phase 4: streamed unload

X-measure the 14 payload wires of `mid ++ row`; the outcome-`m` branch runs the phase leaf on the
address view. The tag-erase lemma (induction over the 14 measured planes) turns the leaf family into
an unload of the table XOR, which is the alias-table XOR of the flat table.
-/

@[expose] public section

namespace QC14.RouteA.Prep.Inner
open QuantumComputationSpecs QuantumComputationSpecs.Algorithms
  QuantumComputationSpecs.Algorithms.P450GroundEnergy
  QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution
open QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution.SelectSwapQROM hiding czCircuit
open QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution.CoherentAlias
  (aliasTableXorUnitary)
open QuantumComputation.Specs QuantumComputation.Specs.P450
open QC14.RouteA.Select (mMidUB nUB)
open QC14.RouteA.Select.Prefix (ketPredProj ketMapOp SubspaceStepU)
open Operator Matrix QProg
open scoped Matrix ComplexOrder MatrixOrder Circuit.Notation

local instance (priority := 1000000) instNeZeroTwoPowP12U6DUnload (k : ℕ) : NeZero (2 ^ k) :=
  ⟨(Nat.two_pow_pos k).ne'⟩

/-! ## Unload -/

/-- Address view `mid[0..5] ++ row[0..8]` of the 34-wire `mid ++ row` register. -/
def liMid34Addr : QRegister 15 34 :=
  (QRegister.block 0 6 (by omega) : QRegister 6 34).concat (QRegister.block 25 9 (by omega))
    liMid34_disjoint_b_row

theorem liUnload_disj {N sScr : ℕ} (r : QRegister (mMidUB 18 + 9) N) (rScr : QRegister sScr N)
    (hdisj : r.DisjointWires rScr) :
    rScr.DisjointWires (r.compose liMid34Payload) := by
  rw [QRegister.disjoint_iff]
  intro i j h
  exact QRegister.disjoint_iff.1 hdisj _ _ h.symm

/-- Cold unload: X-measure the 14 payload wires and branch into the outcome phase leaf, whose
scratch is `rScr` followed by the measured payload. -/
def liInnerUnload {Var : Type} {N sScr : ℕ} (v : Var) (r : QRegister (mMidUB 18 + 9) N)
    (rScr : QRegister sScr N) (hScr : 768 ≤ sScr) (hdisj : r.DisjointWires rScr) :
    DynamicCircuit Var N :=
  measureXResetAndBranch v 14 (r.compose liMid34Payload) fun m ↦
    liInnerLeafG v (r.compose liMid34Addr)
      (rScr.concat (r.compose liMid34Payload) (liUnload_disj r rScr hdisj)) (by omega) m

/-- The address view is disjoint from the payload view. -/
theorem liUnload_addr_pay {N : ℕ} (r : QRegister (mMidUB 18 + 9) N) :
    (r.compose liMid34Addr).DisjointWires (r.compose liMid34Payload) := by
  rw [QRegister.disjoint_iff]
  intro i j h
  exact QRegister.disjoint_iff.1 liMid34_disjoint_address_payload i j (r.wires.injective h)

/-- The address view is disjoint from the leaf scratch `rScr ++ payload`. -/
theorem liUnload_addr_scr {N sScr : ℕ} (r : QRegister (mMidUB 18 + 9) N)
    (rScr : QRegister sScr N) (hdisj : r.DisjointWires rScr) :
    (r.compose liMid34Addr).DisjointWires
      (rScr.concat (r.compose liMid34Payload) (liUnload_disj r rScr hdisj)) := by
  rw [QRegister.disjoint_iff]
  intro i j
  refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) j
  · rw [QRegister.concat_apply_left]
    exact QRegister.disjoint_iff.1 hdisj _ _
  · rw [QRegister.concat_apply_right]
    exact QRegister.disjoint_iff.1 (liUnload_addr_pay r) _ _

theorem liInnerUnload_toff {Var : Type} {N sScr : ℕ}
    (v : Var)  (r : QRegister (mMidUB 18 + 9) N)
    (rScr : QRegister sScr N) (hScr : 768 ≤ sScr) (hdisj : r.DisjointWires rScr) :
    (liInnerUnload v r rScr hScr hdisj).count .TOFF = 0 := by
  exact count_measureXResetAndBranch_toff v 14 _ _ fun m ↦
    (liInnerLeafG_count v _ _ _ (liUnload_addr_scr r rScr hdisj) m).2

theorem liInnerUnload_t {Var : Type} {N sScr : ℕ}
    (v : Var)  (r : QRegister (mMidUB 18 + 9) N)
    (rScr : QRegister sScr N) (hScr : 768 ≤ sScr) (hdisj : r.DisjointWires rScr) :
    (liInnerUnload v r rScr hScr hdisj).count .T = 1408 := by
  exact count_measureXResetAndBranch_t_eq v 14 1408 _ _ fun m ↦
    (liInnerLeafG_count v _ _ _ (liUnload_addr_scr r rScr hdisj) m).1

set_option maxHeartbeats 400000 in
theorem xorLoad_eq_aliasXor (m w L : ℕ) (T : ℕ → Fin w → Bool) (hL : 2 ^ m ≤ L) :
    xorLoadUnitary m w L T =
      aliasTableXorUnitary m w (fun addr k ↦ if T addr.val k then 1 else 0) := by
  apply CoherentAlias.eq_aliasTableXorUnitary_of_mulVec_ket
  intro β
  rw [xorLoadUnitary]
  refine (Route.permutationUnitary_mulVec_ket _ β).trans ?_
  congr 1
  simp only [xorLoadPerm, Equiv.trans_apply, Equiv.apply_symm_apply]
  funext q
  have hlt : ((basisBits m).symm fun i ↦ β (Fin.castAdd w i)).val < L :=
    lt_of_lt_of_le (Fin.isLt _) hL
  refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) q
  · show xorLoadBits m w L T β (Fin.castAdd w i) = _
    have h : ¬ m ≤ (Fin.castAdd w i).val := by simp
    first
    | (simp only [xorLoadBits, finSumFinEquiv_symm_apply_castAdd]
       unfold CoherentAlias.aliasTableXorBits
       dsimp only
       rw [dif_neg h])
    | (simp [xorLoadBits, CoherentAlias.aliasTableXorBits])
  · show xorLoadBits m w L T β (Fin.natAdd m j) = _
    have h : m ≤ (Fin.natAdd m j).val := by simp
    first
    | (simp only [xorLoadBits, finSumFinEquiv_symm_apply_natAdd]
       unfold CoherentAlias.aliasTableXorBits
       dsimp only
       rw [dif_pos h]
       congr 1
       have hj : (⟨(Fin.natAdd m j).val - m, by omega⟩ : Fin w) = j := Fin.ext (by simp)
       rw [hj]
       first
       | (simp only [decide_eq_true_eq, hlt, true_and]; rfl)
       | (simp only [hlt, true_and, decide_eq_true_eq])
       | (by_cases hT : T ((basisBits m).symm fun i ↦ β (Fin.castAdd w i)).val j <;>
            simp [hT, hlt] <;> rfl))
    | (simp [xorLoadBits, CoherentAlias.aliasTableXorBits, hlt] <;> rfl)

/-- The table XOR of the flat table is the alias-table XOR. -/
theorem liInner_xorLoad_eq :
    xorLoadUnitary 15 14 32768 liInnerFlatP =
      aliasTableXorUnitary 15 14 (fun addr ↦ fun k ↦ if liInnerFlatP addr.val k then 1 else 0) :=
  xorLoad_eq_aliasXor 15 14 32768 liInnerFlatP (by norm_num)

/-- The QROM view is the address view followed by the payload view. -/
theorem liMid34_concat_eq {N : ℕ} (r : QRegister (mMidUB 18 + 9) N) :
    (r.compose liMid34Addr).concat (r.compose liMid34Payload) (liUnload_addr_pay r) =
      r.compose liMid34Qrom29 := by
  refine QRegister.ext (Function.Embedding.ext fun q ↦ ?_)
  refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) q
  · change (r.compose liMid34Addr).concat (r.compose liMid34Payload) (liUnload_addr_pay r)
      (Fin.castAdd 14 i) = r (liMid34Qrom29 (Fin.castAdd 14 i))
    rw [QRegister.concat_apply_left, liMid34Qrom29, QRegister.concat_apply_left]
    rfl
  · change (r.compose liMid34Addr).concat (r.compose liMid34Payload) (liUnload_addr_pay r)
      (Fin.natAdd 15 j) = r (liMid34Qrom29 (Fin.natAdd 15 j))
    rw [QRegister.concat_apply_right, liMid34Qrom29, QRegister.concat_apply_right]
    rfl

theorem liInnerUnload_wp {Var : Type} [Fintype Var] [DecidableEq Var]
    {N sScr : ℕ} (v : Var)  (r : QRegister (mMidUB 18 + 9) N)
    (rScr : QRegister sScr N) (hScr : 768 ≤ sScr) (hdisj : r.DisjointWires rScr) :
    SelectSwapQROM.CleanUnloadsSet v
      (rScr.image ∪ (r.compose liMid34Payload).image) (r.compose liMid34Payload).image
      ((r.compose liMid34Qrom29).embedUnitary
        (aliasTableXorUnitary (6 + 9) 14 (fun addr ↦ fun k ↦
          if liInnerFlatP addr.val k then 1 else 0)))
      1 (liInnerUnload v r rScr hScr hdisj) := by
  have H := Route.tagErase_cleanUnloadsSet v
    (rScr.image ∪ (r.compose liMid34Payload).image) 14 32768 liInnerFlatP
    (r.compose liMid34Addr) (r.compose liMid34Payload) (liUnload_addr_pay r)
    Finset.subset_union_right 1 _ fun m ↦ by
      have h := liInnerLeafG_clean v (r.compose liMid34Addr)
        (rScr.concat (r.compose liMid34Payload) (liUnload_disj r rScr hdisj)) (by omega)
        (liUnload_addr_scr r rScr hdisj) m
      have h' := (SelectSwapQROM.cleanRealizes_iff_set v _ _ _ _).mp h
      rw [QRegister.image_concat] at h'
      rw [one_mul]
      exact h'
  rw [liMid34_concat_eq, liInner_xorLoad_eq] at H
  exact H

end QC14.RouteA.Prep.Inner
