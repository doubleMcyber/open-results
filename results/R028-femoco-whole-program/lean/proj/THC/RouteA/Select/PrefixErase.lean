/-
Copyright 2026 QC14 route A contributors.

New Li prefix decoder for QC14 route A (unit U7 phase C). Builds on the DeepMind lean-discoveries
framework (a88de8f) through the accepted `THC.RouteA.Engine` modules.
-/
module

public import THC.RouteA.Select.PrefixKet

/-!
# Measurement-based prefix decoder

Each AND target `(d + 1, 2m + 1)` is erased by X measurement with a CZ correction after the
Clifford copies are undone; the root split is undone by Cliffords. `prefixDecDyn_step` by
induction on the depth.
-/

@[expose] public section

namespace QC14.RouteA.Select.Prefix
open QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution
open Operator Matrix QProg
open scoped Matrix ComplexOrder MatrixOrder Circuit.Notation

/-- Effect of the two CNOTs `R → C`, `P → C` of unsplit `(d, m)`: the left child returns to `0`. -/
theorem unsplit_cnot_assign {n w : ℕ} (L : PrefixLayout n w) (β : BitAssignment n)
    (hv : prefixValid L β) (d : ℕ) (hd : d + 1 < w) (m : ℕ) (hm : m < 2 ^ (d + 1)) :
    Function.update
        (Function.update (setNodes L β (encS d (m + 1))) (cW L d hd m hm)
          (setNodes L β (encS d (m + 1)) (cW L d hd m hm) +
            setNodes L β (encS d (m + 1)) (rW L d hd m hm)))
        (cW L d hd m hm)
        (Function.update (setNodes L β (encS d (m + 1))) (cW L d hd m hm)
            (setNodes L β (encS d (m + 1)) (cW L d hd m hm) +
              setNodes L β (encS d (m + 1)) (rW L d hd m hm)) (cW L d hd m hm) +
          Function.update (setNodes L β (encS d (m + 1))) (cW L d hd m hm)
            (setNodes L β (encS d (m + 1)) (cW L d hd m hm) +
              setNodes L β (encS d (m + 1)) (rW L d hd m hm)) (pW L d hd m hm)) =
      setNodes L β (midS d m) := by
  have hPC : pW L d hd m hm ≠ cW L d hd m hm := nd_ne_nd L _ _ _ _ (Or.inl (by omega))
  rw [Function.update_self, Function.update_of_ne hPC, Function.update_idem]
  have hC : setNodes L β (encS d (m + 1)) (cW L d hd m hm) = ind L β (d + 1) (2 * m) :=
    setNodes_node_in L β _ ⟨d + 1, hd⟩ ⟨2 * m, child_lt hm 0 (by norm_num)⟩
      (Or.inr ⟨rfl, show 2 * m < 2 * (m + 1) by omega⟩)
  have hR : setNodes L β (encS d (m + 1)) (rW L d hd m hm) = ind L β (d + 1) (2 * m + 1) :=
    setNodes_node_in L β _ ⟨d + 1, hd⟩ ⟨2 * m + 1, child_lt hm 1 (by norm_num)⟩
      (Or.inr ⟨rfl, show 2 * m + 1 < 2 * (m + 1) by omega⟩)
  have hP : setNodes L β (encS d (m + 1)) (pW L d hd m hm) = ind L β d m :=
    setNodes_node_in L β _ ⟨d, by omega⟩ ⟨m, hm⟩ (Or.inl le_rfl)
  rw [hC, hR, hP, ind_child_one L β d m hd, ind_child_zero L β d m hd]
  have h0 : ind L β d m + ind L β d m * β (L.addr ⟨d + 1, hd⟩) +
      ind L β d m * β (L.addr ⟨d + 1, hd⟩) + ind L β d m = 0 := by
    generalize ind L β d m = a
    generalize β (L.addr ⟨d + 1, hd⟩) = b
    rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;> decide
  rw [h0]
  exact update_setNodes L β (encS d (m + 1)) (midS d m) ⟨d + 1, hd⟩
    ⟨2 * m, child_lt hm 0 (by norm_num)⟩
    (fun d' j' h ↦ by simp only [encS, midS, Fin.val_mk] at h ⊢ <;> omega) _
    (setNodes_node_out L β (midS d m) hv ⟨d + 1, hd⟩ ⟨2 * m, child_lt hm 0 (by norm_num)⟩
      (by simp only [midS, Fin.val_mk] <;> omega)).symm

theorem unsplitNode_step {Var : Type} [Fintype Var] [DecidableEq Var] {n w : ℕ} (v : Var)
    (L : PrefixLayout n w) (d : ℕ) (hd : d + 1 < w) (m : ℕ) (hm : m < 2 ^ (d + 1)) :
    SubspaceStepU (Var := Var) (nodeOp L (encS d (m + 1))) (nodeOp L (encS d m))
      (unsplitNode v L d hd m hm) := by
  have hPR : pW L d hd m hm ≠ rW L d hd m hm := nd_ne_nd L _ _ _ _ (Or.inl (by omega))
  have hUR : uW L d hd ≠ rW L d hd m hm := L.addr_ne_node _ _ _
  have hf : ∀ (γ : BitAssignment n) (b : ZMod 2),
      (fun γ : BitAssignment n ↦ γ (pW L d hd m hm) * γ (uW L d hd))
          (Function.update γ (rW L d hd m hm) b) =
        (fun γ : BitAssignment n ↦ γ (pW L d hd m hm) * γ (uW L d hd)) γ := fun γ b ↦ by
    simp only [Function.update_of_ne hPR, Function.update_of_ne hUR]
  have hxor : (XMeasCircuit.xorWireUnitary (rW L d hd m hm)
      (fun γ : BitAssignment n ↦ γ (pW L d hd m hm) * γ (uW L d hd)) hf).1 *
        nodeOp L (encS d m) = nodeOp L (midS d m) :=
    mul_nodeOp L _ _ _ fun β hv ↦ by
      rw [XMeasCircuit.xorWireUnitary_mulVec_ket]
      exact congrArg _ (split_toff_assign L β hv d hd m hm)
  have hClean : XMeasCircuit.cleanFinsetProj {rW L d hd m hm} * nodeOp L (encS d m) =
      nodeOp L (encS d m) :=
    mul_nodeOp L _ _ _ fun β hv ↦ by
      rw [XMeasCircuit.ket_cleanFinsetProj, if_pos]
      intro q hq
      rw [Finset.mem_singleton.1 hq]
      exact setNodes_node_out L β _ hv ⟨d + 1, hd⟩ ⟨2 * m + 1, child_lt hm 1 (by norm_num)⟩
        (by simp only [encS, Fin.val_mk] <;> omega)
  unfold unsplitNode
  refine SubspaceStepU.seq
    (SubspaceStepU.of_circuit _ (mul_nodeOp L _ _ (midS d m) fun β hv ↦ ?_)) ?_
  · rw [eval_seq_mulVec, ket_CNOT, ket_CNOT]
    exact congrArg _ (unsplit_cnot_assign L β hv d hd m hm)
  · exact SubspaceStepU.congr hxor rfl
      (SubspaceStepU.xMeasUnload_circuit v (rW L d hd m hm)
        (fun γ : BitAssignment n ↦ γ (pW L d hd m hm) * γ (uW L d hd)) hf
        (SelectSwapQROM.czCircuit (pW L d hd m hm) (uW L d hd) (L.addr_ne_node _ _ _).symm)
        (czCircuit_eval_eq_phaseFlip _ _ _) hClean)

theorem unsplitLevel_step {Var : Type} [Fintype Var] [DecidableEq Var] {n w : ℕ} (v : Var)
    (L : PrefixLayout n w) (d : ℕ) (hd : d + 1 < w) :
    ∀ (m : ℕ) (hm : m ≤ 2 ^ (d + 1)), SubspaceStepU (Var := Var) (nodeOp L (encS d m))
      (nodeOp L (encS d 0)) (unsplitLevel v L d hd m hm)
  | 0, _ => by simp only [unsplitLevel]; exact SubspaceStepU.identity _
  | m + 1, hm => by
      simp only [unsplitLevel]
      exact (unsplitNode_step v L d hd m (by omega)).seq (unsplitLevel_step v L d hd m (by omega))

theorem rootUncirc_step {Var : Type} [Fintype Var] [DecidableEq Var] {n w : ℕ}
    (L : PrefixLayout n w) (hw : 0 < w) :
    SubspaceStepU (Var := Var) (nodeOp L (encS 0 0)) (nodeOp L fun _ _ ↦ False)
      (.circuit (rootUncirc L hw)) := by
  refine SubspaceStepU.of_circuit _ (mul_nodeOp L _ _ _ fun β hv ↦ ?_)
  have han : L.addr ⟨0, hw⟩ ≠ L.nd 0 hw 0 (by norm_num) := L.addr_ne_node _ _ _
  have h00 : setNodes L β (encS 0 0) (L.nd 0 hw 0 (by norm_num)) = ind L β 0 0 :=
    setNodes_node_in L β _ ⟨0, hw⟩ ⟨0, by norm_num⟩ (by simp [encS])
  have h01 : setNodes L β rootS (L.nd 0 hw 1 (by norm_num)) = ind L β 0 1 :=
    setNodes_node_in L β _ ⟨0, hw⟩ ⟨1, by norm_num⟩ (by simp [rootS])
  have hz : ∀ x : ZMod 2, x + 1 + 1 + x = 0 ∧ x + x = 0 := fun x ↦ by
    rcases zmod2_cases x with rfl | rfl <;> decide
  have e1 : Function.update
      (Function.update (setNodes L β (encS 0 0)) (L.nd 0 hw 0 (by norm_num))
        (setNodes L β (encS 0 0) (L.nd 0 hw 0 (by norm_num)) + 1))
      (L.nd 0 hw 0 (by norm_num))
      (Function.update (setNodes L β (encS 0 0)) (L.nd 0 hw 0 (by norm_num))
          (setNodes L β (encS 0 0) (L.nd 0 hw 0 (by norm_num)) + 1) (L.nd 0 hw 0 (by norm_num)) +
        Function.update (setNodes L β (encS 0 0)) (L.nd 0 hw 0 (by norm_num))
          (setNodes L β (encS 0 0) (L.nd 0 hw 0 (by norm_num)) + 1) (L.addr ⟨0, hw⟩)) =
      setNodes L β rootS := by
    rw [Function.update_self, Function.update_of_ne han, Function.update_idem, h00,
      setNodes_addr, (ind_root L β hw).2, (hz _).1]
    refine update_setNodes L β (encS 0 0) rootS ⟨0, hw⟩ ⟨0, by norm_num⟩ (fun d' j' h ↦ ?_) _
      (setNodes_node_out L β rootS hv ⟨0, hw⟩ ⟨0, by norm_num⟩ (by simp [rootS])).symm
    simp only [encS, rootS, Fin.val_mk] at h ⊢
    rcases Nat.eq_zero_or_pos d'.val with h0 | h0
    · have hj : j'.val < 2 := lt_of_lt_of_eq j'.isLt (by simp [h0])
      omega
    · omega
  have e2 : Function.update (setNodes L β rootS) (L.nd 0 hw 1 (by norm_num))
      (setNodes L β rootS (L.nd 0 hw 1 (by norm_num)) + setNodes L β rootS (L.addr ⟨0, hw⟩)) =
      setNodes L β fun _ _ ↦ False := by
    rw [h01, setNodes_addr, (ind_root L β hw).1, (hz _).2]
    refine update_setNodes L β rootS (fun _ _ ↦ False) ⟨0, hw⟩ ⟨1, by norm_num⟩
      (fun d' j' h ↦ (iff_false_intro (show ¬ rootS d'.val j'.val from h)).symm) _ ?_
    rw [setNodes_false]; exact (hv ⟨0, hw⟩ ⟨1, by norm_num⟩).symm
  unfold rootUncirc
  rw [eval_seq_mulVec, eval_seq_mulVec, XMeasCircuit.ket_X, ket_CNOT, ket_CNOT, e1]
  exact congrArg _ e2

theorem decLevels_step {Var : Type} [Fintype Var] [DecidableEq Var] {n w : ℕ} (v : Var)
    (L : PrefixLayout n w) :
    ∀ (R : ℕ) (h : R + 1 ≤ w), SubspaceStepU (Var := Var) (nodeOp L (encS R 0))
      (nodeOp L fun _ _ ↦ False) (decLevels v L R h)
  | 0, h => by simp only [decLevels]; exact rootUncirc_step L _
  | R + 1, h => by
      simp only [decLevels]
      exact (SubspaceStepU.congr (nodeOp_congr L (encS_full R)) rfl
        (unsplitLevel_step v L R h (2 ^ (R + 1)) le_rfl)).seq (decLevels_step v L R (by omega))

theorem prefixDecDyn_step {Var : Type} [Fintype Var] [DecidableEq Var] {n w : ℕ}
    (v : Var) (L : PrefixLayout n w) :
    SubspaceStepU (Var := Var)
      (ketMapOp (prefixValid L) (fun β ↦ XMeasCircuit.ket (prefixAssign L β)))
      (ketPredProj (prefixValid L))
      (prefixDecDyn v L) := by
  rcases w with _ | R
  · have h : ketMapOp (prefixValid L) (fun β ↦ XMeasCircuit.ket (prefixAssign L β)) =
        ketPredProj (prefixValid L) := by
      rw [← ketMapOp_eq_ketPredProj]
      exact ketMapOp_congr fun β _ ↦ by
        rw [funext fun q ↦ prefixAssign_of_not_node L β q fun d ↦ d.elim0]
    rw [h]
    exact SubspaceStepU.identity _
  · exact SubspaceStepU.congr (nodeOp_all L) (nodeOp_false L) (decLevels_step v L R le_rfl)

end QC14.RouteA.Select.Prefix
