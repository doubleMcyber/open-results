/-
Copyright 2026 QC14 route A contributors.

New Li prefix decoder for QC14 route A (unit U7 phase C). Builds on the DeepMind lean-discoveries
framework (a88de8f) through the accepted `THC.RouteA.Engine` modules.
-/
module

public import THC.RouteA.Select.PrefixStep

/-!
# Basis action of the prefix encoder

`prefixAssign` lemmas, the partial-assignment operators `nodeOp L S`, and `prefixEncDyn_step`
by induction on the depth.
-/

@[expose] public section

namespace QC14.RouteA.Select.Prefix
open QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution
open Operator Matrix QProg
open scoped Matrix ComplexOrder MatrixOrder Circuit.Notation

/-! ## `prefixAssign` -/

theorem prefixAssign_of_not_node {n w : ℕ} (L : PrefixLayout n w) (β : BitAssignment n)
    (q : Wire n) (hq : ∀ (d : Fin w) (j : Fin (2 ^ (d.val + 1))), L.node d j ≠ q) :
    prefixAssign L β q = β q := by
  unfold prefixAssign
  rw [if_neg (by rintro ⟨d, j, he, -⟩; exact hq d j he), if_neg (by rintro ⟨d, j, he⟩; exact hq d j he)]

/-- Non-node wires are unchanged by `prefixAssign`. -/
theorem prefixAssign_of_not_mem_nodeSet {n w : ℕ} (L : PrefixLayout n w) (β : BitAssignment n)
    (q : Wire n) (hq : q ∉ L.nodeSet) : prefixAssign L β q = β q := by
  refine prefixAssign_of_not_node L β q fun d j he ↦ hq ?_
  rw [← he]
  exact Finset.mem_biUnion.2 ⟨d, Finset.mem_univ _, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩

/-- Node wire `(d, j)` of `prefixAssign` is the prefix indicator. -/
theorem prefixAssign_node {n w : ℕ} (L : PrefixLayout n w) (β : BitAssignment n) (d : Fin w)
    (j : Fin (2 ^ (d.val + 1))) :
    prefixAssign L β (L.node d j) = if prefixVal L β (d.val + 1) = j.val then 1 else 0 := by
  unfold prefixAssign
  by_cases hp : prefixVal L β (d.val + 1) = j.val
  · rw [if_pos ⟨d, j, rfl, hp⟩, if_pos hp]
  · rw [if_neg, if_pos ⟨d, j, rfl⟩, if_neg hp]
    rintro ⟨d', j', he, hp'⟩
    obtain ⟨rfl, hj⟩ := L.node_inj _ _ _ _ he
    exact hp (hp'.trans hj)

/-- One-hot leaf lemma: leaf `j` is `1` iff `j` is the address value. -/
theorem prefixAssign_leaf {n w : ℕ} (L : PrefixLayout n (w + 1)) (β : BitAssignment n)
    (j : Fin (2 ^ (w + 1))) :
    prefixAssign L β (L.node (Fin.last w) j) = 1 ↔ j.val = addrVal L β := by
  rw [prefixAssign_node]
  simp only [Fin.val_last, addrVal]
  by_cases h : prefixVal L β (w + 1) = j.val
  · rw [if_pos h, h]; exact ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩
  · rw [if_neg h]
    exact ⟨fun h' ↦ absurd h' zero_ne_one, fun h' ↦ absurd h'.symm h⟩

theorem prefixVal_lt {n w : ℕ} (L : PrefixLayout n w) (β : BitAssignment n) :
    ∀ d, prefixVal L β d < 2 ^ d
  | 0 => by simp [prefixVal]
  | d + 1 => by
      have ih := prefixVal_lt L β d
      have hb : (if h : d < w then (β (L.addr ⟨d, h⟩)).val else 0) < 2 := by
        split_ifs
        · exact ZMod.val_lt _
        · norm_num
      have he : prefixVal L β (d + 1) =
          2 * prefixVal L β d + (if h : d < w then (β (L.addr ⟨d, h⟩)).val else 0) := rfl
      rw [he, pow_succ]
      omega

/-- The address value fits in `w` bits. -/
theorem addrVal_lt {n w : ℕ} (L : PrefixLayout n w) (β : BitAssignment n) :
    addrVal L β < 2 ^ w :=
  prefixVal_lt L β w

/-! ## Partial-assignment operators -/

/-- Selected nodes after `m` splits at depth `d + 2`: all depths `≤ d + 1`, plus children `< 2m`. -/
def encS (d m : ℕ) : ℕ → ℕ → Prop := fun d' j' ↦ d' ≤ d ∨ (d' = d + 1 ∧ j' < 2 * m)

/-- `encS d m` plus the AND target `(d + 1, 2m + 1)`. -/
def midS (d m : ℕ) : ℕ → ℕ → Prop :=
  fun d' j' ↦ (d' ≤ d ∨ (d' = d + 1 ∧ j' < 2 * m)) ∨ (d' = d + 1 ∧ j' = 2 * m + 1)

/-- Root half-step: only node `(0, 1)` set. -/
def rootS : ℕ → ℕ → Prop := fun d' j' ↦ d' = 0 ∧ j' = 1

noncomputable def nodeOp {n w : ℕ} (L : PrefixLayout n w) (S : ℕ → ℕ → Prop) : Operator (2 ^ n) :=
  ketMapOp (prefixValid L) (fun β ↦ XMeasCircuit.ket (setNodes L β S))

theorem mul_nodeOp {n w : ℕ} (L : PrefixLayout n w) (U : Operator (2 ^ n)) (S S' : ℕ → ℕ → Prop)
    (h : ∀ β, prefixValid L β →
      U.mulVec (XMeasCircuit.ket (setNodes L β S)) = XMeasCircuit.ket (setNodes L β S')) :
    U * nodeOp L S = nodeOp L S' := by
  unfold nodeOp; rw [mul_ketMapOp]; exact ketMapOp_congr h

theorem nodeOp_congr {n w : ℕ} (L : PrefixLayout n w) {S S' : ℕ → ℕ → Prop}
    (h : ∀ (d : Fin w) (j : Fin (2 ^ (d.val + 1))), S d.val j.val ↔ S' d.val j.val) :
    nodeOp L S = nodeOp L S' := by
  unfold nodeOp; congr 1; funext β; rw [setNodes_congr L β h]

theorem setNodes_node_in {n w : ℕ} (L : PrefixLayout n w) (β : BitAssignment n)
    (S : ℕ → ℕ → Prop) (d : Fin w) (j : Fin (2 ^ (d.val + 1))) (hS : S d.val j.val) :
    setNodes L β S (L.node d j) = ind L β d.val j.val := by
  rw [setNodes_node, if_pos hS]

theorem setNodes_node_out {n w : ℕ} (L : PrefixLayout n w) (β : BitAssignment n)
    (S : ℕ → ℕ → Prop) (hv : prefixValid L β) (d : Fin w) (j : Fin (2 ^ (d.val + 1)))
    (hS : ¬ S d.val j.val) : setNodes L β S (L.node d j) = 0 := by
  rw [setNodes_node, if_neg hS]; exact hv d j

theorem nodeOp_false {n w : ℕ} (L : PrefixLayout n w) :
    nodeOp L (fun _ _ ↦ False) = ketPredProj (prefixValid L) := by
  rw [← ketMapOp_eq_ketPredProj]; unfold nodeOp
  exact ketMapOp_congr fun β _ ↦ by rw [setNodes_false]

theorem setNodes_all {n R : ℕ} (L : PrefixLayout n (R + 1)) (β : BitAssignment n) :
    setNodes L β (encS R 0) = prefixAssign L β :=
  assign_ext L
    (fun d j ↦ by
      rw [setNodes_node_in L β _ d j (Or.inl (Nat.lt_succ_iff.mp d.isLt)), prefixAssign_node]; rfl)
    (fun q hq ↦ by rw [setNodes_of_not_node L β _ q hq, prefixAssign_of_not_node L β q hq])

theorem nodeOp_all {n R : ℕ} (L : PrefixLayout n (R + 1)) :
    nodeOp L (encS R 0) =
      ketMapOp (prefixValid L) (fun β ↦ XMeasCircuit.ket (prefixAssign L β)) := by
  unfold nodeOp; exact ketMapOp_congr fun β _ ↦ by rw [setNodes_all]

theorem encS_full {w : ℕ} (R : ℕ) (d' : Fin w) (j' : Fin (2 ^ (d'.val + 1))) :
    encS R (2 ^ (R + 1)) d'.val j'.val ↔ encS (R + 1) 0 d'.val j'.val := by
  simp only [encS]
  by_cases hd : d'.val = R + 1
  · have hj : j'.val < 2 * 2 ^ (R + 1) :=
      lt_of_lt_of_eq j'.isLt (by rw [hd, pow_succ, mul_comm])
    omega
  · omega

/-! ## Wires of one split -/

abbrev pW {n w : ℕ} (L : PrefixLayout n w) (d : ℕ) (hd : d + 1 < w) (m : ℕ)
    (hm : m < 2 ^ (d + 1)) : Wire n := L.nd d (by omega) m hm
abbrev rW {n w : ℕ} (L : PrefixLayout n w) (d : ℕ) (hd : d + 1 < w) (m : ℕ)
    (hm : m < 2 ^ (d + 1)) : Wire n := L.nd (d + 1) hd (2 * m + 1) (child_lt hm 1 (by norm_num))
abbrev cW {n w : ℕ} (L : PrefixLayout n w) (d : ℕ) (hd : d + 1 < w) (m : ℕ)
    (hm : m < 2 ^ (d + 1)) : Wire n := L.nd (d + 1) hd (2 * m) (child_lt hm 0 (by norm_num))
abbrev uW {n w : ℕ} (L : PrefixLayout n w) (d : ℕ) (hd : d + 1 < w) : Wire n := L.addr ⟨d + 1, hd⟩

/-- Effect of the AND (TOFF on a clean target) of split `(d, m)`. -/
theorem split_toff_assign {n w : ℕ} (L : PrefixLayout n w) (β : BitAssignment n)
    (hv : prefixValid L β) (d : ℕ) (hd : d + 1 < w) (m : ℕ) (hm : m < 2 ^ (d + 1)) :
    Function.update (setNodes L β (encS d m)) (rW L d hd m hm)
      (setNodes L β (encS d m) (rW L d hd m hm) +
        setNodes L β (encS d m) (pW L d hd m hm) * setNodes L β (encS d m) (uW L d hd)) =
      setNodes L β (midS d m) := by
  have hR : setNodes L β (encS d m) (rW L d hd m hm) = 0 :=
    setNodes_node_out L β _ hv ⟨d + 1, hd⟩ ⟨2 * m + 1, child_lt hm 1 (by norm_num)⟩
      (by simp only [encS, Fin.val_mk] <;> omega)
  have hP : setNodes L β (encS d m) (pW L d hd m hm) = ind L β d m :=
    setNodes_node_in L β _ ⟨d, by omega⟩ ⟨m, hm⟩ (by simp only [encS, Fin.val_mk] <;> omega)
  rw [hR, hP, setNodes_addr, zero_add, ← ind_child_one L β d m hd]
  exact update_setNodes L β (encS d m) (midS d m) ⟨d + 1, hd⟩
    ⟨2 * m + 1, child_lt hm 1 (by norm_num)⟩
    (fun d' j' h ↦ by simp only [encS, midS, Fin.val_mk] at h ⊢ <;> omega) _
    (setNodes_node_in L β (midS d m) ⟨d + 1, hd⟩ ⟨2 * m + 1, child_lt hm 1 (by norm_num)⟩
      (Or.inr ⟨rfl, rfl⟩)).symm

/-- Clean-target projection is the identity on `nodeOp (encS d m)`. -/
theorem split_clean {n w : ℕ} (L : PrefixLayout n w) (d : ℕ) (hd : d + 1 < w) (m : ℕ)
    (hm : m < 2 ^ (d + 1)) :
    (QRegister.singleton (rW L d hd m hm)).basisOutcomeProjector 0 * nodeOp L (encS d m) =
      nodeOp L (encS d m) :=
  mul_nodeOp L _ _ _ fun β hv ↦ by
    rw [XMeasCircuit.ket_projector_zero, if_pos]
    exact setNodes_node_out L β _ hv ⟨d + 1, hd⟩ ⟨2 * m + 1, child_lt hm 1 (by norm_num)⟩
      (by simp only [encS, Fin.val_mk] <;> omega)

/-- Effect of the two CNOTs `P → C`, `R → C` of split `(d, m)`. -/
theorem split_cnot_assign {n w : ℕ} (L : PrefixLayout n w) (β : BitAssignment n)
    (hv : prefixValid L β) (d : ℕ) (hd : d + 1 < w) (m : ℕ) (hm : m < 2 ^ (d + 1)) :
    Function.update
        (Function.update (setNodes L β (midS d m)) (cW L d hd m hm)
          (setNodes L β (midS d m) (cW L d hd m hm) + setNodes L β (midS d m) (pW L d hd m hm)))
        (cW L d hd m hm)
        (Function.update (setNodes L β (midS d m)) (cW L d hd m hm)
            (setNodes L β (midS d m) (cW L d hd m hm) +
              setNodes L β (midS d m) (pW L d hd m hm)) (cW L d hd m hm) +
          Function.update (setNodes L β (midS d m)) (cW L d hd m hm)
            (setNodes L β (midS d m) (cW L d hd m hm) +
              setNodes L β (midS d m) (pW L d hd m hm)) (rW L d hd m hm)) =
      setNodes L β (encS d (m + 1)) := by
  have hRC : rW L d hd m hm ≠ cW L d hd m hm := nd_ne_nd L _ _ _ _ (Or.inr (by omega))
  rw [Function.update_self, Function.update_of_ne hRC, Function.update_idem]
  have hC : setNodes L β (midS d m) (cW L d hd m hm) = 0 :=
    setNodes_node_out L β _ hv ⟨d + 1, hd⟩ ⟨2 * m, child_lt hm 0 (by norm_num)⟩
      (by simp only [midS, Fin.val_mk] <;> omega)
  have hP : setNodes L β (midS d m) (pW L d hd m hm) = ind L β d m :=
    setNodes_node_in L β _ ⟨d, by omega⟩ ⟨m, hm⟩ (by simp only [midS, Fin.val_mk] <;> omega)
  have hR : setNodes L β (midS d m) (rW L d hd m hm) = ind L β (d + 1) (2 * m + 1) :=
    setNodes_node_in L β _ ⟨d + 1, hd⟩ ⟨2 * m + 1, child_lt hm 1 (by norm_num)⟩
      (Or.inr ⟨rfl, rfl⟩)
  rw [hC, hP, hR, zero_add, ind_child_one L β d m hd, ← ind_child_zero L β d m hd]
  exact update_setNodes L β (midS d m) (encS d (m + 1)) ⟨d + 1, hd⟩
    ⟨2 * m, child_lt hm 0 (by norm_num)⟩
    (fun d' j' h ↦ by simp only [encS, midS, Fin.val_mk] at h ⊢ <;> omega) _
    (setNodes_node_in L β (encS d (m + 1)) ⟨d + 1, hd⟩ ⟨2 * m, child_lt hm 0 (by norm_num)⟩
      (Or.inr ⟨rfl, show 2 * m < 2 * (m + 1) by omega⟩)).symm

/-! ## Encoder steps -/

theorem splitNode_step {Var : Type} [Fintype Var] [DecidableEq Var] {n w : ℕ}
    (L : PrefixLayout n w) (d : ℕ) (hd : d + 1 < w) (m : ℕ) (hm : m < 2 ^ (d + 1)) :
    SubspaceStepU (Var := Var) (nodeOp L (encS d m)) (nodeOp L (encS d (m + 1)))
      (splitNode L d hd m hm) := by
  have hT : (Circuit.TOFF (pW L d hd m hm) (uW L d hd) (rW L d hd m hm)
      (L.addr_ne_node _ _ _).symm (nd_ne_nd L _ _ _ _ (Or.inl (by omega)))
      (L.addr_ne_node _ _ _)).eval.1 * nodeOp L (encS d m) = nodeOp L (midS d m) :=
    mul_nodeOp L _ _ _ fun β hv ↦ by
      rw [ket_TOFF]; exact congrArg _ (split_toff_assign L β hv d hd m hm)
  unfold splitNode
  refine SubspaceStepU.seq (SubspaceStepU.of_andCompute (pW L d hd m hm) (uW L d hd)
    (rW L d hd m hm) (L.addr_ne_node _ _ _).symm _ _ (split_clean L d hd m hm)) ?_
  refine SubspaceStepU.congr hT.symm rfl
    (SubspaceStepU.of_circuit _ (mul_nodeOp L _ _ _ fun β hv ↦ ?_))
  rw [eval_seq_mulVec, ket_CNOT, ket_CNOT]
  exact congrArg _ (split_cnot_assign L β hv d hd m hm)

theorem splitLevel_step {Var : Type} [Fintype Var] [DecidableEq Var] {n w : ℕ}
    (L : PrefixLayout n w) (d : ℕ) (hd : d + 1 < w) :
    ∀ (m : ℕ) (hm : m ≤ 2 ^ (d + 1)), SubspaceStepU (Var := Var) (nodeOp L (encS d 0))
      (nodeOp L (encS d m)) (splitLevel L d hd m hm)
  | 0, _ => by simp only [splitLevel]; exact SubspaceStepU.identity _
  | m + 1, hm => by
      simp only [splitLevel]
      exact (splitLevel_step L d hd m (by omega)).seq (splitNode_step L d hd m (by omega))

theorem rootCirc_step {Var : Type} [Fintype Var] [DecidableEq Var] {n w : ℕ}
    (L : PrefixLayout n w) (hw : 0 < w) :
    SubspaceStepU (Var := Var) (nodeOp L fun _ _ ↦ False) (nodeOp L (encS 0 0))
      (.circuit (rootCirc L hw)) := by
  refine SubspaceStepU.of_circuit _ (mul_nodeOp L _ _ _ fun β hv ↦ ?_)
  rw [setNodes_false]
  have e1 : Function.update β (L.nd 0 hw 1 (by norm_num))
      (β (L.nd 0 hw 1 (by norm_num)) + β (L.addr ⟨0, hw⟩)) = setNodes L β rootS := by
    have h := update_setNodes L β (fun _ _ ↦ False) rootS ⟨0, hw⟩ ⟨1, by norm_num⟩
      (fun d' j' h ↦ iff_false_intro (by simpa [rootS] using h)) (ind L β 0 1)
      (setNodes_node_in L β rootS ⟨0, hw⟩ ⟨1, by norm_num⟩ (by simp [rootS])).symm
    rw [setNodes_false] at h
    rw [hv ⟨0, hw⟩ ⟨1, by norm_num⟩, zero_add (β (L.addr ⟨0, hw⟩)), ← (ind_root L β hw).1]
    exact h
  have h00 : setNodes L β rootS (L.nd 0 hw 0 (by norm_num)) = 0 :=
    setNodes_node_out L β rootS hv ⟨0, hw⟩ ⟨0, by norm_num⟩ (by simp [rootS])
  have e2 : Function.update (setNodes L β rootS) (L.nd 0 hw 0 (by norm_num))
      (setNodes L β rootS (L.nd 0 hw 0 (by norm_num)) + setNodes L β rootS (L.addr ⟨0, hw⟩) + 1) =
      setNodes L β (encS 0 0) := by
    rw [h00, setNodes_addr, zero_add (β (L.addr ⟨0, hw⟩)), ← (ind_root L β hw).2]
    refine update_setNodes L β rootS (encS 0 0) ⟨0, hw⟩ ⟨0, by norm_num⟩ (fun d' j' h ↦ ?_) _
      (setNodes_node_in L β (encS 0 0) ⟨0, hw⟩ ⟨0, by norm_num⟩ (by simp [encS])).symm
    simp only [encS, rootS, Fin.val_mk] at h ⊢
    rcases Nat.eq_zero_or_pos d'.val with h0 | h0
    · have hj : j'.val < 2 := lt_of_lt_of_eq j'.isLt (by simp [h0])
      omega
    · omega
  have han : L.addr ⟨0, hw⟩ ≠ L.nd 0 hw 0 (by norm_num) := L.addr_ne_node _ _ _
  simp only [rootCirc, eval_seq_mulVec, ket_CNOT, XMeasCircuit.ket_X]
  rw [e1]
  simp only [Function.update_self, Function.update_idem]
  exact congrArg _ e2

theorem encLevels_step {Var : Type} [Fintype Var] [DecidableEq Var] {n w : ℕ}
    (L : PrefixLayout n w) :
    ∀ (R : ℕ) (h : R + 1 ≤ w), SubspaceStepU (Var := Var) (nodeOp L fun _ _ ↦ False)
      (nodeOp L (encS R 0)) (encLevels L R h)
  | 0, h => by simp only [encLevels]; exact rootCirc_step L _
  | R + 1, h => by
      simp only [encLevels]
      exact (encLevels_step L R (by omega)).seq
        (SubspaceStepU.congr rfl (nodeOp_congr L (encS_full R))
          (splitLevel_step L R h (2 ^ (R + 1)) le_rfl))

theorem prefixEncDyn_step {Var : Type} [Fintype Var] [DecidableEq Var] {n w : ℕ}
    (v : Var) (L : PrefixLayout n w) :
    SubspaceStepU (Var := Var)
      (ketPredProj (prefixValid L))
      (ketMapOp (prefixValid L) (fun β ↦ XMeasCircuit.ket (prefixAssign L β)))
      (prefixEncDyn v L) := by
  rcases w with _ | R
  · have h : ketMapOp (prefixValid L) (fun β ↦ XMeasCircuit.ket (prefixAssign L β)) =
        ketPredProj (prefixValid L) := by
      rw [← ketMapOp_eq_ketPredProj]
      exact ketMapOp_congr fun β _ ↦ by
        rw [funext fun q ↦ prefixAssign_of_not_node L β q fun d ↦ d.elim0]
    rw [h]
    exact SubspaceStepU.identity _
  · exact SubspaceStepU.congr (nodeOp_false L) (nodeOp_all L) (encLevels_step L R le_rfl)

end QC14.RouteA.Select.Prefix
