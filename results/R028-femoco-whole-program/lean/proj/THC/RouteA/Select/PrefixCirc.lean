/-
Copyright 2026 QC14 route A contributors.

New Li prefix decoder for QC14 route A (unit U7 phase C). Builds on the DeepMind lean-discoveries
framework (a88de8f) through the accepted `THC.RouteA.Engine` modules.
-/
module

public import THC.RouteA.Select.PrefixSpec

/-!
# Wire support of the prefix encoder and decoder
-/

@[expose] public section

namespace QC14.RouteA.Select.Prefix
open QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution
open Operator Matrix QProg
open scoped Matrix ComplexOrder MatrixOrder Circuit.Notation

theorem mem_wires_addr {n w : ℕ} (L : PrefixLayout n w) (i : Fin w) : L.addr i ∈ L.wires :=
  Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))

theorem mem_wires_node {n w : ℕ} (L : PrefixLayout n w) (d : Fin w) (j : Fin (2 ^ (d.val + 1))) :
    L.node d j ∈ L.wires :=
  Finset.mem_union_right _
    (Finset.mem_biUnion.2 ⟨d, Finset.mem_univ _, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩)

theorem support_xMeasUnloadWireDyn_subset {Var : Type} {n : ℕ} (v : Var) (q : Wire n)
    (fix : DynamicCircuit Var n) (S : Finset (Wire n)) (hq : q ∈ S) (hf : fix.support ⊆ S) :
    (XMeasCircuit.xMeasUnloadWireDyn v q fix).support ⊆ S := by
  simp [XMeasCircuit.xMeasUnloadWireDyn, XMeasCircuit.remeasureIfDyn, QRegister.image_singleton,
    Finset.insert_subset_iff, Finset.union_subset_iff, Circuit.support_single, hq, hf]

theorem support_splitNode {Var : Type} {n w : ℕ} (L : PrefixLayout n w) (d : ℕ) (hd : d + 1 < w)
    (j : ℕ) (hj : j < 2 ^ (d + 1)) : (splitNode (Var := Var) L d hd j hj).support ⊆ L.wires := by
  simp only [splitNode, DynamicCircuit.support_seq, DynamicCircuit.support_circuit,
    Circuit.support_andCompute, Circuit.support_seq, Circuit.support_cnot,
    Finset.union_subset_iff, Finset.insert_subset_iff, Finset.singleton_subset_iff]
  and_intros <;> first | exact mem_wires_addr L _ | exact mem_wires_node L _ _

theorem support_splitLevel {Var : Type} {n w : ℕ} (L : PrefixLayout n w) (d : ℕ) (hd : d + 1 < w) :
    ∀ (m : ℕ) (hm : m ≤ 2 ^ (d + 1)), (splitLevel (Var := Var) L d hd m hm).support ⊆ L.wires
  | 0, _ => by simp [splitLevel]
  | m + 1, hm => by
      simp only [splitLevel, DynamicCircuit.support_seq, Finset.union_subset_iff]
      exact ⟨support_splitLevel L d hd m _, support_splitNode L d hd m _⟩

theorem support_rootCirc {n w : ℕ} (L : PrefixLayout n w) (hw : 0 < w) :
    (rootCirc L hw).support ⊆ L.wires := by
  simp only [rootCirc, Circuit.support_seq, Circuit.support_cnot, Circuit.support_single,
    Finset.union_subset_iff, Finset.insert_subset_iff, Finset.singleton_subset_iff]
  and_intros <;> first | exact mem_wires_addr L _ | exact mem_wires_node L _ _

theorem support_rootUncirc {n w : ℕ} (L : PrefixLayout n w) (hw : 0 < w) :
    (rootUncirc L hw).support ⊆ L.wires := by
  simp only [rootUncirc, Circuit.support_seq, Circuit.support_cnot, Circuit.support_single,
    Finset.union_subset_iff, Finset.insert_subset_iff, Finset.singleton_subset_iff]
  and_intros <;> first | exact mem_wires_addr L _ | exact mem_wires_node L _ _

theorem support_encLevels {Var : Type} {n w : ℕ} (L : PrefixLayout n w) :
    ∀ (R : ℕ) (h : R + 1 ≤ w), (encLevels (Var := Var) L R h).support ⊆ L.wires
  | 0, h => by
      simp only [encLevels, DynamicCircuit.support_circuit]; exact support_rootCirc L _
  | R + 1, h => by
      simp only [encLevels, DynamicCircuit.support_seq, Finset.union_subset_iff]
      exact ⟨support_encLevels L R _, support_splitLevel L R h _ _⟩

theorem support_unsplitNode {Var : Type} {n w : ℕ} (v : Var) (L : PrefixLayout n w) (d : ℕ)
    (hd : d + 1 < w) (j : ℕ) (hj : j < 2 ^ (d + 1)) :
    (unsplitNode v L d hd j hj).support ⊆ L.wires := by
  simp only [unsplitNode, DynamicCircuit.support_seq, Finset.union_subset_iff]
  constructor
  · simp only [DynamicCircuit.support_circuit, Circuit.support_seq, Circuit.support_cnot,
      Finset.union_subset_iff, Finset.insert_subset_iff, Finset.singleton_subset_iff]
    and_intros <;> first | exact mem_wires_addr L _ | exact mem_wires_node L _ _
  · refine support_xMeasUnloadWireDyn_subset v _ _ _ (mem_wires_node L _ _) ?_
    simp only [DynamicCircuit.support_circuit, SelectSwapQROM.czCircuit, Circuit.support_seq,
      Circuit.support_cnot, Circuit.support_single, Finset.union_subset_iff,
      Finset.insert_subset_iff, Finset.singleton_subset_iff]
    and_intros <;> first | exact mem_wires_addr L _ | exact mem_wires_node L _ _

theorem support_unsplitLevel {Var : Type} {n w : ℕ} (v : Var) (L : PrefixLayout n w) (d : ℕ)
    (hd : d + 1 < w) :
    ∀ (m : ℕ) (hm : m ≤ 2 ^ (d + 1)), (unsplitLevel v L d hd m hm).support ⊆ L.wires
  | 0, _ => by simp [unsplitLevel]
  | m + 1, hm => by
      simp only [unsplitLevel, DynamicCircuit.support_seq, Finset.union_subset_iff]
      exact ⟨support_unsplitNode v L d hd m _, support_unsplitLevel v L d hd m _⟩

theorem support_decLevels {Var : Type} {n w : ℕ} (v : Var) (L : PrefixLayout n w) :
    ∀ (R : ℕ) (h : R + 1 ≤ w), (decLevels v L R h).support ⊆ L.wires
  | 0, h => by
      simp only [decLevels, DynamicCircuit.support_circuit]; exact support_rootUncirc L _
  | R + 1, h => by
      simp only [decLevels, DynamicCircuit.support_seq, Finset.union_subset_iff]
      exact ⟨support_unsplitLevel v L R h _ _, support_decLevels v L R _⟩

theorem support_prefixEncDyn {Var : Type} {n w : ℕ} (v : Var) (L : PrefixLayout n w) :
    (prefixEncDyn v L).support ⊆ L.wires := by
  rcases w with _ | R
  · simp [prefixEncDyn]
  · exact support_encLevels L R le_rfl

theorem support_prefixDecDyn {Var : Type} {n w : ℕ} (v : Var) (L : PrefixLayout n w) :
    (prefixDecDyn v L).support ⊆ L.wires := by
  rcases w with _ | R
  · simp [prefixDecDyn]
  · exact support_decLevels v L R le_rfl

end QC14.RouteA.Select.Prefix
