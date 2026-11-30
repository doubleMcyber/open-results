/-
Copyright 2026 QC14 route A contributors.

Li SELECT router for QC14 route A (unit U7 phase D). Builds on the DeepMind lean-discoveries
framework (a88de8f) through the accepted `THC.RouteA.Engine` and `THC.RouteA.Select` modules.
-/
module

public import THC.RouteA.Select.RouterWP
public import THC.RouteA.Select.PrefixCirc
public import THC.RouteA.Select.PrefixCost

/-!
# Li SELECT router: supports, AND and T counts, compile-time pass choice
-/

@[expose] public section

namespace QC14.RouteA.Select.Router
open QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution
open Operator Matrix QProg
open scoped Matrix ComplexOrder MatrixOrder Circuit.Notation
open QC14.RouteA.Select.Prefix

/-! ## Supports -/

theorem liXLayout_wires {W : ℕ} (R : QRegister liRouterWidth W) :
    (liXLayout R).wires ⊆ R.image := by
  intro q hq
  simp only [PrefixLayout.wires, PrefixLayout.addrSet, PrefixLayout.nodeSet, Finset.mem_union,
    Finset.mem_image, Finset.mem_biUnion, Finset.mem_univ, true_and] at hq
  rcases hq with ⟨i, rfl⟩ | ⟨d, j, rfl⟩
  all_goals exact (R.mem_image _).2 ⟨_, rfl⟩

theorem liBLayout_wires {W : ℕ} (R : QRegister liRouterWidth W) :
    (liBLayout R).wires ⊆ R.image := by
  intro q hq
  simp only [PrefixLayout.wires, PrefixLayout.addrSet, PrefixLayout.nodeSet, Finset.mem_union,
    Finset.mem_image, Finset.mem_biUnion, Finset.mem_univ, true_and] at hq
  rcases hq with ⟨i, rfl⟩ | ⟨d, j, rfl⟩
  all_goals exact (R.mem_image _).2 ⟨_, rfl⟩

theorem liSupport_computeGate {Var : Type} {W : ℕ} (R : QRegister liRouterWidth W)
    (g : RGate liRouterWidth) :
    ((g.map R.wires).computeDyn (Var := Var)).support ⊆ R.image := by
  have m : ∀ i, R.wires i ∈ R.image := fun i ↦ (R.mem_image _).2 ⟨i, rfl⟩
  cases g <;>
    simp only [RGate.map, RGate.computeDyn, DynamicCircuit.support_circuit,
      Circuit.support_andCompute, Circuit.support_cnot, Circuit.support_single,
      Finset.union_subset_iff, Finset.insert_subset_iff, Finset.singleton_subset_iff] <;>
    and_intros <;> exact m _

theorem liSupport_eraseGate {Var : Type} {W : ℕ} (v : Var) (R : QRegister liRouterWidth W)
    (g : RGate liRouterWidth) : ((g.map R.wires).eraseDyn v).support ⊆ R.image := by
  have m : ∀ i, R.wires i ∈ R.image := fun i ↦ (R.mem_image _).2 ⟨i, rfl⟩
  cases g with
  | x t =>
      simp only [RGate.map, RGate.eraseDyn, DynamicCircuit.support_circuit, Circuit.support_single,
        Finset.singleton_subset_iff]
      exact m _
  | cnot c t h =>
      simp only [RGate.map, RGate.eraseDyn, DynamicCircuit.support_circuit, Circuit.support_cnot,
        Finset.insert_subset_iff, Finset.singleton_subset_iff]
      exact ⟨m _, m _⟩
  | tand a b t hab hat hbt =>
      refine support_xMeasUnloadWireDyn_subset v _ _ _ (m _) ?_
      simp only [DynamicCircuit.support_circuit, SelectSwapQROM.czCircuit, Circuit.support_seq,
        Circuit.support_cnot, Circuit.support_single, Finset.union_subset_iff,
        Finset.insert_subset_iff, Finset.singleton_subset_iff]
      and_intros <;> exact m _

theorem liSupport_rCompute {Var : Type} {W : ℕ} (R : QRegister liRouterWidth W)
    (gs : List (RGate liRouterWidth)) :
    (rComputeDyn (Var := Var) (gs.map (RGate.map R.wires))).support ⊆ R.image := by
  induction gs with
  | nil => simp [rComputeDyn]
  | cons g gs ih =>
      simp only [List.map_cons, rComputeDyn, DynamicCircuit.support_seq, Finset.union_subset_iff]
      exact ⟨liSupport_computeGate R g, ih⟩

theorem liSupport_rErase {Var : Type} {W : ℕ} (v : Var) (R : QRegister liRouterWidth W)
    (gs : List (RGate liRouterWidth)) :
    (rEraseDyn v (gs.map (RGate.map R.wires))).support ⊆ R.image := by
  induction gs with
  | nil => simp [rEraseDyn]
  | cons g gs ih =>
      simp only [List.map_cons, rEraseDyn, DynamicCircuit.support_seq, Finset.union_subset_iff]
      exact ⟨ih, liSupport_eraseGate v R g⟩

theorem support_liRouterComputeDyn {Var : Type} {W : ℕ} (v : Var)
    (R : QRegister liRouterWidth W) (pass : Bool) :
    (liRouterComputeDyn v R pass).support ⊆ R.image := by
  simp only [liRouterComputeDyn, DynamicCircuit.support_seq, Finset.union_subset_iff]
  exact ⟨(support_prefixEncDyn v _).trans (liXLayout_wires R),
    (support_prefixEncDyn v _).trans (liBLayout_wires R), liSupport_rCompute R _⟩

theorem support_liRouterEraseDyn {Var : Type} {W : ℕ} (v : Var)
    (R : QRegister liRouterWidth W) (pass : Bool) :
    (liRouterEraseDyn v R pass).support ⊆ R.image := by
  simp only [liRouterEraseDyn, DynamicCircuit.support_seq, Finset.union_subset_iff]
  exact ⟨liSupport_rErase v R _, (support_prefixDecDyn v _).trans (liBLayout_wires R),
    (support_prefixDecDyn v _).trans (liXLayout_wires R)⟩

/-! ## Counts

The data-dependent CNOT blocks are counted for arbitrary table bits; no table is evaluated. -/

theorem liCount_noAnd {n : ℕ} (l : List (RGate n)) (h : ∀ g ∈ l, g.isAnd = false) :
    l.countP RGate.isAnd = 0 := by
  rw [List.countP_eq_zero]
  intro g hg
  simp [h g hg]

theorem liCount_map {α : Type} {n : ℕ} (l : List α) (f : α → RGate n)
    (h : ∀ a, (f a).isAnd = false) : (l.map f).countP RGate.isAnd = 0 := by
  refine liCount_noAnd _ fun g hg ↦ ?_
  obtain ⟨a, -, rfl⟩ := List.mem_map.1 hg
  exact h a

theorem liRow_count : liRowGates.countP RGate.isAnd = 0 := by
  refine liCount_noAnd _ fun g hg ↦ ?_
  simp only [liRowGates, List.mem_flatMap, List.mem_map] at hg
  obtain ⟨r, -, c, -, rfl⟩ := hg
  rfl

theorem liCross_count : liCrossGates.countP RGate.isAnd = 435 := by
  rw [liCrossGates, List.countP_flatMap]
  rw [List.map_congr_left (g := fun _ ↦ 29)]
  · simp
  · intro r _
    simp only [Function.comp_apply]
    rw [List.countP_eq_length.2, List.length_map, List.length_finRange]
    intro g hg
    obtain ⟨p, -, rfl⟩ := List.mem_map.1 hg
    rfl

theorem liDyad_count : liDyadGates.countP RGate.isAnd = 0 := by
  refine liCount_noAnd _ fun g hg ↦ ?_
  simp only [liDyadGates, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hg
  obtain ⟨r, -, rfl | rfl⟩ := hg <;> rfl

theorem liBase_count : liBaseGates.countP RGate.isAnd = 0 := by
  refine liCount_noAnd _ fun g hg ↦ ?_
  rcases List.mem_cons.1 hg with rfl | hg
  · rfl
  · obtain ⟨d, -, rfl⟩ := List.mem_map.1 hg
    rfl

theorem liClass_count : liClassGates.countP RGate.isAnd = 0 := by
  rw [liClassGates, List.countP_append, liCount_map, liCount_map]
  all_goals exact fun _ ↦ rfl

theorem liSub_count : liSubGates.countP RGate.isAnd = 1 := by
  rw [liSubGates, List.countP_append, liCount_map]
  · rfl
  · exact fun _ ↦ rfl

theorem liSpin_count : liSpinGates.countP RGate.isAnd = 1 := rfl

theorem liValid_count : liValidGates.countP RGate.isAnd = 1 := by
  rw [liValidGates, List.countP_append, liCount_map]
  · rfl
  · exact fun _ ↦ rfl

theorem liTb_count : liTbGates.countP RGate.isAnd = 1 := rfl

theorem liPassMask_count (pass : Bool) : (liPassMask pass).countP RGate.isAnd = 0 := by
  rw [liPassMask, liCount_map]
  exact fun _ ↦ rfl

theorem liOb_count : liObGates.countP RGate.isAnd = 1 := rfl

theorem liHigh_count (hi : Fin 474 → Bool → Bool) :
    (liHighGates hi).countP RGate.isAnd = 1 := by
  rw [liHighGates, List.countP_append, List.countP_append, liCount_map, liCount_map]
  · rfl
  all_goals exact fun _ ↦ rfl

theorem liNonneg_count (nn : Fin 76 → Bool) : (liNonnegGates nn).countP RGate.isAnd = 0 := by
  rw [liNonnegGates, liCount_map]
  exact fun _ ↦ rfl

theorem liActive_count : liActiveGates.countP RGate.isAnd = 0 := rfl

theorem liLocalGates_andCount (pass : Bool) :
    (liLocalGates pass).countP RGate.isAnd = 441 := by
  unfold liLocalGates liGatesPre liGatesSuf
  simp only [List.countP_append]
  rw [liRow_count, liCross_count, liDyad_count, liBase_count, liClass_count, liSub_count,
    liSpin_count, liValid_count, liTb_count, liPassMask_count, liOb_count, liHigh_count,
    liNonneg_count, liActive_count]

/-- `981` temporary ANDs per pass: `510 + 30` tree ANDs and `441` router ANDs. -/
theorem liRouter_andCount {W : ℕ} (R : QRegister liRouterWidth W) (pass : Bool) :
    (2 ^ 9 - 2) + (2 ^ 5 - 2) + (liRouterGates R pass).countP RGate.isAnd = 981 := by
  rw [liRouterGates, countP_isAnd_map, liLocalGates_andCount]
  norm_num

theorem liRouterGates_andCount {W : ℕ} (R : QRegister liRouterWidth W) (pass : Bool) :
    (liRouterGates R pass).countP RGate.isAnd = 441 := by
  rw [liRouterGates, countP_isAnd_map, liLocalGates_andCount]

theorem count_liRouterComputeDyn_t {Var : Type} {W : ℕ} (v : Var)
    (R : QRegister liRouterWidth W) (pass : Bool) :
    (liRouterComputeDyn v R pass).count .T = 4 * 981 := by
  have e : (liRouterComputeDyn v R pass).count .T =
      (prefixEncDyn v (liXLayout R)).count .T + ((prefixEncDyn v (liBLayout R)).count .T +
        (rComputeDyn (Var := Var) (liRouterGates R pass)).count .T) := rfl
  rw [e, count_prefixEncDyn_t, count_prefixEncDyn_t, (count_rComputeDyn _).1,
    liRouterGates_andCount]
  norm_num

theorem count_liRouterComputeDyn_toff {Var : Type} {W : ℕ} (v : Var)
    (R : QRegister liRouterWidth W) (pass : Bool) :
    (liRouterComputeDyn v R pass).count .TOFF = 0 := by
  have e : (liRouterComputeDyn v R pass).count .TOFF =
      (prefixEncDyn v (liXLayout R)).count .TOFF + ((prefixEncDyn v (liBLayout R)).count .TOFF +
        (rComputeDyn (Var := Var) (liRouterGates R pass)).count .TOFF) := rfl
  rw [e, count_prefixEncDyn_toff, count_prefixEncDyn_toff, (count_rComputeDyn _).2]

theorem count_liRouterEraseDyn_t {Var : Type} {W : ℕ} (v : Var)
    (R : QRegister liRouterWidth W) (pass : Bool) :
    (liRouterEraseDyn v R pass).count .T = 0 := by
  have e : (liRouterEraseDyn v R pass).count .T =
      (rEraseDyn v (liRouterGates R pass)).count .T +
        ((prefixDecDyn v (liBLayout R)).count .T + (prefixDecDyn v (liXLayout R)).count .T) :=
    rfl
  rw [e, (count_rEraseDyn v _).1, count_prefixDecDyn_t, count_prefixDecDyn_t]

theorem count_liRouterEraseDyn_toff {Var : Type} {W : ℕ} (v : Var)
    (R : QRegister liRouterWidth W) (pass : Bool) :
    (liRouterEraseDyn v R pass).count .TOFF = 0 := by
  have e : (liRouterEraseDyn v R pass).count .TOFF =
      (rEraseDyn v (liRouterGates R pass)).count .TOFF +
        ((prefixDecDyn v (liBLayout R)).count .TOFF +
          (prefixDecDyn v (liXLayout R)).count .TOFF) := rfl
  rw [e, (count_rEraseDyn v _).2, count_prefixDecDyn_toff, count_prefixDecDyn_toff]

/-! ## Compile-time pass choice -/

/-- Draft `inPass1Pi145Xo => liInFirstPass` of the U7 design (Appendix A). -/
def liInFirstPass (xo' : Fin (2 ^ 9)) : Bool := decide (285 ≤ xo'.val ∧ xo'.val < 361 ∧ (xo'.val - 285) % 2 = 0)

/-- The two passes share every gate except the one-body mask block. -/
theorem liRouterGates_split {W : ℕ} (R : QRegister liRouterWidth W) (pass : Bool) :
    liRouterGates R pass =
      liGatesPre.map (RGate.map R.wires) ++ (liPassMask pass).map (RGate.map R.wires) ++
        liGatesSuf.map (RGate.map R.wires) := by
  rw [liRouterGates, liLocalGates, List.map_append, List.map_append]

theorem mem_liPassMask (pass : Bool) (g : RGate liRouterWidth) :
    g ∈ liPassMask pass ↔ ∃ k : Fin 76, liInFirstPass ⟨285 + k.val, by omega⟩ = !pass ∧
      ∃ h : liXLeaf ⟨285 + k.val, by omega⟩ ≠ liPassOneW,
        g = .cnot (liXLeaf ⟨285 + k.val, by omega⟩) liPassOneW h := by
  have key : ∀ k : Fin 76,
      liInFirstPass ⟨285 + k.val, by omega⟩ = !(decide (k.val % 2 = 1)) := by
    unfold liInFirstPass
    decide
  have flip : ∀ a b : Bool, (!a) = (!b) ↔ (a == b) = true := by decide
  constructor
  · intro hg
    obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hg
    refine ⟨k, ?_, _, rfl⟩
    rw [key, flip]
    exact (List.mem_filter.1 hk).2
  · rintro ⟨k, hk, h, rfl⟩
    refine List.mem_map.2 ⟨k, List.mem_filter.2 ⟨List.mem_finRange _, ?_⟩, rfl⟩
    rw [key, flip] at hk
    exact hk

theorem length_liPassMask (pass : Bool) : (liPassMask pass).length = 38 := by
  rw [liPassMask, List.length_map]
  cases pass <;> decide

end QC14.RouteA.Select.Router
