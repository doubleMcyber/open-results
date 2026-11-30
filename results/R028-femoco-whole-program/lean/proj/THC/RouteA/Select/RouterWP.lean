/-
Copyright 2026 QC14 route A contributors.

Li SELECT router for QC14 route A (unit U7 phase D). Builds on the DeepMind lean-discoveries
framework (a88de8f) through the accepted `THC.RouteA.Engine` and `THC.RouteA.Select` modules.
-/
module

public import THC.RouteA.Select.RouterFlag
public import THC.RouteA.Select.RouterTruth
public import THC.RouteA.Select.PrefixErase

/-!
# Li SELECT router: basis-state behaviour, measured erase and coherence
-/

@[expose] public section

namespace QC14.RouteA.Select.Router
open QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution
open Operator Matrix QProg
open scoped Matrix ComplexOrder MatrixOrder Circuit.Notation
open QC14.RouteA.Select.Prefix

attribute [local irreducible] QC14.E8.LiData.leafAngles1 QC14.E8.LiData.leafAngles2
  QC14.E8.LiData.leafAngles3 QC14.E8.LiData.oneBodyAngles QC14.E8.LiData.outerZ
attribute [local irreducible] liHiTab liNonnegTab

/-! ## List sums and target sets -/

theorem liSum_flatMap {α β : Type*} (l : List α) (g : α → List β) (h : β → ZMod 2) :
    ((l.flatMap g).map h).sum = (l.map fun a ↦ ((g a).map h).sum).sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
      rw [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons, ih]

theorem liSum_filter {α : Type*} (l : List α) (p : α → Bool) (h : α → ZMod 2) :
    ((l.filter p).map h).sum = (l.map fun a ↦ if p a then h a else 0).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => cases e : p a <;> simp [e, ih]

theorem liSum_finRange {n : ℕ} (f : Fin n → ZMod 2) :
    ((List.finRange n).map f).sum = ∑ i, f i :=
  (Fin.sum_univ_def f).symm

/-- Wires outside the target set `P` keep their value. -/
theorem liFrame {n : ℕ} (l : List (RGate n)) (P : ℕ → Prop) (h : ∀ g ∈ l, P g.target.val)
    (γ : BitAssignment n) (q : Fin n) (hq : ¬P q.val) : rRun l γ q = γ q :=
  rRun_frame l γ q fun g hg e ↦ hq (e ▸ h g hg)

/-! ## Wire indices -/

theorem liBW_val (i : Fin 6) : (liBW i).val = 9 + i.val := rfl
theorem liXLeaf_val (i : Fin 512) : (liXLeaf i).val = 527 + i.val := rfl
theorem liBLeaf_val (p : Fin 32) : (liBLeaf p).val = 1069 + p.val := rfl
theorem liRowW_val (r : Fin 15) : (liRowW r).val = 1101 + r.val := rfl
theorem liGroupW_val (g : Fin 474) : (liGroupW g).val = 1116 + g.val := rfl
theorem liSigOutW_val : liSigOutW.val = 15 := rfl
theorem liSigInW_val : liSigInW.val = 16 := rfl
theorem liTSubW_val : liTSubW.val = 1590 := rfl
theorem liTSpinW_val : liTSpinW.val = 1591 := rfl
theorem liTValidW_val : liTValidW.val = 1592 := rfl
theorem liTTbW_val : liTTbW.val = 1593 := rfl
theorem liTObW_val : liTObW.val = 1594 := rfl
theorem liTHighW_val : liTHighW.val = 1595 := rfl
theorem liSubW_val : liSubW.val = 1596 := rfl
theorem liSpinW_val : liSpinW.val = 1597 := rfl
theorem liActiveW_val : liActiveW.val = 1598 := rfl
theorem liHighW_val : liHighW.val = 1599 := rfl
theorem liNonnegW_val : liNonnegW.val = 1600 := rfl
theorem liFragW_val : liFragW.val = 1601 := rfl
theorem liOneW_val : liOneW.val = 1602 := rfl
theorem liDiffW_val : liDiffW.val = 1603 := rfl
theorem liNb0W_val : liNb0W.val = 1604 := rfl
theorem liValidW_val : liValidW.val = 1605 := rfl
theorem liNsiW_val : liNsiW.val = 1606 := rfl
theorem liPassOneW_val : liPassOneW.val = 1607 := rfl
theorem liDeltaW_val : liDeltaW.val = 1608 := rfl

/-- Discharger for "this wire is not a target of that block". -/
macro "li_wire" : tactic =>
  `(tactic| first | ((try simp only [liBW_val, liXLeaf_val, liBLeaf_val, liRowW_val, liGroupW_val,
      liSigOutW_val, liSigInW_val, liTSubW_val, liTSpinW_val, liTValidW_val, liTTbW_val,
      liTObW_val, liTHighW_val, liSubW_val, liSpinW_val, liActiveW_val, liHighW_val,
      liNonnegW_val, liFragW_val, liOneW_val, liDiffW_val, liNb0W_val, liValidW_val,
      liNsiW_val, liPassOneW_val, liDeltaW_val]) <;> omega) | fail "li_wire")

/-! ## Block 1: row flags -/

theorem liF_row (γ : BitAssignment liRouterWidth) (q : Fin liRouterWidth)
    (hq : q.val < 1101 ∨ 1115 < q.val) : rRun liRowGates γ q = γ q := by
  refine liFrame _ (fun t ↦ 1101 ≤ t ∧ t ≤ 1115) (fun g hg ↦ ?_) γ q (by (try dsimp only); omega)
  simp only [liRowGates, List.mem_flatMap, List.mem_map] at hg
  obtain ⟨r, -, c, -, rfl⟩ := hg
  simp only [RGate.target, liRowW_val]
  omega

theorem liV_row (γ : BitAssignment liRouterWidth) (r : Fin 15) :
    rRun liRowGates γ (liRowW r) =
      γ (liRowW r) + ∑ c : Fin 19, γ (liXLeaf ⟨19 * r.val + c.val, by omega⟩) := by
  rw [rRun_layer]
  · refine (add_right_inj _).2 ?_
    rw [liRowGates, liSum_flatMap, liSum_finRange, Finset.sum_eq_single r]
    · rw [List.map_map, liSum_finRange]
      exact Finset.sum_congr rfl fun c _ ↦ if_pos rfl
    · intro r' _ hr
      rw [List.map_map, liSum_finRange]
      refine Finset.sum_eq_zero fun c _ ↦ if_neg fun e ↦ hr ?_
      have e' := congrArg Fin.val e
      simp only [RGate.target, liRowW_val] at e'
      exact Fin.ext (by omega)
    · exact fun h ↦ absurd (Finset.mem_univ r) h
  · intro g hg g' hg' s hs e
    simp only [liRowGates, List.mem_flatMap, List.mem_map] at hg hg'
    obtain ⟨a, -, c, -, rfl⟩ := hg
    obtain ⟨a', -, c', -, rfl⟩ := hg'
    simp only [RGate.sources, List.mem_singleton] at hs
    subst hs
    have e' := congrArg Fin.val e
    simp only [RGate.target, liRowW_val, liXLeaf_val] at e'
    omega

/-! ## Block 2: cross ANDs -/

theorem liT_cross : ∀ g ∈ liCrossGates, 1117 ≤ g.target.val ∧ g.target.val ≤ 1551 := by
  intro g hg
  simp only [liCrossGates, List.mem_flatMap, List.mem_map] at hg
  obtain ⟨r, -, p, -, rfl⟩ := hg
  simp only [RGate.target, liGroupW_val]
  omega

theorem liF_cross (γ : BitAssignment liRouterWidth) (q : Fin liRouterWidth)
    (hq : q.val < 1117 ∨ 1551 < q.val) : rRun liCrossGates γ q = γ q :=
  liFrame _ (fun t ↦ 1117 ≤ t ∧ t ≤ 1551) liT_cross γ q (by (try dsimp only); omega)

theorem liCross_layer : ∀ g ∈ liCrossGates, ∀ g' ∈ liCrossGates, ∀ s ∈ g.sources,
    s ≠ g'.target := by
  intro g hg g' hg' s hs e
  have ht := liT_cross g' hg'
  rw [← e] at ht
  simp only [liCrossGates, List.mem_flatMap, List.mem_map] at hg
  obtain ⟨r, -, p, -, rfl⟩ := hg
  simp only [RGate.sources, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl
  · simp only [liRowW_val] at ht
    omega
  · simp only [liBLeaf_val] at ht
    omega

theorem liV_cross (γ : BitAssignment liRouterWidth) (r : Fin 15) (p : Fin 29) :
    rRun liCrossGates γ (liGroupW ⟨29 * r.val + p.val + 1, by omega⟩) =
      γ (liGroupW ⟨29 * r.val + p.val + 1, by omega⟩) +
        γ (liRowW r) * γ (liBLeaf ⟨p.val, by omega⟩) := by
  rw [rRun_layer _ liCross_layer]
  refine (add_right_inj _).2 ?_
  rw [liCrossGates, liSum_flatMap, liSum_finRange, Finset.sum_eq_single r]
  · rw [List.map_map, liSum_finRange, Finset.sum_eq_single p]
    · exact if_pos rfl
    · intro p' _ hp
      refine if_neg fun e ↦ hp ?_
      have e' := congrArg Fin.val e
      simp only [RGate.target, liGroupW_val] at e'
      exact Fin.ext (by omega)
    · exact fun h ↦ absurd (Finset.mem_univ p) h
  · intro r' _ hr
    rw [List.map_map, liSum_finRange]
    refine Finset.sum_eq_zero fun p' _ ↦ if_neg fun e ↦ hr ?_
    have e' := congrArg Fin.val e
    simp only [RGate.target, liGroupW_val] at e'
    have := p.isLt
    have := p'.isLt
    exact Fin.ext (by omega)
  · exact fun h ↦ absurd (Finset.mem_univ r) h

theorem liC_cross (γ : BitAssignment liRouterWidth)
    (h0 : ∀ q : Fin liRouterWidth, 1117 ≤ q.val → q.val ≤ 1551 → γ q = 0) :
    rCleanRun liCrossGates γ := by
  refine rCleanRun_layer _ γ (fun g hg _ ↦ h0 _ (liT_cross g hg).1 (liT_cross g hg).2) ?_
  rw [liCrossGates, List.pairwise_flatMap]
  refine ⟨fun r _ ↦ ?_, ?_⟩
  · rw [List.pairwise_map]
    refine (List.nodup_finRange 29).imp fun {p p'} hp _ e ↦ hp ?_
    have e' := congrArg Fin.val e
    simp only [RGate.target, liGroupW_val] at e'
    exact Fin.ext (by omega)
  · refine (List.nodup_finRange 15).imp fun {r r'} hr g hg g' hg' _ e ↦ hr ?_
    simp only [List.mem_map] at hg hg'
    obtain ⟨p, -, rfl⟩ := hg
    obtain ⟨p', -, rfl⟩ := hg'
    have e' := congrArg Fin.val e
    simp only [RGate.target, liGroupW_val] at e'
    have := p.isLt
    have := p'.isLt
    exact Fin.ext (by omega)

/-! ## Block 3: one-body dyads -/

theorem liF_dyad (γ : BitAssignment liRouterWidth) (q : Fin liRouterWidth)
    (hq : q.val < 1552 ∨ 1589 < q.val) : rRun liDyadGates γ q = γ q := by
  refine liFrame _ (fun t ↦ 1552 ≤ t ∧ t ≤ 1589) (fun g hg ↦ ?_) γ q (by (try dsimp only); omega)
  simp only [liDyadGates, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hg
  obtain ⟨k, -, rfl | rfl⟩ := hg <;> simp only [RGate.target, liGroupW_val] <;> omega

theorem liV_dyad (γ : BitAssignment liRouterWidth) (q : Fin 38) :
    rRun liDyadGates γ (liGroupW ⟨436 + q.val, by omega⟩) =
      γ (liGroupW ⟨436 + q.val, by omega⟩) +
        (γ (liXLeaf ⟨285 + 2 * q.val, by omega⟩) +
          γ (liXLeaf ⟨286 + 2 * q.val, by omega⟩)) := by
  rw [rRun_layer]
  · refine (add_right_inj _).2 ?_
    rw [liDyadGates, liSum_flatMap, liSum_finRange, Finset.sum_eq_single q]
    · simp [RGate.target, RGate.val]
    · intro k _ hk
      have hne : (liGroupW ⟨436 + k.val, by omega⟩ : Fin liRouterWidth) ≠
          liGroupW ⟨436 + q.val, by omega⟩ := fun e ↦ hk (by
        have e' := congrArg Fin.val e
        simp only [liGroupW_val] at e'
        exact Fin.ext (by omega))
      simp only [List.map_cons, List.map_nil, RGate.target, List.sum_cons, List.sum_nil, add_zero]
      exact (congrArg₂ (· + ·) (if_neg hne) (if_neg hne)).trans (add_zero 0)
    · exact fun h ↦ absurd (Finset.mem_univ q) h
  · intro g hg g' hg' s hs e
    simp only [liDyadGates, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hg hg'
    obtain ⟨a, -, hg⟩ := hg
    obtain ⟨a', -, hg'⟩ := hg'
    have hs' : s.val < 1039 := by
      rcases hg with rfl | rfl <;>
        · simp only [RGate.sources, List.mem_singleton] at hs
          subst hs
          simp only [liXLeaf_val]
          omega
    have ht : 1039 ≤ g'.target.val := by
      rcases hg' with rfl | rfl <;> simp only [RGate.target, liGroupW_val] <;> omega
    rw [e] at hs'
    omega

/-! ## Block 4: base row -/

theorem liF_base (γ : BitAssignment liRouterWidth) (q : Fin liRouterWidth)
    (hq : q.val ≠ 1116) : rRun liBaseGates γ q = γ q := by
  refine liFrame _ (fun t ↦ t = 1116) (fun g hg ↦ ?_) γ q hq
  simp only [liBaseGates, List.mem_cons, List.mem_map] at hg
  rcases hg with rfl | ⟨d, -, rfl⟩ <;> rfl

theorem liV_base (γ : BitAssignment liRouterWidth) :
    rRun liBaseGates γ (liGroupW 0) =
      γ (liGroupW 0) + (1 + ∑ d : Fin 473, γ (liGroupW ⟨d.val + 1, by omega⟩)) := by
  rw [rRun_layer]
  · refine (add_right_inj _).2 ?_
    rw [liBaseGates, List.map_cons, List.sum_cons, List.map_map, liSum_finRange]
    exact congrArg₂ (· + ·) (if_pos rfl) (Finset.sum_congr rfl fun d _ ↦ if_pos rfl)
  · intro g hg g' hg' s hs e
    simp only [liBaseGates, List.mem_cons, List.mem_map] at hg hg'
    have ht : g'.target.val = 1116 := by
      rcases hg' with rfl | ⟨d, -, rfl⟩ <;> rfl
    rcases hg with rfl | ⟨d, -, rfl⟩
    · simp [RGate.sources] at hs
    · simp only [RGate.sources, List.mem_singleton] at hs
      subst hs
      rw [← e] at ht
      simp only [liGroupW_val] at ht
      omega

/-! ## Block 5: fragment and one-body classes -/

theorem liF_class (γ : BitAssignment liRouterWidth) (q : Fin liRouterWidth)
    (hq : q.val ≠ 1601 ∧ q.val ≠ 1602) : rRun liClassGates γ q = γ q := by
  refine liFrame _ (fun t ↦ t = 1601 ∨ t = 1602) (fun g hg ↦ ?_) γ q (by (try dsimp only); omega)
  simp only [liClassGates, List.mem_append, List.mem_map] at hg
  rcases hg with ⟨d, -, rfl⟩ | ⟨d, -, rfl⟩
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem liClass_layer : ∀ g ∈ liClassGates, ∀ g' ∈ liClassGates, ∀ s ∈ g.sources,
    s ≠ g'.target := by
  intro g hg g' hg' s hs e
  simp only [liClassGates, List.mem_append, List.mem_map] at hg hg'
  have ht : 1601 ≤ g'.target.val := by
    rcases hg' with ⟨d, -, rfl⟩ | ⟨d, -, rfl⟩ <;>
      simp only [RGate.target, liFragW_val, liOneW_val] <;> omega
  rw [← e] at ht
  rcases hg with ⟨d, -, rfl⟩ | ⟨d, -, rfl⟩ <;>
    · simp only [RGate.sources, List.mem_singleton] at hs
      subst hs
      simp only [liRowW_val, liXLeaf_val] at ht
      omega

theorem liV_frag (γ : BitAssignment liRouterWidth) :
    rRun liClassGates γ liFragW = γ liFragW + ∑ r : Fin 15, γ (liRowW r) := by
  rw [rRun_layer _ liClass_layer]
  refine (add_right_inj _).2 ?_
  rw [liClassGates, List.map_append, List.sum_append, List.map_map, List.map_map,
    liSum_finRange, liSum_finRange]
  have h1 : ∀ k : Fin 76, ¬(liOneW : Fin liRouterWidth) = liFragW := fun _ ↦ by decide
  refine (congrArg₂ (· + ·) (Finset.sum_congr rfl fun r _ ↦ if_pos rfl)
    (Finset.sum_eq_zero fun k _ ↦ if_neg (h1 k))).trans (add_zero _)

theorem liV_one (γ : BitAssignment liRouterWidth) :
    rRun liClassGates γ liOneW =
      γ liOneW + ∑ k : Fin 76, γ (liXLeaf ⟨285 + k.val, by omega⟩) := by
  rw [rRun_layer _ liClass_layer]
  refine (add_right_inj _).2 ?_
  rw [liClassGates, List.map_append, List.sum_append, List.map_map, List.map_map,
    liSum_finRange, liSum_finRange]
  have h1 : ∀ r : Fin 15, ¬(liFragW : Fin liRouterWidth) = liOneW := fun _ ↦ by decide
  refine (congrArg₂ (· + ·) (Finset.sum_eq_zero fun r _ ↦ if_neg (h1 r))
    (Finset.sum_congr rfl fun k _ ↦ if_pos rfl)).trans (zero_add _)

/-! ## Block 6: AND (a) and the half bit -/

/-- The odd one-body XORs into `sub`. -/
def liSubTail : List (RGate liRouterWidth) :=
  .cnot liTSubW liSubW (by decide) ::
    ((List.finRange 76).filter fun k ↦ decide (k.val % 2 = 1)).map fun k ↦
      .cnot (liXLeaf ⟨285 + k.val, by omega⟩) liSubW (Fin.ne_of_val_ne (by
        show 527 + (285 + k.val) ≠ 1596; omega))

theorem liSubGates_eq : liSubGates =
    .tand liFragW (liBW 0) liTSubW (by decide) (by decide) (by decide) :: liSubTail := rfl

theorem liT_subTail : ∀ g ∈ liSubTail, g.target = liSubW ∧ g.isAnd = false ∧
    ∀ s ∈ g.sources, s ≠ liSubW := by
  intro g hg
  simp only [liSubTail, List.mem_cons, List.mem_map] at hg
  rcases hg with rfl | ⟨k, -, rfl⟩
  · refine ⟨rfl, rfl, fun s hs ↦ ?_⟩
    simp only [RGate.sources, List.mem_singleton] at hs
    subst hs
    decide
  · refine ⟨rfl, rfl, fun s hs e ↦ ?_⟩
    simp only [RGate.sources, List.mem_singleton] at hs
    subst hs
    have e' := congrArg Fin.val e
    simp only [liXLeaf_val, liSubW_val] at e'
    omega

theorem liF_sub (γ : BitAssignment liRouterWidth) (q : Fin liRouterWidth)
    (hq : q.val ≠ 1590 ∧ q.val ≠ 1596) : rRun liSubGates γ q = γ q := by
  refine liFrame _ (fun t ↦ t = 1590 ∨ t = 1596) (fun g hg ↦ ?_) γ q (by (try dsimp only); omega)
  rw [liSubGates_eq, List.mem_cons] at hg
  rcases hg with rfl | hg
  · exact Or.inl rfl
  · rw [(liT_subTail g hg).1]
    exact Or.inr rfl

theorem liV_tSub (γ : BitAssignment liRouterWidth) :
    rRun liSubGates γ liTSubW = γ liTSubW + γ liFragW * γ (liBW 0) := by
  rw [liSubGates_eq, rRun, rRun_frame]
  · exact (Function.update_self (β := fun _ : Fin liRouterWidth ↦ ZMod 2) _ _ _)
  · intro g hg
    rw [(liT_subTail g hg).1]
    decide

theorem liV_sub (γ : BitAssignment liRouterWidth) :
    rRun liSubGates γ liSubW = γ liSubW + (γ liTSubW + γ liFragW * γ (liBW 0)) +
      ∑ k : Fin 76, if k.val % 2 = 1 then γ (liXLeaf ⟨285 + k.val, by omega⟩) else 0 := by
  rw [liSubGates_eq, rRun, rRun_layer]
  · have h0 : ∀ q : Fin liRouterWidth, q ≠ liTSubW →
        (RGate.tand liFragW (liBW 0) liTSubW (by decide) (by decide) (by decide)).step γ q =
          γ q := fun q hq ↦ Function.update_of_ne hq _ _
    have h1 : (RGate.tand liFragW (liBW 0) liTSubW (by decide) (by decide)
        (by decide)).step γ liTSubW = γ liTSubW + γ liFragW * γ (liBW 0) :=
      (Function.update_self (β := fun _ : Fin liRouterWidth ↦ ZMod 2) _ _ _)
    rw [h0 liSubW (by decide), add_assoc]
    refine (add_right_inj _).2 ?_
    rw [liSubTail, List.map_cons, List.sum_cons, List.map_map, liSum_filter, liSum_finRange]
    refine congrArg₂ (· + ·) ((if_pos rfl).trans h1) (Finset.sum_congr rfl fun k _ ↦ ?_)
    by_cases hk : k.val % 2 = 1
    · rw [if_pos (decide_eq_true hk), if_pos hk]
      refine (if_pos rfl).trans (h0 _ fun e ↦ ?_)
      have e' := congrArg Fin.val e
      simp only [liXLeaf_val, liTSubW_val] at e'
      omega
    · rw [if_neg (by simpa using hk), if_neg hk]
  · intro g hg g' hg' s hs e
    rw [(liT_subTail g' hg').1] at e
    exact (liT_subTail g hg).2.2 s hs e

theorem liC_sub (γ : BitAssignment liRouterWidth) (h0 : γ liTSubW = 0) :
    rCleanRun liSubGates γ := by
  rw [liSubGates_eq]
  exact ⟨h0, rCleanRun_of_noAnd _ _ fun g hg ↦ (liT_subTail g hg).2.1⟩

/-! ## Block 7: AND (b) and the spin mux -/

theorem liF_spin (γ : BitAssignment liRouterWidth) (q : Fin liRouterWidth)
    (hq : q.val ≠ 1603 ∧ q.val ≠ 1591 ∧ q.val ≠ 1597) : rRun liSpinGates γ q = γ q := by
  refine liFrame _ (fun t ↦ t = 1603 ∨ t = 1591 ∨ t = 1597) (fun g hg ↦ ?_) γ q (by (try dsimp only); omega)
  simp only [liSpinGates, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;>
    exact by decide

theorem liV_diff (γ : BitAssignment liRouterWidth) :
    rRun liSpinGates γ liDiffW = γ liDiffW + γ liSigInW + γ liSigOutW := by
  simp (decide := true) [liSpinGates, rRun, RGate.step, Function.update_apply]

theorem liV_tSpin (γ : BitAssignment liRouterWidth) :
    rRun liSpinGates γ liTSpinW =
      γ liTSpinW + γ liOneW * (γ liDiffW + γ liSigInW + γ liSigOutW) := by
  simp (decide := true) [liSpinGates, rRun, RGate.step, Function.update_apply]

theorem liV_spin (γ : BitAssignment liRouterWidth) :
    rRun liSpinGates γ liSpinW = γ liSpinW + γ liSigInW +
      (γ liTSpinW + γ liOneW * (γ liDiffW + γ liSigInW + γ liSigOutW)) := by
  simp (decide := true) [liSpinGates, rRun, RGate.step, Function.update_apply]

theorem liC_spin (γ : BitAssignment liRouterWidth) (h0 : γ liTSpinW = 0) :
    rCleanRun liSpinGates γ := by
  simp (decide := true) [liSpinGates, rCleanRun, RGate.clean, RGate.step, Function.update_apply,
    h0]

/-! ## Block 8: AND (c) and the valid-column flag -/

/-- The `28` column XORs into `validB`. -/
def liValidHead : List (RGate liRouterWidth) :=
  (List.finRange 28).map fun p ↦
    .cnot (liBLeaf ⟨p.val, by omega⟩) liValidW (Fin.ne_of_val_ne (by
      show 1069 + p.val ≠ 1605; omega))

/-- The remaining four gates of block 8. -/
def liValidTail : List (RGate liRouterWidth) :=
  [.cnot (liBW 0) liNb0W (by decide), .x liNb0W,
    .tand (liBLeaf 28) liNb0W liTValidW (by decide) (by decide) (by decide),
    .cnot liTValidW liValidW (by decide)]

theorem liValidGates_eq : liValidGates = liValidHead ++ liValidTail := rfl

theorem liT_validHead : ∀ g ∈ liValidHead, g.target = liValidW ∧ g.isAnd = false := by
  intro g hg
  simp only [liValidHead, List.mem_map] at hg
  obtain ⟨p, -, rfl⟩ := hg
  exact ⟨rfl, rfl⟩

theorem liF_validHead (γ : BitAssignment liRouterWidth) (q : Fin liRouterWidth)
    (hq : q ≠ liValidW) : rRun liValidHead γ q = γ q :=
  rRun_frame _ _ _ fun g hg ↦ by
    rw [(liT_validHead g hg).1]
    exact hq.symm

theorem liV_validHead (γ : BitAssignment liRouterWidth) :
    rRun liValidHead γ liValidW =
      γ liValidW + ∑ p : Fin 28, γ (liBLeaf ⟨p.val, by omega⟩) := by
  rw [rRun_layer]
  · refine (add_right_inj _).2 ?_
    rw [liValidHead, List.map_map, liSum_finRange]
    exact Finset.sum_congr rfl fun p _ ↦ if_pos rfl
  · intro g hg g' hg' s hs e
    rw [(liT_validHead g' hg').1] at e
    simp only [liValidHead, List.mem_map] at hg
    obtain ⟨p, -, rfl⟩ := hg
    simp only [RGate.sources, List.mem_singleton] at hs
    subst hs
    have e' := congrArg Fin.val e
    simp only [liBLeaf_val, liValidW_val] at e'
    omega

theorem liF_valid (γ : BitAssignment liRouterWidth) (q : Fin liRouterWidth)
    (hq : q.val ≠ 1605 ∧ q.val ≠ 1604 ∧ q.val ≠ 1592) : rRun liValidGates γ q = γ q := by
  refine liFrame _ (fun t ↦ t = 1605 ∨ t = 1604 ∨ t = 1592) (fun g hg ↦ ?_) γ q (by (try dsimp only); omega)
  rw [liValidGates_eq, List.mem_append] at hg
  rcases hg with hg | hg
  · rw [(liT_validHead g hg).1]
    exact Or.inl rfl
  · simp only [liValidTail, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl <;>
      exact by decide

theorem liV_nb0 (γ : BitAssignment liRouterWidth) :
    rRun liValidGates γ liNb0W = γ liNb0W + γ (liBW 0) + 1 := by
  have h1 := liF_validHead γ liNb0W (by decide)
  have h2 := liF_validHead γ (liBW 0) (by decide)
  rw [liValidGates_eq, rRun_append]
  generalize rRun liValidHead γ = δ at h1 h2 ⊢
  simp (decide := true) [liValidTail, rRun, RGate.step, Function.update_apply, h1, h2]

theorem liV_tValid (γ : BitAssignment liRouterWidth) :
    rRun liValidGates γ liTValidW =
      γ liTValidW + γ (liBLeaf 28) * (γ liNb0W + γ (liBW 0) + 1) := by
  have h1 := liF_validHead γ liNb0W (by decide)
  have h2 := liF_validHead γ (liBW 0) (by decide)
  have h3 := liF_validHead γ liTValidW (by decide)
  have h4 := liF_validHead γ (liBLeaf 28) (by decide)
  rw [liValidGates_eq, rRun_append]
  generalize rRun liValidHead γ = δ at h1 h2 h3 h4 ⊢
  simp (decide := true) [liValidTail, rRun, RGate.step, Function.update_apply, h1, h2, h3, h4]

theorem liV_valid (γ : BitAssignment liRouterWidth) :
    rRun liValidGates γ liValidW =
      γ liValidW + (∑ p : Fin 28, γ (liBLeaf ⟨p.val, by omega⟩)) +
        (γ liTValidW + γ (liBLeaf 28) * (γ liNb0W + γ (liBW 0) + 1)) := by
  have h1 := liF_validHead γ liNb0W (by decide)
  have h2 := liF_validHead γ (liBW 0) (by decide)
  have h3 := liF_validHead γ liTValidW (by decide)
  have h4 := liF_validHead γ (liBLeaf 28) (by decide)
  have h5 := liV_validHead γ
  rw [liValidGates_eq, rRun_append]
  generalize rRun liValidHead γ = δ at h1 h2 h3 h4 h5 ⊢
  simp (decide := true) [liValidTail, rRun, RGate.step, Function.update_apply, h1, h2, h3, h4, h5]

theorem liC_valid (γ : BitAssignment liRouterWidth) (h0 : γ liTValidW = 0) :
    rCleanRun liValidGates γ := by
  have h1 := liF_validHead γ liTValidW (by decide)
  rw [liValidGates_eq, rCleanRun_append]
  refine ⟨rCleanRun_of_noAnd _ _ fun g hg ↦ (liT_validHead g hg).2, ?_⟩
  generalize rRun liValidHead γ = δ at h1 ⊢
  simp (decide := true) [liValidTail, rCleanRun, RGate.clean, RGate.step, Function.update_apply,
    h1, h0]

/-! ## Block 9: AND (d) -/

theorem liF_tb (γ : BitAssignment liRouterWidth) (q : Fin liRouterWidth)
    (hq : q.val ≠ 1593) : rRun liTbGates γ q = γ q := by
  refine liFrame _ (fun t ↦ t = 1593) (fun g hg ↦ ?_) γ q hq
  simp only [liTbGates, List.mem_singleton] at hg
  subst hg
  rfl

theorem liV_tTb (γ : BitAssignment liRouterWidth) :
    rRun liTbGates γ liTTbW = γ liTTbW + γ liFragW * γ liValidW := by
  simp only [liTbGates, rRun, RGate.step, Function.update_self]

theorem liC_tb (γ : BitAssignment liRouterWidth) (h0 : γ liTTbW = 0) : rCleanRun liTbGates γ :=
  ⟨h0, trivial⟩

/-! ## Block 10: the compile-time pass mask -/

theorem liT_mask (pass : Bool) : ∀ g ∈ liPassMask pass,
    g.target = liPassOneW ∧ g.isAnd = false ∧ ∀ s ∈ g.sources, s ≠ liPassOneW := by
  intro g hg
  simp only [liPassMask, List.mem_map] at hg
  obtain ⟨k, -, rfl⟩ := hg
  refine ⟨rfl, rfl, fun s hs e ↦ ?_⟩
  simp only [RGate.sources, List.mem_singleton] at hs
  subst hs
  have e' := congrArg Fin.val e
  simp only [liXLeaf_val, liPassOneW_val] at e'
  omega

theorem liF_mask (pass : Bool) (γ : BitAssignment liRouterWidth) (q : Fin liRouterWidth)
    (hq : q.val ≠ 1607) : rRun (liPassMask pass) γ q = γ q := by
  refine liFrame _ (fun t ↦ t = 1607) (fun g hg ↦ ?_) γ q hq
  rw [(liT_mask pass g hg).1]
  rfl

theorem liV_passOne (pass : Bool) (γ : BitAssignment liRouterWidth) :
    rRun (liPassMask pass) γ liPassOneW = γ liPassOneW +
      ∑ k : Fin 76, if decide (k.val % 2 = 1) = pass then
        γ (liXLeaf ⟨285 + k.val, by omega⟩) else 0 := by
  rw [rRun_layer]
  · refine (add_right_inj _).2 ?_
    rw [liPassMask, List.map_map, liSum_filter, liSum_finRange]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hk : decide (k.val % 2 = 1) = pass
    · rw [if_pos (beq_iff_eq.2 hk), if_pos hk]
      exact if_pos rfl
    · rw [if_neg (fun h ↦ hk (beq_iff_eq.1 h)), if_neg hk]
  · intro g hg g' hg' s hs e
    rw [(liT_mask pass g' hg').1] at e
    exact (liT_mask pass g hg).2.2 s hs e

/-! ## Block 11: AND (e) -/

theorem liF_ob (γ : BitAssignment liRouterWidth) (q : Fin liRouterWidth)
    (hq : q.val ≠ 1606 ∧ q.val ≠ 1594) : rRun liObGates γ q = γ q := by
  refine liFrame _ (fun t ↦ t = 1606 ∨ t = 1594) (fun g hg ↦ ?_) γ q (by (try dsimp only); omega)
  simp only [liObGates, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl <;>
    exact by decide

theorem liV_nsi (γ : BitAssignment liRouterWidth) :
    rRun liObGates γ liNsiW = γ liNsiW + γ liSigInW + 1 := by
  simp (decide := true) [liObGates, rRun, RGate.step, Function.update_apply]

theorem liV_tOb (γ : BitAssignment liRouterWidth) :
    rRun liObGates γ liTObW =
      γ liTObW + γ liPassOneW * (γ liNsiW + γ liSigInW + 1) := by
  simp (decide := true) [liObGates, rRun, RGate.step, Function.update_apply]

theorem liC_ob (γ : BitAssignment liRouterWidth) (h0 : γ liTObW = 0) : rCleanRun liObGates γ := by
  simp (decide := true) [liObGates, rCleanRun, RGate.clean, RGate.step, Function.update_apply, h0]

/-! ## Block 12: AND (f) and the high-angle mask -/

/-- The table XORs of block 12. -/
def liHighHead (hi : Fin 474 → Bool → Bool) : List (RGate liRouterWidth) :=
  (((List.finRange 474).filter fun g ↦ hi g false).map fun g ↦
      .cnot (liGroupW g) liHighW (Fin.ne_of_val_ne (by
        show 1116 + g.val ≠ 1599; omega))) ++
    (((List.finRange 474).filter fun g ↦ hi g false != hi g true).map fun g ↦
      .cnot (liGroupW g) liDeltaW (Fin.ne_of_val_ne (by
        show 1116 + g.val ≠ 1608; omega)))

/-- The AND and the final XOR of block 12. -/
def liHighTail : List (RGate liRouterWidth) :=
  [.tand liSubW liDeltaW liTHighW (by decide) (by decide) (by decide),
    .cnot liTHighW liHighW (by decide)]

theorem liHighGates_eq (hi : Fin 474 → Bool → Bool) :
    liHighGates hi = liHighHead hi ++ liHighTail := rfl

theorem liT_highHead (hi : Fin 474 → Bool → Bool) : ∀ g ∈ liHighHead hi,
    (g.target = liHighW ∨ g.target = liDeltaW) ∧ g.isAnd = false ∧
      ∀ s ∈ g.sources, s.val < 1590 := by
  intro g hg
  simp only [liHighHead, List.mem_append, List.mem_map] at hg
  rcases hg with ⟨k, -, rfl⟩ | ⟨k, -, rfl⟩
  all_goals
    refine ⟨?_, rfl, fun s hs ↦ ?_⟩
    · first
        | exact Or.inl rfl
        | exact Or.inr rfl
    · simp only [RGate.sources, List.mem_singleton] at hs
      subst hs
      simp only [liGroupW_val]
      omega

theorem liF_highHead (hi : Fin 474 → Bool → Bool) (γ : BitAssignment liRouterWidth)
    (q : Fin liRouterWidth) (h1 : q ≠ liHighW) (h2 : q ≠ liDeltaW) :
    rRun (liHighHead hi) γ q = γ q :=
  rRun_frame _ _ _ fun g hg e ↦ by
    rcases (liT_highHead hi g hg).1 with h | h
    · exact h1 (e.symm.trans h)
    · exact h2 (e.symm.trans h)

theorem liHighHead_layer (hi : Fin 474 → Bool → Bool) :
    ∀ g ∈ liHighHead hi, ∀ g' ∈ liHighHead hi, ∀ s ∈ g.sources, s ≠ g'.target := by
  intro g hg g' hg' s hs e
  have h1 := (liT_highHead hi g hg).2.2 s hs
  rw [e] at h1
  rcases (liT_highHead hi g' hg').1 with h | h
  · rw [h, liHighW_val] at h1
    omega
  · rw [h, liDeltaW_val] at h1
    omega

theorem liV_highHead (hi : Fin 474 → Bool → Bool) (γ : BitAssignment liRouterWidth) :
    rRun (liHighHead hi) γ liHighW =
        γ liHighW + ∑ g : Fin 474, (if hi g false then γ (liGroupW g) else 0) ∧
      rRun (liHighHead hi) γ liDeltaW =
        γ liDeltaW + ∑ g : Fin 474,
          (if (hi g false != hi g true) then γ (liGroupW g) else 0) := by
  have n1 : (liDeltaW : Fin liRouterWidth) ≠ liHighW := by decide
  have n2 : (liHighW : Fin liRouterWidth) ≠ liDeltaW := by decide
  constructor
  · rw [rRun_layer _ (liHighHead_layer hi)]
    refine (add_right_inj _).2 ?_
    rw [liHighHead, List.map_append, List.sum_append, List.map_map, List.map_map,
      liSum_filter, liSum_filter, liSum_finRange, liSum_finRange]
    refine (congrArg₂ (· + ·) (Finset.sum_congr rfl fun g _ ↦ ?_)
      (Finset.sum_eq_zero fun g _ ↦ ?_)).trans (add_zero _)
    · exact if_congr Iff.rfl (if_pos rfl) rfl
    · exact (if_congr Iff.rfl (if_neg n1) rfl).trans (ite_self _)
  · rw [rRun_layer _ (liHighHead_layer hi)]
    refine (add_right_inj _).2 ?_
    rw [liHighHead, List.map_append, List.sum_append, List.map_map, List.map_map,
      liSum_filter, liSum_filter, liSum_finRange, liSum_finRange]
    refine (congrArg₂ (· + ·) (Finset.sum_eq_zero fun g _ ↦ ?_)
      (Finset.sum_congr rfl fun g _ ↦ ?_)).trans (zero_add _)
    · exact (if_congr Iff.rfl (if_neg n2) rfl).trans (ite_self _)
    · exact if_congr Iff.rfl (if_pos rfl) rfl

theorem liF_high (hi : Fin 474 → Bool → Bool) (γ : BitAssignment liRouterWidth)
    (q : Fin liRouterWidth) (hq : q.val ≠ 1599 ∧ q.val ≠ 1608 ∧ q.val ≠ 1595) :
    rRun (liHighGates hi) γ q = γ q := by
  refine liFrame _ (fun t ↦ t = 1599 ∨ t = 1608 ∨ t = 1595) (fun g hg ↦ ?_) γ q (by (try dsimp only); omega)
  rw [liHighGates_eq, List.mem_append] at hg
  rcases hg with hg | hg
  · rcases (liT_highHead hi g hg).1 with h | h <;> rw [h]
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
  · simp only [liHighTail, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl <;>
      exact by decide

theorem liV_high (hi : Fin 474 → Bool → Bool) (γ : BitAssignment liRouterWidth) :
    rRun (liHighGates hi) γ liDeltaW =
        γ liDeltaW + ∑ g : Fin 474,
          (if (hi g false != hi g true) then γ (liGroupW g) else 0) ∧
      rRun (liHighGates hi) γ liTHighW =
        γ liTHighW + γ liSubW * (γ liDeltaW + ∑ g : Fin 474,
          (if (hi g false != hi g true) then γ (liGroupW g) else 0)) ∧
      rRun (liHighGates hi) γ liHighW =
        γ liHighW + (∑ g : Fin 474, (if hi g false then γ (liGroupW g) else 0)) +
          (γ liTHighW + γ liSubW * (γ liDeltaW + ∑ g : Fin 474,
            (if (hi g false != hi g true) then γ (liGroupW g) else 0))) := by
  obtain ⟨h1, h2⟩ := liV_highHead hi γ
  have h3 := liF_highHead hi γ liTHighW (by decide) (by decide)
  have h4 := liF_highHead hi γ liSubW (by decide) (by decide)
  rw [liHighGates_eq, rRun_append]
  generalize rRun (liHighHead hi) γ = δ at h1 h2 h3 h4 ⊢
  refine ⟨?_, ?_, ?_⟩ <;>
    simp (decide := true) [liHighTail, rRun, RGate.step, Function.update_apply, h1, h2, h3, h4]

theorem liC_high (hi : Fin 474 → Bool → Bool) (γ : BitAssignment liRouterWidth)
    (h0 : γ liTHighW = 0) : rCleanRun (liHighGates hi) γ := by
  have h1 := liF_highHead hi γ liTHighW (by decide) (by decide)
  rw [liHighGates_eq, rCleanRun_append]
  refine ⟨rCleanRun_of_noAnd _ _ fun g hg ↦ (liT_highHead hi g hg).2.1, ?_⟩
  generalize rRun (liHighHead hi) γ = δ at h1 ⊢
  simp (decide := true) [liHighTail, rCleanRun, RGate.clean, RGate.step, Function.update_apply,
    h1, h0]

/-! ## Block 13: the nonnegative-weight flag -/

theorem liT_nonneg (nn : Fin 76 → Bool) : ∀ g ∈ liNonnegGates nn,
    g.target = liNonnegW ∧ g.isAnd = false ∧ ∀ s ∈ g.sources, s ≠ liNonnegW := by
  intro g hg
  simp only [liNonnegGates, List.mem_map] at hg
  obtain ⟨k, -, rfl⟩ := hg
  refine ⟨rfl, rfl, fun s hs e ↦ ?_⟩
  simp only [RGate.sources, List.mem_singleton] at hs
  subst hs
  have e' := congrArg Fin.val e
  simp only [liXLeaf_val, liNonnegW_val] at e'
  omega

theorem liF_nonneg (nn : Fin 76 → Bool) (γ : BitAssignment liRouterWidth)
    (q : Fin liRouterWidth) (hq : q.val ≠ 1600) : rRun (liNonnegGates nn) γ q = γ q := by
  refine liFrame _ (fun t ↦ t = 1600) (fun g hg ↦ ?_) γ q hq
  rw [(liT_nonneg nn g hg).1]
  rfl

theorem liV_nonneg (nn : Fin 76 → Bool) (γ : BitAssignment liRouterWidth) :
    rRun (liNonnegGates nn) γ liNonnegW = γ liNonnegW +
      ∑ k : Fin 76, if nn k then γ (liXLeaf ⟨285 + k.val, by omega⟩) else 0 := by
  rw [rRun_layer]
  · refine (add_right_inj _).2 ?_
    rw [liNonnegGates, List.map_map, liSum_filter, liSum_finRange]
    exact Finset.sum_congr rfl fun k _ ↦ if_congr Iff.rfl (if_pos rfl) rfl
  · intro g hg g' hg' s hs e
    rw [(liT_nonneg nn g' hg').1] at e
    exact (liT_nonneg nn g hg).2.2 s hs e

/-! ## Block 14: activity -/

theorem liF_active (γ : BitAssignment liRouterWidth) (q : Fin liRouterWidth)
    (hq : q.val ≠ 1598) : rRun liActiveGates γ q = γ q := by
  refine liFrame _ (fun t ↦ t = 1598) (fun g hg ↦ ?_) γ q hq
  simp only [liActiveGates, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl <;> rfl

theorem liV_active (γ : BitAssignment liRouterWidth) :
    rRun liActiveGates γ liActiveW = γ liActiveW + γ liTTbW + γ liTObW := by
  simp (decide := true) [liActiveGates, rRun, RGate.step, Function.update_apply]

/-! ## The fourteen intermediate states -/

section States
variable (pass : Bool) (σ : BitAssignment liRouterWidth)

def liS1 : BitAssignment liRouterWidth := rRun liRowGates σ
def liS2 : BitAssignment liRouterWidth := rRun liCrossGates (liS1 σ)
def liS3 : BitAssignment liRouterWidth := rRun liDyadGates (liS2 σ)
def liS4 : BitAssignment liRouterWidth := rRun liBaseGates (liS3 σ)
def liS5 : BitAssignment liRouterWidth := rRun liClassGates (liS4 σ)
def liS6 : BitAssignment liRouterWidth := rRun liSubGates (liS5 σ)
def liS7 : BitAssignment liRouterWidth := rRun liSpinGates (liS6 σ)
def liS8 : BitAssignment liRouterWidth := rRun liValidGates (liS7 σ)
def liS9 : BitAssignment liRouterWidth := rRun liTbGates (liS8 σ)
def liS10 : BitAssignment liRouterWidth := rRun (liPassMask pass) (liS9 σ)
def liS11 : BitAssignment liRouterWidth := rRun liObGates (liS10 pass σ)
def liS12 : BitAssignment liRouterWidth := rRun (liHighGates liHiTab) (liS11 pass σ)
def liS13 : BitAssignment liRouterWidth := rRun (liNonnegGates liNonnegTab) (liS12 pass σ)
def liS14 : BitAssignment liRouterWidth := rRun liActiveGates (liS13 pass σ)

theorem liRun_eq : rRun (liLocalGates pass) σ = liS14 pass σ := by
  simp only [liLocalGates, liGatesPre, liGatesSuf, rRun_append, liS1, liS2, liS3, liS4, liS5,
    liS6, liS7, liS8, liS9, liS10, liS11, liS12, liS13, liS14]

end States

/-- Unfold one state and drop every later block that does not target the wire. -/
macro "li_peel" : tactic =>
  `(tactic| simp (disch := li_wire) only [liS1, liS2, liS3, liS4, liS5, liS6, liS7, liS8, liS9,
    liS10, liS11, liS12, liS13, liS14, liF_row, liF_cross, liF_dyad, liF_base, liF_class,
    liF_sub, liF_spin, liF_valid, liF_tb, liF_mask, liF_ob, liF_high, liF_nonneg, liF_active])

/-! ## Values of every wire on a loaded input -/

/-- What the router reads after the two prefix encoders. -/
structure LiLocalInput (σ : BitAssignment liRouterWidth) (x : Fin (2 ^ 9)) (b : Fin (2 ^ 6))
    (so si : ZMod 2) : Prop where
  b0 : σ (liBW 0) = liBit (b.val % 2 = 1)
  so : σ liSigOutW = so
  si : σ liSigInW = si
  xleaf : ∀ i : Fin 512, σ (liXLeaf i) = liBit (i.val = x.val)
  bleaf : ∀ p : Fin 32, σ (liBLeaf p) = liBit (p.val = b.val / 2)
  zero : ∀ k : Fin liRouterWidth, 1101 ≤ k.val → σ k = 0

section Values
variable {σ : BitAssignment liRouterWidth} {x : Fin (2 ^ 9)} {b : Fin (2 ^ 6)} {so si : ZMod 2}
  (h : LiLocalInput σ x b so si) (pass : Bool)
include h

theorem liW_low (k : Fin liRouterWidth) (hk : k.val < 1101) :
    rRun (liLocalGates pass) σ k = σ k := by
  rw [liRun_eq]
  li_peel

theorem liA_row (r : Fin 15) : liS1 σ (liRowW r) = liSigRow x r := by
  rw [liS1, liV_row, h.zero (liRowW r) (by li_wire), zero_add]
  exact Finset.sum_congr rfl fun c _ ↦ h.xleaf _

theorem liW_row (r : Fin 15) : rRun (liLocalGates pass) σ (liRowW r) = liSigRow x r := by
  have := r.isLt
  rw [liRun_eq, ← liA_row h r]
  li_peel

theorem liA_dyad (d : Fin 473) :
    liS3 σ (liGroupW ⟨d.val + 1, by omega⟩) = liSigDyad x b d := by
  have hd : d.val < 473 := d.isLt
  unfold liSigDyad
  split_ifs with hc
  · have e : (⟨d.val + 1, by omega⟩ : Fin 474) =
        ⟨29 * (d.val / 29) + d.val % 29 + 1, by omega⟩ := Fin.ext (by
      show d.val + 1 = 29 * (d.val / 29) + d.val % 29 + 1
      omega)
    rw [e]
    simp (disch := li_wire) only [liS3, liF_dyad]
    rw [liS2,
      liV_cross (liS1 σ) ⟨d.val / 29, by omega⟩ ⟨d.val % 29, by omega⟩]
    have z : liS1 σ (liGroupW ⟨29 * (d.val / 29) + d.val % 29 + 1, by omega⟩) = 0 := by
      li_peel
      exact h.zero _ (by li_wire)
    have bl : liS1 σ (liBLeaf ⟨d.val % 29, by omega⟩) = liSigBs b (d.val % 29) := by
      li_peel
      exact h.bleaf _
    rw [z, zero_add, liA_row h, bl]
  · have e : (⟨d.val + 1, by omega⟩ : Fin 474) = ⟨436 + (d.val - 435), by omega⟩ := Fin.ext (by
      show d.val + 1 = 436 + (d.val - 435)
      omega)
    rw [e, liS3, liV_dyad (liS2 σ) ⟨d.val - 435, by omega⟩]
    have z : liS2 σ (liGroupW ⟨436 + (d.val - 435), by omega⟩) = 0 := by
      li_peel
      exact h.zero _ (by li_wire)
    have l1 : liS2 σ (liXLeaf ⟨285 + 2 * (d.val - 435), by omega⟩) =
        liSigOnes x ⟨2 * (d.val - 435), by omega⟩ := by
      li_peel
      exact h.xleaf _
    have l2 : liS2 σ (liXLeaf ⟨286 + 2 * (d.val - 435), by omega⟩) =
        liSigOnes x ⟨2 * (d.val - 435) + 1, by omega⟩ := by
      li_peel
      refine (h.xleaf _).trans (liBit_congr ?_)
      show 286 + 2 * (d.val - 435) = x.val ↔ 285 + (2 * (d.val - 435) + 1) = x.val
      omega
    rw [z, zero_add, l1, l2]

theorem liW_group (g : Fin 474) : rRun (liLocalGates pass) σ (liGroupW g) = liSigGroup x b g := by
  have hg : g.val < 474 := g.isLt
  rw [liRun_eq]
  unfold liSigGroup
  split_ifs with hc
  · obtain rfl : g = 0 := Fin.ext hc
    have e : liS14 pass σ (liGroupW 0) = liS4 σ (liGroupW 0) := by
      have v : (liGroupW 0).val = 1116 := rfl
      simp (disch := omega) only [liS5, liS6, liS7, liS8, liS9, liS10, liS11, liS12, liS13,
        liS14, liF_class, liF_sub, liF_spin, liF_valid, liF_tb, liF_mask, liF_ob, liF_high,
        liF_nonneg, liF_active]
    have z : liS3 σ (liGroupW 0) = 0 := by
      have v : (liGroupW 0).val = 1116 := rfl
      simp (disch := omega) only [liS1, liS2, liS3, liF_row, liF_cross, liF_dyad]
      exact h.zero _ (by omega)
    rw [e, liS4, liV_base, z, zero_add]
    exact congrArg _ (Finset.sum_congr rfl fun d _ ↦ liA_dyad h d)
  · have e : g = ⟨(⟨g.val - 1, by omega⟩ : Fin 473).val + 1, by
        show g.val - 1 + 1 < 474
        omega⟩ := Fin.ext (by
      show g.val = g.val - 1 + 1
      omega)
    rw [← liA_dyad h ⟨g.val - 1, by omega⟩, ← e]
    li_peel

theorem liA_frag : liS5 σ liFragW = liSigFragment x := by
  have z : liS4 σ liFragW = 0 := by
    li_peel
    exact h.zero _ (by li_wire)
  rw [liS5, liV_frag, z, zero_add]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have := r.isLt
  rw [← liA_row h r]
  li_peel

theorem liA_one : liS5 σ liOneW = liSigOne x := by
  have z : liS4 σ liOneW = 0 := by
    li_peel
    exact h.zero _ (by li_wire)
  rw [liS5, liV_one, z, zero_add]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have := k.isLt
  li_peel
  exact h.xleaf _

theorem liA_tSub : liS6 σ liTSubW = liSigFragment x * liSigB0 b := by
  have z : liS5 σ liTSubW = 0 := by
    li_peel
    exact h.zero _ (by li_wire)
  have b0 : liS5 σ (liBW 0) = liSigB0 b := by
    li_peel
    exact h.b0
  simp only [liS6, liV_tSub, z, zero_add, liA_frag h, b0]

theorem liA_sub : liS6 σ liSubW = liSigSub x b := by
  have z : liS5 σ liSubW = 0 := by
    li_peel
    exact h.zero _ (by li_wire)
  have z' : liS5 σ liTSubW = 0 := by
    li_peel
    exact h.zero _ (by li_wire)
  have b0 : liS5 σ (liBW 0) = liSigB0 b := by
    li_peel
    exact h.b0
  simp only [liS6, liV_sub, z, z', zero_add, liA_frag h, b0]
  rw [liSigSub, liSigOddK]
  refine congrArg _ (Finset.sum_congr rfl fun k _ ↦ if_congr Iff.rfl ?_ rfl)
  have := k.isLt
  li_peel
  exact h.xleaf _

theorem liA_diff : liS7 σ liDiffW = si + so := by
  have z : liS6 σ liDiffW = 0 := by
    li_peel
    exact h.zero _ (by li_wire)
  have s1 : liS6 σ liSigInW = si := by
    li_peel
    exact h.si
  have s2 : liS6 σ liSigOutW = so := by
    li_peel
    exact h.so
  simp only [liS7, liV_diff, z, zero_add, s1, s2]

theorem liA_tSpin : liS7 σ liTSpinW = liSigOne x * (si + so) := by
  have z : liS6 σ liTSpinW = 0 := by
    li_peel
    exact h.zero _ (by li_wire)
  have z' : liS6 σ liDiffW = 0 := by
    li_peel
    exact h.zero _ (by li_wire)
  have s1 : liS6 σ liSigInW = si := by
    li_peel
    exact h.si
  have s2 : liS6 σ liSigOutW = so := by
    li_peel
    exact h.so
  have o : liS6 σ liOneW = liSigOne x := by
    rw [← liA_one h]
    li_peel
  simp only [liS7, liV_tSpin, z, z', zero_add, s1, s2, o]

theorem liA_spin : liS7 σ liSpinW = liSigSpin x so si := by
  have z : liS6 σ liSpinW = 0 := by
    li_peel
    exact h.zero _ (by li_wire)
  have z1 : liS6 σ liTSpinW = 0 := by
    li_peel
    exact h.zero _ (by li_wire)
  have z' : liS6 σ liDiffW = 0 := by
    li_peel
    exact h.zero _ (by li_wire)
  have s1 : liS6 σ liSigInW = si := by
    li_peel
    exact h.si
  have s2 : liS6 σ liSigOutW = so := by
    li_peel
    exact h.so
  have o : liS6 σ liOneW = liSigOne x := by
    rw [← liA_one h]
    li_peel
  simp only [liS7, liV_spin, z, z1, z', zero_add, s1, s2, o, liSigSpin]

theorem liA_b0S7 : liS7 σ (liBW 0) = liSigB0 b := by
  li_peel
  exact h.b0

theorem liA_nb0 : liS8 σ liNb0W = liSigB0 b + 1 := by
  have z : liS7 σ liNb0W = 0 := by
    li_peel
    exact h.zero _ (by li_wire)
  simp only [liS8, liV_nb0, z, zero_add, liA_b0S7 h]

theorem liA_tValid : liS8 σ liTValidW = liSigBs b 28 * (1 + liSigB0 b) := by
  have z : liS7 σ liNb0W = 0 := by
    li_peel
    exact h.zero _ (by li_wire)
  have z' : liS7 σ liTValidW = 0 := by
    li_peel
    exact h.zero _ (by li_wire)
  have l : liS7 σ (liBLeaf 28) = liSigBs b 28 := by
    have v : (liBLeaf 28).val = 1097 := rfl
    simp (disch := omega) only [liS1, liS2, liS3, liS4, liS5, liS6, liS7, liF_row, liF_cross,
      liF_dyad, liF_base, liF_class, liF_sub, liF_spin]
    exact h.bleaf 28
  simp only [liS8, liV_tValid, z, z', zero_add, l, liA_b0S7 h]
  ring

theorem liA_valid : liS8 σ liValidW = liSigValidB b := by
  have z : liS7 σ liValidW = 0 := by
    li_peel
    exact h.zero _ (by li_wire)
  have z1 : liS7 σ liNb0W = 0 := by
    li_peel
    exact h.zero _ (by li_wire)
  have z' : liS7 σ liTValidW = 0 := by
    li_peel
    exact h.zero _ (by li_wire)
  have l : liS7 σ (liBLeaf 28) = liSigBs b 28 := by
    have v : (liBLeaf 28).val = 1097 := rfl
    simp (disch := omega) only [liS1, liS2, liS3, liS4, liS5, liS6, liS7, liF_row, liF_cross,
      liF_dyad, liF_base, liF_class, liF_sub, liF_spin]
    exact h.bleaf 28
  simp only [liS8, liV_valid, z, z1, z', zero_add, l, liA_b0S7 h]
  rw [liSigValidB]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun p _ ↦ ?_) (by ring)
  have := p.isLt
  li_peel
  exact h.bleaf _

theorem liA_tTb : liS9 σ liTTbW = liSigTbAct x b := by
  have z : liS8 σ liTTbW = 0 := by
    li_peel
    exact h.zero _ (by li_wire)
  have f : liS8 σ liFragW = liSigFragment x := by
    rw [← liA_frag h]
    li_peel
  simp only [liS9, liV_tTb, z, zero_add, f, liA_valid h, liSigTbAct]

theorem liA_passOne : liS10 pass σ liPassOneW = liSigPassOne x pass := by
  have z : liS9 σ liPassOneW = 0 := by
    li_peel
    exact h.zero _ (by li_wire)
  simp only [liS10, liV_passOne, z, zero_add]
  rw [liSigPassOne]
  refine Finset.sum_congr rfl fun k _ ↦ if_congr Iff.rfl ?_ rfl
  have := k.isLt
  li_peel
  exact h.xleaf _

theorem liA_nsi : liS11 pass σ liNsiW = 1 + si := by
  have z : liS10 pass σ liNsiW = 0 := by
    li_peel
    exact h.zero _ (by li_wire)
  have s1 : liS10 pass σ liSigInW = si := by
    li_peel
    exact h.si
  simp only [liS11, liV_nsi, z, zero_add, s1]
  ring

theorem liA_tOb : liS11 pass σ liTObW = liSigObAct x si pass := by
  have z : liS10 pass σ liNsiW = 0 := by
    li_peel
    exact h.zero _ (by li_wire)
  have z' : liS10 pass σ liTObW = 0 := by
    li_peel
    exact h.zero _ (by li_wire)
  have s1 : liS10 pass σ liSigInW = si := by
    li_peel
    exact h.si
  simp only [liS11, liV_tOb, z, z', zero_add, s1, liA_passOne h]
  rw [liSigObAct]
  ring

theorem liA_groupS11 (g : Fin 474) : liS11 pass σ (liGroupW g) = liSigGroup x b g := by
  have := g.isLt
  rw [← liW_group h pass g, liRun_eq]
  li_peel

theorem liA_subS11 : liS11 pass σ liSubW = liSigSub x b := by
  rw [← liA_sub h]
  li_peel

theorem liA_highAll :
    liS12 pass σ liDeltaW = liSigDelta x b ∧
      liS12 pass σ liTHighW = liSigSub x b * liSigDelta x b ∧
      liS12 pass σ liHighW = liSigHigh x b := by
  have z1 : liS11 pass σ liDeltaW = 0 := by
    li_peel
    exact h.zero _ (by li_wire)
  have z2 : liS11 pass σ liTHighW = 0 := by
    li_peel
    exact h.zero _ (by li_wire)
  have z3 : liS11 pass σ liHighW = 0 := by
    li_peel
    exact h.zero _ (by li_wire)
  obtain ⟨v1, v2, v3⟩ := liV_high liHiTab (liS11 pass σ)
  simp only [z1, z2, z3, zero_add, liA_groupS11 h, liA_subS11 h] at v1 v2 v3
  exact ⟨v1, v2, v3⟩

theorem liA_nonneg : liS13 pass σ liNonnegW = liSigNonneg x := by
  have z : liS12 pass σ liNonnegW = 0 := by
    li_peel
    exact h.zero _ (by li_wire)
  simp only [liS13, liV_nonneg, z, zero_add]
  rw [liSigNonneg]
  refine Finset.sum_congr rfl fun k _ ↦ if_congr Iff.rfl ?_ rfl
  have := k.isLt
  li_peel
  exact h.xleaf _

theorem liA_active :
    liS14 pass σ liActiveW = liSigTbAct x b + liSigObAct x si pass := by
  have z : liS13 pass σ liActiveW = 0 := by
    li_peel
    exact h.zero _ (by li_wire)
  have t : liS13 pass σ liTTbW = liSigTbAct x b := by
    rw [← liA_tTb h]
    li_peel
  have o : liS13 pass σ liTObW = liSigObAct x si pass := by
    rw [← liA_tOb h pass]
    li_peel
  simp only [liS14, liV_active, z, zero_add, t, o]

/-- Every AND in the router has a clean target when it fires. -/
theorem liLocal_clean : rCleanRun (liLocalGates pass) σ := by
  simp only [liLocalGates, liGatesPre, liGatesSuf, rCleanRun_append, rRun_append]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨?c1, ?c2⟩, ?c3⟩, ?c4⟩, ?c5⟩, ?c6⟩, ?c7⟩, ?c8⟩, ?c9⟩, ?c10⟩,
    ⟨⟨⟨?c11, ?c12⟩, ?c13⟩, ?c14⟩⟩
  case c1 =>
    refine rCleanRun_of_noAnd _ _ fun g hg ↦ ?_
    simp only [liRowGates, List.mem_flatMap, List.mem_map] at hg
    obtain ⟨r, -, c, -, rfl⟩ := hg
    rfl
  case c2 =>
    refine liC_cross _ fun q h1 h2 ↦ ?_
    rw [liF_row σ q (by omega)]
    exact h.zero _ (by omega)
  case c3 =>
    refine rCleanRun_of_noAnd _ _ fun g hg ↦ ?_
    simp only [liDyadGates, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hg
    obtain ⟨k, -, rfl | rfl⟩ := hg <;> rfl
  case c4 =>
    refine rCleanRun_of_noAnd _ _ fun g hg ↦ ?_
    simp only [liBaseGates, List.mem_cons, List.mem_map] at hg
    rcases hg with rfl | ⟨d, -, rfl⟩ <;> rfl
  case c5 =>
    refine rCleanRun_of_noAnd _ _ fun g hg ↦ ?_
    simp only [liClassGates, List.mem_append, List.mem_map] at hg
    rcases hg with ⟨d, -, rfl⟩ | ⟨d, -, rfl⟩ <;> rfl
  case c6 =>
    refine liC_sub _ ?_
    change liS5 σ liTSubW = 0
    li_peel
    exact h.zero _ (by li_wire)
  case c7 =>
    refine liC_spin _ ?_
    change liS6 σ liTSpinW = 0
    li_peel
    exact h.zero _ (by li_wire)
  case c8 =>
    refine liC_valid _ ?_
    change liS7 σ liTValidW = 0
    li_peel
    exact h.zero _ (by li_wire)
  case c9 =>
    refine liC_tb _ ?_
    change liS8 σ liTTbW = 0
    li_peel
    exact h.zero _ (by li_wire)
  case c10 =>
    exact rCleanRun_of_noAnd _ _ fun g hg ↦ (liT_mask pass g hg).2.1
  case c11 =>
    refine liC_ob _ ?_
    change liS10 pass σ liTObW = 0
    li_peel
    exact h.zero _ (by li_wire)
  case c12 =>
    refine liC_high _ _ ?_
    change liS11 pass σ liTHighW = 0
    li_peel
    exact h.zero _ (by li_wire)
  case c13 =>
    exact rCleanRun_of_noAnd _ _ fun g hg ↦ (liT_nonneg _ g hg).2.1
  case c14 =>
    refine rCleanRun_of_noAnd _ _ fun g hg ↦ ?_
    simp only [liActiveGates, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl <;> rfl

end Values

/-! ## The loaded input produced by the two prefix encoders -/

theorem liClean_xValid {W : ℕ} (R : QRegister liRouterWidth W) (β : BitAssignment W)
    (hβ : liRouterClean R β) : prefixValid (liXLayout R) β := fun d j ↦
  hβ (liXNode d j) (by
    have : 2 ≤ 2 ^ (d.val + 1) := Nat.le_self_pow (Nat.succ_ne_zero _) 2
    show 17 ≤ 15 + 2 ^ (d.val + 1) + j.val
    omega)

theorem liNode_ne {d : Fin 9} {j : Fin (2 ^ (d.val + 1))} {k : Fin liRouterWidth}
    (hk : k.val < 17 ∨ 1039 ≤ k.val) : liXNode d j ≠ k := by
  intro e
  have e' : 15 + 2 ^ (d.val + 1) + j.val = k.val := congrArg Fin.val e
  have h1 : 2 ≤ 2 ^ (d.val + 1) := Nat.le_self_pow (Nat.succ_ne_zero _) 2
  have h2 : 2 ^ (d.val + 1) ≤ 2 ^ 9 := Nat.pow_le_pow_right (by norm_num) (by omega)
  have := j.isLt
  omega

theorem liBNode_ne {d : Fin 5} {j : Fin (2 ^ (d.val + 1))} {k : Fin liRouterWidth}
    (hk : k.val < 1039 ∨ 1101 ≤ k.val) : liBNode d j ≠ k := by
  intro e
  have e' : 1037 + 2 ^ (d.val + 1) + j.val = k.val := congrArg Fin.val e
  have h1 : 2 ≤ 2 ^ (d.val + 1) := Nat.le_self_pow (Nat.succ_ne_zero _) 2
  have h2 : 2 ^ (d.val + 1) ≤ 2 ^ 5 := Nat.pow_le_pow_right (by norm_num) (by omega)
  have := j.isLt
  omega

/-- The `x` encoder writes only its own tree. -/
theorem liPA_x {W : ℕ} (R : QRegister liRouterWidth W) (β : BitAssignment W)
    (k : Fin liRouterWidth) (hk : k.val < 17 ∨ 1039 ≤ k.val) :
    prefixAssign (liXLayout R) β (R k) = β (R k) :=
  prefixAssign_of_not_node _ _ _ fun _ _ e ↦ liNode_ne hk (R.wires.injective e)

/-- The `b` encoder writes only its own tree. -/
theorem liPA_b {W : ℕ} (R : QRegister liRouterWidth W) (β : BitAssignment W)
    (k : Fin liRouterWidth) (hk : k.val < 1039 ∨ 1101 ≤ k.val) :
    prefixAssign (liBLayout R) β (R k) = β (R k) :=
  prefixAssign_of_not_node _ _ _ fun _ _ e ↦ liBNode_ne hk (R.wires.injective e)

theorem liClean_bValid {W : ℕ} (R : QRegister liRouterWidth W) (β : BitAssignment W)
    (hβ : liRouterClean R β) :
    prefixValid (liBLayout R) (prefixAssign (liXLayout R) β) := fun d j ↦ by
  have h1 : 2 ≤ 2 ^ (d.val + 1) := Nat.le_self_pow (Nat.succ_ne_zero _) 2
  have h2 : 1039 ≤ (liBNode d j).val := by
    show 1039 ≤ 1037 + 2 ^ (d.val + 1) + j.val
    omega
  change prefixAssign (liXLayout R) β (R (liBNode d j)) = 0
  rw [liPA_x R β _ (Or.inr h2)]
  exact hβ _ (by omega)

/-- The state the router gates start from, on the local wires. -/
def liLoaded {W : ℕ} (R : QRegister liRouterWidth W) (β : BitAssignment W) :
    BitAssignment liRouterWidth :=
  fun k ↦ prefixAssign (liBLayout R) (prefixAssign (liXLayout R) β) (R.wires k)

theorem liLoaded_xTree {W : ℕ} (R : QRegister liRouterWidth W) (β : BitAssignment W)
    (d : Fin 9) (j : Fin (2 ^ (d.val + 1))) :
    liLoaded R β (liXNode d j) = liBit ((liInX R β).val / 2 ^ (8 - d.val) = j.val) := by
  have h2 : (liXNode d j).val < 1039 := by
    have h2 : 2 ^ (d.val + 1) ≤ 2 ^ 9 := Nat.pow_le_pow_right (by norm_num) (by omega)
    have := j.isLt
    show 15 + 2 ^ (d.val + 1) + j.val < 1039
    omega
  change prefixAssign (liBLayout R) (prefixAssign (liXLayout R) β) (R (liXNode d j)) = _
  rw [liPA_b R _ _ (Or.inl h2)]
  change prefixAssign (liXLayout R) β ((liXLayout R).node d j) = _
  rw [prefixAssign_node, liXLayout_prefixVal R β (d.val + 1) (by omega),
    show 9 - (d.val + 1) = 8 - d.val by omega]
  rfl

theorem liLoaded_bTree {W : ℕ} (R : QRegister liRouterWidth W) (β : BitAssignment W)
    (d : Fin 5) (j : Fin (2 ^ (d.val + 1))) :
    liLoaded R β (liBNode d j) =
      liBit ((liInB R β).val / 2 / 2 ^ (4 - d.val) = j.val) := by
  have hv : prefixVal (liBLayout R) (prefixAssign (liXLayout R) β) (d.val + 1) =
      prefixVal (liBLayout R) β (d.val + 1) := by
    have key : ∀ i : Fin 5, prefixAssign (liXLayout R) β ((liBLayout R).addr i) =
        β ((liBLayout R).addr i) := fun i ↦
      liPA_x R β (liBW ⟨5 - i.val, by omega⟩) (Or.inl (by
        show 9 + (5 - i.val) < 17
        omega))
    have go : ∀ m, prefixVal (liBLayout R) (prefixAssign (liXLayout R) β) m =
        prefixVal (liBLayout R) β m := by
      intro m
      induction m with
      | zero => rfl
      | succ m ih => simp only [prefixVal, ih, key]
    exact go _
  change prefixAssign (liBLayout R) (prefixAssign (liXLayout R) β) ((liBLayout R).node d j) = _
  rw [prefixAssign_node, hv, liBLayout_prefixVal R β (d.val + 1) (by omega),
    show 6 - (d.val + 1) = (4 - d.val) + 1 by omega, pow_succ' 2 (4 - d.val), ← Nat.div_div_eq_div_mul]
  rfl

theorem liLoaded_keep {W : ℕ} (R : QRegister liRouterWidth W) (β : BitAssignment W)
    (k : Fin liRouterWidth) (hk : k.val < 17 ∨ 1101 ≤ k.val) :
    liLoaded R β k = β (R k) := by
  change prefixAssign (liBLayout R) (prefixAssign (liXLayout R) β) (R k) = _
  rw [liPA_b R _ _ (by omega), liPA_x R β _ (by omega)]

theorem liLoaded_input {W : ℕ} (R : QRegister liRouterWidth W) (β : BitAssignment W)
    (hβ : liRouterClean R β) :
    LiLocalInput (liLoaded R β) (liInX R β) (liInB R β) (β (R liSigOutW)) (β (R liSigInW)) where
  b0 := by
    have key : ∀ z : ZMod 2, z = liBit (z.val = 1) := by decide
    rw [liLoaded_keep R β (liBW 0) (Or.inl (by decide)), key (β (R (liBW 0))), liInB_bit]
    refine liBit_congr ?_
    show (liInB R β).val / 2 ^ 0 % 2 = 1 ↔ _
    rw [pow_zero, Nat.div_one]
  so := liLoaded_keep R β liSigOutW (Or.inl (by decide))
  si := liLoaded_keep R β liSigInW (Or.inl (by decide))
  xleaf i := by
    have e : liXLeaf i = liXNode 8 ⟨i.val, i.isLt⟩ := Fin.ext (by
      show 527 + i.val = 15 + 2 ^ 9 + i.val
      norm_num)
    rw [e, liLoaded_xTree]
    refine liBit_congr ?_
    show (liInX R β).val / 2 ^ 0 = i.val ↔ _
    rw [pow_zero, Nat.div_one, eq_comm]
  bleaf p := by
    have e : liBLeaf p = liBNode 4 ⟨p.val, p.isLt⟩ := Fin.ext (by
      show 1069 + p.val = 1037 + 2 ^ 5 + p.val
      norm_num)
    rw [e, liLoaded_bTree]
    refine liBit_congr ?_
    show (liInB R β).val / 2 / 2 ^ 0 = p.val ↔ _
    rw [pow_zero, Nat.div_one, eq_comm]
  zero k hk := by
    rw [liLoaded_keep R β k (Or.inr hk)]
    exact hβ k (by omega)

/-! ## Basis-state theorems -/

theorem liRouterGates_cleanRun {W : ℕ} (R : QRegister liRouterWidth W) (pass : Bool)
    (β : BitAssignment W) (hβ : liRouterClean R β) :
    rCleanRun (liRouterGates R pass)
      (prefixAssign (liBLayout R) (prefixAssign (liXLayout R) β)) := by
  rw [liRouterGates, rCleanRun_map]
  exact liLocal_clean (liLoaded_input R β hβ) pass

/-- The value of every wire after compute, from the inputs `x, b, σout, σin` held by `β`. -/
structure LiRouterState {W : ℕ} (R : QRegister liRouterWidth W) (pass : Bool)
    (β γ : BitAssignment W) (x : Fin (2 ^ 9)) (b : Fin (2 ^ 6)) (so si : ZMod 2) : Prop where
  outside : ∀ q : Wire W, q ∉ R.image → γ q = β q
  inputs : ∀ k : Fin liRouterWidth, k.val < 17 → γ (R k) = β (R k)
  xTree : ∀ (d : Fin 9) (j : Fin (2 ^ (d.val + 1))),
    γ (R (liXNode d j)) = liBit (x.val / 2 ^ (8 - d.val) = j.val)
  bTree : ∀ (d : Fin 5) (j : Fin (2 ^ (d.val + 1))),
    γ (R (liBNode d j)) = liBit (b.val / 2 / 2 ^ (4 - d.val) = j.val)
  rowFlag : ∀ r : Fin 15, γ (R (liRowW r)) = liBit (x.val < 285 ∧ x.val / 19 = r.val)
  group : ∀ g : Fin 474, γ (R (liGroupW g)) = (liRouterBits x b so si pass).group g
  tSub : γ (R liTSubW) = liBit (x.val < 285 ∧ b.val % 2 = 1)
  tSpin : γ (R liTSpinW) = if 285 ≤ x.val ∧ x.val < 361 then si + so else 0
  tValid : γ (R liTValidW) = liBit (b.val = 56)
  tTb : γ (R liTTbW) = (liRouterBits x b so si pass).tbAct
  tOb : γ (R liTObW) = (liRouterBits x b so si pass).obAct
  tHigh : γ (R liTHighW) = liOracleSub x b *
    (liBit (liHiTab (liOracleGroup x b) false = true) +
      liBit (liHiTab (liOracleGroup x b) true = true))
  sub : γ (R liSubW) = (liRouterBits x b so si pass).sub
  spin : γ (R liSpinW) = (liRouterBits x b so si pass).spin
  active : γ (R liActiveW) = (liRouterBits x b so si pass).active
  high : γ (R liHighW) = (liRouterBits x b so si pass).high
  nonneg : γ (R liNonnegW) = (liRouterBits x b so si pass).nonneg
  fragment : γ (R liFragW) = liBit (x.val < 285)
  one : γ (R liOneW) = liBit (285 ≤ x.val ∧ x.val < 361)
  diff : γ (R liDiffW) = si + so
  nb0 : γ (R liNb0W) = liBit (b.val % 2 = 0)
  validB : γ (R liValidW) = liBit (b.val < 57)
  nsi : γ (R liNsiW) = 1 + si
  passOne : γ (R liPassOneW) =
    liBit ((285 ≤ x.val ∧ x.val < 361) ∧ decide ((x.val - 285) % 2 = 1) = pass)
  delta : γ (R liDeltaW) = liBit (liHiTab (liOracleGroup x b) false = true) +
    liBit (liHiTab (liOracleGroup x b) true = true)

theorem liRouterAssign_state {W : ℕ} (R : QRegister liRouterWidth W) (pass : Bool)
    (β : BitAssignment W) (hβ : liRouterClean R β) :
    LiRouterState R pass β (liRouterAssign R pass β) (liInX R β) (liInB R β)
      (β (R liSigOutW)) (β (R liSigInW)) := by
  have hI := liLoaded_input R β hβ
  have hm : ∀ k : Fin liRouterWidth, liRouterAssign R pass β (R k) =
      rRun (liLocalGates pass) (liLoaded R β) k := fun k ↦
    congrFun (rRun_map_comp R.wires (liLocalGates pass) _) k
  obtain ⟨hrow, hf, ho, -, -, -⟩ := liXFacts_all (liInX R β)
  have hsub : ∀ k : Fin liRouterWidth, k.val < 1101 →
      liRouterAssign R pass β (R k) = liLoaded R β k := fun k hk ↦ by
    rw [hm, liW_low hI pass k hk]
  refine
    { outside := fun q hq ↦ ?_
      inputs := fun k hk ↦ ?_
      xTree := fun d j ↦ ?_
      bTree := fun d j ↦ ?_
      rowFlag := fun r ↦ ?_
      group := fun g ↦ ?_
      tSub := ?_
      tSpin := ?_
      tValid := ?_
      tTb := ?_
      tOb := ?_
      tHigh := ?_
      sub := ?_
      spin := ?_
      active := ?_
      high := ?_
      nonneg := ?_
      fragment := ?_
      one := ?_
      diff := ?_
      nb0 := ?_
      validB := ?_
      nsi := ?_
      passOne := ?_
      delta := ?_ }
  · have hn : ∀ k, R.wires k ≠ q := fun k e ↦ hq ((R.mem_image q).2 ⟨k, e⟩)
    unfold liRouterAssign liRouterGates
    rw [rRun_map_outside _ _ _ q hn,
      prefixAssign_of_not_node (liBLayout R) _ q fun d j ↦ hn (liBNode d j),
      prefixAssign_of_not_node (liXLayout R) _ q fun d j ↦ hn (liXNode d j)]
  · rw [hsub k (by omega), liLoaded_keep R β k (Or.inl hk)]
  · rw [hsub, liLoaded_xTree]
    have h2 : 2 ^ (d.val + 1) ≤ 2 ^ 9 := Nat.pow_le_pow_right (by norm_num) (by omega)
    have := j.isLt
    show 15 + 2 ^ (d.val + 1) + j.val < 1101
    omega
  · rw [hsub, liLoaded_bTree]
    have h2 : 2 ^ (d.val + 1) ≤ 2 ^ 5 := Nat.pow_le_pow_right (by norm_num) (by omega)
    have := j.isLt
    show 1037 + 2 ^ (d.val + 1) + j.val < 1101
    omega
  · rw [hm, liW_row hI]
    exact hrow r
  · rw [hm, liW_group hI]
    rfl
  · have := (liInX R β).isLt
    rw [hm, liRun_eq]
    have e : liS14 pass (liLoaded R β) liTSubW = liS6 (liLoaded R β) liTSubW := by li_peel
    rw [e, liA_tSub hI, hf, liSigB0, liBit_mul]
  · rw [hm, liRun_eq]
    have e : liS14 pass (liLoaded R β) liTSpinW = liS7 (liLoaded R β) liTSpinW := by li_peel
    rw [e, liA_tSpin hI, ho]
    unfold liBit
    split_ifs
    · rw [one_mul]
    · rw [zero_mul]
  · rw [hm, liRun_eq]
    have e : liS14 pass (liLoaded R β) liTValidW = liS8 (liLoaded R β) liTValidW := by li_peel
    rw [e, liA_tValid hI]
    have key : ∀ b : Fin (2 ^ 6),
        liSigBs b 28 * (1 + liSigB0 b) = liBit (b.val = 56) := by
      unfold liSigBs liSigB0
      decide
    exact key _
  · rw [hm, liRun_eq]
    have e : liS14 pass (liLoaded R β) liTTbW = liS9 (liLoaded R β) liTTbW := by li_peel
    rw [e, liA_tTb hI]
    rfl
  · rw [hm, liRun_eq]
    have e : liS14 pass (liLoaded R β) liTObW = liS11 pass (liLoaded R β) liTObW := by li_peel
    rw [e, liA_tOb hI]
    rfl
  · rw [hm, liRun_eq]
    have e : liS14 pass (liLoaded R β) liTHighW = liS12 pass (liLoaded R β) liTHighW := by
      li_peel
    have key : ∀ p q : Bool, liBit ((p != q) = true) = liBit (p = true) + liBit (q = true) := by
      decide
    rw [e, (liA_highAll hI pass).2.1, liSigSub_eq, liSigDelta_eq, key]
  · rw [hm, liRun_eq]
    have e : liS14 pass (liLoaded R β) liSubW = liS6 (liLoaded R β) liSubW := by li_peel
    rw [e, liA_sub hI]
    rfl
  · rw [hm, liRun_eq]
    have e : liS14 pass (liLoaded R β) liSpinW = liS7 (liLoaded R β) liSpinW := by li_peel
    rw [e, liA_spin hI]
    rfl
  · rw [hm, liRun_eq, liA_active hI]
    rfl
  · rw [hm, liRun_eq]
    have e : liS14 pass (liLoaded R β) liHighW = liS12 pass (liLoaded R β) liHighW := by li_peel
    rw [e, (liA_highAll hI pass).2.2]
    rfl
  · rw [hm, liRun_eq]
    have e : liS14 pass (liLoaded R β) liNonnegW = liS13 pass (liLoaded R β) liNonnegW := by
      li_peel
    rw [e, liA_nonneg hI]
    rfl
  · rw [hm, liRun_eq]
    have e : liS14 pass (liLoaded R β) liFragW = liS5 (liLoaded R β) liFragW := by li_peel
    rw [e, liA_frag hI, hf]
  · rw [hm, liRun_eq]
    have e : liS14 pass (liLoaded R β) liOneW = liS5 (liLoaded R β) liOneW := by li_peel
    rw [e, liA_one hI, ho]
  · rw [hm, liRun_eq]
    have e : liS14 pass (liLoaded R β) liDiffW = liS7 (liLoaded R β) liDiffW := by li_peel
    rw [e, liA_diff hI]
  · rw [hm, liRun_eq]
    have e : liS14 pass (liLoaded R β) liNb0W = liS8 (liLoaded R β) liNb0W := by li_peel
    have key : ∀ b : Fin (2 ^ 6), liSigB0 b + 1 = liBit (b.val % 2 = 0) := by
      unfold liSigB0
      decide
    rw [e, liA_nb0 hI]
    exact key _
  · rw [hm, liRun_eq]
    have e : liS14 pass (liLoaded R β) liValidW = liS8 (liLoaded R β) liValidW := by li_peel
    rw [e, liA_valid hI, liSigValidB_eq]
  · rw [hm, liRun_eq]
    have e : liS14 pass (liLoaded R β) liNsiW = liS11 pass (liLoaded R β) liNsiW := by li_peel
    rw [e, liA_nsi hI]
  · rw [hm, liRun_eq]
    have e : liS14 pass (liLoaded R β) liPassOneW = liS10 pass (liLoaded R β) liPassOneW := by
      li_peel
    rw [e, liA_passOne hI, liSigPassOne_eq]
  · rw [hm, liRun_eq]
    have e : liS14 pass (liLoaded R β) liDeltaW = liS12 pass (liLoaded R β) liDeltaW := by
      li_peel
    have key : ∀ p q : Bool, liBit ((p != q) = true) = liBit (p = true) + liBit (q = true) := by
      decide
    rw [e, (liA_highAll hI pass).1, liSigDelta_eq, key]

/-- The output wires carry the oracle values. -/
theorem liRouterAssign_oracle {W : ℕ} (R : QRegister liRouterWidth W) (pass : Bool)
    (β : BitAssignment W) (hβ : liRouterClean R β) :
    let y := liRouterOracle (liInX R β) (liInB R β) (β (R liSigOutW)) (β (R liSigInW)) pass
    let γ := liRouterAssign R pass β
    (∀ g, γ (R (liGroupW g)) = y.group g) ∧ γ (R liSubW) = y.sub ∧ γ (R liSpinW) = y.spin ∧
      γ (R liTTbW) = y.tbAct ∧ γ (R liTObW) = y.obAct ∧ γ (R liActiveW) = y.active ∧
      γ (R liHighW) = y.high ∧ γ (R liNonnegW) = y.nonneg := by
  intro y γ
  have s := liRouterAssign_state R pass β hβ
  have hy : y = liRouterBits (liInX R β) (liInB R β) (β (R liSigOutW)) (β (R liSigInW)) pass :=
    (liRouterBits_eq_oracle _ _ _ _ _).symm
  rw [hy]
  exact ⟨s.group, s.sub, s.spin, s.tTb, s.tOb, s.active, s.high, s.nonneg⟩

/-! ## Operator steps -/

/-- A subspace step survives restriction to the range of any further operator. -/
theorem liStep_mul_right {Var : Type} [Fintype Var] [DecidableEq Var] {n : ℕ}
    {R₀ R₁ : Operator (2 ^ n)} {d : DynamicCircuit Var n} (A : Operator (2 ^ n))
    (h : SubspaceStepU R₀ R₁ d) : SubspaceStepU (R₀ * A) (R₁ * A) d := fun M ↦ by
  obtain ⟨M', hwp, heq⟩ := h M
  refine ⟨M', hwp, ?_⟩
  have e := congrArg (fun X ↦ Aᴴ * X * A) heq
  simpa only [Matrix.conjTranspose_mul, Matrix.mul_assoc] using e

/-- Composition of basis maps: the first lands in the domain of the second. -/
theorem liOp_comp {n : ℕ} (V S : BitAssignment n → Prop)
    (g : BitAssignment n → (Fin (2 ^ n) → ℂ)) (f : BitAssignment n → BitAssignment n)
    (h : ∀ β, S β → V (f β)) :
    ketMapOp V g * ketMapOp S (fun β ↦ XMeasCircuit.ket (f β)) =
      ketMapOp S (fun β ↦ g (f β)) := by
  classical
  rw [mul_ketMapOp]
  refine ketMapOp_congr fun β hβ ↦ ?_
  rw [ketMapOp_mulVec_ket, if_pos (h β hβ)]

section Steps
variable {W : ℕ} (R : QRegister liRouterWidth W)

theorem liOp_x0 : ketPredProj (prefixValid (liXLayout R)) *
    ketMapOp (liRouterClean R) XMeasCircuit.ket = ketPredProj (liRouterClean R) := by
  rw [← ketMapOp_eq_ketPredProj, ← ketMapOp_eq_ketPredProj]
  exact liOp_comp _ _ XMeasCircuit.ket (fun β ↦ β) fun β hβ ↦ liClean_xValid R β hβ

theorem liOp_x1 : ketMapOp (prefixValid (liXLayout R))
      (fun β ↦ XMeasCircuit.ket (prefixAssign (liXLayout R) β)) *
    ketMapOp (liRouterClean R) XMeasCircuit.ket =
      ketMapOp (liRouterClean R)
        (fun β ↦ XMeasCircuit.ket (prefixAssign (liXLayout R) β)) :=
  liOp_comp _ _ _ (fun β ↦ β) fun β hβ ↦ liClean_xValid R β hβ

theorem liOp_b0 : ketPredProj (prefixValid (liBLayout R)) *
    ketMapOp (liRouterClean R)
      (fun β ↦ XMeasCircuit.ket (prefixAssign (liXLayout R) β)) =
    ketMapOp (liRouterClean R)
      (fun β ↦ XMeasCircuit.ket (prefixAssign (liXLayout R) β)) := by
  rw [← ketMapOp_eq_ketPredProj]
  exact liOp_comp _ _ XMeasCircuit.ket (prefixAssign (liXLayout R))
    fun β hβ ↦ liClean_bValid R β hβ

theorem liOp_b1 : ketMapOp (prefixValid (liBLayout R))
      (fun β ↦ XMeasCircuit.ket (prefixAssign (liBLayout R) β)) *
    ketMapOp (liRouterClean R)
      (fun β ↦ XMeasCircuit.ket (prefixAssign (liXLayout R) β)) =
    ketMapOp (liRouterClean R) (fun β ↦ XMeasCircuit.ket
      (prefixAssign (liBLayout R) (prefixAssign (liXLayout R) β))) :=
  liOp_comp _ _ _ (prefixAssign (liXLayout R)) fun β hβ ↦ liClean_bValid R β hβ

end Steps

theorem liRouterCompute_step {Var : Type} [Fintype Var] [DecidableEq Var] {W : ℕ} (v : Var)
    (R : QRegister liRouterWidth W) (pass : Bool) :
    SubspaceStepU (Var := Var) (ketPredProj (liRouterClean R))
      (ketMapOp (liRouterClean R) (fun β ↦ XMeasCircuit.ket (liRouterAssign R pass β)))
      (liRouterComputeDyn v R pass) := by
  have h1 := (liStep_mul_right (ketMapOp (liRouterClean R) XMeasCircuit.ket)
    (prefixEncDyn_step (Var := Var) v (liXLayout R))).congr (liOp_x0 R) (liOp_x1 R)
  have h2 := (liStep_mul_right (ketMapOp (liRouterClean R)
      (fun β ↦ XMeasCircuit.ket (prefixAssign (liXLayout R) β)))
    (prefixEncDyn_step (Var := Var) v (liBLayout R))).congr (liOp_b0 R) (liOp_b1 R)
  have h3 := rComputeDyn_step (Var := Var) (liRouterGates R pass) (liRouterClean R)
    (fun β ↦ prefixAssign (liBLayout R) (prefixAssign (liXLayout R) β))
    (fun β hβ ↦ liRouterGates_cleanRun R pass β hβ)
  exact h1.seq (h2.seq h3)

theorem liRouterErase_step {Var : Type} [Fintype Var] [DecidableEq Var] {W : ℕ} (v : Var)
    (R : QRegister liRouterWidth W) (pass : Bool) :
    SubspaceStepU (Var := Var)
      (ketMapOp (liRouterClean R) (fun β ↦ XMeasCircuit.ket (liRouterAssign R pass β)))
      (ketPredProj (liRouterClean R))
      (liRouterEraseDyn v R pass) := by
  have h1 := rEraseDyn_step (Var := Var) v (liRouterGates R pass) (liRouterClean R)
    (fun β ↦ prefixAssign (liBLayout R) (prefixAssign (liXLayout R) β))
    (fun β hβ ↦ liRouterGates_cleanRun R pass β hβ)
  have h2 := (liStep_mul_right (ketMapOp (liRouterClean R)
      (fun β ↦ XMeasCircuit.ket (prefixAssign (liXLayout R) β)))
    (prefixDecDyn_step (Var := Var) v (liBLayout R))).congr (liOp_b1 R) (liOp_b0 R)
  have h3 := (liStep_mul_right (ketMapOp (liRouterClean R) XMeasCircuit.ket)
    (prefixDecDyn_step (Var := Var) v (liXLayout R))).congr (liOp_x1 R) (liOp_x0 R)
  exact h1.seq (h2.seq h3)

theorem liRouterRoundtrip_step {Var : Type} [Fintype Var] [DecidableEq Var] {W : ℕ} (v : Var)
    (R : QRegister liRouterWidth W) (pass : Bool) :
    SubspaceStepU (Var := Var) (ketPredProj (liRouterClean R)) (ketPredProj (liRouterClean R))
      (.seq (liRouterComputeDyn v R pass) (liRouterEraseDyn v R pass)) := by
  exact (liRouterCompute_step v R pass).seq (liRouterErase_step v R pass)

/-- Coherence: the compute map acts term by term on every superposition of clean basis states. -/
theorem liRouterAssign_superposition {W : ℕ} (R : QRegister liRouterWidth W) (pass : Bool)
    (s : Finset (BitAssignment W)) (hs : ∀ β ∈ s, liRouterClean R β)
    (c : BitAssignment W → ℂ) :
    (ketMapOp (liRouterClean R)
        (fun β ↦ XMeasCircuit.ket (liRouterAssign R pass β))).mulVec
      (∑ β ∈ s, c β • XMeasCircuit.ket β) =
      ∑ β ∈ s, c β • XMeasCircuit.ket (liRouterAssign R pass β) := by
  classical
  rw [Matrix.mulVec_sum]
  refine Finset.sum_congr rfl fun β hβ ↦ ?_
  rw [Matrix.mulVec_smul, ketMapOp_mulVec_ket, if_pos (hs β hβ)]

/-- A clean local input with the given register values. -/
def liRouterInput (x : Fin (2 ^ 9)) (b : Fin (2 ^ 6)) (so si : ZMod 2) :
    BitAssignment liRouterWidth :=
  fun k ↦
    if h : k.val < 9 then basisBits 9 x ⟨k.val, h⟩
    else if h' : k.val < 15 then basisBits 6 b ⟨k.val - 9, by omega⟩
    else if k.val = 15 then so
    else if k.val = 16 then si
    else 0

theorem liRouterInput_spec (x : Fin (2 ^ 9)) (b : Fin (2 ^ 6)) (so si : ZMod 2) :
    liRouterClean (QRegister.whole _) (liRouterInput x b so si) ∧
      liInX (QRegister.whole _) (liRouterInput x b so si) = x ∧
      liInB (QRegister.whole _) (liRouterInput x b so si) = b ∧
      liRouterInput x b so si liSigOutW = so ∧ liRouterInput x b so si liSigInW = si := by
  refine ⟨fun k hk ↦ ?_, ?_, ?_, rfl, rfl⟩
  · change liRouterInput x b so si k = 0
    unfold liRouterInput
    rw [dif_neg (by omega), dif_neg (by omega), if_neg (by omega), if_neg (by omega)]
  · rw [liInX, Equiv.symm_apply_eq]
    funext i
    change liRouterInput x b so si (liXW i) = basisBits 9 x i
    unfold liRouterInput
    rw [dif_pos (show (liXW i).val < 9 from i.isLt)]
    rfl
  · rw [liInB, Equiv.symm_apply_eq]
    funext i
    change liRouterInput x b so si (liBW i) = basisBits 6 b i
    have h1 : ¬(liBW i).val < 9 := by
      show ¬9 + i.val < 9
      omega
    have h2 : (liBW i).val < 15 := by
      show 9 + i.val < 15
      omega
    unfold liRouterInput
    rw [dif_neg h1, dif_pos h2]
    exact congrArg _ (Fin.ext (by
      show 9 + i.val - 9 = i.val
      omega))

end QC14.RouteA.Select.Router
