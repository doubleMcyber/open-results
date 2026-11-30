/-
Copyright 2026 QC14 route A contributors.

Li SELECT router for QC14 route A (unit U7 phase D). Builds on the DeepMind lean-discoveries
framework (a88de8f) through the accepted `THC.RouteA.Engine` and `THC.RouteA.Select` modules.
-/
module

public import THC.RouteA.Select.RouterTruthShards

/-!
# Li SELECT router: the router function agrees with the arithmetic oracle on all inputs
-/

@[expose] public section

namespace QC14.RouteA.Select.Router
open QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution
open QC14.RouteA.Select (liXoEquiv liRowIdx)
open QC14.E8.LiSpec (leafAngle oneBodyAngle)
open QC14.RouteA (oneBodyWeightInt)

attribute [local irreducible] QC14.E8.LiData.leafAngles1 QC14.E8.LiData.leafAngles2
  QC14.E8.LiData.leafAngles3 QC14.E8.LiData.oneBodyAngles QC14.E8.LiData.outerZ

/-- All `x` facts, collected from the shards. -/
theorem liXFacts_all (x : Fin (2 ^ 9)) : liXFacts x := by
  have hx : x.val < 512 := x.isLt
  have key : ∀ (k : ℕ) (hk : k < 16),
      (∀ i : Fin 32, liXFacts ⟨32 * k + i.val, by omega⟩) → x.val / 32 = k → liXFacts x := by
    intro k hk h e
    have h' := h ⟨x.val % 32, Nat.mod_lt _ (by norm_num)⟩
    have e' : (⟨32 * k + x.val % 32, by omega⟩ : Fin (2 ^ 9)) = x :=
      Fin.ext (show 32 * k + x.val % 32 = x.val by omega)
    rwa [e'] at h'
  have hq : x.val / 32 < 16 := by omega
  have hcases : x.val / 32 = 0 ∨ x.val / 32 = 1 ∨ x.val / 32 = 2 ∨ x.val / 32 = 3 ∨
      x.val / 32 = 4 ∨ x.val / 32 = 5 ∨ x.val / 32 = 6 ∨ x.val / 32 = 7 ∨
      x.val / 32 = 8 ∨ x.val / 32 = 9 ∨ x.val / 32 = 10 ∨ x.val / 32 = 11 ∨
      x.val / 32 = 12 ∨ x.val / 32 = 13 ∨ x.val / 32 = 14 ∨ x.val / 32 = 15 := by omega
  rcases hcases with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact key 0 (by norm_num) liXFacts_shard0 h
  · exact key 1 (by norm_num) liXFacts_shard1 h
  · exact key 2 (by norm_num) liXFacts_shard2 h
  · exact key 3 (by norm_num) liXFacts_shard3 h
  · exact key 4 (by norm_num) liXFacts_shard4 h
  · exact key 5 (by norm_num) liXFacts_shard5 h
  · exact key 6 (by norm_num) liXFacts_shard6 h
  · exact key 7 (by norm_num) liXFacts_shard7 h
  · exact key 8 (by norm_num) liXFacts_shard8 h
  · exact key 9 (by norm_num) liXFacts_shard9 h
  · exact key 10 (by norm_num) liXFacts_shard10 h
  · exact key 11 (by norm_num) liXFacts_shard11 h
  · exact key 12 (by norm_num) liXFacts_shard12 h
  · exact key 13 (by norm_num) liXFacts_shard13 h
  · exact key 14 (by norm_num) liXFacts_shard14 h
  · exact key 15 (by norm_num) liXFacts_shard15 h

theorem liBit_eq_one (p : Prop) [Decidable p] : liBit p = 1 ↔ p := by
  unfold liBit
  split_ifs with h
  · simp [h]
  · simp [h]

theorem liBit_congr {p q : Prop} [Decidable p] [Decidable q] (h : p ↔ q) : liBit p = liBit q := by
  unfold liBit
  exact if_congr h rfl rfl

theorem liBit_mul (p q : Prop) [Decidable p] [Decidable q] :
    liBit p * liBit q = liBit (p ∧ q) := by
  unfold liBit
  by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq]

theorem liBit_true {p : Prop} [Decidable p] (h : p) : liBit p = 1 := if_pos h

theorem liBit_false {p : Prop} [Decidable p] (h : ¬p) : liBit p = 0 := if_neg h

/-- XOR of the rows selected by `Q` of a one-hot vector at `a`. -/
theorem liBit_sum_onehot {α : Type*} [Fintype α] [DecidableEq α] (Q : α → Bool) (a : α) :
    (∑ g : α, if Q g then liBit (g = a) else 0) = liBit (Q a = true) := by
  rw [Finset.sum_eq_single a]
  · unfold liBit
    cases Q a <;> simp
  · intro b _ hb
    rw [liBit_false hb, ite_self]
  · simp

/-- Each dyad is the indicator of its group. -/
theorem liSigDyad_eq (x : Fin (2 ^ 9)) (b : Fin (2 ^ 6)) (d : Fin 473) :
    liSigDyad x b d = liBit (liOracleGroup x b = ⟨d.val + 1, by omega⟩) := by
  have hx : x.val < 512 := x.isLt
  have hb : b.val < 64 := b.isLt
  have hd : d.val < 473 := d.isLt
  obtain ⟨hrow, _, _, _, _, hdy⟩ := liXFacts_all x
  unfold liSigDyad
  split_ifs with h
  · rw [hrow, liSigBs, liBit_mul]
    apply liBit_congr
    unfold liOracleGroup
    split_ifs with h1 h2 <;> simp only [Fin.ext_iff, Fin.val_zero] <;> omega
  · rw [hdy ⟨d.val - 435, by omega⟩]
    apply liBit_congr
    unfold liOracleGroup
    split_ifs with h1 h2 <;> simp only [Fin.ext_iff, Fin.val_zero] <;> omega

/-- The `474` group signals form the one-hot vector of the oracle group. -/
theorem liSigGroup_eq (x : Fin (2 ^ 9)) (b : Fin (2 ^ 6)) (g : Fin 474) :
    liSigGroup x b g = liBit (g = liOracleGroup x b) := by
  have hg : g.val < 474 := g.isLt
  unfold liSigGroup
  split_ifs with h
  · have hg0 : g = 0 := Fin.ext h
    subst hg0
    simp only [liSigDyad_eq]
    by_cases h0 : liOracleGroup x b = 0
    · rw [Finset.sum_eq_zero, liBit_true h0.symm, add_zero]
      intro d _
      apply liBit_false
      rw [h0, Fin.ext_iff]
      simp
    · have hpos : 0 < (liOracleGroup x b).val := Nat.pos_of_ne_zero fun e ↦ h0 (Fin.ext e)
      have hlt := (liOracleGroup x b).isLt
      rw [Finset.sum_eq_single (⟨(liOracleGroup x b).val - 1, by omega⟩ : Fin 473),
        liBit_true, liBit_false (Ne.symm h0)]
      · decide
      · exact Fin.ext (show (liOracleGroup x b).val = (liOracleGroup x b).val - 1 + 1 by omega)
      · intro d _ hd
        apply liBit_false
        intro e
        apply hd
        have e' : (liOracleGroup x b).val = d.val + 1 := congrArg Fin.val e
        exact Fin.ext (show d.val = (liOracleGroup x b).val - 1 by omega)
      · simp
  · rw [liSigDyad_eq]
    apply liBit_congr
    simp only [Fin.ext_iff]
    omega

theorem liSigSub_eq (x : Fin (2 ^ 9)) (b : Fin (2 ^ 6)) : liSigSub x b = liOracleSub x b := by
  obtain ⟨_, hf, _, ho, _, _⟩ := liXFacts_all x
  rw [liSigSub, hf, ho, liSigB0, liBit_mul, liOracleSub]
  split_ifs with h1 h2
  · rw [liBit_false (p := (285 ≤ x.val ∧ x.val < 361) ∧ _) (by omega), add_zero]
    exact liBit_congr (by simp [h1])
  · rw [liBit_false (p := x.val < 285 ∧ _) (by omega), zero_add]
    exact liBit_congr (by omega)
  · rw [liBit_false (p := x.val < 285 ∧ _) (by omega),
      liBit_false (p := (285 ≤ x.val ∧ x.val < 361) ∧ _) (by omega), add_zero]

theorem liSigSpin_eq (x : Fin (2 ^ 9)) (so si : ZMod 2) :
    liSigSpin x so si = if 285 ≤ x.val ∧ x.val < 361 then so else si := by
  obtain ⟨_, _, ho, _, _, _⟩ := liXFacts_all x
  rw [liSigSpin, ho]
  split_ifs with h
  · rw [liBit_true h]
    revert so si
    decide
  · rw [liBit_false h, zero_mul, add_zero]

theorem liSigTbAct_eq (x : Fin (2 ^ 9)) (b : Fin (2 ^ 6)) :
    liSigTbAct x b = liBit (x.val < 285 ∧ b.val < 57) := by
  obtain ⟨_, hf, _, _, _, _⟩ := liXFacts_all x
  rw [liSigTbAct, hf, liSigValidB_eq, liBit_mul]

theorem liSigPassOne_eq (x : Fin (2 ^ 9)) (pass : Bool) :
    liSigPassOne x pass =
      liBit ((285 ≤ x.val ∧ x.val < 361) ∧ decide ((x.val - 285) % 2 = 1) = pass) :=
  (liXFacts_all x).2.2.2.2.1 pass

theorem liSigObAct_eq (x : Fin (2 ^ 9)) (si : ZMod 2) (pass : Bool) :
    liSigObAct x si pass = liBit ((285 ≤ x.val ∧ x.val < 361) ∧
      decide ((x.val - 285) % 2 = 1) = pass ∧ si = 0) := by
  have h1 : 1 + si = liBit (si = 0) := by
    revert si
    decide
  rw [liSigObAct, liSigPassOne_eq, h1, liBit_mul]
  exact liBit_congr and_assoc

theorem liSigNonneg_eq (x : Fin (2 ^ 9)) :
    liSigNonneg x =
      liBit ((285 ≤ x.val ∧ x.val < 361) ∧ liNonnegAt (x.val - 285) = true) := by
  unfold liSigNonneg liSigOnes liSigXs
  by_cases h : 285 ≤ x.val ∧ x.val < 361
  · rw [Finset.sum_eq_single (⟨x.val - 285, by omega⟩ : Fin 76)]
    · rw [liBit_true (p := 285 + (x.val - 285) = x.val) (by omega)]
      unfold liNonnegTab liBit
      simp only [h, and_self, true_and]
    · intro k _ hk
      rw [liBit_false, ite_self]
      intro e
      exact hk (Fin.ext (show k.val = x.val - 285 by omega))
    · simp
  · rw [Finset.sum_eq_zero, liBit_false (fun hc ↦ h hc.1)]
    intro k _
    have hk := k.isLt
    rw [liBit_false (p := 285 + k.val = x.val) (by omega), ite_self]

theorem liSigDelta_eq (x : Fin (2 ^ 9)) (b : Fin (2 ^ 6)) :
    liSigDelta x b = liBit ((liHiTab (liOracleGroup x b) false !=
      liHiTab (liOracleGroup x b) true) = true) := by
  unfold liSigDelta
  simp only [liSigGroup_eq]
  exact liBit_sum_onehot (fun g ↦ liHiTab g false != liHiTab g true) _

/-- The group table read at the oracle group and half gives the oracle high bit. -/
theorem liHiTab_oracleGroup (x : Fin (2 ^ 9)) (b : Fin (2 ^ 6)) :
    liHiTab (liOracleGroup x b) (decide (liOracleSub x b = 1)) = liOracleHigh x b := by
  have hx : x.val < 512 := x.isLt
  have hb : b.val < 64 := b.isLt
  unfold liOracleHigh liOracleSub
  by_cases h1 : x.val < 285
  · rw [if_pos h1, if_pos h1]
    have hs : (decide (liBit (b.val % 2 = 1) = 1)).toNat = b.val % 2 := by
      rcases Nat.mod_two_eq_zero_or_one b.val with e | e
      · simp [liBit, e]
      · simp [liBit, e]
    by_cases h2 : b.val < 58
    · have hg : (liOracleGroup x b).val = 1 + 29 * (x.val / 19) + b.val / 2 := by
        unfold liOracleGroup
        rw [dif_pos ⟨h1, h2⟩]
      unfold liHiTab
      rw [if_neg (by omega), if_pos (by omega), hs]
      have e1 : 2 * (((liOracleGroup x b).val - 1) % 29) + b.val % 2 = b.val := by omega
      have e2 : ((liOracleGroup x b).val - 1) / 29 = x.val / 19 := by omega
      rw [e1, e2]
      by_cases h3 : b.val < 57
      · rw [if_pos h3, decide_eq_true h3, Bool.true_and]
      · rw [if_neg h3, decide_eq_false h3, Bool.false_and]
    · have hg : liOracleGroup x b = 0 := by
        unfold liOracleGroup
        rw [dif_neg (by omega), dif_neg (by omega)]
      rw [hg, decide_eq_false (show ¬b.val < 57 by omega), Bool.false_and]
      rfl
  · rw [if_neg h1, if_neg h1]
    by_cases h2 : x.val < 361
    · rw [if_pos h2]
      have hg : (liOracleGroup x b).val = 436 + (x.val - 285) / 2 := by
        unfold liOracleGroup
        rw [dif_neg (by omega), dif_pos ⟨by omega, h2⟩]
      have hs : (decide (liBit ((x.val - 285) % 2 = 1) = 1)).toNat = (x.val - 285) % 2 := by
        rcases Nat.mod_two_eq_zero_or_one (x.val - 285) with e | e
        · simp [liBit, e]
        · simp [liBit, e]
      unfold liHiTab
      rw [if_neg (by omega), if_neg (by omega), hs, decide_eq_true h2, Bool.true_and]
      exact congrArg liOneHigh (by omega)
    · have hg : liOracleGroup x b = 0 := by
        unfold liOracleGroup
        rw [dif_neg (by omega), dif_neg (by omega)]
      rw [hg, decide_eq_false h2, Bool.false_and]
      rfl

theorem liSigHigh_eq (x : Fin (2 ^ 9)) (b : Fin (2 ^ 6)) :
    liSigHigh x b = liBit (liOracleHigh x b = true) := by
  have key : ∀ (s : ZMod 2) (h : Bool → Bool),
      liBit (h false = true) + s * liBit ((h false != h true) = true) =
        liBit (h (decide (s = 1)) = true) := by decide
  have h0 : (∑ g : Fin 474, if liHiTab g false then liSigGroup x b g else 0) =
      liBit (liHiTab (liOracleGroup x b) false = true) := by
    simp only [liSigGroup_eq]
    exact liBit_sum_onehot (fun g ↦ liHiTab g false) _
  rw [liSigHigh, h0, liSigDelta_eq, liSigSub_eq,
    key (liOracleSub x b) (liHiTab (liOracleGroup x b)), liHiTab_oracleGroup]

theorem liRouterBits_eq_oracle (x : Fin (2 ^ 9)) (b : Fin (2 ^ 6)) (so si : ZMod 2)
    (pass : Bool) : liRouterBits x b so si pass = liRouterOracle x b so si pass := by
  simp only [liRouterBits, liRouterOracle, LiRouterBits.mk.injEq]
  exact ⟨funext fun g ↦ liSigGroup_eq x b g, liSigSub_eq x b, liSigSpin_eq x so si,
    liSigTbAct_eq x b, liSigObAct_eq x si pass, liSigHigh_eq x b, liSigNonneg_eq x⟩

theorem liOracleRow_eq_gated (x : Fin (2 ^ 9)) (b : Fin (2 ^ 6)) (so si : ZMod 2) (pass : Bool) :
    liOracleRow x b si pass =
      if (liRouterOracle x b so si pass).tbAct = 1 ∨ (liRouterOracle x b so si pass).obAct = 1
      then (liOracleGroup x b).val else 0 := by
  have hx : x.val < 512 := x.isLt
  have hb : b.val < 64 := b.isLt
  simp only [liRouterOracle, liBit_eq_one]
  unfold liOracleRow
  by_cases h1 : x.val < 285 ∧ b.val < 57
  · rw [if_pos h1, if_pos (Or.inl h1)]
    unfold liOracleGroup
    rw [dif_pos ⟨h1.1, by omega⟩]
  · rw [if_neg h1]
    by_cases h2 : (285 ≤ x.val ∧ x.val < 361) ∧ decide ((x.val - 285) % 2 = 1) = pass ∧ si = 0
    · rw [if_pos h2, if_pos (Or.inr h2)]
      unfold liOracleGroup
      rw [dif_neg (by omega), dif_pos h2.1]
    · rw [if_neg h2, if_neg (not_or.mpr ⟨h1, h2⟩)]

/-! ### Binding to the U5 order and the phase A row index -/

theorem liRouter_rowIdx (x : Fin (2 ^ 9)) (b : Fin (2 ^ 6))
    (h : (x.val < 285 ∧ b.val < 57) ∨ (285 ≤ x.val ∧ x.val < 361)) :
    (liRowIdx (liXoEquiv x) b).val =
      if x.val < 285 then 76 + (57 * (x.val / 19) + b.val) else x.val - 285 := by
  have hx : x.val < 512 := x.isLt
  have hb : b.val < 64 := b.isLt
  have hv := QC14.RouteA.Select.liXoEquiv_val x
  by_cases h1 : x.val < 285
  · rw [if_pos h1]
    rw [if_pos h1] at hv
    have h2 : b.val < 57 := by omega
    have hn : ¬(liXoEquiv x).val < 76 := by omega
    have hrc : (QC14.RouteA.Select.liRcBits (liXoEquiv x)).val = x.val := by
      show (if (liXoEquiv x).val < 76 then 0 else ((liXoEquiv x).val - 76) % 512) = x.val
      rw [if_neg hn]
      omega
    have hr := QC14.RouteA.Select.liRDivOfRc_eq_div
      (QC14.RouteA.Select.liRcBits (liXoEquiv x)) (by omega)
    unfold liRowIdx
    rw [dif_neg hn]
    show 76 + 57 * (QC14.RouteA.Select.liRDivOfRc
      (QC14.RouteA.Select.liRcBits (liXoEquiv x))).val + min b.val 56 = _
    rw [hr, hrc, Nat.min_eq_left (by omega)]
    omega
  · rw [if_neg h1]
    rw [if_neg h1, if_pos (show x.val < 361 by omega)] at hv
    have hn : (liXoEquiv x).val < 76 := by omega
    unfold liRowIdx
    rw [dif_pos hn]
    exact hv

theorem liOracleHigh_rowIdx (x : Fin (2 ^ 9)) (b : Fin (2 ^ 6))
    (h : (x.val < 285 ∧ b.val < 57) ∨ (285 ≤ x.val ∧ x.val < 361)) :
    liOracleHigh x b = decide (8192 ≤ liRowLastWord (liRowIdx (liXoEquiv x) b)) := by
  have hx : x.val < 512 := x.isLt
  have hb : b.val < 64 := b.isLt
  have hr := liRouter_rowIdx x b h
  unfold liOracleHigh liRowLastWord
  by_cases h1 : x.val < 285
  · rw [if_pos h1] at hr
    have h2 : b.val < 57 := by omega
    rw [if_pos h1, decide_eq_true h2, Bool.true_and]
    rw [dif_neg (by omega)]
    unfold liLeafHigh
    rw [dif_pos (show 57 * (x.val / 19) + b.val < 855 by omega)]
    have e : (⟨57 * (x.val / 19) + b.val, by omega⟩ : Fin 855) =
        ⟨(liRowIdx (liXoEquiv x) b).val - 76, by omega⟩ :=
      Fin.ext (show 57 * (x.val / 19) + b.val = (liRowIdx (liXoEquiv x) b).val - 76 by omega)
    rw [e]
  · rw [if_neg h1] at hr
    have h2 : x.val < 361 := by omega
    rw [if_neg h1, decide_eq_true h2, Bool.true_and]
    rw [dif_pos (show (liRowIdx (liXoEquiv x) b).val < 76 by omega)]
    unfold liOneHigh
    rw [dif_pos (show x.val - 285 < 76 by omega)]
    have e : (⟨x.val - 285, by omega⟩ : Fin 76) =
        ⟨(liRowIdx (liXoEquiv x) b).val, by omega⟩ := Fin.ext hr.symm
    rw [e]

/-! ### Non-vacuity instances -/

theorem liOracle_ex_first :
    liOracleGroup 0 0 = 1 ∧ liOracleSub 0 0 = 0 ∧
      (liRouterOracle 0 0 0 1 false).tbAct = 1 ∧ (liRouterOracle 0 0 0 1 false).spin = 1 := by
  refine ⟨by decide, by decide, ?_, ?_⟩
  · simp only [liRouterOracle]
    refine liBit_true ?_
    decide
  · simp [liRouterOracle]

theorem liOracle_ex_lastFragment :
    liOracleGroup 284 56 = 435 ∧ liOracleSub 284 56 = 0 ∧
      (liRouterOracle 284 56 0 0 false).tbAct = 1 ∧ liOracleRow 284 56 0 false = 435 := by
  refine ⟨by decide, by decide, ?_, by decide⟩
  simp only [liRouterOracle]
  refine liBit_true ?_
  decide

theorem liOracle_ex_scalar :
    liOracleGroup 284 57 = 435 ∧ (liRouterOracle 284 57 0 0 false).tbAct = 0 ∧
      liOracleRow 284 57 0 false = 0 ∧ liOracleGroup 284 58 = 0 := by
  refine ⟨by decide, ?_, by decide, by decide⟩
  simp only [liRouterOracle]
  refine liBit_false ?_
  decide

theorem liOracle_ex_lastOneBody :
    liOracleGroup 360 0 = 473 ∧ liOracleSub 360 0 = 1 ∧
      (liRouterOracle 360 0 1 0 true).obAct = 1 ∧ (liRouterOracle 360 0 1 0 false).obAct = 0 ∧
      (liRouterOracle 360 0 1 0 true).spin = 1 ∧ liOracleRow 360 0 1 true = 0 := by
  refine ⟨by decide, by decide, ?_, ?_, ?_, by decide⟩
  · simp only [liRouterOracle]
    refine liBit_true ?_
    decide
  · simp only [liRouterOracle]
    refine liBit_false ?_
    decide
  · simp only [liRouterOracle]
    refine if_pos ?_
    decide

theorem liOracle_ex_padding :
    liOracleGroup 400 0 = 0 ∧ (liRouterOracle 400 0 1 0 false).tbAct = 0 ∧
      (liRouterOracle 400 0 1 0 false).obAct = 0 ∧ liOracleRow 400 0 0 false = 0 := by
  refine ⟨by decide, ?_, ?_, by decide⟩
  · simp only [liRouterOracle]
    refine liBit_false ?_
    decide
  · simp only [liRouterOracle]
    refine liBit_false ?_
    decide

end QC14.RouteA.Select.Router
