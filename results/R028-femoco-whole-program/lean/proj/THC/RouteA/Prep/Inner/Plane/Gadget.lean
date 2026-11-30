/-
QC14 route A, unit U6 phase 4: congruence of the Lempel carry sign and the CNOT sweep on kets.
-/
module

public import THC.RouteA.Prep.Inner.Plane.Leaf
public import THC.RouteA.Prep.Inner.Plane.Pair

/-!
# Li inner PREP, phase 4: gadget congruence

The carry sign of the Lempel gadget reads the input only through the parities of its affine
forms. Every scheduled form is an XOR of the pair forms, so two inputs that agree on the pair
parities give the same sign (`pairSign_congr`). `cnotRowsC_ket` evaluates the CNOT sweep on a
basis state.
-/

@[expose] public section

namespace QC14.RouteA.Prep.Inner
open QuantumComputationSpecs QuantumComputationSpecs.Algorithms
  QuantumComputationSpecs.Algorithms.P450GroundEnergy
  QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution
open Operator Matrix
open scoped Matrix Circuit.Notation

/-! ## Agreement of affine forms -/

/-- `f` and `g` give the same parity on the form `a`. -/
def AgreeF {α : Type} (f g : α → Bool) (a : Route.AffForm α) : Prop :=
  Route.evStep f a = Route.evStep g a

theorem agree_xorAff {V : Type} [DecidableEq V] {f g : V → Bool} {a b : Route.AffForm V}
    (ha : AgreeF f g a) (hb : AgreeF f g b) : AgreeF f g (Route.xorAff a b) := by
  unfold AgreeF at *
  rw [Route.evalStep_xorAff, Route.evalStep_xorAff, ha, hb]

theorem agree_zero {V : Type} (f g : V → Bool) : AgreeF f g Route.zeroAff := rfl

theorem agree_posTail {V : Type} [DecidableEq V] {f g : V → Bool} :
    ∀ (pref : Route.AffForm V) (ps : List (Route.AffPair V)), AgreeF f g pref →
      (∀ p ∈ ps, AgreeF f g p.1 ∧ AgreeF f g p.2) → ∀ a ∈ Route.posTail pref ps, AgreeF f g a
  | _, [], _, _, a, ha => by simp [Route.posTail] at ha
  | pref, (u, v) :: ps, hp, hps, a, ha => by
    have huv := hps (u, v) (by simp)
    have hpu := agree_xorAff hp huv.1
    rw [Route.posTail, List.mem_cons] at ha
    rcases ha with rfl | ha
    · exact agree_xorAff hpu huv.2
    · exact agree_posTail _ ps hpu (fun q hq ↦ hps q (List.mem_cons_of_mem _ hq)) a ha

theorem agree_negTail {V : Type} [DecidableEq V] {f g : V → Bool} :
    ∀ (pref : Route.AffForm V) (ps : List (Route.AffPair V)), AgreeF f g pref →
      (∀ p ∈ ps, AgreeF f g p.1 ∧ AgreeF f g p.2) → ∀ a ∈ Route.negTail pref ps, AgreeF f g a
  | _, [], _, _, a, ha => by simp [Route.negTail] at ha
  | pref, (u, v) :: ps, hp, hps, a, ha => by
    have huv := hps (u, v) (by simp)
    have hpu := agree_xorAff hp huv.1
    rw [Route.negTail, List.mem_cons] at ha
    rcases ha with rfl | ha
    · exact agree_xorAff hp huv.2
    · exact agree_negTail _ ps hpu (fun q hq ↦ hps q (List.mem_cons_of_mem _ hq)) a ha

theorem agree_sumU {V : Type} [DecidableEq V] {f g : V → Bool} :
    ∀ (pref : Route.AffForm V) (ps : List (Route.AffPair V)), AgreeF f g pref →
      (∀ p ∈ ps, AgreeF f g p.1 ∧ AgreeF f g p.2) → AgreeF f g (Route.sumU pref ps)
  | _, [], hp, _ => hp
  | pref, (u, v) :: ps, hp, hps => by
    have huv := hps (u, v) (by simp)
    rw [Route.sumU]
    exact agree_sumU _ ps (agree_xorAff hp huv.1) (fun q hq ↦ hps q (List.mem_cons_of_mem _ hq))

theorem agree_dFrom {V : Type} [DecidableEq V] {f g : V → Bool} :
    ∀ (prev : Route.AffForm V) (ts : List (Route.AffForm V)), AgreeF f g prev →
      (∀ t ∈ ts, AgreeF f g t) → ∀ a ∈ Route.dFrom prev ts, AgreeF f g a
  | _, [], _, _, a, ha => by simp [Route.dFrom] at ha
  | prev, t :: ts, hp, hts, a, ha => by
    have ht := hts t (by simp)
    rw [Route.dFrom, List.mem_cons] at ha
    rcases ha with rfl | ha
    · exact agree_xorAff hp ht
    · exact agree_dFrom t ts ht (fun q hq ↦ hts q (List.mem_cons_of_mem _ hq)) a ha

theorem agree_lastFrom {V : Type} {f g : V → Bool} :
    ∀ (prev : Route.AffForm V) (ts : List (Route.AffForm V)), AgreeF f g prev →
      (∀ t ∈ ts, AgreeF f g t) → AgreeF f g (Route.lastFrom prev ts)
  | _, [], hp, _ => hp
  | _, t :: ts, _, hts => by
    rw [Route.lastFrom]
    exact agree_lastFrom t ts (hts t (by simp)) (fun q hq ↦ hts q (List.mem_cons_of_mem _ hq))

/-! ## Sign congruence -/

theorem runSignG_congr (neg : Bool) {α : Type} {f g : α → Bool} :
    ∀ (sts : List (Route.AffForm α)) (acc : Bool) (s : Bool × Bool × Bool),
      (∀ st ∈ sts, AgreeF f g st) → Route.runSignG neg f sts acc s = Route.runSignG neg g sts acc s
  | [], _, _, _ => rfl
  | st :: sts, acc, s, h => by
    have h1 : Route.evStep f st = Route.evStep g st := h st (by simp)
    simp only [Route.runSignG]
    rw [h1]
    exact runSignG_congr neg sts _ _ fun q hq ↦ h q (List.mem_cons_of_mem _ hq)

theorem evalHGad_congr {α : Type} {f g : α → Bool} (ps ns : List (Route.AffForm α)) (uc : Bool)
    (ul : List α) (hps : ∀ st ∈ ps, AgreeF f g st) (hns : ∀ st ∈ ns, AgreeF f g st)
    (hu : AgreeF f g (uc, ul)) : Route.evalHGad f ps ns uc ul = Route.evalHGad g ps ns uc ul := by
  have hu' : Route.evStep f (uc, ul) = Route.evStep g (uc, ul) := hu
  simp only [Route.evalHGad]
  rw [runSignG_congr false ps _ _ hps, runSignG_congr true ns _ _ hns, hu']

theorem lempel_congr {V : Type} [DecidableEq V] {f g : V → Bool} (pairs : List (Route.AffPair V))
    (h : ∀ p ∈ pairs, AgreeF f g p.1 ∧ AgreeF f g p.2) :
    (∀ a ∈ (Route.lempelSch pairs).1, AgreeF f g a) ∧
      (∀ a ∈ (Route.lempelSch pairs).2.1, AgreeF f g a) ∧
        AgreeF f g (Route.lempelSch pairs).2.2 := by
  have hz := agree_zero f g
  have hpos : ∀ a ∈ Route.zeroAff :: Route.posTail Route.zeroAff pairs, AgreeF f g a := by
    intro a ha
    rw [List.mem_cons] at ha
    rcases ha with rfl | ha
    · exact hz
    · exact agree_posTail _ _ hz h a ha
  have hneg : ∀ a ∈ Route.sumU Route.zeroAff pairs :: Route.negTail Route.zeroAff pairs,
      AgreeF f g a := by
    intro a ha
    rw [List.mem_cons] at ha
    rcases ha with rfl | ha
    · exact agree_sumU _ _ hz h
    · exact agree_negTail _ _ hz h a ha
  have hl1 := agree_lastFrom _ _ hz hpos
  exact ⟨agree_dFrom _ _ hz hpos, agree_dFrom _ _ hl1 hneg, agree_lastFrom _ _ hl1 hneg⟩

theorem hGadLempelSign_congr {n : ℕ} (t : Wire n) (ps : List (Route.AffPair (Route.CtrlWire n t)))
    (β β' : BitAssignment n)
    (h : ∀ p ∈ ps, AgreeF (fun c : Route.CtrlWire n t ↦ Route.z2b (β c.1))
        (fun c ↦ Route.z2b (β' c.1)) p.1 ∧
      AgreeF (fun c : Route.CtrlWire n t ↦ Route.z2b (β c.1)) (fun c ↦ Route.z2b (β' c.1)) p.2) :
    Route.hGadLempelSign t ps β = Route.hGadLempelSign t ps β' := by
  obtain ⟨h1, h2, h3⟩ := lempel_congr ps h
  unfold Route.hGadLempelSign
  rw [evalHGad_congr (Route.lempelSch ps).1 (Route.lempelSch ps).2.1 (Route.lempelSch ps).2.2.1
    (Route.lempelSch ps).2.2.2 h1 h2 h3]

theorem b2z_inj {a b : Bool} (h : Route.b2z a = Route.b2z b) : a = b := by
  rw [← Route.z2b_b2z a, h, Route.z2b_b2z]

/-- Two inputs with the same pair parities have the same leaf carry sign. -/
theorem pairSign_congr {n : ℕ} (t : Wire n) (ps : List (PairData n t)) (β β' : BitAssignment n)
    (h : ∀ p ∈ ps, parZ β (p.1 ++ [p.2.2.2]) = parZ β' (p.1 ++ [p.2.2.2]) ∧
      parZ β (p.2.1 ++ [p.2.2.1]) = parZ β' (p.2.1 ++ [p.2.2.1])) :
    pairSign t ps β = pairSign t ps β' := by
  unfold pairSign
  rw [hGadLempelSign_congr t _ β β']
  intro q hq
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hq
  obtain ⟨h1, h2⟩ := h p hp
  refine ⟨?_, ?_⟩
  · show Route.evStep _ (false, p.1 ++ [p.2.2.2]) = Route.evStep _ (false, p.1 ++ [p.2.2.2])
    apply b2z_inj
    rw [b2z_evStep_form, b2z_evStep_form]
    exact h1
  · show Route.evStep _ (false, p.2.1 ++ [p.2.2.1]) = Route.evStep _ (false, p.2.1 ++ [p.2.2.1])
    apply b2z_inj
    rw [b2z_evStep_form, b2z_evStep_form]
    exact h2

/-! ## CNOT sweep on kets -/

theorem cnotIf_ket {n : ℕ} (p : Bool) (a t : Wire n) (β : BitAssignment n) :
    (cnotIf p a t).eval.1.mulVec (XMeasCircuit.ket β) =
      XMeasCircuit.ket (Function.update β t (β t + if p = true ∧ a ≠ t then β a else 0)) := by
  unfold cnotIf
  split_ifs with h
  · exact SelectSwapQROM.ket_CNOT a t h.2 β
  · rw [Circuit.eval_identity, Submonoid.coe_one, Matrix.one_mulVec, add_zero,
      Function.update_eq_self]

theorem cnotRowsC_ket {n : ℕ} (p : ℕ → Bool) (a : ℕ → Wire n) (t : Wire n) (R : ℕ)
    (β : BitAssignment n) :
    (cnotRowsC p a t R).eval.1.mulVec (XMeasCircuit.ket β) =
      XMeasCircuit.ket (Function.update β t
        (β t + ∑ r ∈ Finset.range R, if p r = true ∧ a r ≠ t then β (a r) else 0)) := by
  induction R with
  | zero =>
    rw [cnotRowsC, Circuit.eval_identity, Submonoid.coe_one, Matrix.one_mulVec,
      Finset.sum_range_zero, add_zero, Function.update_eq_self]
  | succ R ih =>
    rw [cnotRowsC, Route.eval_seq_mv, ih, cnotIf_ket, Function.update_self,
      Function.update_idem, Finset.sum_range_succ, add_assoc]
    split_ifs with h
    · rw [Function.update_of_ne h.2]
    · rfl

end QC14.RouteA.Prep.Inner
