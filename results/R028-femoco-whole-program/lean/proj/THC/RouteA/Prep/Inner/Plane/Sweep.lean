/-
QC14 route A, unit U6 phase 4: CZ and CNOT sweeps over rail pairs.
-/
module

public import THC.RouteA.Prep.Route.XErase
public import THC.RouteA.Select.PrefixStep

/-!
# Li inner PREP, phase 4: rail sweeps

`czGridC p a b C R` applies `CZ(a r, b c)` for `r < R`, `c < C` where `p r c` holds; it is the phase
flip of `gridF`. On one-hot rails the phase is the predicate at the hot pair. `cnotRowsC` XORs the
selected rails into one target. All sweeps are Clifford.
-/

@[expose] public section

namespace QC14.RouteA.Prep.Inner
open QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution
open Operator Matrix
open scoped Matrix Circuit.Notation

/-- `CZ(a, b)` when `p` holds and the wires differ, else nothing. -/
def czIf {n : ℕ} (p : Bool) (a b : Wire n) : Circuit n :=
  if h : p = true ∧ a ≠ b then SelectSwapQROM.czCircuit a b h.2 else .identity

/-- `CZ(a, b c)` for `c < C` where `p c` holds. -/
def czRowC {n : ℕ} (p : ℕ → Bool) (a : Wire n) (b : ℕ → Wire n) : ℕ → Circuit n
  | 0 => .identity
  | c + 1 => czRowC p a b c ;;ᶜ czIf (p c) a (b c)

/-- `CZ(a r, b c)` for `r < R`, `c < C` where `p r c` holds. -/
def czGridC {n : ℕ} (p : ℕ → ℕ → Bool) (a b : ℕ → Wire n) (C : ℕ) : ℕ → Circuit n
  | 0 => .identity
  | r + 1 => czGridC p a b C r ;;ᶜ czRowC (p r) (a r) b C

/-- Phase exponent of `czGridC`. -/
def gridF {n : ℕ} (p : ℕ → ℕ → Bool) (a b : ℕ → Wire n) (R C : ℕ) (β : BitAssignment n) :
    ZMod 2 :=
  ∑ r ∈ Finset.range R, ∑ c ∈ Finset.range C,
    if p r c = true ∧ a r ≠ b c then β (a r) * β (b c) else 0

theorem czIf_eval {n : ℕ} (p : Bool) (a b : Wire n) :
    (czIf p a b).eval = XMeasCircuit.phaseFlipUnitary
      (fun β ↦ if p = true ∧ a ≠ b then β a * β b else 0) := by
  unfold czIf
  split_ifs with h
  · rw [Route.czCircuit_eval_eq_phaseFlip]
    congr 1
  · rw [Circuit.eval_identity, ← XMeasCircuit.phaseFlipUnitary_zero]

theorem czRowC_eval {n : ℕ} (p : ℕ → Bool) (a : Wire n) (b : ℕ → Wire n) (C : ℕ) :
    (czRowC p a b C).eval = XMeasCircuit.phaseFlipUnitary
      (fun β ↦ ∑ c ∈ Finset.range C, if p c = true ∧ a ≠ b c then β a * β (b c) else 0) := by
  induction C with
  | zero =>
    rw [czRowC, Circuit.eval_identity, ← XMeasCircuit.phaseFlipUnitary_zero]
    congr 1
  | succ C ih =>
    rw [czRowC, Circuit.eval_seq, ih, czIf_eval, ← XMeasCircuit.phaseFlipUnitary_add]
    congr 1; funext β; rw [Finset.sum_range_succ, add_comm]

theorem czGridC_eval {n : ℕ} (p : ℕ → ℕ → Bool) (a b : ℕ → Wire n) (R C : ℕ) :
    (czGridC p a b C R).eval = XMeasCircuit.phaseFlipUnitary (gridF p a b R C) := by
  induction R with
  | zero =>
    rw [czGridC, Circuit.eval_identity, ← XMeasCircuit.phaseFlipUnitary_zero]
    congr 1
  | succ R ih =>
    rw [czGridC, Circuit.eval_seq, ih, czRowC_eval, ← XMeasCircuit.phaseFlipUnitary_add]
    congr 1; funext β; rw [gridF, gridF, Finset.sum_range_succ, add_comm]

theorem czIf_count {n : ℕ} (p : Bool) (a b : Wire n) :
    (czIf p a b).count .T = 0 ∧ (czIf p a b).count .TOFF = 0 := by
  unfold czIf
  split_ifs
  · exact ⟨SelectSwapQROM.count_czCircuit_t _ _ _, SelectSwapQROM.count_czCircuit_toff _ _ _⟩
  · exact ⟨rfl, rfl⟩

theorem czRowC_count {n : ℕ} (p : ℕ → Bool) (a : Wire n) (b : ℕ → Wire n) :
    ∀ C, (czRowC p a b C).count .T = 0 ∧ (czRowC p a b C).count .TOFF = 0
  | 0 => ⟨rfl, rfl⟩
  | C + 1 => by
    have ih := czRowC_count p a b C
    have h := czIf_count (p C) a (b C)
    simp only [czRowC, Circuit.count_seq, ih.1, ih.2, h.1, h.2, and_self]

theorem czGridC_count {n : ℕ} (p : ℕ → ℕ → Bool) (a b : ℕ → Wire n) (R C : ℕ) :
    (czGridC p a b C R).count .T = 0 ∧ (czGridC p a b C R).count .TOFF = 0 := by
  induction R with
  | zero => exact ⟨rfl, rfl⟩
  | succ R ih =>
    have h := czRowC_count (p R) (a R) b C
    simp only [czGridC, Circuit.count_seq, ih.1, ih.2, h.1, h.2, and_self]

/-- On one-hot rails the grid phase is the predicate at the hot pair. -/
theorem gridF_oneHot {n : ℕ} (p : ℕ → ℕ → Bool) (a b : ℕ → Wire n) (R C : ℕ)
    (β : BitAssignment n) (r₀ c₀ : ℕ) (hab : ∀ r < R, ∀ c < C, a r ≠ b c)
    (ha : ∀ r < R, β (a r) = if r = r₀ then 1 else 0)
    (hb : ∀ c < C, β (b c) = if c = c₀ then 1 else 0) :
    gridF p a b R C β = if r₀ < R ∧ c₀ < C ∧ p r₀ c₀ = true then 1 else 0 := by
  unfold gridF
  have key : ∀ r ∈ Finset.range R, ∀ c ∈ Finset.range C,
      (if p r c = true ∧ a r ≠ b c then β (a r) * β (b c) else 0) =
        if c = c₀ then (if r = r₀ then (if p r₀ c₀ = true then (1 : ZMod 2) else 0) else 0)
        else 0 := by
    intro r hr c hc
    rw [Finset.mem_range] at hr hc
    rw [ha r hr, hb c hc]
    by_cases h1 : r = r₀ <;> by_cases h2 : c = c₀
    · subst h1; subst h2
      by_cases h3 : p r c = true <;> simp [h3, hab r hr c hc]
    all_goals simp [h1, h2]
  rw [Finset.sum_congr rfl fun r hr ↦ Finset.sum_congr rfl (key r hr)]
  by_cases hc0 : c₀ < C <;> by_cases hr0 : r₀ < R <;> by_cases hp : p r₀ c₀ = true <;>
    simp [hc0, hr0, hp, Finset.sum_ite_eq', Finset.mem_range]

/-- `CNOT(a, t)` when `p` holds and the wires differ. -/
def cnotIf {n : ℕ} (p : Bool) (a t : Wire n) : Circuit n :=
  if h : p = true ∧ a ≠ t then Circuit.CNOT a t h.2 else .identity

/-- `CNOT(a r, t)` for `r < R` where `p r` holds. -/
def cnotRowsC {n : ℕ} (p : ℕ → Bool) (a : ℕ → Wire n) (t : Wire n) : ℕ → Circuit n
  | 0 => .identity
  | r + 1 => cnotRowsC p a t r ;;ᶜ cnotIf (p r) (a r) t

theorem cnotIf_count {n : ℕ} (p : Bool) (a t : Wire n) :
    (cnotIf p a t).count .T = 0 ∧ (cnotIf p a t).count .TOFF = 0 := by
  unfold cnotIf
  split_ifs
  · exact ⟨by simp, by simp⟩
  · exact ⟨rfl, rfl⟩

theorem cnotRowsC_count {n : ℕ} (p : ℕ → Bool) (a : ℕ → Wire n) (t : Wire n) (R : ℕ) :
    (cnotRowsC p a t R).count .T = 0 ∧ (cnotRowsC p a t R).count .TOFF = 0 := by
  induction R with
  | zero => exact ⟨rfl, rfl⟩
  | succ R ih =>
    have h := cnotIf_count (p R) (a R) t
    simp only [cnotRowsC, Circuit.count_seq, ih.1, ih.2, h.1, h.2, and_self]

end QC14.RouteA.Prep.Inner
