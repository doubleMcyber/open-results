/-
Copyright 2026 QC14 route A contributors.

Li SELECT router for QC14 route A (unit U7 phase D). Builds on the DeepMind lean-discoveries
framework (a88de8f) through the accepted `THC.RouteA.Engine` and `THC.RouteA.Select` modules.
-/
module

public import THC.RouteA.Select.PrefixStep

/-!
# Router gate language: Clifford gates and temporary ANDs with measured erase
-/

@[expose] public section

namespace QC14.RouteA.Select.Router
open QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution
open Operator Matrix QProg
open scoped Matrix ComplexOrder MatrixOrder Circuit.Notation
open QC14.RouteA.Select.Prefix

/-! ## Gate language: Clifford gates and temporary ANDs -/

/-- A router gate. -/
inductive RGate (n : ℕ) where
  | x (t : Fin n)
  | cnot (c t : Fin n) (h : c ≠ t)
  | tand (a b t : Fin n) (hab : a ≠ b) (hat : a ≠ t) (hbt : b ≠ t)

/-- Relocate a gate along an embedding of wires. -/
def RGate.map {n m : ℕ} (f : Fin n ↪ Fin m) : RGate n → RGate m
  | .x t => .x (f t)
  | .cnot c t h => .cnot (f c) (f t) (f.injective.ne h)
  | .tand a b t hab hat hbt =>
      .tand (f a) (f b) (f t) (f.injective.ne hab) (f.injective.ne hat) (f.injective.ne hbt)

def RGate.isAnd {n : ℕ} : RGate n → Bool
  | .tand .. => true
  | _ => false

/-- Forward form: an AND uses the `4 T` temporary-AND circuit. -/
def RGate.computeDyn {Var : Type} {n : ℕ} : RGate n → DynamicCircuit Var n
  | .x t => .circuit (Circuit.X t)
  | .cnot c t h => .circuit (Circuit.CNOT c t h)
  | .tand a b t _ hat hbt => .circuit (Circuit.andCompute a b t hat hbt)

/-- Reverse form: an AND is erased by X measurement with a `CZ` fixup (`0 T`). -/
def RGate.eraseDyn {Var : Type} {n : ℕ} (v : Var) : RGate n → DynamicCircuit Var n
  | .x t => .circuit (Circuit.X t)
  | .cnot c t h => .circuit (Circuit.CNOT c t h)
  | .tand a b t hab _ _ =>
      XMeasCircuit.xMeasUnloadWireDyn v t (.circuit (SelectSwapQROM.czCircuit a b hab))

def rComputeDyn {Var : Type} {n : ℕ} : List (RGate n) → DynamicCircuit Var n
  | [] => .identity
  | g :: gs => .seq g.computeDyn (rComputeDyn gs)

/-- Erase the gates in reverse order. -/
def rEraseDyn {Var : Type} {n : ℕ} (v : Var) : List (RGate n) → DynamicCircuit Var n
  | [] => .identity
  | g :: gs => .seq (rEraseDyn v gs) (g.eraseDyn v)

/-- Classical action of a gate. -/
def RGate.step {n : ℕ} : RGate n → BitAssignment n → BitAssignment n
  | .x t, β => Function.update β t (β t + 1)
  | .cnot c t _, β => Function.update β t (β t + β c)
  | .tand a b t _ _ _, β => Function.update β t (β t + β a * β b)

/-- An AND needs a clean target. -/
def RGate.clean {n : ℕ} : RGate n → BitAssignment n → Prop
  | .tand _ _ t _ _ _, β => β t = 0
  | _, _ => True

def rRun {n : ℕ} : List (RGate n) → BitAssignment n → BitAssignment n
  | [], β => β
  | g :: gs, β => rRun gs (g.step β)

def rCleanRun {n : ℕ} : List (RGate n) → BitAssignment n → Prop
  | [], _ => True
  | g :: gs, β => g.clean β ∧ rCleanRun gs (g.step β)

/-! ### One gate at a time -/

theorem RGate.computeDyn_step {Var : Type} [Fintype Var] [DecidableEq Var] {n : ℕ}
    (g : RGate n) (S : BitAssignment n → Prop) (f : BitAssignment n → BitAssignment n)
    (h : ∀ β, S β → g.clean (f β)) :
    SubspaceStepU (Var := Var) (ketMapOp S (fun β ↦ XMeasCircuit.ket (f β)))
      (ketMapOp S (fun β ↦ XMeasCircuit.ket (g.step (f β)))) g.computeDyn := by
  cases g with
  | x t =>
      refine SubspaceStepU.of_circuit _ ?_
      rw [mul_ketMapOp]
      exact ketMapOp_congr fun β _ ↦ XMeasCircuit.ket_X t (f β)
  | cnot c t hct =>
      refine SubspaceStepU.of_circuit _ ?_
      rw [mul_ketMapOp]
      exact ketMapOp_congr fun β _ ↦ ket_CNOT c t hct (f β)
  | tand a b t hab hat hbt =>
      have hClean : (QRegister.singleton t).basisOutcomeProjector 0 *
          ketMapOp S (fun β ↦ XMeasCircuit.ket (f β)) =
            ketMapOp S (fun β ↦ XMeasCircuit.ket (f β)) := by
        rw [mul_ketMapOp]
        refine ketMapOp_congr fun β hβ ↦ ?_
        rw [XMeasCircuit.ket_projector_zero]
        exact if_pos (show f β t = 0 from h β hβ)
      refine SubspaceStepU.congr rfl ?_
        (SubspaceStepU.of_andCompute (Var := Var) a b t hab hat hbt hClean)
      rw [mul_ketMapOp]
      exact ketMapOp_congr fun β _ ↦ ket_TOFF a b t hab hat hbt (f β)

theorem RGate.eraseDyn_step {Var : Type} [Fintype Var] [DecidableEq Var] {n : ℕ} (v : Var)
    (g : RGate n) (S : BitAssignment n → Prop) (f : BitAssignment n → BitAssignment n)
    (h : ∀ β, S β → g.clean (f β)) :
    SubspaceStepU (Var := Var) (ketMapOp S (fun β ↦ XMeasCircuit.ket (g.step (f β))))
      (ketMapOp S (fun β ↦ XMeasCircuit.ket (f β))) (g.eraseDyn v) := by
  cases g with
  | x t =>
      refine SubspaceStepU.of_circuit (Circuit.X t) ?_
      rw [mul_ketMapOp]
      refine ketMapOp_congr fun β _ ↦ ?_
      have h2 : ∀ a : ZMod 2, a + 1 + 1 = a := by decide
      change (Circuit.X t).eval.1.mulVec
        (XMeasCircuit.ket (Function.update (f β) t (f β t + 1))) = XMeasCircuit.ket (f β)
      rw [XMeasCircuit.ket_X, Function.update_self, Function.update_idem, h2,
        Function.update_eq_self]
  | cnot c t hct =>
      refine SubspaceStepU.of_circuit (Circuit.CNOT c t hct) ?_
      rw [mul_ketMapOp]
      refine ketMapOp_congr fun β _ ↦ ?_
      have h2 : ∀ a b : ZMod 2, a + b + b = a := by decide
      change (Circuit.CNOT c t hct).eval.1.mulVec
        (XMeasCircuit.ket (Function.update (f β) t (f β t + f β c))) = XMeasCircuit.ket (f β)
      rw [ket_CNOT, Function.update_self, Function.update_of_ne hct, Function.update_idem, h2,
        Function.update_eq_self]
  | tand a b t hab hat hbt =>
      have hf : ∀ (γ : BitAssignment n) (z : ZMod 2),
          (fun γ : BitAssignment n ↦ γ a * γ b) (Function.update γ t z) =
            (fun γ : BitAssignment n ↦ γ a * γ b) γ := fun γ z ↦ by
        simp only [Function.update_of_ne hat, Function.update_of_ne hbt]
      have hClean : XMeasCircuit.cleanFinsetProj {t} *
          ketMapOp S (fun β ↦ XMeasCircuit.ket (f β)) =
            ketMapOp S (fun β ↦ XMeasCircuit.ket (f β)) := by
        rw [mul_ketMapOp]
        refine ketMapOp_congr fun β hβ ↦ ?_
        rw [XMeasCircuit.ket_cleanFinsetProj, if_pos]
        intro q hq
        rw [Finset.mem_singleton.1 hq]
        exact h β hβ
      have hxor : (XMeasCircuit.xorWireUnitary t (fun γ : BitAssignment n ↦ γ a * γ b) hf).1 *
          ketMapOp S (fun β ↦ XMeasCircuit.ket (f β)) =
            ketMapOp S (fun β ↦ XMeasCircuit.ket
              ((RGate.tand a b t hab hat hbt).step (f β))) := by
        rw [mul_ketMapOp]
        exact ketMapOp_congr fun β _ ↦
          XMeasCircuit.xorWireUnitary_mulVec_ket t _ hf (f β)
      exact SubspaceStepU.congr hxor rfl
        (SubspaceStepU.xMeasUnload_circuit v t (fun γ : BitAssignment n ↦ γ a * γ b) hf
          (SelectSwapQROM.czCircuit a b hab) (czCircuit_eval_eq_phaseFlip a b hab) hClean)

theorem rComputeDyn_step {Var : Type} [Fintype Var] [DecidableEq Var] {n : ℕ}
    (gs : List (RGate n)) (S : BitAssignment n → Prop) (f : BitAssignment n → BitAssignment n)
    (h : ∀ β, S β → rCleanRun gs (f β)) :
    SubspaceStepU (Var := Var) (ketMapOp S (fun β ↦ XMeasCircuit.ket (f β)))
      (ketMapOp S (fun β ↦ XMeasCircuit.ket (rRun gs (f β)))) (rComputeDyn gs) := by
  induction gs generalizing f with
  | nil => exact SubspaceStepU.identity _
  | cons g gs ih =>
      exact (RGate.computeDyn_step g S f fun β hβ ↦ (h β hβ).1).seq
        (ih (fun β ↦ g.step (f β)) fun β hβ ↦ (h β hβ).2)

theorem rEraseDyn_step {Var : Type} [Fintype Var] [DecidableEq Var] {n : ℕ} (v : Var)
    (gs : List (RGate n)) (S : BitAssignment n → Prop) (f : BitAssignment n → BitAssignment n)
    (h : ∀ β, S β → rCleanRun gs (f β)) :
    SubspaceStepU (Var := Var) (ketMapOp S (fun β ↦ XMeasCircuit.ket (rRun gs (f β))))
      (ketMapOp S (fun β ↦ XMeasCircuit.ket (f β))) (rEraseDyn v gs) := by
  induction gs generalizing f with
  | nil => exact SubspaceStepU.identity _
  | cons g gs ih =>
      exact (ih (fun β ↦ g.step (f β)) fun β hβ ↦ (h β hβ).2).seq
        (RGate.eraseDyn_step v g S f fun β hβ ↦ (h β hβ).1)

theorem count_rComputeDyn {Var : Type} {n : ℕ} (gs : List (RGate n)) :
    (rComputeDyn (Var := Var) gs).count .T = 4 * gs.countP RGate.isAnd ∧
      (rComputeDyn (Var := Var) gs).count .TOFF = 0 := by
  induction gs with
  | nil => simp [rComputeDyn]
  | cons g gs ih =>
      cases g <;> simp [rComputeDyn, RGate.computeDyn, RGate.isAnd, ih.1, ih.2,
        List.countP_cons, Nat.mul_add, Nat.add_comm]

theorem count_rEraseDyn {Var : Type} {n : ℕ} (v : Var) (gs : List (RGate n)) :
    (rEraseDyn v gs).count .T = 0 ∧ (rEraseDyn v gs).count .TOFF = 0 := by
  induction gs with
  | nil => simp [rEraseDyn]
  | cons g gs ih =>
      cases g <;> simp [rEraseDyn, RGate.eraseDyn, ih.1, ih.2,
        XMeasCircuit.xMeasUnloadWireDyn, XMeasCircuit.remeasureIfDyn, SelectSwapQROM.czCircuit]

/-! ### Classical semantics: targets, sources and layers -/

/-- Wire written by a gate. -/
def RGate.target {n : ℕ} : RGate n → Fin n
  | .x t => t
  | .cnot _ t _ => t
  | .tand _ _ t _ _ _ => t

/-- Wires read by a gate. -/
def RGate.sources {n : ℕ} : RGate n → List (Fin n)
  | .x _ => []
  | .cnot c _ _ => [c]
  | .tand a b _ _ _ _ => [a, b]

/-- Bit XORed into the target. -/
def RGate.val {n : ℕ} : RGate n → BitAssignment n → ZMod 2
  | .x _, _ => 1
  | .cnot c _ _, β => β c
  | .tand a b _ _ _ _, β => β a * β b

theorem RGate.step_eq {n : ℕ} (g : RGate n) (β : BitAssignment n) :
    g.step β = Function.update β g.target (β g.target + g.val β) := by
  cases g <;> rfl

theorem RGate.val_congr {n : ℕ} (g : RGate n) (β γ : BitAssignment n)
    (h : ∀ s ∈ g.sources, β s = γ s) : g.val β = g.val γ := by
  cases g with
  | x t => rfl
  | cnot c t hct => exact h c (by simp [RGate.sources])
  | tand a b t _ _ _ =>
      show β a * β b = γ a * γ b
      rw [h a (by simp [RGate.sources]), h b (by simp [RGate.sources])]

theorem rRun_append {n : ℕ} (l₁ l₂ : List (RGate n)) (β : BitAssignment n) :
    rRun (l₁ ++ l₂) β = rRun l₂ (rRun l₁ β) := by
  induction l₁ generalizing β with
  | nil => rfl
  | cons g gs ih => exact ih (g.step β)

theorem rCleanRun_append {n : ℕ} (l₁ l₂ : List (RGate n)) (β : BitAssignment n) :
    rCleanRun (l₁ ++ l₂) β ↔ rCleanRun l₁ β ∧ rCleanRun l₂ (rRun l₁ β) := by
  induction l₁ generalizing β with
  | nil => simp [rCleanRun, rRun]
  | cons g gs ih =>
      simp only [List.cons_append, rCleanRun, rRun, ih, and_assoc]

/-- Wires no gate targets keep their value. -/
theorem rRun_frame {n : ℕ} (l : List (RGate n)) (β : BitAssignment n) (q : Fin n)
    (h : ∀ g ∈ l, g.target ≠ q) : rRun l β q = β q := by
  induction l generalizing β with
  | nil => rfl
  | cons g gs ih =>
      rw [rRun, ih _ fun g' hg' ↦ h g' (List.mem_cons_of_mem _ hg'), g.step_eq,
        Function.update_of_ne (h g List.mem_cons_self).symm]

/-- A layer whose sources are never targeted XORs all gate values read on the input state. -/
theorem rRun_layer {n : ℕ} (l : List (RGate n))
    (h : ∀ g ∈ l, ∀ g' ∈ l, ∀ s ∈ g.sources, s ≠ g'.target) (β : BitAssignment n) (q : Fin n) :
    rRun l β q = β q + (l.map fun g ↦ if g.target = q then g.val β else 0).sum := by
  induction l generalizing β with
  | nil => simp [rRun]
  | cons g gs ih =>
      have h' : ∀ a ∈ gs, ∀ b ∈ gs, ∀ s ∈ a.sources, s ≠ b.target := fun a ha b hb ↦
        h a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb)
      have hv : (gs.map fun g' ↦ if g'.target = q then g'.val (g.step β) else 0) =
          gs.map fun g' ↦ if g'.target = q then g'.val β else 0 := by
        refine List.map_congr_left fun g' hg' ↦ ?_
        have e : g'.val (g.step β) = g'.val β := g'.val_congr _ _ fun s hs ↦ by
          rw [g.step_eq]
          exact Function.update_of_ne
            (h g' (List.mem_cons_of_mem _ hg') g List.mem_cons_self s hs) _ _
        rw [e]
      rw [rRun, ih h', hv, List.map_cons, List.sum_cons, g.step_eq]
      by_cases hq : g.target = q
      · subst hq
        rw [Function.update_self, if_pos rfl, add_assoc]
      · rw [Function.update_of_ne (Ne.symm hq), if_neg hq, zero_add]

/-- AND targets that are zero and not written earlier in the layer keep the run clean. -/
theorem rCleanRun_layer {n : ℕ} (l : List (RGate n)) (β : BitAssignment n)
    (h0 : ∀ g ∈ l, g.isAnd = true → β g.target = 0)
    (hp : l.Pairwise fun g g' ↦ g'.isAnd = true → g.target ≠ g'.target) : rCleanRun l β := by
  induction l generalizing β with
  | nil => trivial
  | cons g gs ih =>
      rw [List.pairwise_cons] at hp
      refine ⟨?_, ih _ (fun g' hg' ha ↦ ?_) hp.2⟩
      · cases g with
        | x t => trivial
        | cnot c t hct => trivial
        | tand a b t _ _ _ => exact h0 _ List.mem_cons_self rfl
      · rw [g.step_eq, Function.update_of_ne (Ne.symm (hp.1 g' hg' ha))]
        exact h0 g' (List.mem_cons_of_mem _ hg') ha

/-- A layer without ANDs is always clean. -/
theorem rCleanRun_of_noAnd {n : ℕ} (l : List (RGate n)) (β : BitAssignment n)
    (h : ∀ g ∈ l, g.isAnd = false) : rCleanRun l β := by
  refine rCleanRun_layer l β (fun g hg ha ↦ ?_) (List.pairwise_of_forall_mem_list ?_)
  · rw [h g hg] at ha
    exact absurd ha Bool.false_ne_true
  · intro a _ b hb ha
    rw [h b hb] at ha
    exact absurd ha Bool.false_ne_true

/-! ### Relocation -/

theorem RGate.step_map_comp {n m : ℕ} (f : Fin n ↪ Fin m) (g : RGate n) (β : BitAssignment m) :
    (fun i ↦ (g.map f).step β (f i)) = g.step (fun i ↦ β (f i)) := by
  cases g <;> funext i <;>
    simp [RGate.map, RGate.step, Function.update_apply, f.injective.eq_iff]

theorem RGate.step_map_outside {n m : ℕ} (f : Fin n ↪ Fin m) (g : RGate n)
    (β : BitAssignment m) (q : Fin m) (hq : ∀ i, f i ≠ q) : (g.map f).step β q = β q := by
  cases g <;> exact Function.update_of_ne (hq _).symm _ _

theorem RGate.clean_map {n m : ℕ} (f : Fin n ↪ Fin m) (g : RGate n) (β : BitAssignment m) :
    (g.map f).clean β ↔ g.clean (fun i ↦ β (f i)) := by
  cases g <;> exact Iff.rfl

theorem rRun_map_comp {n m : ℕ} (f : Fin n ↪ Fin m) (l : List (RGate n))
    (β : BitAssignment m) :
    (fun i ↦ rRun (l.map (RGate.map f)) β (f i)) = rRun l (fun i ↦ β (f i)) := by
  induction l generalizing β with
  | nil => rfl
  | cons g gs ih =>
      simp only [List.map_cons, rRun]
      rw [ih, RGate.step_map_comp]

theorem rRun_map_outside {n m : ℕ} (f : Fin n ↪ Fin m) (l : List (RGate n))
    (β : BitAssignment m) (q : Fin m) (hq : ∀ i, f i ≠ q) :
    rRun (l.map (RGate.map f)) β q = β q := by
  induction l generalizing β with
  | nil => rfl
  | cons g gs ih =>
      simp only [List.map_cons, rRun]
      rw [ih, RGate.step_map_outside f g β q hq]

theorem rCleanRun_map {n m : ℕ} (f : Fin n ↪ Fin m) (l : List (RGate n))
    (β : BitAssignment m) :
    rCleanRun (l.map (RGate.map f)) β ↔ rCleanRun l (fun i ↦ β (f i)) := by
  induction l generalizing β with
  | nil => exact Iff.rfl
  | cons g gs ih =>
      simp only [List.map_cons, rCleanRun]
      rw [ih, RGate.step_map_comp, RGate.clean_map]

theorem countP_isAnd_map {n m : ℕ} (f : Fin n ↪ Fin m) (l : List (RGate n)) :
    (l.map (RGate.map f)).countP RGate.isAnd = l.countP RGate.isAnd := by
  rw [List.countP_map]
  congr 1
  funext g
  cases g <;> rfl

end QC14.RouteA.Select.Router
