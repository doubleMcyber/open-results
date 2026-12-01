/-
Copyright 2026 QC14 contributors. Licensed under the Apache License, Version 2.0.
Ripple schedule adapted from Google's Apache-2.0 Arcsin EqualTableAdd.
-/
module

public import THC.SelectU

/-! The last carry acts by a sign on the antisymmetric top catalyst bit.
The two reversible lists flank a single Clifford circuit. -/

@[expose] public section

namespace QC14.RegKickT

open QuantumComputation QuantumComputation.Specs Matrix
open QuantumComputation.Specs.ArcsinImpl
open QC14.Catalytic QC14.GivensPlane QC14.GivensCascade QC14.RegKick QC14.RegCascade QC14.RegKickS
open QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution.GivensOps
open Operator QProg Function
open scoped Matrix ComplexOrder MatrixOrder

variable {n : ℕ}

structure rktParts (n : ℕ) where
  pre : List (Step n)
  diag : Circuit n
  post : List (Step n)

def rktWrap (pre : List (Step n)) (p : rktParts n) (post : List (Step n)) : rktParts n :=
  ⟨pre ++ p.pre, p.diag, p.post ++ post⟩

def rktPhase (hi a d c : Wire n) : Circuit n :=
  .seq (Circuit.Z hi) (.seq (fixupCZ a d) (.seq (fixupCZ a c) (fixupCZ d c)))

def rktDown (a d c t : Wire n) : List (Step n) :=
  [.cnot c a, .cnot c d, .and4t a d t, .cnot c t]

def rktUp (a d c t : Wire n) : List (Step n) :=
  [.cnot c t, .unand a d t, .cnot c a, .cnot a d]

def rktRipple : (k : ℕ) → QRegister (k + 2) n → QRegister (k + 2) n →
    Wire n → QRegister (k + 1) n → rktParts n
  | 0, a, d, c, _ =>
    ⟨[], rktPhase (a 1) (a 0) (d 0) c, [.cnot (a 0) (d 0), .cnot c (d 0)]⟩
  | k + 1, a, d, c, t =>
    rktWrap (rktDown (a 0) (d 0) c (t 0))
      (rktRipple k (regTail a) (regTail d) (t 0) (regTail t))
      (rktUp (a 0) (d 0) c (t 0))

def rktToggle (neg : Bool) (w : Wire n) : List (Step n) :=
  if neg then [] else [.x w]

def rktKickParts (b : ℕ) (neg : Bool) (rT : QRegister (b + 1) n)
    (rS : QRegister (2 * b) n) (rCat : QRegister b n) : rktParts n :=
  match b, rT, rS, rCat with
  | 0, t, s, d => ⟨regKickSSteps 0 neg t s d, .identity, []⟩
  | 1, t, s, d => ⟨regKickSSteps 1 neg t s d, .identity, []⟩
  | k + 2, t, s, d =>
    let tg := rktToggle neg (t 0)
    let fan := xorSteps (some (t 0)) (k + 2) (regTail t) (fun _ ↦ 1)
    rktWrap (tg ++ fan) (rktRipple k (regTail t) d (t 0) (s.slice 0 (k + 1) (by omega)))
      (fan ++ tg)

/-- The step language in Arcsin has no standalone Z or CZ. Keep the middle
Clifford circuit explicit between two ordinary Arcsin step lists. -/
def regKickTSteps (b : ℕ) (neg : Bool) (rT : QRegister (b + 1) n)
    (rS : QRegister (2 * b) n) (rCat : QRegister b n) :
    List (Sum (List (Step n)) (Circuit n)) :=
  let p := rktKickParts b neg rT rS rCat
  [.inl p.pre, .inr p.diag, .inl p.post]

noncomputable def rktCompile {Var : Type} (v : Var) :
    List (Sum (List (Step n)) (Circuit n)) → DynamicCircuit Var n
  | [] => .circuit .identity
  | .inl ss :: tail => .seq (compileList v ss) (rktCompile v tail)
  | .inr c :: tail => .seq (.circuit c) (rktCompile v tail)

noncomputable def regKickTProgram {Var : Type} (v : Var) (b : ℕ) (neg : Bool)
    (rT : QRegister (b + 1) n) (rS : QRegister (2 * b) n) (rCat : QRegister b n) :
    DynamicCircuit Var n :=
  rktCompile v (regKickTSteps b neg rT rS rCat)

abbrev rktAnds (ss : List (Step n)) := (ss.map Step.andCount).sum

theorem rktRippleCount (k : ℕ) (a d : QRegister (k + 2) n) (c : Wire n)
    (t : QRegister (k + 1) n) :
    let p := rktRipple k a d c t
    rktAnds p.pre + rktAnds p.post = k ∧ p.diag.count .T = 0 ∧ p.diag.count .TOFF = 0 := by
  induction k generalizing c with
  | zero =>
    simp [rktRipple, rktPhase, rktAnds, Step.andCount, count_T_fixupCZ, count_TOFF_fixupCZ]
  | succ k ih =>
    obtain ⟨hs, ht, hf⟩ := ih (regTail a) (regTail d) (t 0) (regTail t)
    refine ⟨?_, ht, hf⟩
    change rktAnds (rktDown (a 0) (d 0) c (t 0) ++ _) +
        rktAnds (_ ++ rktUp (a 0) (d 0) c (t 0)) = k + 1
    simp only [rktAnds, List.map_append, List.sum_append] at hs ⊢
    have down : rktAnds (rktDown (a 0) (d 0) c (t 0)) = 1 := rfl
    have up : rktAnds (rktUp (a 0) (d 0) c (t 0)) = 0 := rfl
    dsimp only [rktAnds] at down up
    omega

theorem rktPartsCount (b : ℕ) (neg : Bool) (t : QRegister (b + 1) n)
    (s : QRegister (2 * b) n) (d : QRegister b n) :
    let p := rktKickParts b neg t s d
    rktAnds p.pre + rktAnds p.post = b - 2 ∧ p.diag.count .T = 0 ∧ p.diag.count .TOFF = 0 := by
  match b, t, s, d with
  | 0, t, s, d => exact ⟨rfl, rfl, rfl⟩
  | 1, t, s, d =>
    cases neg <;> exact ⟨rfl, rfl, rfl⟩
  | k + 2, t, s, d =>
    have h := rktRippleCount k (regTail t) d (t 0) (s.slice 0 (k + 1) (by omega))
    have hz : ((rktToggle neg (t 0)).map Step.andCount).sum = 0 := by cases neg <;> rfl
    simpa only [rktKickParts, rktWrap, rktAnds, List.map_append, List.sum_append, hz,
      andCount_xorSteps, zero_add, add_zero, Nat.add_sub_cancel] using h

theorem regKickT_count {Var : Type} (v : Var) (b : ℕ) (neg : Bool)
    (rT : QRegister (b + 1) n) (rS : QRegister (2 * b) n) (rCat : QRegister b n) :
    (regKickTProgram v b neg rT rS rCat).count PrimitiveGate.TOFF = 0 ∧
      (regKickTProgram v b neg rT rS rCat).count PrimitiveGate.T ≤ 4 * (b - 2) := by
  obtain ⟨hs, ht, hf⟩ := rktPartsCount b neg rT rS rCat
  have hp := count_T_compileList v (rktKickParts b neg rT rS rCat).pre
  have hq := count_T_compileList v (rktKickParts b neg rT rS rCat).post
  have hp' := count_TOFF_compileList v (rktKickParts b neg rT rS rCat).pre
  have hq' := count_TOFF_compileList v (rktKickParts b neg rT rS rCat).post
  dsimp only [rktAnds] at hs ht hf
  constructor
  · simp only [regKickTProgram, regKickTSteps, rktCompile, DynamicCircuit.count, Circuit.count,
      hp', hq', hf]
  · simp only [regKickTProgram, regKickTSteps, rktCompile, DynamicCircuit.count, Circuit.count,
      ht]
    omega

/-! Compare the old and new circuits only on differences of top-bit kets.
The classical runs in the premise are for the original S schedule. -/

def rktRoute (p : rktParts n) (ss : List (Step n)) (w : Wire n) : Prop :=
  ∀ (β γ₀ γ₁ : BitAssignment n),
    runList ss (update β w 0) = some γ₀ → runList ss (update β w 1) = some γ₁ →
    ∃ u₀ u₁ v₀ v₁ : BitAssignment n,
      runList p.pre (update β w 0) = some u₀ ∧ runList p.pre (update β w 1) = some u₁ ∧
      runList p.post v₀ = some γ₀ ∧ runList p.post v₁ = some γ₁ ∧
      p.diag.eval.1 *ᵥ (ket u₀ - ket u₁) = ket v₀ - ket v₁

theorem rktRunUpdate (ss : List (Step n)) (w : Wire n) (h : ∀ s ∈ ss, s.Avoids w)
    (β : BitAssignment n) (i : ZMod 2) :
    runList ss (update β w i) = (runList ss β).map (fun γ ↦ update γ w i) := by
  have hw (γ : BitAssignment n) : writeReg γ (QRegister.singleton w) (fun _ ↦ i) =
      update γ w i := by
    rw [writeReg_eq_update _ _ _ 0 (fun j e ↦ absurd (Subsingleton.elim j 0) e)] <;> rfl
  simpa only [hw] using runList_writeReg_of_avoids ss (QRegister.singleton w)
    (fun s hs j ↦ by simpa only [QRegister.singleton_apply] using h s hs) β (fun _ ↦ i)

theorem rktRouteWrap {p : rktParts n} {ss : List (Step n)} {w : Wire n} (h : rktRoute p ss w)
    (P Q : List (Step n)) (avoid : ∀ s ∈ P, s.Avoids w) :
    rktRoute (rktWrap P p Q) (P ++ ss ++ Q) w := by
  intro β γ₀ γ₁ h₀ h₁
  rw [List.append_assoc, runList_append, rktRunUpdate P w avoid] at h₀ h₁
  cases e : runList P β with
  | none => simp [e] at h₀
  | some δ =>
    simp only [e, Option.map_some, Option.bind_some, runList_append, Option.bind_eq_some_iff] at h₀ h₁
    obtain ⟨η₀, m₀, q₀⟩ := h₀
    obtain ⟨η₁, m₁, q₁⟩ := h₁
    obtain ⟨u₀, u₁, v₀, v₁, a, b, c, d, f⟩ := h δ η₀ η₁ m₀ m₁
    exact ⟨u₀, u₁, v₀, v₁, by simp [rktWrap, runList_append, rktRunUpdate P w avoid, e, a],
      by simp [rktWrap, runList_append, rktRunUpdate P w avoid, e, b],
      by simp [rktWrap, runList_append, c, q₀], by simp [rktWrap, runList_append, d, q₁], f⟩

theorem rktMajority (a d c : ZMod 2) : (a + c) * (d + c) + c = a*d + a*c + d*c := by
  revert a d c
  decide

def rktFlip (hi a d c : ZMod 2) := hi + a*d + a*c + d*c

theorem rktPhaseKet (hi a d c : Wire n) (had : a ≠ d) (hac : a ≠ c) (hdc : d ≠ c)
    (β : BitAssignment n) : (rktPhase hi a d c).eval.1 *ᵥ ket β =
      bitSign (rktFlip (β hi) (β a) (β d) (β c)) • ket β := by
  simp only [rktPhase, rktFlip, eval_seq_mulVec, ket_Z, fixupCZ_mulVec_ket a d had,
    fixupCZ_mulVec_ket a c hac, fixupCZ_mulVec_ket d c hdc, Matrix.mulVec_smul,
    smul_smul, bitSign_add, mul_assoc]

theorem rktTwoBits (a A d D c : ZMod 2) (j : Fin 2) :
    ((((a.val + 2*A.val + (d.val + 2*D.val) + c.val) % 4 / 2 ^ j.val % 2 : ℕ) : ZMod 2)) =
      if j = 0 then d + a + c else D + rktFlip A a d c := by
  revert a A d D c j
  decide

/-- For a successful *reference* run, flipping the top bit classically before
the two low CNOTs gives its output. This flip is used only in the proof. -/
theorem rktLeafColumn (a d : QRegister 2 n) (t : QRegister 1 n) (c : Wire n)
    (had : a.DisjointWires d) (hat : a.DisjointWires t) (hdt : d.DisjointWires t)
    (hcA : c ∉ Set.range a.wires) (hcD : c ∉ Set.range d.wires) (hcT : c ∉ Set.range t.wires)
    (ρ γ : BitAssignment n) (hr : runList (rippleSteps 1 a d c t) ρ = some γ) :
    runList [.cnot (a 0) (d 0), .cnot c (d 0)]
      (update ρ (d 1) (ρ (d 1) + rktFlip (ρ (a 1)) (ρ (a 0)) (ρ (d 0)) (ρ c))) = some γ := by
  have ca (i : Fin 2) : c ≠ a i := fun e ↦ hcA ⟨i, e.symm⟩
  have cd (i : Fin 2) : c ≠ d i := fun e ↦ hcD ⟨i, e.symm⟩
  have tclean : ρ (t 0) = 0 := by
    by_contra e
    simp [rippleSteps, runList, Step.run, ca 0, cd 0, had.ne 0 0, hat.ne 0 0, hdt.ne 0 0,
      (had.ne 0 0).symm, (hat.ne 0 0).symm, (hdt.ne 0 0).symm, e] at hr
  have hs := runList_rippleSteps 1 a d c t had hat hdt hcA hcD hcT ρ
    (fun i ↦ by simpa only [Fin.fin_one_eq_zero i] using tclean)
  rw [hr, Option.some.injEq] at hs
  have dd : d 0 ≠ d 1 := fun e ↦ (by decide : (0 : Fin 2) ≠ 1) (d.wires.injective e)
  rw [hs]
  simp only [runList_cons, runList_nil, Step.run, if_pos (had.ne 0 0), if_pos (cd 0),
    Option.bind_some, update_self, update_of_ne dd, update_of_ne (had.ne 0 1),
    update_of_ne (cd 0), update_of_ne (cd 1), update_idem, Option.some.injEq]
  have bits (j : Fin 2) := rktTwoBits (ρ (a 0)) (ρ (a 1)) (ρ (d 0)) (ρ (d 1)) (ρ c) j
  funext w
  by_cases hw : w ∈ Set.range d.wires
  · obtain ⟨j, rfl⟩ := hw
    rw [writeReg_apply_reg, basisBits_mk_apply, localIdx_val, localIdx_val, Fin.sum_univ_two,
      Fin.sum_univ_two]
    fin_cases j
    · simpa [dd, dd.symm, Nat.mul_comm] using (bits 0).symm
    · simpa [dd, dd.symm, Nat.mul_comm] using (bits 1).symm
  · have h0 : w ≠ d 0 := fun e ↦ hw ⟨0, e.symm⟩
    have h1 : w ≠ d 1 := fun e ↦ hw ⟨1, e.symm⟩
    rw [writeReg_apply_of_not_mem _ _ _ _ hw, update_of_ne h0, update_of_ne h1]

theorem rktLeafRoute (a d : QRegister 2 n) (t : QRegister 1 n) (c : Wire n)
    (had : a.DisjointWires d) (hat : a.DisjointWires t) (hdt : d.DisjointWires t)
    (hcA : c ∉ Set.range a.wires) (hcD : c ∉ Set.range d.wires) (hcT : c ∉ Set.range t.wires) :
    rktRoute (rktRipple 0 a d c t) (rippleSteps 1 a d c t) (d 1) := by
  intro β γ₀ γ₁ h₀ h₁
  let f := rktFlip (β (a 1)) (β (a 0)) (β (d 0)) (β c)
  have dd : d 0 ≠ d 1 := fun e ↦ (by decide : (0 : Fin 2) ≠ 1) (d.wires.injective e)
  have ca : a 0 ≠ c := fun e ↦ hcA ⟨0, e⟩
  have cd : d 0 ≠ c := fun e ↦ hcD ⟨0, e⟩
  have ch : c ≠ d 1 := fun e ↦ hcD ⟨1, e.symm⟩
  have phase (i : ZMod 2) :
      (rktPhase (a 1) (a 0) (d 0) c).eval.1 *ᵥ ket (update β (d 1) i) =
        bitSign f • ket (update β (d 1) i) := by
    simpa only [f, update_of_ne (had.ne 1 1), update_of_ne (had.ne 0 1),
      update_of_ne dd, update_of_ne ch] using
      rktPhaseKet (a 1) (a 0) (d 0) c (had.ne 0 0) ca cd (update β (d 1) i)
  have cols := rktLeafColumn a d t c had hat hdt hcA hcD hcT
  refine ⟨_, _, update β (d 1) (0 + f), update β (d 1) (1 + f), rfl, rfl, ?_, ?_, ?_⟩
  · simpa only [rktRipple, f, update_of_ne (had.ne 1 1), update_of_ne (had.ne 0 1),
      update_of_ne dd, update_of_ne ch, update_self, update_idem] using cols _ _ h₀
  · simpa only [rktRipple, f, update_of_ne (had.ne 1 1), update_of_ne (had.ne 0 1),
      update_of_ne dd, update_of_ne ch, update_self, update_idem] using cols _ _ h₁
  · change (rktPhase _ _ _ _).eval.1 *ᵥ (_ - _) = _
    rw [Matrix.mulVec_sub, phase, phase]
    rcases bit_cases f with e | e
    · simp [e, bitSign]
    · simp [e, bitSign, one_add_one_zmod2] <;> abel

theorem rktRippleRoute (k : ℕ) (a d : QRegister (k + 2) n) (c : Wire n)
    (t : QRegister (k + 1) n) (had : a.DisjointWires d) (hat : a.DisjointWires t)
    (hdt : d.DisjointWires t) (hcA : c ∉ Set.range a.wires) (hcD : c ∉ Set.range d.wires)
    (hcT : c ∉ Set.range t.wires) :
    rktRoute (rktRipple k a d c t) (rippleSteps (k + 1) a d c t) (d (Fin.last (k + 1))) := by
  induction k generalizing c with
  | zero => exact rktLeafRoute a d t c had hat hdt hcA hcD hcT
  | succ k ih =>
    have inner := ih (regTail a) (regTail d) (t 0) (regTail t)
      ((had.compose_left _).compose_right _) ((hat.compose_left _).compose_right _)
      ((hdt.compose_left _).compose_right _)
      (not_mem_regTail (not_mem_of_disjoint (QRegister.disjoint_comm.mp hat) 0))
      (not_mem_regTail (not_mem_of_disjoint (QRegister.disjoint_comm.mp hdt) 0))
      (zero_not_mem_regTail t)
    rw [regTail_apply] at inner
    let j := Fin.last (k + 2)
    have hd : d 0 ≠ d j := fun e ↦ by have v := congrArg Fin.val (d.wires.injective e); simp [j] at v
    have hc : c ≠ d j := fun e ↦ hcD ⟨j, e.symm⟩
    have ha := had.ne 0 j
    have ht := (hdt.ne j 0).symm
    refine rktRouteWrap inner (rktDown (a 0) (d 0) c (t 0)) (rktUp (a 0) (d 0) c (t 0)) ?_
    intro s hs
    simp only [rktDown, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl
    · exact ⟨hc, ha⟩
    · exact ⟨hc, hd⟩
    · exact ⟨ha, hd, ht⟩
    · exact ⟨hc, ht⟩

theorem rktFanAvoid (k : ℕ) (a : QRegister k n) (u w : Wire n)
    (hu : u ≠ w) (ha : ∀ i, a i ≠ w) :
    ∀ s ∈ xorSteps (some u) k a (fun _ ↦ 1), s.Avoids w := by
  induction k with
  | zero => simp [xorSteps]
  | succ k ih =>
    intro s hs
    have htail := ih (regTail a) (fun i ↦ by rw [regTail_apply]; exact ha i.succ)
    have e : xorSteps (some u) (k + 1) a (fun _ ↦ 1) =
        ctrlFlip (some u) (a 0) :: xorSteps (some u) k (regTail a) (fun _ ↦ 1) := by
      simp [xorSteps]
    rw [e, List.mem_cons] at hs
    rcases hs with rfl | hs
    · exact ⟨hu, ha 0⟩
    · exact htail s hs

theorem rktKickRoute (k : ℕ) (neg : Bool) (t : QRegister (k + 2 + 1) n)
    (s : QRegister (2 * (k + 2)) n) (d : QRegister (k + 2) n)
    (hTD : t.DisjointWires d) (hTS : t.DisjointWires s) (hSD : s.DisjointWires d) :
    rktRoute (rktKickParts (k + 2) neg t s d) (regKickSSteps (k + 2) neg t s d)
      (d (Fin.last (k + 1))) := by
  let a := regTail t
  let j := Fin.last (k + 1)
  let C := s.slice 0 (k + 1) (by omega)
  have hAD := rksDisj_regTail_left hTD
  have hTC : t.DisjointWires C := QRegister.disjoint_comm.mp
    (rkDisj_slice_left (QRegister.disjoint_comm.mp hTS) 0 (k + 1) (by omega))
  have hCD := rkDisj_slice_left hSD 0 (k + 1) (by omega)
  have inner := rktRippleRoute k a d (t 0) C hAD (rksDisj_regTail_left hTC)
    (QRegister.disjoint_comm.mp hCD) (zero_not_mem_regTail t) (not_mem_of_disjoint hTD 0)
    (not_mem_of_disjoint hTC 0)
  let fan := xorSteps (some (t 0)) (k + 2) a (fun _ ↦ 1)
  let tg := rktToggle neg (t 0)
  have avoid : ∀ z ∈ tg ++ fan, z.Avoids (d j) := by
    intro z hz
    rcases List.mem_append.mp hz with h | h
    · cases neg <;> simp [tg, rktToggle] at h
      subst z
      exact hTD.ne 0 j
    · exact rktFanAvoid _ a _ _ (hTD.ne 0 j) (fun i ↦ hAD.ne i j) z h
  simpa only [regKickSSteps, rktKickParts, tg, fan, a, C, rktToggle, List.append_assoc] using
    rktRouteWrap inner (tg ++ fan) (fan ++ tg) avoid

theorem rktRouteKraus {Var : Type} [DecidableEq Var] [NeZero (2 ^ n)] (v : Var)
    (p : rktParts n) (ss : List (Step n)) (w : Wire n) (hr : rktRoute p ss w) :
    ∃ R, LowerKraus (rktCompile v [.inl p.pre, .inr p.diag, .inl p.post]).compile R ∧
      ∀ β γ₀ γ₁, runList ss (update β w 0) = some γ₀ → runList ss (update β w 1) = some γ₁ →
        R *ᵥ (ket (update β w 0) - ket (update β w 1)) = ket γ₀ - ket γ₁ := by
  obtain ⟨A, hA, ha, _⟩ := exists_lowerKraus_compileList v p.pre
  obtain ⟨B, hB, hb, _⟩ := exists_lowerKraus_compileList v p.post
  refine ⟨_, hA.qSeq ((lowerKraus_circuit p.diag).qSeq (hB.qSeq lowerKraus_skip)), ?_⟩
  intro β γ₀ γ₁ e₀ e₁
  obtain ⟨u₀, u₁, v₀, v₁, p₀, p₁, q₀, q₁, he⟩ := hr β γ₀ γ₁ e₀ e₁
  simp only [← Matrix.mulVec_mulVec, Matrix.one_mulVec]
  rw [Matrix.mulVec_sub A, ha _ _ p₀, ha _ _ p₁, he, Matrix.mulVec_sub B, hb _ _ q₀, hb _ _ q₁]

abbrev rktIndex (k : ℕ) (x : Fin (2 ^ k)) (i : Fin (2 ^ 1)) :=
  (rcSplit k 1).symm (x, i)

theorem rktIndexLo (k : ℕ) (x : Fin (2 ^ k)) (i : Fin (2 ^ 1)) :
    bdLo (rktIndex k x i) = x :=
  congrArg Prod.fst ((rcSplit k 1).apply_symm_apply (x, i))

theorem rktIndexHi (k : ℕ) (x : Fin (2 ^ k)) (i : Fin (2 ^ 1)) :
    bdHi (rktIndex k x i) = i :=
  congrArg Prod.snd ((rcSplit k 1).apply_symm_apply (x, i))

theorem rktHighPhase (k : ℕ) (x : Fin (2 ^ k)) :
    phaseGradientState (k + 1) (rktIndex k x 1) = -phaseGradientState (k + 1) (rktIndex k x 0) := by
  have h := phaseGradient_shift (k + 1) (rktIndex k x 0) (rktIndex k x 1) (2 ^ k) (by
    change x.val + 2^k * 1 = (x.val + 2^k * 0 + 2^k) % 2^(k+1)
    have hx := x.isLt
    rw [pow_succ, Nat.mod_eq_of_lt (by omega)] <;> omega)
  have ep : Complex.exp (2 * Real.pi * Complex.I * ((2 ^ k : ℕ) : ℂ) / 2^(k+1)) = -1 := by
    push_cast
    rw [pow_succ]
    have hp : (2 : ℂ)^k ≠ 0 := pow_ne_zero _ two_ne_zero
    have he : 2 * (Real.pi : ℂ) * Complex.I * 2^k / (2^k * 2) = Real.pi * Complex.I := by
      field_simp <;> ring
    rw [he, Complex.exp_pi_mul_I]
  rw [h, ep]
  simp

theorem rktSplitSum (k : ℕ) (F : Fin (2 ^ (k+1)) → Fin (2 ^ n) → ℂ) :
    ∑ y, phaseGradientState (k+1) y • F y =
      ∑ x : Fin (2^k), phaseGradientState (k+1) (rktIndex k x 0) •
        (F (rktIndex k x 0) - F (rktIndex k x 1)) := by
  rw [← Equiv.sum_comp (rcSplit k 1).symm (fun y ↦ phaseGradientState (k+1) y • F y),
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  change (∑ i : Fin 2, phaseGradientState (k+1) (rktIndex k x i) • F (rktIndex k x i)) = _
  rw [Fin.sum_univ_two, rktHighPhase, neg_smul, smul_sub, sub_eq_add_neg]

theorem rktWriteIndex (k : ℕ) (d : QRegister (k + 1) n) (β : BitAssignment n)
    (x : Fin (2 ^ k)) (i : Fin (2^1)) :
    writeReg β d (basisBits _ (rktIndex k x i)) =
      update (writeReg β d (basisBits _ (rktIndex k x 0))) (d (Fin.last k)) (basisBits 1 i 0) := by
  let ρ := writeReg β d (basisBits _ (rktIndex k x 0))
  have hi : Fin.last k = Fin.natAdd k (0 : Fin 1) := Fin.ext (by simp)
  have ht : basisBits (k+1) (rktIndex k x i) (Fin.last k) = basisBits 1 i 0 := by
    rw [hi, rcBits_hi, rktIndexHi]
  calc writeReg β d (basisBits _ (rktIndex k x i)) =
      writeReg ρ d (basisBits _ (rktIndex k x i)) := (writeReg_writeReg _ _ _ _).symm
    _ = _ := by
      rw [← ht]
      apply writeReg_eq_update
      intro j hj
      have hk : j.val < k := by
        have h := j.isLt
        have hn : j.val ≠ k := fun e ↦ hj (Fin.ext e)
        omega
      let l : Fin k := ⟨j.val, hk⟩
      have ej : j = Fin.castAdd 1 l := Fin.ext rfl
      rw [ej]
      simp only [ρ, writeReg_apply_reg, rcBits_lo, rktIndexLo]

/-- The same Fourier sum as in the reference kick, after treating each top-bit pair together. -/
theorem rktFourierSum {w b : ℕ} (rT : QRegister w n) (rCat : QRegister b n)
    (hCT : rCat.DisjointWires rT) (β : BitAssignment n) (f : Fin (2 ^ w) → ℕ) :
    ∑ y : Fin (2^b), phaseGradientState b y • ket (writeReg β rCat (basisBits b
        ⟨(y.val + f (localIdx rT β)) % 2^b, Nat.mod_lt _ (by positivity)⟩)) =
      (rT.embedUnitary (phaseUnitary w b f)).1 *ᵥ catalystKet rCat β := by
  set t := localIdx rT β with ht
  have hE : ∀ γ : BitAssignment n, (rT.embedUnitary (phaseUnitary w b f)).1 *ᵥ ket γ =
      Complex.exp (2 * Real.pi * Complex.I * (f (localIdx rT γ) : ℂ) / 2 ^ b) • ket γ := by
    intro γ
    rw [QRegister.embedUnitary_val, embedMatrix_mulVec_ket, phaseUnitary_val,
      Finset.sum_eq_single (localIdx rT γ)]
    · simp only [Matrix.diagonal_apply_eq, writeReg_localIdx_self]
    · intro l _ hl
      rw [Matrix.diagonal_apply_ne _ hl, zero_smul]
    · intro h
      exact absurd (Finset.mem_univ _) h
  set e := Complex.exp (2 * Real.pi * Complex.I * (f t : ℂ) / 2 ^ b) with he
  have hR2 : (rT.embedUnitary (phaseUnitary w b f)).1 *ᵥ catalystKet rCat β =
      ∑ y : Fin (2 ^ b), phaseGradientState b y • (e • ket (writeReg β rCat (basisBits b y))) := by
    unfold catalystKet
    rw [Matrix.mulVec_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [Matrix.mulVec_smul, hE, localIdx_writeReg_of_disjoint β rCat rT hCT]
  rw [hR2]
  set c : Fin (2 ^ b) := ⟨f t % 2 ^ b, Nat.mod_lt _ (by positivity)⟩ with hc
  have hFin : ∀ y : Fin (2 ^ b),
      (⟨((y : ℕ) + f t) % 2 ^ b, Nat.mod_lt _ (by positivity)⟩ : Fin (2 ^ b)) = y + c := by
    intro y
    apply Fin.ext
    rw [Fin.val_add]
    simp only [hc]
    exact (Nat.add_mod_mod _ _ _).symm
  calc ∑ y : Fin (2 ^ b), phaseGradientState b y •
        ket (writeReg β rCat (basisBits b
          ⟨((y : ℕ) + f t) % 2 ^ b, Nat.mod_lt _ (by positivity)⟩))
      = ∑ y : Fin (2 ^ b), (e * phaseGradientState b (y + c)) •
          ket (writeReg β rCat (basisBits b (y + c))) := by
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        rw [hFin y, phaseGradient_shift b y (y + c) (f t)
          (by rw [← hFin y])]
    _ = ∑ z : Fin (2 ^ b), (e * phaseGradientState b z) •
          ket (writeReg β rCat (basisBits b z)) :=
        Equiv.sum_comp (Equiv.addRight c)
          (fun z ↦ (e * phaseGradientState b z) • ket (writeReg β rCat (basisBits b z)))
    _ = _ := by
        refine Finset.sum_congr rfl fun z _ ↦ ?_
        rw [smul_smul, mul_comm]

theorem regKickT_catKet {Var : Type} [DecidableEq Var] [NeZero (2 ^ n)] (v : Var) (b : ℕ)
    (hb : 2 ≤ b) (neg : Bool) (rT : QRegister (b + 1) n) (rS : QRegister (2 * b) n)
    (rCat : QRegister b n) (hsc : rS.DisjointWires rCat)
    (hdisj : rT.DisjointWires (rS.concat rCat hsc)) :
    CatKet rT rS rCat hsc (regKickTProgram v b neg rT rS rCat).compile
      (phaseUnitary (b + 1) b (signedKickF b neg)) := by
  obtain ⟨k, rfl⟩ : ∃ k, b = k + 2 := ⟨b-2, by omega⟩
  obtain ⟨hTC, hTS⟩ := disjoint_cat rT rS rCat hsc hdisj
  obtain ⟨R, hR, hpair⟩ := rktRouteKraus v _ _ _ (rktKickRoute k neg rT rS rCat hTC hTS hsc)
  refine ⟨R, hR, fun β hβ ↦ ?_⟩
  let f := signedKickF (k + 2) neg
  let input (y : Fin (2^(k+2))) := writeReg β rCat (basisBits _ y)
  let output (y : Fin (2^(k+2))) := writeReg β rCat (basisBits (k+2)
    ⟨(y.val + f (localIdx rT β)) % 2^(k+2), Nat.mod_lt _ (by positivity)⟩)
  have refRun (y) : runList (regKickSSteps (k+2) neg rT rS rCat) (input y) = some (output y) := by
    have hs : localIdx rS (input y) = 0 := by
      show localIdx rS (writeReg β rCat (basisBits _ y)) = 0
      rw [localIdx_writeReg_of_disjoint _ _ _ (QRegister.disjoint_comm.mp hsc)]
      exact (localIdx_concat_zero rS rCat hsc β hβ).1
    have hr := rksRun (k+1) neg rT rS rCat hTC hTS hsc (input y)
      (eq_zero_of_localIdx_eq_zero _ _ hs)
    simpa only [input, output, f, localIdx_writeReg, basisBitsEquiv_symm_basisBits,
      localIdx_writeReg_of_disjoint β rCat rT (QRegister.disjoint_comm.mp hTC),
      writeReg_writeReg] using hr
  rw [← rktFourierSum rT rCat (QRegister.disjoint_comm.mp hTC) β f]
  change R *ᵥ (∑ y, phaseGradientState (k+2) y • ket (input y)) =
    ∑ y, phaseGradientState (k+2) y • ket (output y)
  rw [rktSplitSum (k+1) (fun y ↦ ket (input y)), rktSplitSum (k+1) (fun y ↦ ket (output y)),
    Matrix.mulVec_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Matrix.mulVec_smul]
  congr 1
  let y₀ := rktIndex (k+1) x 0
  let y₁ := rktIndex (k+1) x 1
  have b0 : basisBits 1 0 0 = 0 := by rw [basisBits_eq_div_mod]; decide
  have b1 : basisBits 1 1 0 = 1 := by rw [basisBits_eq_div_mod]; decide
  have h₀ : update (input y₀) (rCat (Fin.last (k+1))) 0 = input y₀ := by
    have e := (rktWriteIndex (k+1) rCat β x 0).symm
    rw [b0] at e
    exact e
  have h₁ : update (input y₀) (rCat (Fin.last (k+1))) 1 = input y₁ := by
    have e := (rktWriteIndex (k+1) rCat β x 1).symm
    rw [b1] at e
    exact e
  have key := hpair (input y₀) (output y₀) (output y₁)
    ((congrArg (runList (regKickSSteps (k+2) neg rT rS rCat)) h₀).trans (refRun y₀))
    ((congrArg (runList (regKickSSteps (k+2) neg rT rS rCat)) h₁).trans (refRun y₁))
  rw [h₀, h₁] at key
  exact key

/-- One Givens plane on `r2` whose angle is read from the word `rW`, with signed kicks. -/
noncomputable def regPlaneTProgram {Var : Type} (v : Var) (b : ℕ) (inv : Bool)
    (r2 : QRegister 2 n) (rW : QRegister b n) (h2W : r2.DisjointWires rW)
    (rS : QRegister (2 * b) n) (rCat : QRegister b n) : DynamicCircuit Var n :=
  .seq (.circuit (planeClifford.onRegister r2))
    (.seq (regKickTProgram v b (!inv) ((r2.concat rW h2W).compose (kickSel b 0)) rS rCat)
      (.seq (regKickTProgram v b inv ((r2.concat rW h2W).compose (kickSel b 1)) rS rCat)
        (.circuit (planeClifford.inverse.onRegister r2))))

theorem regPlaneT_catKet {Var : Type} [DecidableEq Var] [NeZero (2 ^ n)] (v : Var) (b : ℕ)
    (hb : 2 ≤ b) (inv : Bool) (r2 : QRegister 2 n) (rW : QRegister b n)
    (h2W : r2.DisjointWires rW) (rS : QRegister (2 * b) n) (rCat : QRegister b n)
    (hsc : rS.DisjointWires rCat) (hdisj : (r2.concat rW h2W).DisjointWires (rS.concat rCat hsc)) :
    CatKet (r2.concat rW h2W) rS rCat hsc (regPlaneTProgram v b inv r2 rW h2W rS rCat).compile
      (blockDiag fun a ↦ givensPlaneUnitary (regPlaneAngle b inv a)) := by
  have hc : ∀ c : Circuit 2, CatKet (r2.concat rW h2W) rS rCat hsc
      ((c.onRegister r2).compile (Var := Var)) (blockDiag fun _ : Fin (2 ^ b) ↦ c.eval) := by
    intro c
    have h0 : CatKet ((r2.concat rW h2W).compose (QRegister.block 0 2 (by omega))) rS rCat hsc
        ((c.onRegister r2).compile (Var := Var)) c.eval := by
      rw [rcConcat_lo]
      exact CatKet.circuit r2 rS rCat hsc c
    rw [blockDiag_const]
    exact CatKet.compose _ h0
  have hp : ∀ (i : Fin 2) (neg : Bool), CatKet (r2.concat rW h2W) rS rCat hsc
      (regKickTProgram v b neg ((r2.concat rW h2W).compose (kickSel b i)) rS rCat).compile
      (blockDiag (k := 2) (j := b) fun a ↦ (QRegister.singleton (n := 2) i).embedUnitary
        (phaseUnitary 1 b (fun t ↦ rcsG b neg t.val a.val))) := by
    intro i neg
    rw [← rcsKick b neg i]
    exact CatKet.compose (outer := r2.concat rW h2W) (kickSel b i)
      (regKickT_catKet v b hb neg ((r2.concat rW h2W).compose (kickSel b i)) rS rCat hsc
        (hdisj.compose_left _))
  have h := CatKet.seq hdisj (hc planeClifford) (CatKet.seq hdisj (hp 0 (!inv))
    (CatKet.seq hdisj (hp 1 inv) (hc planeClifford.inverse)))
  simp only [blockDiag_mul, rcsBlock] at h
  exact h

theorem regPlaneT_count {Var : Type} (v : Var) (b : ℕ) (inv : Bool) (r2 : QRegister 2 n)
    (rW : QRegister b n) (h2W : r2.DisjointWires rW) (rS : QRegister (2 * b) n)
    (rCat : QRegister b n) :
    (regPlaneTProgram v b inv r2 rW h2W rS rCat).count PrimitiveGate.TOFF = 0 ∧
      (regPlaneTProgram v b inv r2 rW h2W rS rCat).count PrimitiveGate.T ≤ 8 * (b - 2) := by
  obtain ⟨a0, a1⟩ := regKickT_count v b (!inv) ((r2.concat rW h2W).compose (kickSel b 0)) rS rCat
  obtain ⟨c0, c1⟩ := regKickT_count v b inv ((r2.concat rW h2W).compose (kickSel b 1)) rS rCat
  have iT : planeClifford.inverse.count PrimitiveGate.T = 0 := by
    rw [Circuit.count_inverse_of_ne _ (by simp) (by simp)]
    exact planeClifford_count_T
  have iTOFF : planeClifford.inverse.count PrimitiveGate.TOFF = 0 := by
    rw [Circuit.count_inverse_of_ne _ (by simp) (by simp)]
    exact planeClifford_count_TOFF
  unfold regPlaneTProgram
  simp only [DynamicCircuit.count, Circuit.count_onRegister, iT, iTOFF, planeClifford_count_T,
    planeClifford_count_TOFF, a0, c0]
  exact ⟨trivial, by omega⟩

/-! ## The two cascade orders -/

/-- Planes `m − 1` down to `0`, angles from the words of `rA`, signed kicks. -/
noncomputable def regCascadeTProgram {Var : Type} (v : Var) (b : ℕ) {N : ℕ}
    (rT : QRegister N n) (rA : QRegister (N * b) n) (hTA : rT.DisjointWires rA)
    (rS : QRegister (2 * b) n) (rCat : QRegister b n) : (m : ℕ) → m < N → DynamicCircuit Var n
  | 0, _ => .circuit .identity
  | m + 1, hm =>
      .seq (regPlaneTProgram v b false (rT.compose (pairAdj N m hm)) (angleWord b m rA (by omega))
          (rcDisj rT rA hTA m hm) rS rCat)
        (regCascadeTProgram v b rT rA hTA rS rCat m (by omega))

/-- Inverse planes `0` up to `m − 1`, angles from the words of `rA`, signed kicks. -/
noncomputable def regCascadeInvTProgram {Var : Type} (v : Var) (b : ℕ) {N : ℕ}
    (rT : QRegister N n) (rA : QRegister (N * b) n) (hTA : rT.DisjointWires rA)
    (rS : QRegister (2 * b) n) (rCat : QRegister b n) : (m : ℕ) → m < N → DynamicCircuit Var n
  | 0, _ => .circuit .identity
  | m + 1, hm =>
      .seq (regCascadeInvTProgram v b rT rA hTA rS rCat m (by omega))
        (regPlaneTProgram v b true (rT.compose (pairAdj N m hm)) (angleWord b m rA (by omega))
          (rcDisj rT rA hTA m hm) rS rCat)

theorem rktPlaneLift {Var : Type} [DecidableEq Var] [NeZero (2 ^ n)] (v : Var) (b : ℕ)
    (hb : 2 ≤ b) (inv : Bool) {N : ℕ} (rT : QRegister N n) (rA : QRegister (N * b) n)
    (hTA : rT.DisjointWires rA) (rS : QRegister (2 * b) n) (rCat : QRegister b n)
    (hsc : rS.DisjointWires rCat) (hdisj : (rT.concat rA hTA).DisjointWires (rS.concat rCat hsc))
    (m : ℕ) (hm : m + 1 < N) (hq : m * b + b ≤ N * b) :
    CatKet (rT.concat rA hTA) rS rCat hsc
      (regPlaneTProgram v b inv (rT.compose (pairAdj N m hm)) (angleWord b m rA (by omega))
        (rcDisj rT rA hTA m hm) rS rCat).compile
      (blockDiag fun x : Fin (2 ^ (N * b)) ↦ (pairAdj N m hm).embedUnitary
        (givensPlaneUnitary (regPlaneAngle b inv ((QRegister.block (m * b) b hq).extractIndex x)))) := by
  have hd' := hdisj.compose_left (lrReg (pairAdj N m hm) (QRegister.block (m * b) b hq))
  rw [concat_compose_lrReg] at hd'
  have hp0 : CatKet ((rT.concat rA hTA).compose
      (lrReg (pairAdj N m hm) (QRegister.block (m * b) b hq))) rS rCat hsc
      (regPlaneTProgram v b inv (rT.compose (pairAdj N m hm)) (angleWord b m rA (by omega))
        (rcDisj rT rA hTA m hm) rS rCat).compile
      (blockDiag fun a ↦ givensPlaneUnitary (regPlaneAngle b inv a)) := by
    rw [concat_compose_lrReg]
    exact regPlaneT_catKet v b hb inv (rT.compose (pairAdj N m hm)) (angleWord b m rA (by omega))
      (rcDisj rT rA hTA m hm) rS rCat hsc hd'
  have hp := CatKet.compose (outer := rT.concat rA hTA)
    (lrReg (pairAdj N m hm) (QRegister.block (m * b) b hq)) hp0
  rw [embedUnitary_lrReg_blockDiag] at hp
  exact hp

theorem regCascadeT_catKet {Var : Type} [DecidableEq Var] [NeZero (2 ^ n)] (v : Var) (b : ℕ)
    (hb : 2 ≤ b) {N : ℕ} (rT : QRegister N n) (rA : QRegister (N * b) n)
    (hTA : rT.DisjointWires rA) (rS : QRegister (2 * b) n) (rCat : QRegister b n)
    (hsc : rS.DisjointWires rCat) (hdisj : (rT.concat rA hTA).DisjointWires (rS.concat rCat hsc))
    (m : ℕ) (hm : m < N) :
    CatKet (rT.concat rA hTA) rS rCat hsc
      (regCascadeTProgram v b rT rA hTA rS rCat m hm).compile
      (blockDiag fun x ↦ givensCascadePrefix N (givensLeafAngle N b (angleVec N b x)) m hm) := by
  induction m with
  | zero =>
      have h := CatKet.circuit (Var := Var) (rT.concat rA hTA) rS rCat hsc Circuit.identity
      have e : (blockDiag fun x : Fin (2 ^ (N * b)) ↦
          givensCascadePrefix N (givensLeafAngle N b (angleVec N b x)) 0 hm) =
          Circuit.identity.eval := by
        simp only [givensCascadePrefix, Circuit.eval_identity]
        exact blockDiag_one
      simp only [regCascadeTProgram, DynamicCircuit.compile_circuit]
      rw [e]
      exact h
  | succ m ih =>
      have hq : m * b + b ≤ N * b := angleWord_le N b m (by omega)
      have hp := rktPlaneLift v b hb false rT rA hTA rS rCat hsc hdisj m hm hq
      have h := CatKet.seq hdisj hp (ih (by omega))
      simp only [blockDiag_mul] at h
      have e : (fun x : Fin (2 ^ (N * b)) ↦
          givensCascadePrefix N (givensLeafAngle N b (angleVec N b x)) (m + 1) hm) =
          fun x ↦ givensCascadePrefix N (givensLeafAngle N b (angleVec N b x)) m (by omega) *
            (pairAdj N m hm).embedUnitary (givensPlaneUnitary
              (regPlaneAngle b false ((QRegister.block (m * b) b hq).extractIndex x))) := by
        funext x
        rw [rcAngle N b m (by omega) hq x]
        simp only [givensCascadePrefix, givensAdjUnitary]
      simp only [regCascadeTProgram, DynamicCircuit.compile_seq]
      rw [e]
      exact h

theorem regCascadeInvT_catKet {Var : Type} [DecidableEq Var] [NeZero (2 ^ n)] (v : Var) (b : ℕ)
    (hb : 2 ≤ b) {N : ℕ} (rT : QRegister N n) (rA : QRegister (N * b) n)
    (hTA : rT.DisjointWires rA) (rS : QRegister (2 * b) n) (rCat : QRegister b n)
    (hsc : rS.DisjointWires rCat) (hdisj : (rT.concat rA hTA).DisjointWires (rS.concat rCat hsc))
    (m : ℕ) (hm : m < N) :
    CatKet (rT.concat rA hTA) rS rCat hsc
      (regCascadeInvTProgram v b rT rA hTA rS rCat m hm).compile
      (blockDiag fun x ↦ (givensCascadePrefix N (givensLeafAngle N b (angleVec N b x)) m hm)⁻¹) := by
  induction m with
  | zero =>
      have h := CatKet.circuit (Var := Var) (rT.concat rA hTA) rS rCat hsc Circuit.identity
      have e : (blockDiag fun x : Fin (2 ^ (N * b)) ↦
          (givensCascadePrefix N (givensLeafAngle N b (angleVec N b x)) 0 hm)⁻¹) =
          Circuit.identity.eval := by
        simp only [givensCascadePrefix, inv_one, Circuit.eval_identity]
        exact blockDiag_one
      simp only [regCascadeInvTProgram, DynamicCircuit.compile_circuit]
      rw [e]
      exact h
  | succ m ih =>
      have hq : m * b + b ≤ N * b := angleWord_le N b m (by omega)
      have hp := rktPlaneLift v b hb true rT rA hTA rS rCat hsc hdisj m hm hq
      have h := CatKet.seq hdisj (ih (by omega)) hp
      simp only [blockDiag_mul] at h
      have e : (fun x : Fin (2 ^ (N * b)) ↦
          (givensCascadePrefix N (givensLeafAngle N b (angleVec N b x)) (m + 1) hm)⁻¹) =
          fun x ↦ (pairAdj N m hm).embedUnitary (givensPlaneUnitary
              (regPlaneAngle b true ((QRegister.block (m * b) b hq).extractIndex x))) *
            (givensCascadePrefix N (givensLeafAngle N b (angleVec N b x)) m (by omega))⁻¹ := by
        funext x
        rw [rcAngleInv, givensPlaneUnitary_neg, QRegister.embedUnitary_inv,
          rcAngle N b m (by omega) hq x]
        simp only [givensCascadePrefix, givensAdjUnitary, _root_.mul_inv_rev]
      simp only [regCascadeInvTProgram, DynamicCircuit.compile_seq]
      rw [e]
      exact h

theorem regCascadeT_count {Var : Type} (v : Var) (b : ℕ) {N : ℕ} (rT : QRegister N n)
    (rA : QRegister (N * b) n) (hTA : rT.DisjointWires rA) (rS : QRegister (2 * b) n)
    (rCat : QRegister b n) (m : ℕ) (hm : m < N) :
    (regCascadeTProgram v b rT rA hTA rS rCat m hm).count PrimitiveGate.TOFF = 0 ∧
      (regCascadeTProgram v b rT rA hTA rS rCat m hm).count PrimitiveGate.T ≤ 8 * m * (b - 2) := by
  induction m with
  | zero => simp [regCascadeTProgram]
  | succ m ih =>
      obtain ⟨a, c⟩ := regPlaneT_count v b false (rT.compose (pairAdj N m hm))
        (angleWord b m rA (by omega)) (rcDisj rT rA hTA m hm) rS rCat
      obtain ⟨a', c'⟩ := ih (by omega)
      simp only [regCascadeTProgram, DynamicCircuit.count]
      have e : 8 * (m + 1) * (b - 2) = 8 * m * (b - 2) + 8 * (b - 2) := by ring
      rw [e]
      exact ⟨by omega, by omega⟩

theorem regCascadeInvT_count {Var : Type} (v : Var) (b : ℕ) {N : ℕ} (rT : QRegister N n)
    (rA : QRegister (N * b) n) (hTA : rT.DisjointWires rA) (rS : QRegister (2 * b) n)
    (rCat : QRegister b n) (m : ℕ) (hm : m < N) :
    (regCascadeInvTProgram v b rT rA hTA rS rCat m hm).count PrimitiveGate.TOFF = 0 ∧
      (regCascadeInvTProgram v b rT rA hTA rS rCat m hm).count PrimitiveGate.T ≤
        8 * m * (b - 2) := by
  induction m with
  | zero => simp [regCascadeInvTProgram]
  | succ m ih =>
      obtain ⟨a, c⟩ := regPlaneT_count v b true (rT.compose (pairAdj N m hm))
        (angleWord b m rA (by omega)) (rcDisj rT rA hTA m hm) rS rCat
      obtain ⟨a', c'⟩ := ih (by omega)
      simp only [regCascadeInvTProgram, DynamicCircuit.count]
      have e : 8 * (m + 1) * (b - 2) = 8 * m * (b - 2) + 8 * (b - 2) := by ring
      rw [e]
      exact ⟨by omega, by omega⟩

end QC14.RegKickT
