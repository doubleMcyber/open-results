/-
Copyright 2026 QC14 contributors. Licensed under the Apache License, Version 2.0.
-/
module

public import THC.GivensPlane

/-!
# A phase kick driven by an angle register (QC14, E1.3a)

`notes/PHASE3.md`, section 7. The constant kick of A1 (`kickConstProgram`) adds `t · a` for a
classical `a` into the phase-gradient catalyst. E1.3 loads each SELECT row's angles into a register
with a QROM and runs one cascade whose kicks read that register. This file gives that kick.

Target register `rT` (`b + 1` wires): bit 0 is the target qubit `t`, bits `1 .. b` hold the angle word
`a` (least significant first). The kick adds `t · 2a` (or `t · (2^b − 2a)` for the negative kick)
into the catalyst `rCat` modulo `2^b`, which by `catKet_kick_compileList` (`THC/Catalytic.lean`) is
the phase `phaseUnitary (b + 1) b (kickF b neg)` on `rT`.

Suggested construction (`2b` scratch wires): mask `m_i ⊕= t ∧ a_i` (`and4t`, or the complemented word
for `neg`), add the mask into catalyst bits `1 .. b − 1` with `rippleSteps` (discoveries
`EqualTableAdd.lean`; carry-in a clean wire for the positive kick, `t` for the negative kick, since
`2^b − 2a ≡ 2(¬a + 1)` modulo `2^b` on `b − 1` bits), unmask (`unand`). About `8b` T.

The bit order of `rT` enters only through `basisBits`, the inverse of `localIdx`. The worker
defines `regKickSteps`; the statements below are fixed.
-/

@[expose] public section

namespace QC14.RegKick
open QuantumComputation QuantumComputation.Specs Matrix
open QuantumComputation.Specs.ArcsinImpl
open QC14.Catalytic QC14.GivensPlane
open Operator QProg Function

variable {n : ℕ}

/-- The angle word: bits `1 .. b` of `j`. -/
def kickWord (b : ℕ) (j : Fin (2 ^ (b + 1))) : ℕ :=
  ∑ i : Fin b, (basisBits (b + 1) j i.succ).val * 2 ^ i.val

/-- The kick constant on target ++ word: `t · 2a`, or `t · (2^b − 2a mod 2^b)` when `neg`. -/
def kickF (b : ℕ) (neg : Bool) (j : Fin (2 ^ (b + 1))) : ℕ :=
  (basisBits (b + 1) j 0).val *
    (if neg then 2 ^ b - 2 * kickWord b j % 2 ^ b else 2 * kickWord b j)

/-! ### Mask steps -/

/-- Mask bit: `c ∧ w`, or `c ∧ ¬w = c ∧ w ⊕ c` for the complemented word. -/
def rkBit (neg : Bool) (c w : ZMod 2) : ZMod 2 :=
  c * w + if neg then c else 0

/-- One mask bit: `m := c ∧ w` (`and4t`), then `m ⊕= c` when complementing. -/
def rkMaskBit (neg : Bool) (c w m : Wire n) : List (Step n) :=
  Step.and4t c w m :: (if neg then [Step.cnot c m] else [])

/-- Undo of `rkMaskBit`. -/
def rkUnmaskBit (neg : Bool) (c w m : Wire n) : List (Step n) :=
  (if neg then [Step.cnot c m] else []) ++ [Step.unand c w m]

def rkMask (neg : Bool) : (k : ℕ) → Wire n → QRegister k n → QRegister k n → List (Step n)
  | 0, _, _, _ => []
  | k + 1, c, rW, rM => rkMaskBit neg c (rW 0) (rM 0) ++ rkMask neg k c (regTail rW) (regTail rM)

def rkUnmask (neg : Bool) : (k : ℕ) → Wire n → QRegister k n → QRegister k n → List (Step n)
  | 0, _, _, _ => []
  | k + 1, c, rW, rM =>
      rkUnmaskBit neg c (rW 0) (rM 0) ++ rkUnmask neg k c (regTail rW) (regTail rM)

theorem rkMask_run (neg : Bool) (k : ℕ) (c : Wire n) (rW rM : QRegister k n)
    (hWM : rW.DisjointWires rM) (hcW : c ∉ Set.range rW.wires) (hcM : c ∉ Set.range rM.wires)
    (β : BitAssignment n) (hclean : ∀ i, β (rM i) = 0) :
    runList (rkMask neg k c rW rM) β =
      some (writeReg β rM (fun i ↦ rkBit neg (β c) (β (rW i)))) := by
  induction k generalizing β with
  | zero =>
    rw [rkMask, runList_nil]
    congr 1
    rw [show (fun i ↦ rkBit neg (β c) (β (rW i))) = fun i ↦ β (rM i) from
      funext fun i ↦ i.elim0, writeReg_self]
  | succ k ih =>
    have hw0 : rW 0 ≠ rM 0 := hWM.ne 0 0
    have hc0w : c ≠ rW 0 := fun h ↦ hcW ⟨0, h.symm⟩
    have hc0m : c ≠ rM 0 := fun h ↦ hcM ⟨0, h.symm⟩
    have hT : rM 0 ∉ Set.range (regTail rM).wires := zero_not_mem_regTail rM
    have h0 := hclean 0
    have hfirst : runList (rkMaskBit neg c (rW 0) (rM 0)) β =
        some (update β (rM 0) (rkBit neg (β c) (β (rW 0)))) := by
      cases neg <;>
        simp [rkMaskBit, rkBit, runList_cons, Step.run, hw0, hc0w, hc0m, h0]
    obtain ⟨β1, hβ1⟩ : ∃ β1, β1 = update β (rM 0) (rkBit neg (β c) (β (rW 0))) := ⟨_, rfl⟩
    have hne : ∀ i : Fin k, rM i.succ ≠ rM 0 :=
      fun i h ↦ Fin.succ_ne_zero i (rM.wires.injective h)
    have hcl : ∀ i : Fin k, β1 (regTail rM i) = 0 := fun i ↦ by
      rw [hβ1, regTail_apply, update_of_ne (hne i)]
      exact hclean i.succ
    have h1 := ih (regTail rW) (regTail rM) ((hWM.compose_left _).compose_right _)
      (not_mem_regTail hcW) (not_mem_regTail hcM) β1 hcl
    rw [rkMask, runList_append, hfirst, ← hβ1, Option.bind_some, h1]
    congr 1
    have hγ : (fun i : Fin k ↦ rkBit neg (β1 c) (β1 (regTail rW i))) =
        fun i ↦ rkBit neg (β c) (β (rW i.succ)) := by
      funext i
      rw [hβ1, update_of_ne hc0m, regTail_apply, update_of_ne (hWM.ne i.succ 0)]
    rw [hγ, writeReg_succ β rM, hβ1, writeReg_update_of_not_mem _ _ _ hT]

theorem rkUnmask_run (neg : Bool) (k : ℕ) (c : Wire n) (rW rM : QRegister k n)
    (hWM : rW.DisjointWires rM) (hcW : c ∉ Set.range rW.wires) (hcM : c ∉ Set.range rM.wires)
    (β : BitAssignment n) (hm : ∀ i, β (rM i) = rkBit neg (β c) (β (rW i))) :
    runList (rkUnmask neg k c rW rM) β = some (writeReg β rM (fun _ ↦ 0)) := by
  induction k generalizing β with
  | zero =>
    rw [rkUnmask, runList_nil]
    congr 1
    rw [show (fun _ : Fin 0 ↦ (0 : ZMod 2)) = fun i ↦ β (rM i) from funext fun i ↦ i.elim0,
      writeReg_self]
  | succ k ih =>
    have hw0 : rW 0 ≠ rM 0 := hWM.ne 0 0
    have hc0w : c ≠ rW 0 := fun h ↦ hcW ⟨0, h.symm⟩
    have hc0m : c ≠ rM 0 := fun h ↦ hcM ⟨0, h.symm⟩
    have hT : rM 0 ∉ Set.range (regTail rM).wires := zero_not_mem_regTail rM
    have h0 := hm 0
    have hfirst : runList (rkUnmaskBit neg c (rW 0) (rM 0)) β = some (update β (rM 0) 0) := by
      cases neg <;> simp_all [rkUnmaskBit, rkBit, runList_cons, Step.run, add_add_self_zmod2]
    obtain ⟨β1, hβ1⟩ : ∃ β1, β1 = update β (rM 0) 0 := ⟨_, rfl⟩
    have hne : ∀ i : Fin k, rM i.succ ≠ rM 0 :=
      fun i h ↦ Fin.succ_ne_zero i (rM.wires.injective h)
    have hm1 : ∀ i : Fin k, β1 (regTail rM i) = rkBit neg (β1 c) (β1 (regTail rW i)) := fun i ↦ by
      rw [hβ1, regTail_apply, regTail_apply, update_of_ne (hne i), update_of_ne hc0m,
        update_of_ne (hWM.ne i.succ 0)]
      exact hm i.succ
    have h1 := ih (regTail rW) (regTail rM) ((hWM.compose_left _).compose_right _)
      (not_mem_regTail hcW) (not_mem_regTail hcM) β1 hm1
    rw [rkUnmask, runList_append, hfirst, ← hβ1, Option.bind_some, h1]
    congr 1
    rw [writeReg_succ β rM, hβ1, writeReg_update_of_not_mem _ _ _ hT]

theorem andCount_rkMask (neg : Bool) (k : ℕ) (c : Wire n) (rW rM : QRegister k n) :
    ((rkMask neg k c rW rM).map Step.andCount).sum = k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [rkMask, List.map_append, List.sum_append, ih]
    cases neg <;> simp [rkMaskBit, Step.andCount] <;> omega

theorem andCount_rkUnmask (neg : Bool) (k : ℕ) (c : Wire n) (rW rM : QRegister k n) :
    ((rkUnmask neg k c rW rM).map Step.andCount).sum = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [rkUnmask, List.map_append, List.sum_append, ih]
    cases neg <;> simp [rkUnmaskBit, Step.andCount]

/-! ### The step list -/

/-- Register helpers for `b = K + 2`: word bits `1 .. K + 1`. -/
def rkWord {K : ℕ} (rT : QRegister (K + 2 + 1) n) : QRegister (K + 1) n :=
  rT.slice 1 (K + 1) (by omega)

/-- Mask: scratch wires `0 .. K`. -/
def rkMaskReg {K : ℕ} (rS : QRegister (2 * (K + 2)) n) : QRegister (K + 1) n :=
  rS.slice 0 (K + 1) (by omega)

/-- Ripple carries: scratch wires `K + 1 .. 2K`. -/
def rkCarry {K : ℕ} (rS : QRegister (2 * (K + 2)) n) : QRegister K n :=
  rS.slice (K + 1) K (by omega)

/-- Clean carry-in for the positive kick: scratch wire `2K + 1`. -/
def rkCiWire {K : ℕ} (rS : QRegister (2 * (K + 2)) n) : Wire n :=
  rS ⟨2 * K + 1, by omega⟩

/-- Carry-in wire: `t` for the negative kick, a clean scratch wire for the positive kick. -/
def rkCi {K : ℕ} (neg : Bool) (rT : QRegister (K + 2 + 1) n) (rS : QRegister (2 * (K + 2)) n) :
    Wire n :=
  if neg then rT 0 else rkCiWire rS

/-- The kick for `b = K + 2`: mask, ripple-add into catalyst bits `1 .. K + 1`, unmask. -/
def rkSteps (K : ℕ) (neg : Bool) (rT : QRegister (K + 2 + 1) n) (rS : QRegister (2 * (K + 2)) n)
    (rCat : QRegister (K + 2) n) : List (Step n) :=
  rkMask neg (K + 1) (rT 0) (rkWord rT) (rkMaskReg rS) ++
    rippleSteps K (rkMaskReg rS) (regTail rCat) (rkCi neg rT rS) (rkCarry rS) ++
    rkUnmask neg (K + 1) (rT 0) (rkWord rT) (rkMaskReg rS)

/-- The step list. Target `rT 0`, word `rT i.succ`, scratch `rS`, catalyst `rCat`. For `b < 2`
the list is empty (the theorems assume `2 ≤ b`). -/
def regKickSteps (b : ℕ) (neg : Bool) (rT : QRegister (b + 1) n) (rS : QRegister (2 * b) n)
    (rCat : QRegister b n) : List (Step n) :=
  match b, rT, rS, rCat with
  | 0, _, _, _ => []
  | 1, _, _, _ => []
  | K + 2, rT, rS, rCat => rkSteps K neg rT rS rCat

/-! ### Numerics -/

theorem rkZ2_cases (x : ZMod 2) : x = 0 ∨ x = 1 := by revert x; decide

theorem rkZ2_val_add_one (x : ZMod 2) : (x + 1).val + x.val = 1 := by revert x; decide

theorem rk_geom (m : ℕ) : ∑ i : Fin m, 2 ^ (i : ℕ) + 1 = 2 ^ m := by
  induction m with
  | zero => simp
  | succ m ih => rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last]; rw [pow_succ]; omega

/-- Value of a mask register. -/
theorem rk_mask_val (neg : Bool) (m : ℕ) (c : ZMod 2) (w : Fin m → ZMod 2) :
    ∑ i : Fin m, (rkBit neg c (w i)).val * 2 ^ (i : ℕ) =
      c.val * (if neg then 2 ^ m - 1 - ∑ i : Fin m, (w i).val * 2 ^ (i : ℕ)
        else ∑ i : Fin m, (w i).val * 2 ^ (i : ℕ)) := by
  rcases rkZ2_cases c with rfl | rfl
  · cases neg <;> simp [rkBit]
  · have h1 : (1 : ZMod 2).val = 1 := rfl
    cases neg
    · simp [rkBit, h1]
    · have hr : ∀ x : ZMod 2, rkBit true 1 x = x + 1 := fun x ↦ by simp [rkBit]
      simp only [hr, h1, one_mul, ite_true]
      have hsum : ∑ i : Fin m, (w i + 1).val * 2 ^ (i : ℕ) +
          ∑ i : Fin m, (w i).val * 2 ^ (i : ℕ) + 1 = 2 ^ m := by
        rw [← Finset.sum_add_distrib]
        have : ∀ i : Fin m, (w i + 1).val * 2 ^ (i : ℕ) + (w i).val * 2 ^ (i : ℕ) = 2 ^ (i : ℕ) :=
          fun i ↦ by rw [← add_mul, rkZ2_val_add_one, one_mul]
        simp only [this]
        exact rk_geom m
      omega

theorem rk_mod2 (P wl h : ℕ) (hwl : wl < P) (hh : h ≤ 1) :
    (2 * (wl + P * h)) % (2 * P) = 2 * wl := by
  rcases (by omega : h = 0 ∨ h = 1) with rfl | rfl
  · rw [Nat.mul_zero, Nat.add_zero]; exact Nat.mod_eq_of_lt (by omega)
  · have : 2 * (wl + P * 1) = 2 * wl + 2 * P := by ring
    rw [this, Nat.add_mod_right]; exact Nat.mod_eq_of_lt (by omega)

theorem rk_num (P u0 Cv wl h t A ci : ℕ) (neg : Bool) (hwl : wl < P) (hh : h ≤ 1) (ht : t ≤ 1)
    (hA : A = t * (if neg then P - 1 - wl else wl)) (hci : ci = if neg then t else 0) :
    (u0 + 2 * Cv + t * (if neg then 2 * P - (2 * (wl + P * h)) % (2 * P)
        else 2 * (wl + P * h))) % (2 * P) = (u0 + 2 * (A + Cv + ci)) % (2 * P) := by
  have hm := rk_mod2 P wl h hwl hh
  rcases (by omega : t = 0 ∨ t = 1) with rfl | rfl
  · subst hA hci; cases neg <;> simp
  · cases neg
    · simp only [Bool.false_eq_true, ite_false] at hA hci ⊢
      subst hA hci
      rcases (by omega : h = 0 ∨ h = 1) with rfl | rfl
      · congr 1; omega
      · have : u0 + 2 * Cv + 1 * (2 * (wl + P * 1)) = (u0 + 2 * (1 * wl + Cv + 0)) + 2 * P := by
          ring
        rw [this, Nat.add_mod_right]
    · simp only [ite_true] at hA hci ⊢
      subst hA hci
      rw [hm]
      congr 1
      omega

theorem rk_mod_split (P u0 S : ℕ) (hu : u0 ≤ 1) :
    (u0 + 2 * S) % (2 * P) = u0 + 2 * (S % P) := by
  rcases Nat.eq_zero_or_pos P with rfl | hP
  · simp
  · have h1 : u0 + 2 * S = u0 + 2 * (S % P) + 2 * P * (S / P) := by
      have := Nat.mod_add_div S P
      nlinarith
    rw [h1, Nat.add_mul_mod_self_left]
    exact Nat.mod_eq_of_lt (by have := Nat.mod_lt S hP; omega)

/-! ### Disjointness helpers -/

theorem rkDisj_slice {k m : ℕ} {r : QRegister k n} {s : QRegister m n} (h : r.DisjointWires s)
    (a b a' b' : ℕ) (ha : a + b ≤ k) (ha' : a' + b' ≤ m) :
    (r.slice a b ha).DisjointWires (s.slice a' b' ha') := by
  rw [QRegister.disjoint_iff] at h ⊢
  intro i j
  rw [QRegister.slice_apply, QRegister.slice_apply]
  exact h _ _

theorem rkDisj_slice_left {k m : ℕ} {r : QRegister k n} {s : QRegister m n}
    (h : r.DisjointWires s) (a b : ℕ) (ha : a + b ≤ k) : (r.slice a b ha).DisjointWires s := by
  rw [QRegister.disjoint_iff] at h ⊢
  intro i j
  rw [QRegister.slice_apply]
  exact h _ _

theorem rkDisj_regTail_right {k m : ℕ} {r : QRegister k n} {s : QRegister (m + 1) n}
    (h : r.DisjointWires s) : r.DisjointWires (regTail s) := by
  rw [QRegister.disjoint_iff] at h ⊢
  intro i j
  rw [regTail_apply]
  exact h _ _

/-- The word value in terms of the low `K + 1` word bits and the top word bit. -/
theorem rk_kickWord (K : ℕ) (rT : QRegister (K + 2 + 1) n) (β : BitAssignment n) :
    kickWord (K + 2) (localIdx rT β) = (localIdx (rkWord rT) β : ℕ) +
      2 ^ (K + 1) * (β (rT (Fin.last (K + 1)).succ)).val := by
  have hb : ∀ i, basisBits (K + 2 + 1) (localIdx rT β) i = β (rT i) := fun i ↦
    congrFun ((basisBits (K + 2 + 1)).apply_symm_apply _) i
  unfold kickWord
  simp only [hb]
  rw [Fin.sum_univ_castSucc, localIdx_val, mul_comm (2 ^ (K + 1))]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    have : rT (Fin.castSucc i).succ = rkWord rT i :=
      congrArg rT (Fin.ext (by simp; omega))
    rw [this]
    simp

/-! ### The run lemma -/

theorem rkRun (K : ℕ) (neg : Bool) (rT : QRegister (K + 2 + 1) n)
    (rS : QRegister (2 * (K + 2)) n) (rCat : QRegister (K + 2) n)
    (hTC : rT.DisjointWires rCat) (hTS : rT.DisjointWires rS) (hsc : rS.DisjointWires rCat)
    (β : BitAssignment n) (hβ : ∀ i, β (rS i) = 0) :
    runList (rkSteps K neg rT rS rCat) β = some (writeReg β rCat (basisBits (K + 2)
      ⟨(localIdx rCat β + kickF (K + 2) neg (localIdx rT β)) % 2 ^ (K + 2),
        Nat.mod_lt _ (by positivity)⟩)) := by
  -- disjointness
  have hWM : (rkWord rT).DisjointWires (rkMaskReg rS) := rkDisj_slice hTS _ _ _ _ _ _
  have hWB : (rkWord rT).DisjointWires (regTail rCat) :=
    rkDisj_regTail_right (rkDisj_slice_left hTC _ _ _)
  have hMB : (rkMaskReg rS).DisjointWires (regTail rCat) :=
    rkDisj_regTail_right (rkDisj_slice_left hsc _ _ _)
  have hMC : (rkMaskReg rS).DisjointWires (rkCarry rS) :=
    QRegister.slice_disjoint_of_le rS 0 (K + 1) (K + 1) K (by omega) (by omega) (by omega)
  have hCB : (rkCarry rS).DisjointWires (regTail rCat) :=
    rkDisj_regTail_right (rkDisj_slice_left hsc _ _ _)
  have htW : rT 0 ∉ Set.range (rkWord rT).wires :=
    apply_not_mem_slice rT 0 1 (K + 1) (by omega) (Or.inl (by simp))
  have htM : rT 0 ∉ Set.range (rkMaskReg rS).wires :=
    not_mem_slice (not_mem_of_disjoint hTS 0) 0 (K + 1) (by omega)
  have htC : rT 0 ∉ Set.range (rkCarry rS).wires :=
    not_mem_slice (not_mem_of_disjoint hTS 0) (K + 1) K (by omega)
  have htB : rT 0 ∉ Set.range (regTail rCat).wires :=
    not_mem_regTail (not_mem_of_disjoint hTC 0)
  have hciM : rkCi neg rT rS ∉ Set.range (rkMaskReg rS).wires := by
    cases neg
    · exact apply_not_mem_slice rS ⟨2 * K + 1, by omega⟩ 0 (K + 1) (by omega)
        (Or.inr (by show 0 + (K + 1) ≤ 2 * K + 1; omega))
    · exact htM
  have hciC : rkCi neg rT rS ∉ Set.range (rkCarry rS).wires := by
    cases neg
    · exact apply_not_mem_slice rS ⟨2 * K + 1, by omega⟩ (K + 1) K (by omega)
        (Or.inr (by show K + 1 + K ≤ 2 * K + 1; omega))
    · exact htC
  have hciB : rkCi neg rT rS ∉ Set.range (regTail rCat).wires := by
    cases neg
    · exact not_mem_regTail (not_mem_of_disjoint hsc ⟨2 * K + 1, by omega⟩)
    · exact htB
  have hclM : ∀ i, β (rkMaskReg rS i) = 0 := fun i ↦ by
    rw [rkMaskReg, QRegister.slice_apply]; exact hβ _
  have hclC : ∀ i, β (rkCarry rS i) = 0 := fun i ↦ by
    rw [rkCarry, QRegister.slice_apply]; exact hβ _
  -- step 1: mask
  have h1 := rkMask_run neg (K + 1) (rT 0) (rkWord rT) (rkMaskReg rS) hWM htW htM β hclM
  obtain ⟨β1, hβ1⟩ : ∃ β1, β1 = writeReg β (rkMaskReg rS)
      (fun i ↦ rkBit neg (β (rT 0)) (β (rkWord rT i))) := ⟨_, rfl⟩
  have hclC1 : ∀ i, β1 (rkCarry rS i) = 0 := fun i ↦ by
    rw [hβ1, writeReg_apply_of_not_mem _ _ _ _
      (not_mem_of_disjoint (QRegister.disjoint_comm.mp hMC) i)]
    exact hclC i
  -- step 2: ripple add
  have hBC : (regTail rCat).DisjointWires (rkCarry rS) := QRegister.disjoint_comm.mp hCB
  have h2 := runList_rippleSteps K (rkMaskReg rS) (regTail rCat) (rkCi neg rT rS) (rkCarry rS)
    hMB hMC hBC hciM hciB hciC β1 hclC1
  obtain ⟨X, hX⟩ : ∃ X : BitAssignment (K + 1), X = basisBits (K + 1)
      ⟨((localIdx (rkMaskReg rS) β1 : ℕ) + (localIdx (regTail rCat) β1 : ℕ) +
        (β1 (rkCi neg rT rS)).val) % 2 ^ (K + 1), Nat.mod_lt _ (by positivity)⟩ := ⟨_, rfl⟩
  rw [← hX] at h2
  obtain ⟨β2, hβ2⟩ : ∃ β2, β2 = writeReg β1 (regTail rCat) X := ⟨_, rfl⟩
  have ht2 : β2 (rT 0) = β (rT 0) := by
    rw [hβ2, writeReg_apply_of_not_mem _ _ _ _ htB, hβ1, writeReg_apply_of_not_mem _ _ _ _ htM]
  have hw2 : ∀ i, β2 (rkWord rT i) = β (rkWord rT i) := fun i ↦ by
    rw [hβ2, writeReg_apply_of_not_mem _ _ _ _ (not_mem_of_disjoint hWB i), hβ1,
      writeReg_apply_of_not_mem _ _ _ _ (not_mem_of_disjoint hWM i)]
  have hm2 : ∀ i, β2 (rkMaskReg rS i) = rkBit neg (β2 (rT 0)) (β2 (rkWord rT i)) := fun i ↦ by
    rw [ht2, hw2 i, hβ2, writeReg_apply_of_not_mem _ _ _ _ (not_mem_of_disjoint hMB i), hβ1,
      writeReg_apply_reg]
  have h3 := rkUnmask_run neg (K + 1) (rT 0) (rkWord rT) (rkMaskReg rS) hWM htW htM β2 hm2
  rw [rkSteps, runList_append, runList_append, h1, ← hβ1, Option.bind_some, h2, ← hβ2,
    Option.bind_some, h3]
  have hzero : writeReg β (rkMaskReg rS) (fun _ ↦ (0 : ZMod 2)) = β := by
    rw [show (fun _ : Fin (K + 1) ↦ (0 : ZMod 2)) = fun i ↦ β (rkMaskReg rS i) from
      funext fun i ↦ (hclM i).symm, writeReg_self]
  have e1 : writeReg β2 (rkMaskReg rS) (fun _ ↦ (0 : ZMod 2)) = writeReg β (regTail rCat) X := by
    rw [hβ2, hβ1, writeReg_comm _ (regTail rCat) (rkMaskReg rS) (QRegister.disjoint_comm.mp hMB),
      writeReg_writeReg, hzero]
  rw [e1]
  congr 1
  have hsub := writeReg_eq_of_eqOn β (writeReg β (regTail rCat) X) rCat
    (fun w hw ↦ writeReg_apply_of_not_mem _ _ _ _ (fun ⟨i, h⟩ ↦
      hw ⟨i.succ, by rw [← h, regTail_apply]⟩))
  rw [← hsub]
  congr 1
  rw [show (fun i ↦ writeReg β (regTail rCat) X (rCat i)) =
    basisBits (K + 2) (localIdx rCat (writeReg β (regTail rCat) X)) from
    ((basisBits (K + 2)).apply_symm_apply _).symm]
  congr 1
  apply Fin.ext
  -- numerics
  have hpow : 2 ^ (K + 2) = 2 * 2 ^ (K + 1) := by ring
  have hu0 : (β (rCat 0)).val ≤ 1 := by have := ZMod.val_lt (β (rCat 0)); omega
  have hlocB : (localIdx (regTail rCat) β1 : ℕ) = localIdx (regTail rCat) β := by
    rw [hβ1, localIdx_writeReg_of_disjoint _ _ _ hMB]
  have hci1 : β1 (rkCi neg rT rS) = β (rkCi neg rT rS) := by
    rw [hβ1, writeReg_apply_of_not_mem _ _ _ _ hciM]
  have hA : (localIdx (rkMaskReg rS) β1 : ℕ) = (β (rT 0)).val *
      (if neg then 2 ^ (K + 1) - 1 - (localIdx (rkWord rT) β : ℕ)
        else (localIdx (rkWord rT) β : ℕ)) := by
    rw [localIdx_val (rkMaskReg rS) β1, localIdx_val (rkWord rT) β]
    simp only [hβ1, writeReg_apply_reg]
    exact rk_mask_val neg (K + 1) (β (rT 0)) (fun i ↦ β (rkWord rT i))
  have hciv : (β (rkCi neg rT rS)).val = if neg then (β (rT 0)).val else 0 := by
    cases neg
    · simp [rkCi, rkCiWire, hβ]
    · simp [rkCi]
  have hb : ∀ i, basisBits (K + 2 + 1) (localIdx rT β) i = β (rT i) := fun i ↦
    congrFun ((basisBits (K + 2 + 1)).apply_symm_apply _) i
  have hkick : kickF (K + 2) neg (localIdx rT β) = (β (rT 0)).val *
      (if neg then 2 * 2 ^ (K + 1) - (2 * ((localIdx (rkWord rT) β : ℕ) + 2 ^ (K + 1) *
          (β (rT (Fin.last (K + 1)).succ)).val)) % (2 * 2 ^ (K + 1))
        else 2 * ((localIdx (rkWord rT) β : ℕ) + 2 ^ (K + 1) *
          (β (rT (Fin.last (K + 1)).succ)).val)) := by
    unfold kickF
    rw [rk_kickWord, hb 0, hpow]
  have hnum := rk_num (2 ^ (K + 1)) (β (rCat 0)).val (localIdx (regTail rCat) β : ℕ)
    (localIdx (rkWord rT) β : ℕ) (β (rT (Fin.last (K + 1)).succ)).val (β (rT 0)).val
    (localIdx (rkMaskReg rS) β1 : ℕ) (β (rkCi neg rT rS)).val neg (localIdx (rkWord rT) β).isLt
    (by have := ZMod.val_lt (β (rT (Fin.last (K + 1)).succ)); omega)
    (by have := ZMod.val_lt (β (rT 0)); omega) hA hciv
  have hLval : (localIdx rCat (writeReg β (regTail rCat) X) : ℕ) = (β (rCat 0)).val +
      2 * (((localIdx (rkMaskReg rS) β1 : ℕ) + (localIdx (regTail rCat) β : ℕ) +
        (β (rkCi neg rT rS)).val) % 2 ^ (K + 1)) := by
    rw [localIdx_val_succ rCat, writeReg_apply_of_not_mem _ _ _ _ (zero_not_mem_regTail rCat),
      localIdx_writeReg, hX, Equiv.symm_apply_apply]
    simp only [hlocB, hci1]
  show (localIdx rCat (writeReg β (regTail rCat) X) : ℕ) =
    ((localIdx rCat β : ℕ) + kickF (K + 2) neg (localIdx rT β)) % 2 ^ (K + 2)
  rw [hLval, localIdx_val_succ rCat β, hkick, hpow, hnum, rk_mod_split _ _ _ hu0]

noncomputable def regKickProgram {Var : Type} (v : Var) (b : ℕ) (neg : Bool)
    (rT : QRegister (b + 1) n) (rS : QRegister (2 * b) n) (rCat : QRegister b n) :
    DynamicCircuit Var n :=
  compileList v (regKickSteps b neg rT rS rCat)

theorem regKick_catKet {Var : Type} [DecidableEq Var] [NeZero (2 ^ n)] (v : Var) (b : ℕ)
    (hb : 2 ≤ b) (neg : Bool) (rT : QRegister (b + 1) n) (rS : QRegister (2 * b) n)
    (rCat : QRegister b n) (hsc : rS.DisjointWires rCat)
    (hdisj : rT.DisjointWires (rS.concat rCat hsc)) :
    CatKet rT rS rCat hsc (regKickProgram v b neg rT rS rCat).compile
      (phaseUnitary (b + 1) b (kickF b neg)) := by
  obtain ⟨K, rfl⟩ : ∃ K, b = K + 2 := ⟨b - 2, by omega⟩
  obtain ⟨hTC, hTS⟩ := disjoint_cat rT rS rCat hsc hdisj
  obtain ⟨R, hR, hk⟩ := catKet_kick_compileList v (regKickSteps (K + 2) neg rT rS rCat) rT rS rCat
    hsc hdisj (kickF (K + 2) neg) (fun β hβ ↦
      rkRun K neg rT rS rCat hTC hTS hsc β (eq_zero_of_localIdx_eq_zero rS β hβ))
  exact ⟨R, hR, hk⟩

theorem regKick_count {Var : Type} (v : Var) (b : ℕ) (neg : Bool) (rT : QRegister (b + 1) n)
    (rS : QRegister (2 * b) n) (rCat : QRegister b n) :
    (regKickProgram v b neg rT rS rCat).count PrimitiveGate.TOFF = 0 ∧
      (regKickProgram v b neg rT rS rCat).count PrimitiveGate.T ≤ 8 * b := by
  refine ⟨count_TOFF_compileList v _, ?_⟩
  refine (count_T_compileList v _).trans ?_
  match b, rT, rS, rCat with
  | 0, rT, rS, rCat => simp [regKickSteps]
  | 1, rT, rS, rCat => simp [regKickSteps]
  | K + 2, rT, rS, rCat =>
    have h : ((regKickSteps (K + 2) neg rT rS rCat).map Step.andCount).sum = 2 * K + 1 := by
      change ((rkSteps K neg rT rS rCat).map Step.andCount).sum = 2 * K + 1
      rw [rkSteps, List.map_append, List.map_append, List.sum_append, List.sum_append,
        andCount_rkMask, andCount_rippleSteps, andCount_rkUnmask]
      omega
    rw [h]
    omega

end QC14.RegKick
