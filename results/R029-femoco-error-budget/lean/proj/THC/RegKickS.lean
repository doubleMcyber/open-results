/-
Copyright 2026 QC14 contributors. Licensed under the Apache License, Version 2.0.
-/
module

public import THC.RegCascade

/-!
# Signed register kick, signed Givens plane and cascade (QC14, P4.2)

Design: `workers_codex/cx_p42/DESIGN.md` (Codex, 2026-11-25), checked by the lead.

Signed kick (`regKickSProgram`, target `rT`: bit 0 the target `t`, bits `1 .. b` the word `a`):
with `c = t` (`neg = true`) or `c = 1 − t` (`neg = false`, an `X` on the target before and after),
fan `c` onto every word bit (CNOTs), ripple-add the word into the catalyst with carry-in `c`, fan
again. The catalyst moves by `a` at `c = 0` and by `2^b − a` at `c = 1`, so the kick is the phase
`phaseUnitary (b + 1) b (signedKickF b neg)`. No mask: `b − 1` ANDs, `T ≤ 4 (b − 1)`.

Signed plane (`regPlaneSProgram`): as `RegCascade.regPlaneProgram` with the signed kicks (flag
`!inv` on wire 0, `inv` on wire 1, the same word). The two signed exponents add to
`2a (t₁ − t₀)`, the same as the two masked kicks of `regPlaneProgram`, so the plane unitary is
unchanged (`rcsPair`): `blockDiag (a ↦ givensPlaneUnitary (regPlaneAngle b inv a))`.
`T ≤ 8 (b − 1)` (against `16 b`).

Signed cascade: `RegCascade.regCascadeProgram` / `regCascadeInvProgram` with the signed plane, the
same `CatKet` targets, `T ≤ 8 m (b − 1)`.

The statements are fixed by the lead (P4.2 skeleton); the worker replaces each `sorry`. Helper
names carry the prefix `rks`/`rcs` (no `private`; the solution inlines every module).
-/

@[expose] public section

namespace QC14.RegKickS

open QuantumComputation QuantumComputation.Specs Matrix
open QuantumComputation.Specs.ArcsinImpl
open QC14.Catalytic QC14.GivensPlane QC14.GivensCascade QC14.RegKick QC14.RegCascade
open QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution.GivensOps
open Operator QProg Function
open scoped Matrix ComplexOrder MatrixOrder

variable {n : ℕ}

/-! ## The signed kick -/

/-- Signed kick constant on target ++ word: with `c = t` (`neg`) or `c = 1 − t` (`¬neg`),
`a` at `c = 0` and `2^b − a mod 2^b` at `c = 1`. -/
def signedKickF (b : ℕ) (neg : Bool) (j : Fin (2 ^ (b + 1))) : ℕ :=
  let a := kickWord b j
  let t := (basisBits (b + 1) j 0).val
  let c := if neg then t else 1 - t
  if c = 0 then a else (2 ^ b - a) % 2 ^ b

/-- Signed kick steps: optional `X` on the target, fan of the target onto the word, ripple add
of the word into the catalyst with the target as carry-in (carries on scratch `0 .. b − 2`),
fan, optional `X`. The scratch interface (`2 b` wires) matches `regKickSteps`. -/
def regKickSSteps (b : ℕ) (neg : Bool) (rT : QRegister (b + 1) n)
    (rS : QRegister (2 * b) n) (rCat : QRegister b n) : List (Step n) :=
  match b, rT, rS, rCat with
  | 0, _, _, _ => []
  | k + 1, rT, rS, rCat =>
    let target := rT 0
    let word := regTail rT
    let toggle : List (Step n) := if neg then [] else [Step.x target]
    let fan := xorSteps (some target) (k + 1) word (fun _ ↦ 1)
    let carries := rS.slice 0 k (by omega)
    toggle ++ fan ++ rippleSteps k word rCat target carries ++ fan ++ toggle

noncomputable def regKickSProgram {Var : Type} (v : Var) (b : ℕ) (neg : Bool)
    (rT : QRegister (b + 1) n) (rS : QRegister (2 * b) n) (rCat : QRegister b n) :
    DynamicCircuit Var n :=
  compileList v (regKickSSteps b neg rT rS rCat)

/-! ### Helpers for the run lemma -/

theorem rksZ2_add_one_add_one (x : ZMod 2) : x + 1 + 1 = x := by revert x; decide

theorem rksZ2_add_self (x y : ZMod 2) : x + y + y = x := by revert x y; decide

/-- Value of the complemented word. -/
theorem rks_compl_val (m : ℕ) (w : Fin m → ZMod 2) :
    ∑ i : Fin m, (w i + 1).val * 2 ^ (i : ℕ) =
      2 ^ m - 1 - ∑ i : Fin m, (w i).val * 2 ^ (i : ℕ) := by
  have h := rk_mask_val true m 1 w
  have hr : ∀ x : ZMod 2, rkBit true 1 x = x + 1 := fun x ↦ by simp [rkBit]
  have h1 : (1 : ZMod 2).val = 1 := rfl
  simp only [hr] at h
  rw [h, h1, one_mul, if_pos trivial]

/-- Value of the word after the fan of `c`. -/
theorem rks_word_val (m : ℕ) (w : Fin m → ZMod 2) (c : ZMod 2) :
    ∑ i : Fin m, (w i + c).val * 2 ^ (i : ℕ) =
      if c.val = 0 then ∑ i : Fin m, (w i).val * 2 ^ (i : ℕ)
      else 2 ^ m - 1 - ∑ i : Fin m, (w i).val * 2 ^ (i : ℕ) := by
  rcases rkZ2_cases c with rfl | rfl
  · simp
  · rw [rks_compl_val, if_neg (by decide)]

theorem rks_num (P a cat cv : ℕ) (ha : a < P) (hc : cv ≤ 1) :
    ((if cv = 0 then a else P - 1 - a) + cat + cv) % P =
      (cat + (if cv = 0 then a else (P - a) % P)) % P := by
  rcases (by omega : cv = 0 ∨ cv = 1) with rfl | rfl
  · simp only [↓reduceIte]
    congr 1
    omega
  · simp only [Nat.one_ne_zero, ↓reduceIte]
    rw [Nat.add_mod_mod]
    congr 1
    omega

theorem rksDisj_regTail_left {k m : ℕ} {r : QRegister (k + 1) n} {s : QRegister m n}
    (h : r.DisjointWires s) : (regTail r).DisjointWires s := by
  rw [QRegister.disjoint_iff] at h ⊢
  intro i j
  rw [regTail_apply]
  exact h _ _

theorem rks_kickWord (K : ℕ) (rT : QRegister (K + 1 + 1) n) (β : BitAssignment n) :
    kickWord (K + 1) (localIdx rT β) = (localIdx (regTail rT) β : ℕ) := by
  have hb : ∀ i, basisBits (K + 1 + 1) (localIdx rT β) i = β (rT i) := fun i ↦
    congrFun ((basisBits (K + 1 + 1)).apply_symm_apply _) i
  unfold kickWord
  simp only [hb]
  rw [localIdx_val]
  simp only [regTail_apply]

/-- The optional `X` on the target, run once and run again after a catalyst write. -/
theorem rks_toggle_spec (neg : Bool) {k : ℕ} (w : Wire n) (rCat : QRegister k n)
    (hw : w ∉ Set.range rCat.wires) (β : BitAssignment n) :
    ∃ β0 : BitAssignment n, runList (if neg then [] else [Step.x w]) β = some β0 ∧
      (∀ w', w' ≠ w → β0 w' = β w') ∧
      (β0 w).val = (if neg then (β w).val else 1 - (β w).val) ∧
      ∀ X, runList (if neg then [] else [Step.x w]) (writeReg β0 rCat X) =
        some (writeReg β rCat X) := by
  cases neg
  · refine ⟨update β w (β w + 1), rfl, fun w' h ↦ update_of_ne h _ _, ?_, fun X ↦ ?_⟩
    · rw [update_self]
      have := rkZ2_val_add_one (β w)
      simp only [Bool.false_eq_true, ↓reduceIte]
      omega
    · show some (update (writeReg (update β w (β w + 1)) rCat X) w
          (writeReg (update β w (β w + 1)) rCat X w + 1)) = _
      rw [writeReg_apply_of_not_mem _ _ _ _ hw, update_self,
        ← writeReg_update_of_not_mem _ _ _ hw, update_idem, rksZ2_add_one_add_one,
        update_eq_self]
  · exact ⟨β, rfl, fun _ _ ↦ rfl, by simp, fun X ↦ rfl⟩

/-! ### The run lemma -/

theorem rksRun (K : ℕ) (neg : Bool) (rT : QRegister (K + 1 + 1) n)
    (rS : QRegister (2 * (K + 1)) n) (rCat : QRegister (K + 1) n)
    (hTC : rT.DisjointWires rCat) (hTS : rT.DisjointWires rS) (hsc : rS.DisjointWires rCat)
    (β : BitAssignment n) (hβ : ∀ i, β (rS i) = 0) :
    runList (regKickSSteps (K + 1) neg rT rS rCat) β = some (writeReg β rCat (basisBits (K + 1)
      ⟨(localIdx rCat β + signedKickF (K + 1) neg (localIdx rT β)) % 2 ^ (K + 1),
        Nat.mod_lt _ (by positivity)⟩)) := by
  -- disjointness
  have hWC : (regTail rT).DisjointWires rCat := rksDisj_regTail_left hTC
  have hWS : (regTail rT).DisjointWires (rS.slice 0 K (by omega)) :=
    rksDisj_regTail_left (QRegister.disjoint_comm.mp
      (rkDisj_slice_left (QRegister.disjoint_comm.mp hTS) 0 K (by omega)))
  have hCS : rCat.DisjointWires (rS.slice 0 K (by omega)) :=
    QRegister.disjoint_comm.mp (rkDisj_slice_left hsc 0 K (by omega))
  have htW : rT 0 ∉ Set.range (regTail rT).wires := zero_not_mem_regTail rT
  have htC : rT 0 ∉ Set.range rCat.wires := not_mem_of_disjoint hTC 0
  have htS : rT 0 ∉ Set.range (rS.slice 0 K (by omega)).wires :=
    not_mem_slice (not_mem_of_disjoint hTS 0) 0 K (by omega)
  have hctl : ∀ i, CtrlNe (some (rT 0)) (regTail rT i) :=
    fun i ↦ CtrlNe.some (regTail_ne_zero rT i).symm
  -- toggle
  obtain ⟨β0, h0, hβ0, ht0, hfin⟩ := rks_toggle_spec neg (rT 0) rCat htC β
  -- fan
  have h1 := runList_xorSteps (some (rT 0)) (K + 1) (regTail rT) (fun _ ↦ 1) hctl β0
  simp only [ctrlVal, mul_one] at h1
  obtain ⟨β1, hβ1⟩ : ∃ β1, β1 = writeReg β0 (regTail rT)
      (fun i ↦ β0 (regTail rT i) + β0 (rT 0)) := ⟨_, rfl⟩
  rw [← hβ1] at h1
  have hclS : ∀ i, β1 (rS.slice 0 K (by omega) i) = 0 := fun i ↦ by
    rw [hβ1, writeReg_apply_of_not_mem _ _ _ _
      (not_mem_of_disjoint (QRegister.disjoint_comm.mp hWS) i),
      hβ0 _ (fun h ↦ htS ⟨i, h⟩), QRegister.slice_apply]
    exact hβ _
  -- ripple add
  have h2 := runList_rippleSteps K (regTail rT) rCat (rT 0) (rS.slice 0 K (by omega)) hWC hWS hCS
    htW htC htS β1 hclS
  obtain ⟨X, hX⟩ : ∃ X : BitAssignment (K + 1), X = basisBits (K + 1)
      ⟨((localIdx (regTail rT) β1 : ℕ) + (localIdx rCat β1 : ℕ) + (β1 (rT 0)).val) % 2 ^ (K + 1),
        Nat.mod_lt _ (by positivity)⟩ := ⟨_, rfl⟩
  rw [← hX] at h2
  obtain ⟨β2, hβ2⟩ : ∃ β2, β2 = writeReg β1 rCat X := ⟨_, rfl⟩
  rw [← hβ2] at h2
  -- fan again
  have h3 := runList_xorSteps (some (rT 0)) (K + 1) (regTail rT) (fun _ ↦ 1) hctl β2
  simp only [ctrlVal, mul_one] at h3
  have ht1 : β1 (rT 0) = β0 (rT 0) := by rw [hβ1, writeReg_apply_of_not_mem _ _ _ _ htW]
  have ht2 : β2 (rT 0) = β0 (rT 0) := by rw [hβ2, writeReg_apply_of_not_mem _ _ _ _ htC, ht1]
  have hw : ∀ i, β2 (regTail rT i) + β2 (rT 0) = β0 (regTail rT i) := fun i ↦ by
    rw [ht2, hβ2, writeReg_apply_of_not_mem _ _ _ _ (not_mem_of_disjoint hWC i), hβ1,
      writeReg_apply_reg, rksZ2_add_self]
  have e3 : writeReg β2 (regTail rT) (fun i ↦ β2 (regTail rT i) + β2 (rT 0)) =
      writeReg β0 rCat X := by
    simp only [hw]
    rw [hβ2, hβ1, writeReg_comm _ (regTail rT) rCat hWC, writeReg_writeReg,
      show (fun i ↦ β0 (regTail rT i)) = fun i ↦ writeReg β0 rCat X (regTail rT i) from
        funext fun i ↦ (writeReg_apply_of_not_mem _ _ _ _ (not_mem_of_disjoint hWC i)).symm,
      writeReg_self]
  -- assemble
  show runList ((if neg then [] else [Step.x (rT 0)]) ++
      xorSteps (some (rT 0)) (K + 1) (regTail rT) (fun _ ↦ 1) ++
      rippleSteps K (regTail rT) rCat (rT 0) (rS.slice 0 K (by omega)) ++
      xorSteps (some (rT 0)) (K + 1) (regTail rT) (fun _ ↦ 1) ++
      (if neg then [] else [Step.x (rT 0)])) β = _
  rw [runList_append, runList_append, runList_append, runList_append, h0, Option.bind_some, h1,
    Option.bind_some, h2, Option.bind_some, h3, Option.bind_some, e3, hfin]
  -- numerics
  have hlc : (localIdx rCat β1 : ℕ) = localIdx rCat β := by
    rw [hβ1, localIdx_writeReg_of_disjoint _ _ _ hWC, localIdx_val, localIdx_val]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hβ0 _ (fun h ↦ htC ⟨i, h⟩)]
  have hlw : (localIdx (regTail rT) β1 : ℕ) = if (β0 (rT 0)).val = 0 then
      (localIdx (regTail rT) β : ℕ) else 2 ^ (K + 1) - 1 - localIdx (regTail rT) β := by
    have hsw : ∑ i : Fin (K + 1), (β0 (regTail rT i)).val * 2 ^ (i : ℕ) =
        ∑ i : Fin (K + 1), (β (regTail rT i)).val * 2 ^ (i : ℕ) :=
      Finset.sum_congr rfl fun i _ ↦ by rw [hβ0 _ (regTail_ne_zero rT i)]
    rw [localIdx_val, hβ1]
    simp only [writeReg_apply_reg]
    rw [rks_word_val, hsw, ← localIdx_val]
  have hb0 : basisBits (K + 1 + 1) (localIdx rT β) 0 = β (rT 0) :=
    congrFun ((basisBits (K + 1 + 1)).apply_symm_apply _) 0
  have hsk : signedKickF (K + 1) neg (localIdx rT β) =
      if (if neg then (β (rT 0)).val else 1 - (β (rT 0)).val) = 0 then
        (localIdx (regTail rT) β : ℕ)
      else (2 ^ (K + 1) - localIdx (regTail rT) β) % 2 ^ (K + 1) := by
    simp only [signedKickF, rks_kickWord, hb0]
  have hval : ((localIdx (regTail rT) β1 : ℕ) + (localIdx rCat β1 : ℕ) + (β1 (rT 0)).val) %
      2 ^ (K + 1) = (localIdx rCat β + signedKickF (K + 1) neg (localIdx rT β)) % 2 ^ (K + 1) := by
    rw [hlw, hlc, ht1, hsk, ← ht0]
    exact rks_num _ _ _ _ (localIdx (regTail rT) β).isLt
      (by have := ZMod.val_lt (β0 (rT 0)); omega)
  rw [hX]
  exact congrArg (fun x ↦ some (writeReg β rCat (basisBits (K + 1) x))) (Fin.ext hval)

theorem regKickS_catKet {Var : Type} [DecidableEq Var] [NeZero (2 ^ n)] (v : Var) (b : ℕ)
    (hb : 2 ≤ b) (neg : Bool) (rT : QRegister (b + 1) n) (rS : QRegister (2 * b) n)
    (rCat : QRegister b n) (hsc : rS.DisjointWires rCat)
    (hdisj : rT.DisjointWires (rS.concat rCat hsc)) :
    CatKet rT rS rCat hsc (regKickSProgram v b neg rT rS rCat).compile
      (phaseUnitary (b + 1) b (signedKickF b neg)) := by
  obtain ⟨K, rfl⟩ : ∃ K, b = K + 1 := ⟨b - 1, by omega⟩
  obtain ⟨hTC, hTS⟩ := disjoint_cat rT rS rCat hsc hdisj
  obtain ⟨R, hR, hk⟩ := catKet_kick_compileList v (regKickSSteps (K + 1) neg rT rS rCat) rT rS
    rCat hsc hdisj (signedKickF (K + 1) neg) (fun β hβ ↦
      rksRun K neg rT rS rCat hTC hTS hsc β (eq_zero_of_localIdx_eq_zero rS β hβ))
  exact ⟨R, hR, hk⟩

theorem regKickS_count {Var : Type} (v : Var) (b : ℕ) (neg : Bool)
    (rT : QRegister (b + 1) n) (rS : QRegister (2 * b) n) (rCat : QRegister b n) :
    (regKickSProgram v b neg rT rS rCat).count PrimitiveGate.TOFF = 0 ∧
      (regKickSProgram v b neg rT rS rCat).count PrimitiveGate.T ≤ 4 * (b - 1) := by
  refine ⟨count_TOFF_compileList v _, ?_⟩
  refine (count_T_compileList v _).trans ?_
  match b, rT, rS, rCat with
  | 0, rT, rS, rCat => simp [regKickSSteps]
  | K + 1, rT, rS, rCat =>
    have ht : (((if neg then [] else [Step.x (rT 0)]) : List (Step n)).map Step.andCount).sum =
        0 := by
      cases neg <;> rfl
    have h : ((regKickSSteps (K + 1) neg rT rS rCat).map Step.andCount).sum = K := by
      show (((if neg then [] else [Step.x (rT 0)]) ++
          xorSteps (some (rT 0)) (K + 1) (regTail rT) (fun _ ↦ 1) ++
          rippleSteps K (regTail rT) rCat (rT 0) (rS.slice 0 K (by omega)) ++
          xorSteps (some (rT 0)) (K + 1) (regTail rT) (fun _ ↦ 1) ++
          (if neg then [] else [Step.x (rT 0)])).map Step.andCount).sum = K
      simp only [List.map_append, List.sum_append, ht, andCount_xorSteps, andCount_rippleSteps,
        Nat.zero_add, Nat.add_zero]
    rw [h]
    omega

/-! ## The signed plane -/

/-- The signed kick constant as a function of the target bit `t` and the word value `w`. -/
def rcsG (b : ℕ) (neg : Bool) (t w : ℕ) : ℕ :=
  if (if neg then t else 1 - t) = 0 then w else (2 ^ b - w) % 2 ^ b

theorem rcsGmod (b : ℕ) (neg : Bool) (t w : ℕ) (hw : w ≤ 2 ^ b) :
    ((rcsG b neg t w : ℕ) : ℤ) ≡
      (if (if neg then t else 1 - t) = 0 then (w : ℤ) else -(w : ℤ)) [ZMOD 2 ^ b] := by
  unfold rcsG
  by_cases hc : (if neg then t else 1 - t) = 0
  · rw [if_pos hc, if_pos hc]
  · rw [if_neg hc, if_neg hc]
    have e : (((2 ^ b - w) % 2 ^ b : ℕ) : ℤ) = ((2 : ℤ) ^ b - w) % 2 ^ b := by
      rw [Int.natCast_mod, Nat.cast_sub hw]
      push_cast
      try rfl
    show (((2 ^ b - w) % 2 ^ b : ℕ) : ℤ) % 2 ^ b = (-(w : ℤ)) % 2 ^ b
    rw [e, Int.emod_emod, show (2 : ℤ) ^ b - w = -(w : ℤ) + 2 ^ b * 1 by ring,
      Int.add_mul_emod_self_left]

theorem rcsPairInt (b : ℕ) (inv : Bool) (w t1 t0 : ℕ) (hw : w ≤ 2 ^ b) (h1 : t1 < 2 ^ 1)
    (h0 : t0 < 2 ^ 1) :
    ((rcsG b inv t1 w + rcsG b (!inv) t0 w : ℕ) : ℤ) ≡
      ((t1 * rcG b inv w + t0 * rcG b (!inv) w : ℕ) : ℤ) [ZMOD 2 ^ b] := by
  have h1' : t1 < 2 := by simpa using h1
  have h0' : t0 < 2 := by simpa using h0
  have hL := (rcsGmod b inv t1 w hw).add (rcsGmod b (!inv) t0 w hw)
  have g1 : ((rcG b inv w : ℕ) : ℤ) ≡ (if inv then -(2 * (w : ℤ)) else 2 * w) [ZMOD 2 ^ b] :=
    rcGmod b w inv
  have g0 : ((rcG b (!inv) w : ℕ) : ℤ) ≡ (if !inv then -(2 * (w : ℤ)) else 2 * w)
      [ZMOD 2 ^ b] := rcGmod b w (!inv)
  have hR := (g1.mul_left (t1 : ℤ)).add (g0.mul_left (t0 : ℤ))
  push_cast
  refine hL.trans (Int.ModEq.trans (congrArg (· % (2 ^ b : ℤ)) ?_) hR.symm)
  interval_cases t1 <;> interval_cases t0 <;> cases inv <;> simp <;> ring

/-- The two signed kicks of a plane (flag `!inv` on wire 0, `inv` on wire 1, word value `a`)
multiply to the same diagonal as the two masked kicks of `regPlaneProgram`. -/
theorem rcsPair (b : ℕ) (inv : Bool) (a : Fin (2 ^ b)) :
    (QRegister.singleton (n := 2) (1 : Fin 2)).embedUnitary
        (phaseUnitary 1 b fun t ↦ rcsG b inv t.val a.val) *
      (QRegister.singleton (n := 2) (0 : Fin 2)).embedUnitary
        (phaseUnitary 1 b fun t ↦ rcsG b (!inv) t.val a.val) =
    (QRegister.singleton (n := 2) (1 : Fin 2)).embedUnitary
        (phaseUnitary 1 b fun t ↦ t.val * rcG b inv a.val) *
      (QRegister.singleton (n := 2) (0 : Fin 2)).embedUnitary
        (phaseUnitary 1 b fun t ↦ t.val * rcG b (!inv) a.val) := by
  have hexp : ∀ u1 u0 v1 v0 : ℕ, ((u1 + u0 : ℕ) : ℤ) ≡ ((v1 + v0 : ℕ) : ℤ) [ZMOD 2 ^ b] →
      Complex.exp (2 * Real.pi * Complex.I * (u1 : ℂ) / 2 ^ b) *
        Complex.exp (2 * Real.pi * Complex.I * (u0 : ℂ) / 2 ^ b) =
      Complex.exp (2 * Real.pi * Complex.I * (v1 : ℂ) / 2 ^ b) *
        Complex.exp (2 * Real.pi * Complex.I * (v0 : ℂ) / 2 ^ b) := by
    intro u1 u0 v1 v0 h
    rw [← Complex.exp_add, ← Complex.exp_add]
    have e := rcExpCongr b (u1 + u0) (v1 + v0) h
    push_cast at e
    convert e using 2 <;> ring
  apply Subtype.ext
  simp only [Submonoid.coe_mul, QRegister.embedUnitary_val, phaseUnitary_val,
    QRegister.embedMatrix_diagonal, diagonal_mul_diagonal]
  congr 1
  funext g
  exact hexp _ _ _ _ (rcsPairInt b inv a.val _ _ a.isLt.le (Fin.isLt _) (Fin.isLt _))

/-- One Givens plane on `r2` whose angle is read from the word `rW`, with signed kicks. -/
noncomputable def regPlaneSProgram {Var : Type} (v : Var) (b : ℕ) (inv : Bool)
    (r2 : QRegister 2 n) (rW : QRegister b n) (h2W : r2.DisjointWires rW)
    (rS : QRegister (2 * b) n) (rCat : QRegister b n) : DynamicCircuit Var n :=
  .seq (.circuit (planeClifford.onRegister r2))
    (.seq (regKickSProgram v b (!inv) ((r2.concat rW h2W).compose (kickSel b 0)) rS rCat)
      (.seq (regKickSProgram v b inv ((r2.concat rW h2W).compose (kickSel b 1)) rS rCat)
        (.circuit (planeClifford.inverse.onRegister r2))))

theorem rcsKickF (b : ℕ) (neg : Bool) (i : Fin 2) (x : Fin (2 ^ (2 + b))) :
    signedKickF b neg ((kickSel b i).extractIndex x) =
      rcsG b neg ((QRegister.singleton (n := 2) i).extractIndex (bdLo x)).val (bdHi x).val := by
  have h0 : (basisBits (b + 1) ((kickSel b i).extractIndex x) 0).val =
      ((QRegister.singleton (n := 2) i).extractIndex (bdLo x)).val := by
    rw [rcFin1 ((QRegister.singleton (n := 2) i).extractIndex (bdLo x)),
      QRegister.basisBits_extractIndex, QRegister.basisBits_extractIndex, rcKickSel_zero,
      QRegister.singleton_apply, rcBits_lo]
  simp only [signedKickF, rcsG, h0, rcWord]

theorem rcsKick (b : ℕ) (neg : Bool) (i : Fin 2) :
    (kickSel b i).embedUnitary (phaseUnitary (b + 1) b (signedKickF b neg)) =
      blockDiag (k := 2) (j := b) (fun a ↦ (QRegister.singleton (n := 2) i).embedUnitary
        (phaseUnitary 1 b (fun t ↦ rcsG b neg t.val a.val))) := by
  have hd : ∀ a : Fin (2 ^ b), ((QRegister.singleton (n := 2) i).embedUnitary
      (phaseUnitary 1 b (fun t ↦ rcsG b neg t.val a.val))).1 =
      diagonal (fun g ↦ Complex.exp (2 * Real.pi * Complex.I *
        ((rcsG b neg ((QRegister.singleton (n := 2) i).extractIndex g).val a.val : ℕ) : ℂ) /
          2 ^ b)) := by
    intro a
    rw [QRegister.embedUnitary_val, phaseUnitary_val, QRegister.embedMatrix_diagonal]
  apply Subtype.ext
  rw [QRegister.embedUnitary_val, phaseUnitary_val, QRegister.embedMatrix_diagonal, blockDiag_val,
    rcBD_diag _ _ hd]
  congr 1
  funext x
  rw [rcsKickF]

theorem rcsBlock (b : ℕ) (inv : Bool) (a : Fin (2 ^ b)) :
    ((planeClifford.inverse.eval *
        (QRegister.singleton (n := 2) (1 : Fin 2)).embedUnitary
          (phaseUnitary 1 b fun t ↦ rcsG b inv t.val a.val)) *
        (QRegister.singleton (n := 2) (0 : Fin 2)).embedUnitary
          (phaseUnitary 1 b fun t ↦ rcsG b (!inv) t.val a.val)) *
      planeClifford.eval = givensPlaneUnitary (regPlaneAngle b inv a) := by
  rw [mul_assoc planeClifford.inverse.eval, rcsPair, ← mul_assoc, rcBlock]

theorem regPlaneS_catKet {Var : Type} [DecidableEq Var] [NeZero (2 ^ n)] (v : Var) (b : ℕ)
    (hb : 2 ≤ b) (inv : Bool) (r2 : QRegister 2 n) (rW : QRegister b n)
    (h2W : r2.DisjointWires rW) (rS : QRegister (2 * b) n) (rCat : QRegister b n)
    (hsc : rS.DisjointWires rCat) (hdisj : (r2.concat rW h2W).DisjointWires (rS.concat rCat hsc)) :
    CatKet (r2.concat rW h2W) rS rCat hsc (regPlaneSProgram v b inv r2 rW h2W rS rCat).compile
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
      (regKickSProgram v b neg ((r2.concat rW h2W).compose (kickSel b i)) rS rCat).compile
      (blockDiag (k := 2) (j := b) fun a ↦ (QRegister.singleton (n := 2) i).embedUnitary
        (phaseUnitary 1 b (fun t ↦ rcsG b neg t.val a.val))) := by
    intro i neg
    rw [← rcsKick b neg i]
    exact CatKet.compose (outer := r2.concat rW h2W) (kickSel b i)
      (regKickS_catKet v b hb neg ((r2.concat rW h2W).compose (kickSel b i)) rS rCat hsc
        (hdisj.compose_left _))
  have h := CatKet.seq hdisj (hc planeClifford) (CatKet.seq hdisj (hp 0 (!inv))
    (CatKet.seq hdisj (hp 1 inv) (hc planeClifford.inverse)))
  simp only [blockDiag_mul, rcsBlock] at h
  exact h

theorem regPlaneS_count {Var : Type} (v : Var) (b : ℕ) (inv : Bool) (r2 : QRegister 2 n)
    (rW : QRegister b n) (h2W : r2.DisjointWires rW) (rS : QRegister (2 * b) n)
    (rCat : QRegister b n) :
    (regPlaneSProgram v b inv r2 rW h2W rS rCat).count PrimitiveGate.TOFF = 0 ∧
      (regPlaneSProgram v b inv r2 rW h2W rS rCat).count PrimitiveGate.T ≤ 8 * (b - 1) := by
  obtain ⟨a0, a1⟩ := regKickS_count v b (!inv) ((r2.concat rW h2W).compose (kickSel b 0)) rS rCat
  obtain ⟨c0, c1⟩ := regKickS_count v b inv ((r2.concat rW h2W).compose (kickSel b 1)) rS rCat
  have iT : planeClifford.inverse.count PrimitiveGate.T = 0 := by
    rw [Circuit.count_inverse_of_ne _ (by simp) (by simp)]
    exact planeClifford_count_T
  have iTOFF : planeClifford.inverse.count PrimitiveGate.TOFF = 0 := by
    rw [Circuit.count_inverse_of_ne _ (by simp) (by simp)]
    exact planeClifford_count_TOFF
  unfold regPlaneSProgram
  simp only [DynamicCircuit.count, Circuit.count_onRegister, iT, iTOFF, planeClifford_count_T,
    planeClifford_count_TOFF, a0, c0]
  exact ⟨trivial, by omega⟩

/-! ## The signed cascade (lead-written copies of the `RegCascade` proofs) -/

/-- Planes `m − 1` down to `0`, angles from the words of `rA`, signed kicks. -/
noncomputable def regCascadeSProgram {Var : Type} (v : Var) (b : ℕ) {N : ℕ}
    (rT : QRegister N n) (rA : QRegister (N * b) n) (hTA : rT.DisjointWires rA)
    (rS : QRegister (2 * b) n) (rCat : QRegister b n) : (m : ℕ) → m < N → DynamicCircuit Var n
  | 0, _ => .circuit .identity
  | m + 1, hm =>
      .seq (regPlaneSProgram v b false (rT.compose (pairAdj N m hm)) (angleWord b m rA (by omega))
          (rcDisj rT rA hTA m hm) rS rCat)
        (regCascadeSProgram v b rT rA hTA rS rCat m (by omega))

/-- Inverse planes `0` up to `m − 1`, angles from the words of `rA`, signed kicks. -/
noncomputable def regCascadeInvSProgram {Var : Type} (v : Var) (b : ℕ) {N : ℕ}
    (rT : QRegister N n) (rA : QRegister (N * b) n) (hTA : rT.DisjointWires rA)
    (rS : QRegister (2 * b) n) (rCat : QRegister b n) : (m : ℕ) → m < N → DynamicCircuit Var n
  | 0, _ => .circuit .identity
  | m + 1, hm =>
      .seq (regCascadeInvSProgram v b rT rA hTA rS rCat m (by omega))
        (regPlaneSProgram v b true (rT.compose (pairAdj N m hm)) (angleWord b m rA (by omega))
          (rcDisj rT rA hTA m hm) rS rCat)

theorem rcsPlaneLift {Var : Type} [DecidableEq Var] [NeZero (2 ^ n)] (v : Var) (b : ℕ)
    (hb : 2 ≤ b) (inv : Bool) {N : ℕ} (rT : QRegister N n) (rA : QRegister (N * b) n)
    (hTA : rT.DisjointWires rA) (rS : QRegister (2 * b) n) (rCat : QRegister b n)
    (hsc : rS.DisjointWires rCat) (hdisj : (rT.concat rA hTA).DisjointWires (rS.concat rCat hsc))
    (m : ℕ) (hm : m + 1 < N) (hq : m * b + b ≤ N * b) :
    CatKet (rT.concat rA hTA) rS rCat hsc
      (regPlaneSProgram v b inv (rT.compose (pairAdj N m hm)) (angleWord b m rA (by omega))
        (rcDisj rT rA hTA m hm) rS rCat).compile
      (blockDiag fun x : Fin (2 ^ (N * b)) ↦ (pairAdj N m hm).embedUnitary
        (givensPlaneUnitary (regPlaneAngle b inv ((QRegister.block (m * b) b hq).extractIndex x)))) := by
  have hd' := hdisj.compose_left (lrReg (pairAdj N m hm) (QRegister.block (m * b) b hq))
  rw [concat_compose_lrReg] at hd'
  have hp0 : CatKet ((rT.concat rA hTA).compose
      (lrReg (pairAdj N m hm) (QRegister.block (m * b) b hq))) rS rCat hsc
      (regPlaneSProgram v b inv (rT.compose (pairAdj N m hm)) (angleWord b m rA (by omega))
        (rcDisj rT rA hTA m hm) rS rCat).compile
      (blockDiag fun a ↦ givensPlaneUnitary (regPlaneAngle b inv a)) := by
    rw [concat_compose_lrReg]
    exact regPlaneS_catKet v b hb inv (rT.compose (pairAdj N m hm)) (angleWord b m rA (by omega))
      (rcDisj rT rA hTA m hm) rS rCat hsc hd'
  have hp := CatKet.compose (outer := rT.concat rA hTA)
    (lrReg (pairAdj N m hm) (QRegister.block (m * b) b hq)) hp0
  rw [embedUnitary_lrReg_blockDiag] at hp
  exact hp

theorem regCascadeS_catKet {Var : Type} [DecidableEq Var] [NeZero (2 ^ n)] (v : Var) (b : ℕ)
    (hb : 2 ≤ b) {N : ℕ} (rT : QRegister N n) (rA : QRegister (N * b) n)
    (hTA : rT.DisjointWires rA) (rS : QRegister (2 * b) n) (rCat : QRegister b n)
    (hsc : rS.DisjointWires rCat) (hdisj : (rT.concat rA hTA).DisjointWires (rS.concat rCat hsc))
    (m : ℕ) (hm : m < N) :
    CatKet (rT.concat rA hTA) rS rCat hsc
      (regCascadeSProgram v b rT rA hTA rS rCat m hm).compile
      (blockDiag fun x ↦ givensCascadePrefix N (givensLeafAngle N b (angleVec N b x)) m hm) := by
  induction m with
  | zero =>
      have h := CatKet.circuit (Var := Var) (rT.concat rA hTA) rS rCat hsc Circuit.identity
      have e : (blockDiag fun x : Fin (2 ^ (N * b)) ↦
          givensCascadePrefix N (givensLeafAngle N b (angleVec N b x)) 0 hm) =
          Circuit.identity.eval := by
        simp only [givensCascadePrefix, Circuit.eval_identity]
        exact blockDiag_one
      simp only [regCascadeSProgram, DynamicCircuit.compile_circuit]
      rw [e]
      exact h
  | succ m ih =>
      have hq : m * b + b ≤ N * b := angleWord_le N b m (by omega)
      have hp := rcsPlaneLift v b hb false rT rA hTA rS rCat hsc hdisj m hm hq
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
      simp only [regCascadeSProgram, DynamicCircuit.compile_seq]
      rw [e]
      exact h

theorem regCascadeInvS_catKet {Var : Type} [DecidableEq Var] [NeZero (2 ^ n)] (v : Var) (b : ℕ)
    (hb : 2 ≤ b) {N : ℕ} (rT : QRegister N n) (rA : QRegister (N * b) n)
    (hTA : rT.DisjointWires rA) (rS : QRegister (2 * b) n) (rCat : QRegister b n)
    (hsc : rS.DisjointWires rCat) (hdisj : (rT.concat rA hTA).DisjointWires (rS.concat rCat hsc))
    (m : ℕ) (hm : m < N) :
    CatKet (rT.concat rA hTA) rS rCat hsc
      (regCascadeInvSProgram v b rT rA hTA rS rCat m hm).compile
      (blockDiag fun x ↦ (givensCascadePrefix N (givensLeafAngle N b (angleVec N b x)) m hm)⁻¹) := by
  induction m with
  | zero =>
      have h := CatKet.circuit (Var := Var) (rT.concat rA hTA) rS rCat hsc Circuit.identity
      have e : (blockDiag fun x : Fin (2 ^ (N * b)) ↦
          (givensCascadePrefix N (givensLeafAngle N b (angleVec N b x)) 0 hm)⁻¹) =
          Circuit.identity.eval := by
        simp only [givensCascadePrefix, inv_one, Circuit.eval_identity]
        exact blockDiag_one
      simp only [regCascadeInvSProgram, DynamicCircuit.compile_circuit]
      rw [e]
      exact h
  | succ m ih =>
      have hq : m * b + b ≤ N * b := angleWord_le N b m (by omega)
      have hp := rcsPlaneLift v b hb true rT rA hTA rS rCat hsc hdisj m hm hq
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
      simp only [regCascadeInvSProgram, DynamicCircuit.compile_seq]
      rw [e]
      exact h

theorem regCascadeS_count {Var : Type} (v : Var) (b : ℕ) {N : ℕ} (rT : QRegister N n)
    (rA : QRegister (N * b) n) (hTA : rT.DisjointWires rA) (rS : QRegister (2 * b) n)
    (rCat : QRegister b n) (m : ℕ) (hm : m < N) :
    (regCascadeSProgram v b rT rA hTA rS rCat m hm).count PrimitiveGate.TOFF = 0 ∧
      (regCascadeSProgram v b rT rA hTA rS rCat m hm).count PrimitiveGate.T ≤ 8 * m * (b - 1) := by
  induction m with
  | zero => simp [regCascadeSProgram]
  | succ m ih =>
      obtain ⟨a, c⟩ := regPlaneS_count v b false (rT.compose (pairAdj N m hm))
        (angleWord b m rA (by omega)) (rcDisj rT rA hTA m hm) rS rCat
      obtain ⟨a', c'⟩ := ih (by omega)
      simp only [regCascadeSProgram, DynamicCircuit.count]
      have e : 8 * (m + 1) * (b - 1) = 8 * m * (b - 1) + 8 * (b - 1) := by ring
      rw [e]
      exact ⟨by omega, by omega⟩

theorem regCascadeInvS_count {Var : Type} (v : Var) (b : ℕ) {N : ℕ} (rT : QRegister N n)
    (rA : QRegister (N * b) n) (hTA : rT.DisjointWires rA) (rS : QRegister (2 * b) n)
    (rCat : QRegister b n) (m : ℕ) (hm : m < N) :
    (regCascadeInvSProgram v b rT rA hTA rS rCat m hm).count PrimitiveGate.TOFF = 0 ∧
      (regCascadeInvSProgram v b rT rA hTA rS rCat m hm).count PrimitiveGate.T ≤
        8 * m * (b - 1) := by
  induction m with
  | zero => simp [regCascadeInvSProgram]
  | succ m ih =>
      obtain ⟨a, c⟩ := regPlaneS_count v b true (rT.compose (pairAdj N m hm))
        (angleWord b m rA (by omega)) (rcDisj rT rA hTA m hm) rS rCat
      obtain ⟨a', c'⟩ := ih (by omega)
      simp only [regCascadeInvSProgram, DynamicCircuit.count]
      have e : 8 * (m + 1) * (b - 1) = 8 * m * (b - 1) + 8 * (b - 1) := by ring
      rw [e]
      exact ⟨by omega, by omega⟩

end QC14.RegKickS
