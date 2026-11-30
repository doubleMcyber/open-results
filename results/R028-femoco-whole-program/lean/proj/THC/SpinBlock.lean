/-
Copyright 2026 doubleMcyber. Licensed under the Apache License, Version 2.0.
-/
module

public import THC.GivensCascade
public import THC.RouteA.Engine.JordanWignerOrbitalAlgebra

/-!
# The orbital reflection on the spec's spin-orbital register (QC14 milestone A4)

The spec numbers spin orbital `(p, σ)` as wire `2p + σ` of a `2N`-qubit register, and its
Jordan–Wigner string runs over every lower wire, of both spins. A3 realizes `1 - 2 n_u` for the
string over one spin only. The two differ by a diagonal sign `S = parityFixSign N σ`, the product of
`CZ(w, w')` over wires `w` of spin `σ` and lower wires `w'` of the other spin:

    jwAnnihilate (2N) (2p + σ) = S · (spinReg N σ).embedMatrix (jwAnnihilate N p) · S.

Annihilating at `w` changes `S` by exactly the parity of the other-spin wires below `w`, which is the
missing part of the string. `S` is real, diagonal and squares to one, so the identity passes to
`orbitalNumberOp` and `orbitalReflection`. The circuit is `parityFix ; A3 on spin σ ; parityFix`,
Clifford around A3, so the T count is A3's: `16 (N - 1) (b - 1)`, no Toffoli.
-/

@[expose] public section

namespace QC14.SpinBlock

open QuantumComputation QuantumComputation.Specs Matrix
open QuantumComputation.Specs.ArcsinImpl
open QC14.Catalytic QC14.GivensPlane QC14.GivensCascade
open QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution.GivensOps
open QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution.OrbitalBridge (orbitalReflection)
open Operator QProg Function
open scoped Matrix ComplexOrder MatrixOrder

variable {n : ℕ}

/-- The spin-`σ` wires `2q + σ` of the `2N`-qubit spin-orbital register. -/
def spinReg (N : ℕ) (σ : Fin 2) : QRegister N (2 * N) where
  wires := ⟨fun q ↦ spinOrbital N q σ, fun p q h ↦ by
    simp only [spinOrbital, Fin.mk.injEq] at h
    exact Fin.ext (by omega)⟩

/-- `CZ` on wires `a ≠ c`, as `H_c · CNOT(a → c) · H_c`; the identity when `a = c`. -/
def czGate (a c : Wire n) : Circuit n :=
  if h : a ≠ c then .seq (Circuit.H c) (.seq (Circuit.CNOT a c h) (Circuit.H c)) else .identity

/-- `CZ` gates in sequence. -/
def czCircuit : List (Wire n × Wire n) → Circuit n
  | [] => .identity
  | x :: xs => .seq (czGate x.1 x.2) (czCircuit xs)

/-- Pairs `(w, w')`: `w` of spin `σ`, `w'` of the other spin, `w' < w`. -/
def czPairs (N : ℕ) (σ : Fin 2) : List (Wire (2 * N) × Wire (2 * N)) :=
  ((List.finRange (2 * N)).flatMap fun a ↦ (List.finRange (2 * N)).map fun c ↦ (a, c)).filter
    fun x ↦ x.1.val % 2 = σ.val ∧ x.2.val % 2 ≠ σ.val ∧ x.2 < x.1

/-- The Clifford parity fix for spin `σ`. -/
def parityFix (N : ℕ) (σ : Fin 2) : Circuit (2 * N) := czCircuit (czPairs N σ)

/-- The `±1` diagonal of `parityFix`. -/
noncomputable def parityFixSign (N : ℕ) (σ : Fin 2) (i : Fin (2 ^ (2 * N))) : ℂ :=
  (-1) ^ ((czPairs N σ).map fun x ↦
    (basisBits (2 * N) i x.1).val * (basisBits (2 * N) i x.2).val).sum

/-- Local one-wire diagonals, written through `Fin.val` so that `fin_cases` closes them. -/
private def d0 : Fin (2 ^ 1) → ℂ := fun x ↦ if x.val = 0 then 1 else 0
private def d1 : Fin (2 ^ 1) → ℂ := fun x ↦ if x.val = 0 then 0 else 1
private def dz : Fin (2 ^ 1) → ℂ := fun x ↦ (-1 : ℂ) ^ x.val

private theorem bit1_val (x : Fin (2 ^ 1)) : (basisBits 1 x 0).val = x.val := by
  have h := x.isLt
  norm_num at h
  rw [basisBits_eq_div_mod, ZMod.val_natCast]
  simp only [Fin.val_zero, pow_zero, Nat.div_one]
  omega

private theorem extract_val (a : Wire n) (i : Fin (2 ^ n)) :
    ((QRegister.singleton a).extractIndex i).val = (basisBits n i a).val := by
  rw [← bit1_val, QRegister.basisBits_extractIndex]
  rfl

private theorem single_ne (x y : Fin (2 ^ 1))
    (h : (Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ℂ)) x y ≠ 0) : x.val = 0 ∧ y.val = 1 := by
  fin_cases x <;> fin_cases y <;> simp_all [Matrix.single_apply]

private theorem emb_diag (a : Wire n) (d : Fin (2 ^ 1) → ℂ) :
    (QRegister.singleton a).embedMatrix (diagonal d) =
      diagonal fun i ↦ d ((QRegister.singleton a).extractIndex i) :=
  QRegister.embedMatrix_diagonal _ _

private theorem emb0_d0 :
    (QRegister.singleton (0 : Wire 2)).embedMatrix (diagonal d0) = diagonal ![1, 0, 1, 0] := by
  ext i j
  rw [singleton0_embedMatrix_apply']
  fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal_apply, d0]

private theorem emb0_d1 :
    (QRegister.singleton (0 : Wire 2)).embedMatrix (diagonal d1) = diagonal ![0, 1, 0, 1] := by
  ext i j
  rw [singleton0_embedMatrix_apply']
  fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal_apply, d1]

private theorem emb1_X :
    (QRegister.singleton (1 : Wire 2)).embedMatrix Qubit.X.1 =
      !![0, 0, 1, 0; 0, 0, 0, 1; 1, 0, 0, 0; 0, 1, 0, 0] := by
  ext i j
  rw [singleton1_embedMatrix_apply']
  fin_cases i <;> fin_cases j <;> simp [Qubit.X]

private theorem cnot_local :
    (PrimitiveGate.eval .cnot).1 =
      (QRegister.singleton (0 : Wire 2)).embedMatrix (diagonal d0) +
        (QRegister.singleton (0 : Wire 2)).embedMatrix (diagonal d1) *
          (QRegister.singleton (1 : Wire 2)).embedMatrix Qubit.X.1 := by
  have h := CN_val
  rw [QRegister.pair_zero_one_eq_whole, QRegister.whole_embedMatrix] at h
  rw [h, emb0_d0, emb0_d1, emb1_X]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_four, Matrix.diagonal_apply]

private theorem cnot_global (a c : Wire n) (h : a ≠ c) :
    (QRegister.pair a c h).embedMatrix (PrimitiveGate.eval .cnot).1 =
      (QRegister.singleton a).embedMatrix (diagonal d0) +
        (QRegister.singleton a).embedMatrix (diagonal d1) *
          (QRegister.singleton c).embedMatrix Qubit.X.1 := by
  have e0 : QRegister.singleton a =
      (QRegister.pair a c h).compose (QRegister.singleton (0 : Wire 2)) := rfl
  have e1 : QRegister.singleton c =
      (QRegister.pair a c h).compose (QRegister.singleton (1 : Wire 2)) := rfl
  rw [e0, e1]
  simp only [QRegister.embedMatrix_compose]
  rw [← QRegister.embedMatrix_mul, ← QRegister.embedMatrix_add, ← cnot_local]

private theorem dz_eq : Qubit.Z.1 = diagonal dz := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Qubit.Z, Matrix.diagonal_apply, dz]

private theorem czGate_val (a c : Wire n) (h : a ≠ c) :
    (czGate a c).eval.1 =
      (QRegister.singleton a).embedMatrix (diagonal d0) +
        (QRegister.singleton a).embedMatrix (diagonal d1) *
          (QRegister.singleton c).embedMatrix Qubit.Z.1 := by
  have hdis := QRegister.singleton_disjoint h
  have e : (czGate a c).eval.1 =
      (QRegister.singleton c).embedMatrix Qubit.H.1 *
        (QRegister.pair a c h).embedMatrix (PrimitiveGate.eval .cnot).1 *
        (QRegister.singleton c).embedMatrix Qubit.H.1 := by
    unfold czGate; rw [dif_pos h]; rfl
  have hH : (QRegister.singleton c).embedMatrix Qubit.H.1 *
      (QRegister.singleton c).embedMatrix Qubit.H.1 = 1 := by
    rw [← QRegister.embedMatrix_mul]
    have : Qubit.H.1 * Qubit.H.1 = 1 := congrArg Subtype.val Qubit.H_sq
    rw [this, QRegister.embedMatrix_one]
  have hHXH : (QRegister.singleton c).embedMatrix Qubit.H.1 *
      (QRegister.singleton c).embedMatrix Qubit.X.1 *
      (QRegister.singleton c).embedMatrix Qubit.H.1 =
      (QRegister.singleton c).embedMatrix Qubit.Z.1 := by
    rw [← QRegister.embedMatrix_mul, ← QRegister.embedMatrix_mul]
    have : Qubit.H * Qubit.X * Qubit.H = Qubit.Z := by
      rw [Qubit.H_mul_X_eq_Z_mul_H, mul_assoc, Qubit.H_sq, mul_one]
    exact congrArg (fun U : Unitary (2 ^ 1) ↦ (QRegister.singleton c).embedMatrix U.1) this
  have c0 := QRegister.embedMatrix_comm_of_disjoint _ _ hdis (diagonal d0) Qubit.H.1
  have c1 := QRegister.embedMatrix_comm_of_disjoint _ _ hdis (diagonal d1) Qubit.H.1
  rw [e, cnot_global, ← hHXH]
  set Ha := (QRegister.singleton c).embedMatrix Qubit.H.1
  set Xc := (QRegister.singleton c).embedMatrix Qubit.X.1
  set P0 := (QRegister.singleton a).embedMatrix (diagonal d0)
  set P1 := (QRegister.singleton a).embedMatrix (diagonal d1)
  calc Ha * (P0 + P1 * Xc) * Ha = (Ha * P0) * Ha + (Ha * P1) * Xc * Ha := by noncomm_ring
    _ = P0 + P1 * (Ha * Xc * Ha) := by
      rw [← c0, ← c1]
      calc P0 * Ha * Ha + P1 * Ha * Xc * Ha = P0 * (Ha * Ha) + P1 * (Ha * Xc * Ha) := by
            noncomm_ring
        _ = _ := by rw [hH, mul_one]

theorem czGate_eval (a c : Wire n) (h : a ≠ c) :
    (czGate a c).eval.1 =
      diagonal fun i ↦ (-1 : ℂ) ^ ((basisBits n i a).val * (basisBits n i c).val) := by
  rw [czGate_val a c h, dz_eq, emb_diag, emb_diag, emb_diag, Matrix.diagonal_mul_diagonal,
    Matrix.diagonal_add]
  congr 1
  funext i
  simp only [d0, d1, dz, extract_val]
  have ha : (basisBits n i a).val = 0 ∨ (basisBits n i a).val = 1 := by
    have := ZMod.val_lt (basisBits n i a); omega
  rcases ha with ha | ha <;> simp [ha]

theorem czCircuit_eval (l : List (Wire n × Wire n)) (hl : ∀ x ∈ l, x.1 ≠ x.2) :
    (czCircuit l).eval.1 =
      diagonal fun i ↦ (-1 : ℂ) ^ (l.map fun x ↦
        (basisBits n i x.1).val * (basisBits n i x.2).val).sum := by
  induction l with
  | nil => simp [czCircuit]
  | cons x xs ih =>
    have hx := hl x List.mem_cons_self
    have hxs := ih fun y hy ↦ hl y (List.mem_cons_of_mem _ hy)
    change (czCircuit xs).eval.1 * (czGate x.1 x.2).eval.1 = _
    rw [hxs, czGate_eval _ _ hx, Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    simp [List.sum_cons, pow_add, mul_comm]

private theorem czPairs_ne (N : ℕ) (σ : Fin 2) : ∀ x ∈ czPairs N σ, x.1 ≠ x.2 := by
  intro x hx heq
  have h := (List.mem_filter.mp hx).2
  simp only [decide_eq_true_eq] at h
  have := congrArg Fin.val heq
  omega

theorem parityFix_eval (N : ℕ) (σ : Fin 2) :
    (parityFix N σ).eval.1 = diagonal (parityFixSign N σ) :=
  czCircuit_eval _ (czPairs_ne N σ)

private theorem czGate_count {a : ℕ} (g : PrimitiveGate a)
    (h1 : (⟨1, PrimitiveGate.h⟩ : Σ b, PrimitiveGate b) ≠ ⟨a, g⟩)
    (h2 : (⟨2, PrimitiveGate.cnot⟩ : Σ b, PrimitiveGate b) ≠ ⟨a, g⟩) (x : Wire n × Wire n) :
    (czGate x.1 x.2).count g = 0 := by
  unfold czGate
  split_ifs <;> simp [Circuit.count, h1, h2]

private theorem czCircuit_count {a : ℕ} (g : PrimitiveGate a)
    (h1 : (⟨1, PrimitiveGate.h⟩ : Σ b, PrimitiveGate b) ≠ ⟨a, g⟩)
    (h2 : (⟨2, PrimitiveGate.cnot⟩ : Σ b, PrimitiveGate b) ≠ ⟨a, g⟩)
    (l : List (Wire n × Wire n)) : (czCircuit l).count g = 0 := by
  induction l with
  | nil => simp [czCircuit]
  | cons x xs ih =>
    simp only [czCircuit, Circuit.count, czGate_count g h1 h2 x, ih]

private theorem list_sum_filter {α : Type*} (L : List α) (P : α → Prop) [DecidablePred P]
    (g : α → ℕ) :
    ((L.filter fun x ↦ decide (P x)).map g).sum = (L.map fun x ↦ if P x then g x else 0).sum := by
  induction L with
  | nil => simp
  | cons x xs ih => by_cases hx : P x <;> simp [List.filter_cons, hx, ih]

private theorem flat_sum {α β : Type*} (L1 : List α) (L2 : List β) (h : α × β → ℕ) :
    ((L1.flatMap fun a ↦ L2.map fun c ↦ (a, c)).map h).sum =
      (L1.map fun a ↦ (L2.map fun c ↦ h (a, c)).sum).sum := by
  induction L1 with
  | nil => simp
  | cons a l ih => simp [List.flatMap_cons, ih, List.map_map, Function.comp_def]

private theorem czPairs_sum (N : ℕ) (σ : Fin 2) (g : Wire (2 * N) × Wire (2 * N) → ℕ) :
    ((czPairs N σ).map g).sum =
      ∑ a : Wire (2 * N), ∑ c : Wire (2 * N),
        if a.val % 2 = σ.val ∧ c.val % 2 ≠ σ.val ∧ c < a then g (a, c) else 0 := by
  unfold czPairs
  rw [list_sum_filter _ (fun x : Wire (2 * N) × Wire (2 * N) ↦
    x.1.val % 2 = σ.val ∧ x.2.val % 2 ≠ σ.val ∧ x.2 < x.1) g, flat_sum]
  simp only [Fin.sum_univ_def]

/-- Flipping bit `w` (spin `σ`) from 0 to 1 changes the exponent of `parityFixSign` by the number of
other-spin bits below `w`. -/
private theorem exponent_flip (N : ℕ) (σ : Fin 2) (w : Wire (2 * N)) (hw : w.val % 2 = σ.val)
    (i j : Fin (2 ^ (2 * N))) (hi : (basisBits (2 * N) i w).val = 0)
    (hj : (basisBits (2 * N) j w).val = 1)
    (hq : ∀ q, q ≠ w → basisBits (2 * N) j q = basisBits (2 * N) i q) :
    ((czPairs N σ).map fun x ↦
        (basisBits (2 * N) j x.1).val * (basisBits (2 * N) j x.2).val).sum =
      ((czPairs N σ).map fun x ↦
        (basisBits (2 * N) i x.1).val * (basisBits (2 * N) i x.2).val).sum +
      ∑ q ∈ Finset.univ.filter (fun q : Wire (2 * N) ↦ q < w ∧ ¬ q.val % 2 = σ.val),
        (basisBits (2 * N) i q).val := by
  have hmap : ((czPairs N σ).map fun x ↦
        (basisBits (2 * N) j x.1).val * (basisBits (2 * N) j x.2).val) =
      (czPairs N σ).map fun x ↦
        ((basisBits (2 * N) i x.1).val * (basisBits (2 * N) i x.2).val +
          if x.1 = w then (basisBits (2 * N) i x.2).val else 0) := by
    refine List.map_congr_left fun x hx ↦ ?_
    have h := (List.mem_filter.mp hx).2
    simp only [decide_eq_true_eq] at h
    have h2 : x.2 ≠ w := fun e ↦ by
      have := congrArg Fin.val e
      omega
    simp only [hq x.2 h2]
    by_cases h1 : x.1 = w
    · rw [if_pos h1, h1, hi, hj]; simp
    · rw [if_neg h1, hq x.1 h1]; simp
  rw [hmap, List.sum_map_add]
  congr 1
  rw [czPairs_sum]
  have step : ∀ a : Wire (2 * N), (∑ c : Wire (2 * N),
      if a.val % 2 = σ.val ∧ c.val % 2 ≠ σ.val ∧ c < a then
        (if (a, c).1 = w then (basisBits (2 * N) i (a, c).2).val else 0) else 0) =
      if a = w then ∑ c : Wire (2 * N),
        if c.val % 2 ≠ σ.val ∧ c < w then (basisBits (2 * N) i c).val else 0 else 0 := by
    intro a
    by_cases ha : a = w
    · subst ha
      simp [hw]
    · simp [ha]
  refine (Finset.sum_congr rfl fun a _ ↦ step a).trans ?_
  rw [Finset.sum_ite_eq']
  simp only [Finset.mem_univ, if_true, Finset.sum_filter]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  by_cases h1 : c < w <;> by_cases h2 : c.val % 2 = σ.val <;> simp [h1, h2]

/-- Splitting the full string at wire `w = 2p + σ` into same-spin and other-spin parts. -/
private theorem string_split (N : ℕ) (σ : Fin 2) (p : Fin N) (i : Fin (2 ^ (2 * N))) :
    ∑ q ∈ Finset.univ.filter (· < spinOrbital N p σ), (basisBits (2 * N) i q).val =
      (∑ q ∈ Finset.univ.filter (· < p), (basisBits (2 * N) i (spinOrbital N q σ)).val) +
      ∑ q ∈ Finset.univ.filter (fun q : Wire (2 * N) ↦
          q < spinOrbital N p σ ∧ ¬ q.val % 2 = σ.val), (basisBits (2 * N) i q).val := by
  have hσ := σ.isLt
  rw [← Finset.sum_filter_add_sum_filter_not _ (fun q : Wire (2 * N) ↦ q.val % 2 = σ.val),
    Finset.filter_filter, Finset.filter_filter]
  congr 1
  refine Eq.symm (Finset.sum_bij (fun q _ ↦ spinOrbital N q σ) ?_ ?_ ?_ ?_)
  · intro q hq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def] at hq ⊢
    simp only [spinOrbital]
    exact ⟨by omega, by omega⟩
  · intro q1 _ q2 _ h
    simp only [spinOrbital, Fin.mk.injEq] at h
    exact Fin.ext (by omega)
  · intro q hq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def] at hq
    refine ⟨⟨q.val / 2, by omega⟩, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]
      simp only [spinOrbital] at hq
      omega
    · apply Fin.ext
      simp only [spinOrbital]
      omega
  · intro q _
    rfl

private theorem sq_neg_one_pow (e : ℕ) : ((-1 : ℂ) ^ e) * (-1 : ℂ) ^ e = 1 := by
  rw [← mul_pow]; norm_num

theorem jwAnnihilate_spinOrbital (N : ℕ) (σ : Fin 2) (p : Fin N) :
    jwAnnihilate (2 * N) (spinOrbital N p σ) =
      diagonal (parityFixSign N σ) * (spinReg N σ).embedMatrix (jwAnnihilate N p) *
        diagonal (parityFixSign N σ) := by
  have hreg : (spinReg N σ).compose (QRegister.singleton p) =
      QRegister.singleton (spinOrbital N p σ) := rfl
  have hemb : (spinReg N σ).embedMatrix (jwAnnihilate N p) =
      diagonal (fun i ↦ (-1 : ℂ) ^ ∑ q ∈ Finset.univ.filter (· < p),
        (basisBits N ((spinReg N σ).extractIndex i) q).val) *
        (QRegister.singleton (spinOrbital N p σ)).embedMatrix
          (Matrix.single (0 : Fin 2) (1 : Fin 2) 1) := by
    unfold jwAnnihilate
    rw [QRegister.embedMatrix_mul, QRegister.embedMatrix_diagonal,
      ← QRegister.embedMatrix_compose, hreg]
  rw [hemb]
  unfold jwAnnihilate
  set w := spinOrbital N p σ with hw
  ext i j
  simp only [Matrix.mul_diagonal, Matrix.diagonal_mul]
  by_cases hM : (QRegister.singleton w).embedMatrix (Matrix.single (0 : Fin 2) (1 : Fin 2) 1) i j
      = 0
  · rw [hM]; simp
  rw [QRegister.embedMatrix_apply] at hM
  by_cases henv : ((QRegister.singleton w).basisSplitEquiv i).2 =
      ((QRegister.singleton w).basisSplitEquiv j).2
  swap
  · exact absurd (by rw [if_neg henv, mul_zero]) hM
  rw [if_pos henv, mul_one] at hM
  obtain ⟨hx, hy⟩ := single_ne _ _ hM
  rw [extract_val] at hx hy
  have hq : ∀ q, q ≠ w → basisBits (2 * N) j q = basisBits (2 * N) i q := fun q hqw ↦ by
    have h := congrFun henv ⟨q, fun ⟨x, hx⟩ ↦ hqw hx.symm⟩
    rw [QRegister.basisSplitEquiv_apply_snd, QRegister.basisSplitEquiv_apply_snd] at h
    exact h.symm
  have hwσ : w.val % 2 = σ.val := by
    simp only [hw, spinOrbital]; have := σ.isLt; omega
  have hflip := exponent_flip N σ w hwσ i j hx hy hq
  have hsplit : ∑ q ∈ Finset.univ.filter (· < w), (basisBits (2 * N) i q).val =
      (∑ q ∈ Finset.univ.filter (· < p), (basisBits (2 * N) i (spinOrbital N q σ)).val) +
      ∑ q ∈ Finset.univ.filter (fun q : Wire (2 * N) ↦
          q < w ∧ ¬ q.val % 2 = σ.val), (basisBits (2 * N) i q).val := string_split N σ p i
  have hD : ∀ q : Fin N, basisBits N ((spinReg N σ).extractIndex i) q =
      basisBits (2 * N) i (spinOrbital N q σ) := fun q ↦ by
    rw [QRegister.basisBits_extractIndex]; rfl
  simp only [hD, parityFixSign]
  rw [hflip, hsplit]
  generalize ((czPairs N σ).map fun x ↦
      (basisBits (2 * N) i x.1).val * (basisBits (2 * N) i x.2).val).sum = e
  generalize (∑ q ∈ Finset.univ.filter (· < p),
      (basisBits (2 * N) i (spinOrbital N q σ)).val) = a
  generalize (∑ q ∈ Finset.univ.filter (fun q : Wire (2 * N) ↦
      q < w ∧ ¬ q.val % 2 = σ.val), (basisBits (2 * N) i q).val) = t
  have key : (-1 : ℂ) ^ e * (-1 : ℂ) ^ a * (-1 : ℂ) ^ (e + t) = (-1 : ℂ) ^ (a + t) := by
    calc (-1 : ℂ) ^ e * (-1 : ℂ) ^ a * (-1 : ℂ) ^ (e + t)
        = ((-1 : ℂ) ^ e * (-1 : ℂ) ^ e) * ((-1 : ℂ) ^ a * (-1 : ℂ) ^ t) := by
          rw [pow_add]; ring
      _ = _ := by rw [sq_neg_one_pow, one_mul, pow_add]
  rw [← key]
  ring

private theorem sign_mul_self (N : ℕ) (σ : Fin 2) :
    diagonal (parityFixSign N σ) * diagonal (parityFixSign N σ) = 1 := by
  rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext i
  exact sq_neg_one_pow _

private theorem sign_conjTranspose (N : ℕ) (σ : Fin 2) :
    (diagonal (parityFixSign N σ))ᴴ = diagonal (parityFixSign N σ) := by
  rw [Matrix.diagonal_conjTranspose]
  congr 1
  funext i
  simp [parityFixSign, star_pow]

theorem orbitalNumberOp_eq_parityFix (N : ℕ) (χ : Fin N → ℝ) (σ : Fin 2) :
    orbitalNumberOp N χ σ =
      diagonal (parityFixSign N σ) * (spinReg N σ).embedMatrix (singleSpinOrbitalNumberOp N χ) *
        diagonal (parityFixSign N σ) := by
  set S := diagonal (parityFixSign N σ) with hS
  have hSS : S * S = 1 := sign_mul_self N σ
  have hSh : Sᴴ = S := sign_conjTranspose N σ
  set B : Matrix (Fin (2 ^ N)) (Fin (2 ^ N)) ℂ := ∑ p : Fin N, (χ p : ℂ) • jwAnnihilate N p
    with hB
  have hb : ∑ p : Fin N, (χ p : ℂ) • jwAnnihilate (2 * N) (spinOrbital N p σ) =
      S * (spinReg N σ).embedMatrix B * S := by
    rw [hB, QRegister.embedMatrix_sum, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [QRegister.embedMatrix_smul, jwAnnihilate_spinOrbital, Matrix.mul_smul,
      Matrix.smul_mul]
  have hbh : (S * (spinReg N σ).embedMatrix B * S)ᴴ = S * (spinReg N σ).embedMatrix Bᴴ * S := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hSh, QRegister.embedMatrix_conjTranspose]
    simp only [Matrix.mul_assoc]
  have hnum : singleSpinOrbitalNumberOp N χ = Bᴴ * B := rfl
  unfold orbitalNumberOp
  simp only []
  rw [hb, hbh, hnum, QRegister.embedMatrix_mul]
  calc S * (spinReg N σ).embedMatrix Bᴴ * S * (S * (spinReg N σ).embedMatrix B * S)
      = S * (spinReg N σ).embedMatrix Bᴴ * (S * S) * (spinReg N σ).embedMatrix B * S := by
        simp only [Matrix.mul_assoc]
    _ = _ := by rw [hSS]; simp only [Matrix.mul_one, Matrix.mul_assoc]

theorem orbitalReflection_eq_parityFix (N : ℕ) (χ : Fin N → ℝ) (σ : Fin 2) :
    orbitalReflection N χ σ =
      diagonal (parityFixSign N σ) *
        (spinReg N σ).embedMatrix (1 - (2 : ℂ) • singleSpinOrbitalNumberOp N χ) *
          diagonal (parityFixSign N σ) := by
  have hSS := sign_mul_self N σ
  have e : (spinReg N σ).embedMatrix (1 - (2 : ℂ) • singleSpinOrbitalNumberOp N χ) =
      1 - (2 : ℂ) • (spinReg N σ).embedMatrix (singleSpinOrbitalNumberOp N χ) := by
    have h := QRegister.embedMatrix_add (spinReg N σ) (1 - (2 : ℂ) • singleSpinOrbitalNumberOp N χ)
      ((2 : ℂ) • singleSpinOrbitalNumberOp N χ)
    rw [sub_add_cancel, QRegister.embedMatrix_one, QRegister.embedMatrix_smul] at h
    exact eq_sub_of_add_eq h.symm
  unfold orbitalReflection
  rw [orbitalNumberOp_eq_parityFix, e]
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_smul, Matrix.smul_mul, hSS]

/-- The spec's orbital reflection for spin `σ` at `u = givensLeaf b k`. -/
noncomputable def spinReflectProgram {Var : Type} (v : Var) (b : ℕ) {N : ℕ} [NeZero N]
    (k : Fin N → ℤ) (σ : Fin 2) (rT : QRegister (2 * N) n) (rS : QRegister (2 * b) n)
    (rCat : QRegister b n) (hcT : rCat.DisjointWires rT) : DynamicCircuit Var n :=
  .seq (.circuit ((parityFix N σ).onRegister rT))
    (.seq (leafReflectProgram v b k (rT.compose (spinReg N σ)) rS rCat (hcT.compose_right _))
      (.circuit ((parityFix N σ).onRegister rT)))

/-- `1 - 2 · orbitalNumberOp N (givensLeaf b k) σ` exactly, catalyst restored. -/
theorem spinReflect_catKet {Var : Type} [DecidableEq Var] [NeZero (2 ^ n)] (v : Var) (b : ℕ)
    {N : ℕ} [NeZero N] (k : Fin N → ℤ) (σ : Fin 2) (rT : QRegister (2 * N) n)
    (rS : QRegister (2 * b) n) (rCat : QRegister b n) (hcT : rCat.DisjointWires rT)
    (hsc : rS.DisjointWires rCat) (hdisj : rT.DisjointWires (rS.concat rCat hsc)) :
    ∃ U : Unitary (2 ^ (2 * N)),
      U.1 = orbitalReflection N (givensLeaf b k) σ ∧
      CatKet rT rS rCat hsc (spinReflectProgram v b k σ rT rS rCat hcT).compile U := by
  obtain ⟨Ul, hUl, hcat⟩ := leafReflect_catKet v b k (rT.compose (spinReg N σ)) rS rCat
    (hcT.compose_right _) hsc (hdisj.compose_left _)
  have hc := CatKet.circuit (Var := Var) rT rS rCat hsc (parityFix N σ)
  have hl := CatKet.compose (outer := rT) (spinReg N σ) hcat
  refine ⟨(parityFix N σ).eval * (spinReg N σ).embedUnitary Ul * (parityFix N σ).eval, ?_, ?_⟩
  · rw [orbitalReflection_eq_parityFix]
    change (parityFix N σ).eval.1 * (spinReg N σ).embedMatrix Ul.1 * (parityFix N σ).eval.1 = _
    rw [parityFix_eval, hUl]
  · have h := CatKet.seq hdisj hc (CatKet.seq hdisj hl hc)
    simp only [spinReflectProgram, DynamicCircuit.compile_seq, DynamicCircuit.compile_circuit]
    exact h

theorem spinReflect_count {Var : Type} (v : Var) (b : ℕ) {N : ℕ} [NeZero N] (k : Fin N → ℤ)
    (σ : Fin 2) (rT : QRegister (2 * N) n) (rS : QRegister (2 * b) n) (rCat : QRegister b n)
    (hcT : rCat.DisjointWires rT) :
    (spinReflectProgram v b k σ rT rS rCat hcT).count PrimitiveGate.TOFF = 0 ∧
      (spinReflectProgram v b k σ rT rS rCat hcT).count PrimitiveGate.T ≤
        16 * (N - 1) * (b - 1) := by
  obtain ⟨a, c⟩ := leafReflect_count v b k (rT.compose (spinReg N σ)) rS rCat
    (hcT.compose_right _)
  have hO : ((parityFix N σ).onRegister rT).count PrimitiveGate.TOFF = 0 := by
    rw [Circuit.count_onRegister]; exact czCircuit_count _ (by decide) (by decide) _
  have hT : ((parityFix N σ).onRegister rT).count PrimitiveGate.T = 0 := by
    rw [Circuit.count_onRegister]; exact czCircuit_count _ (by decide) (by decide) _
  simp only [spinReflectProgram, DynamicCircuit.count, hO, hT]
  omega

end QC14.SpinBlock
