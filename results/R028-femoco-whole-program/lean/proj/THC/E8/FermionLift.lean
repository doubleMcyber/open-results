/-
Copyright 2026 Google LLC (DeepMind lean-discoveries); adaptations 2026 doubleMcyber.
Licensed under the Apache License, Version 2.0.
-/
module

public import THC.E8.Variational

/-!
# Fermionic lift of a real orthogonal orbital rotation (QC14 P8, E8)

Generic in `N`. Jordan-Wigner CAR and orbital reflections from DeepMind's `FermionPerm.lean`
(Parts 1 and 2), the Householder lift from `TightGapDeep63Base.lean`, and the conjugation identity
for `thcHamiltonian` with a general symmetric one-body matrix.
-/

@[expose] public section

namespace QC14.E8

open Matrix Operator QuantumComputation.Specs
open scoped Matrix

local instance (priority := 100000) instNeZeroTwoPowE8F (k : ℕ) : NeZero (2 ^ k) :=
  ⟨Nat.pos_iff_ne_zero.mp (Nat.two_pow_pos k)⟩

-- Adapted from DeepMind lean-discoveries a88de8f, FermionPerm.lean lines 44 to 636 (Apache 2.0)
/-!
## Part 1: Jordan–Wigner Parity Strings & Canonical Anticommutation Relations
-/

/-- Diagonal parity string $\prod_{q \in s} Z_q$ on `k` wires. -/
noncomputable def jwParity (k : ℕ) (s : Finset (Fin k)) : Operator (2 ^ k) :=
  Matrix.diagonal fun i ↦ (-1 : ℂ) ^ ∑ q ∈ s, (basisBits k i q).val

/-- Local lowering operator $(|0\rangle\langle 1|)_j$ embedded on wire `j` of `k` wires. -/
noncomputable def jwLowering (k : ℕ) (j : Fin k) : Operator (2 ^ k) :=
  (QRegister.singleton j).embedMatrix (Matrix.single (0 : Fin 2) (1 : Fin 2) 1)

theorem jwAnnihilate_eq_jwParity_mul_jwLowering (k : ℕ) (j : Fin k) :
    jwAnnihilate k j = jwParity k (Finset.univ.filter (· < j)) * jwLowering k j := rfl

@[simp]
theorem jwParity_empty (k : ℕ) : jwParity k ∅ = 1 := by
  simp [jwParity]

@[simp]
theorem jwParity_conjTranspose (k : ℕ) (s : Finset (Fin k)) :
    (jwParity k s)ᴴ = jwParity k s := by
  rw [jwParity, Matrix.diagonal_conjTranspose]
  congr 1
  ext i
  simp

@[simp]
theorem jwParity_mul_self (k : ℕ) (s : Finset (Fin k)) :
    jwParity k s * jwParity k s = 1 := by
  rw [jwParity, Matrix.diagonal_mul_diagonal]
  convert Matrix.diagonal_one (n := Fin (2 ^ k)) (α := ℂ) with i
  rw [← pow_add, ← two_mul, pow_mul]
  norm_num

theorem jwParity_comm (k : ℕ) (s t : Finset (Fin k)) :
    jwParity k s * jwParity k t = jwParity k t * jwParity k s := by
  simp only [jwParity, Matrix.diagonal_mul_diagonal, mul_comm]

theorem jwParity_union_of_disjoint {k : ℕ} {s t : Finset (Fin k)} (hst : Disjoint s t) :
    jwParity k (s ∪ t) = jwParity k s * jwParity k t := by
  simp only [jwParity, Matrix.diagonal_mul_diagonal, Finset.sum_union hst, pow_add]

theorem jwParity_cons {k : ℕ} (q : Fin k) (s : Finset (Fin k)) (hq : q ∉ s) :
    jwParity k (Finset.cons q s hq) = jwParity k {q} * jwParity k s := by
  rw [Finset.cons_eq_insert, ← Finset.singleton_union]
  exact jwParity_union_of_disjoint (Finset.disjoint_singleton_left.mpr hq)

private lemma qubit_z_eq_diagonal :
    Qubit.Z.1 = Matrix.diagonal (fun b : Fin 2 ↦ (-1 : ℂ) ^ b.val) := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp [Qubit.Z]

private lemma basisBits_one_val (x : Fin (2 ^ 1)) :
    (basisBits 1 x 0).val = x.val := by
  fin_cases x <;> decide

private lemma singleton_extractIndex_val {k : ℕ} (q : Fin k) (i : Fin (2 ^ k)) :
    ((QRegister.singleton q).extractIndex i).val = (basisBits k i q).val := by
  rw [← basisBits_one_val ((QRegister.singleton q).extractIndex i),
    QRegister.basisBits_extractIndex, QRegister.singleton_apply]

theorem jwParity_singleton (k : ℕ) (q : Fin k) :
    jwParity k {q} = (QRegister.singleton q).embedMatrix Qubit.Z.1 := by
  rw [qubit_z_eq_diagonal, QRegister.embedMatrix_diagonal, jwParity]
  congr 1
  ext i
  rw [Finset.sum_singleton, singleton_extractIndex_val]

theorem compose_singleton {n k : ℕ} (r : QRegister k n) (q : Fin k) :
    r.compose (QRegister.singleton q) = QRegister.singleton (r q) := by
  ext i
  fin_cases i
  rfl

theorem embedMatrix_jwParity {n k : ℕ} (r : QRegister k n) (s : Finset (Fin k)) :
    r.embedMatrix (jwParity k s) = jwParity n (s.map r.wires) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons q t hqt ih =>
      have hqt' : r q ∉ t.map r.wires := by simp [hqt]
      rw [jwParity_cons, r.embedMatrix_mul, ih, jwParity_singleton,
        ← QRegister.embedMatrix_compose, compose_singleton, ← jwParity_singleton,
        Finset.map_cons, jwParity_cons _ _ hqt']

theorem jwParity_comm_embedMatrix_of_not_mem {k m : ℕ} (s : Finset (Fin k))
    (r : QRegister m k) (hr : ∀ x : Fin m, r x ∉ s) (A : Operator (2 ^ m)) :
    jwParity k s * r.embedMatrix A = r.embedMatrix A * jwParity k s := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons q t hqt ih =>
      have hdisj : (QRegister.singleton q).DisjointWires r := by
        rw [QRegister.disjoint_iff]
        intro a b hab
        fin_cases a
        exact hr b (Finset.mem_cons.mpr (Or.inl hab.symm))
      have hrt : ∀ x : Fin m, r x ∉ t := fun x hx ↦ hr x (Finset.mem_cons_of_mem hx)
      rw [jwParity_cons q t hqt, jwParity_singleton, Matrix.mul_assoc, ih hrt,
        ← Matrix.mul_assoc, QRegister.embedMatrix_comm_of_disjoint _ _ hdisj, Matrix.mul_assoc,
        ← jwParity_singleton]

private lemma single01_mul_self :
    (Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ℂ)) *
      Matrix.single (0 : Fin 2) (1 : Fin 2) 1 = 0 := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp

private lemma single01_anticomm_z :
    Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ℂ) * Qubit.Z.1 =
      -(Qubit.Z.1 * Matrix.single (0 : Fin 2) (1 : Fin 2) 1) := by
  ext a b
  rw [Matrix.mul_apply, Matrix.neg_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two]
  fin_cases a <;> fin_cases b <;> simp [Qubit.Z]

private lemma single01_conj_add :
    (Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ℂ))ᴴ *
        Matrix.single (0 : Fin 2) (1 : Fin 2) 1 +
      Matrix.single (0 : Fin 2) (1 : Fin 2) 1 *
        (Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ℂ))ᴴ = 1 := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp

theorem jwLowering_mul_self (k : ℕ) (p : Fin k) :
    jwLowering k p * jwLowering k p = 0 := by
  rw [jwLowering, ← QRegister.embedMatrix_mul, single01_mul_self, QRegister.embedMatrix_zero]

theorem jwLowering_comm_of_ne {k : ℕ} {p q : Fin k} (hpq : p ≠ q) :
    jwLowering k p * jwLowering k q = jwLowering k q * jwLowering k p :=
  QRegister.embedMatrix_comm_of_disjoint _ _ (QRegister.singleton_disjoint hpq) _ _

theorem jwLowering_conjTranspose_comm_of_ne {k : ℕ} {p q : Fin k} (hpq : p ≠ q) :
    (jwLowering k p)ᴴ * jwLowering k q = jwLowering k q * (jwLowering k p)ᴴ := by
  rw [jwLowering, ← QRegister.embedMatrix_conjTranspose]
  exact QRegister.embedMatrix_comm_of_disjoint _ _ (QRegister.singleton_disjoint hpq) _ _

theorem jwLowering_comm_jwParity_of_not_mem {k : ℕ} (p : Fin k) (s : Finset (Fin k))
    (hp : p ∉ s) :
    jwLowering k p * jwParity k s = jwParity k s * jwLowering k p :=
  (jwParity_comm_embedMatrix_of_not_mem s (QRegister.singleton p)
    (fun i ↦ by fin_cases i; exact hp) _).symm

theorem jwLowering_conjTranspose_comm_jwParity_of_not_mem {k : ℕ} (p : Fin k) (s : Finset (Fin k))
    (hp : p ∉ s) :
    (jwLowering k p)ᴴ * jwParity k s = jwParity k s * (jwLowering k p)ᴴ := by
  rw [jwLowering, ← QRegister.embedMatrix_conjTranspose]
  exact (jwParity_comm_embedMatrix_of_not_mem s (QRegister.singleton p)
    (fun i ↦ by fin_cases i; exact hp) _).symm

theorem jwLowering_anticomm_jwParity_of_mem {k : ℕ} (p : Fin k) (s : Finset (Fin k))
    (hp : p ∈ s) :
    jwLowering k p * jwParity k s = -(jwParity k s * jwLowering k p) := by
  have hnot : p ∉ s.erase p := by simp
  have hs : s = Finset.cons p (s.erase p) hnot := by
    ext x
    simp only [Finset.mem_cons, Finset.mem_erase]
    constructor
    · intro hx
      by_cases hxp : x = p
      · exact Or.inl hxp
      · exact Or.inr ⟨hxp, hx⟩
    · rintro (rfl | ⟨_, hx⟩)
      · exact hp
      · exact hx
  have hanti :
      jwLowering k p * (QRegister.singleton p).embedMatrix Qubit.Z.1 =
        -((QRegister.singleton p).embedMatrix Qubit.Z.1 * jwLowering k p) := by
    rw [jwLowering, ← QRegister.embedMatrix_mul, single01_anticomm_z,
      ← neg_one_smul ℂ, QRegister.embedMatrix_smul, QRegister.embedMatrix_mul, neg_one_smul]
  conv_lhs => rw [hs]
  conv_rhs => rw [hs]
  rw [jwParity_cons p (s.erase p) hnot, jwParity_singleton, ← Matrix.mul_assoc, hanti, neg_mul,
    Matrix.mul_assoc, jwLowering_comm_jwParity_of_not_mem p (s.erase p) hnot, Matrix.mul_assoc]

theorem jwLowering_conjTranspose_anticomm_jwParity_of_mem {k : ℕ} (p : Fin k) (s : Finset (Fin k))
    (hp : p ∈ s) :
    (jwLowering k p)ᴴ * jwParity k s = -(jwParity k s * (jwLowering k p)ᴴ) := by
  have h := congrArg Matrix.conjTranspose (jwLowering_anticomm_jwParity_of_mem p s hp)
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_neg, jwParity_conjTranspose] at h
  rw [eq_comm, neg_eq_iff_eq_neg] at h
  exact h

/-- Canonical anticommutation $\{a_p, a_q\} = 0$ for Jordan–Wigner annihilation operators. -/
theorem jwAnnihilate_anticomm (k : ℕ) (p q : Fin k) :
    jwAnnihilate k p * jwAnnihilate k q + jwAnnihilate k q * jwAnnihilate k p = 0 := by
  rcases lt_trichotomy p q with hpq | rfl | hqp
  · have hmem : p ∈ Finset.univ.filter (· < q) := by simp [hpq]
    have hnot : q ∉ Finset.univ.filter (· < p) := by simp [not_lt.mpr hpq.le]
    have h1 : jwAnnihilate k p * jwAnnihilate k q =
        -(jwParity k (Finset.univ.filter (· < p)) * jwParity k (Finset.univ.filter (· < q)) *
          (jwLowering k p * jwLowering k q)) := by
      rw [jwAnnihilate_eq_jwParity_mul_jwLowering, jwAnnihilate_eq_jwParity_mul_jwLowering]
      calc
        (jwParity k (Finset.univ.filter (· < p)) * jwLowering k p) *
            (jwParity k (Finset.univ.filter (· < q)) * jwLowering k q)
          = jwParity k (Finset.univ.filter (· < p)) *
              (jwLowering k p * jwParity k (Finset.univ.filter (· < q))) * jwLowering k q := by
            simp only [Matrix.mul_assoc]
        _ = -(jwParity k (Finset.univ.filter (· < p)) *
              jwParity k (Finset.univ.filter (· < q)) *
              (jwLowering k p * jwLowering k q)) := by
            rw [jwLowering_anticomm_jwParity_of_mem p _ hmem]
            simp only [mul_neg, neg_mul, Matrix.mul_assoc]
    have h2 : jwAnnihilate k q * jwAnnihilate k p =
        jwParity k (Finset.univ.filter (· < p)) * jwParity k (Finset.univ.filter (· < q)) *
          (jwLowering k p * jwLowering k q) := by
      rw [jwAnnihilate_eq_jwParity_mul_jwLowering, jwAnnihilate_eq_jwParity_mul_jwLowering]
      calc
        (jwParity k (Finset.univ.filter (· < q)) * jwLowering k q) *
            (jwParity k (Finset.univ.filter (· < p)) * jwLowering k p)
          = jwParity k (Finset.univ.filter (· < q)) *
              (jwLowering k q * jwParity k (Finset.univ.filter (· < p))) * jwLowering k p := by
            simp only [Matrix.mul_assoc]
        _ = (jwParity k (Finset.univ.filter (· < q)) *
              jwParity k (Finset.univ.filter (· < p))) *
              (jwLowering k q * jwLowering k p) := by
            rw [jwLowering_comm_jwParity_of_not_mem q _ hnot]
            simp only [Matrix.mul_assoc]
        _ = jwParity k (Finset.univ.filter (· < p)) * jwParity k (Finset.univ.filter (· < q)) *
              (jwLowering k p * jwLowering k q) := by
            rw [jwParity_comm, jwLowering_comm_of_ne hpq.ne']
    rw [h1, h2, neg_add_cancel]
  · have hnot : p ∉ Finset.univ.filter (· < p) := by simp
    have hsq : jwAnnihilate k p * jwAnnihilate k p = 0 := by
      rw [jwAnnihilate_eq_jwParity_mul_jwLowering]
      calc
        (jwParity k (Finset.univ.filter (· < p)) * jwLowering k p) *
            (jwParity k (Finset.univ.filter (· < p)) * jwLowering k p)
          = jwParity k (Finset.univ.filter (· < p)) *
              (jwLowering k p * jwParity k (Finset.univ.filter (· < p))) * jwLowering k p := by
            simp only [Matrix.mul_assoc]
        _ = (jwParity k (Finset.univ.filter (· < p)) * jwParity k (Finset.univ.filter (· < p))) *
              (jwLowering k p * jwLowering k p) := by
            rw [jwLowering_comm_jwParity_of_not_mem p _ hnot]
            simp only [Matrix.mul_assoc]
        _ = 0 := by rw [jwLowering_mul_self, mul_zero]
    rw [hsq, add_zero]
  · have hnot : p ∉ Finset.univ.filter (· < q) := by simp [not_lt.mpr hqp.le]
    have hmem : q ∈ Finset.univ.filter (· < p) := by simp [hqp]
    have h1 : jwAnnihilate k q * jwAnnihilate k p =
        -(jwParity k (Finset.univ.filter (· < q)) * jwParity k (Finset.univ.filter (· < p)) *
          (jwLowering k q * jwLowering k p)) := by
      rw [jwAnnihilate_eq_jwParity_mul_jwLowering, jwAnnihilate_eq_jwParity_mul_jwLowering]
      calc
        (jwParity k (Finset.univ.filter (· < q)) * jwLowering k q) *
            (jwParity k (Finset.univ.filter (· < p)) * jwLowering k p)
          = jwParity k (Finset.univ.filter (· < q)) *
              (jwLowering k q * jwParity k (Finset.univ.filter (· < p))) * jwLowering k p := by
            simp only [Matrix.mul_assoc]
        _ = -(jwParity k (Finset.univ.filter (· < q)) *
              jwParity k (Finset.univ.filter (· < p)) *
              (jwLowering k q * jwLowering k p)) := by
            rw [jwLowering_anticomm_jwParity_of_mem q _ hmem]
            simp only [mul_neg, neg_mul, Matrix.mul_assoc]
    have h2 : jwAnnihilate k p * jwAnnihilate k q =
        jwParity k (Finset.univ.filter (· < q)) * jwParity k (Finset.univ.filter (· < p)) *
          (jwLowering k q * jwLowering k p) := by
      rw [jwAnnihilate_eq_jwParity_mul_jwLowering, jwAnnihilate_eq_jwParity_mul_jwLowering]
      calc
        (jwParity k (Finset.univ.filter (· < p)) * jwLowering k p) *
            (jwParity k (Finset.univ.filter (· < q)) * jwLowering k q)
          = jwParity k (Finset.univ.filter (· < p)) *
              (jwLowering k p * jwParity k (Finset.univ.filter (· < q))) * jwLowering k q := by
            simp only [Matrix.mul_assoc]
        _ = (jwParity k (Finset.univ.filter (· < p)) *
              jwParity k (Finset.univ.filter (· < q))) *
              (jwLowering k p * jwLowering k q) := by
            rw [jwLowering_comm_jwParity_of_not_mem p _ hnot]
            simp only [Matrix.mul_assoc]
        _ = jwParity k (Finset.univ.filter (· < q)) * jwParity k (Finset.univ.filter (· < p)) *
              (jwLowering k q * jwLowering k p) := by
            rw [jwParity_comm, jwLowering_comm_of_ne hqp.ne']
    rw [h2, h1, add_neg_cancel]

/-- Nilpotence $a_p^2 = 0$ of each Jordan–Wigner annihilation operator. -/
@[simp]
theorem jwAnnihilate_mul_self (k : ℕ) (p : Fin k) :
    jwAnnihilate k p * jwAnnihilate k p = 0 := by
  have h := jwAnnihilate_anticomm k p p
  have h2 : (2 : ℂ) • (jwAnnihilate k p * jwAnnihilate k p) = 0 := by
    rw [two_smul]
    exact h
  exact (smul_eq_zero.mp h2).resolve_left (by norm_num)

private lemma jwAnnihilate_conjTranspose_anticomm_of_lt {k : ℕ} {p q : Fin k} (hpq : p < q) :
    (jwAnnihilate k p)ᴴ * jwAnnihilate k q + jwAnnihilate k q * (jwAnnihilate k p)ᴴ = 0 := by
  have hpnot : p ∉ Finset.univ.filter (· < p) := by simp
  have hpmem : p ∈ Finset.univ.filter (· < q) := by simp [hpq]
  have hqnot : q ∉ Finset.univ.filter (· < p) := by simp [not_lt.mpr hpq.le]
  have h1 : (jwAnnihilate k p)ᴴ * jwAnnihilate k q =
      -(jwParity k (Finset.univ.filter (· < p)) * jwParity k (Finset.univ.filter (· < q)) *
        ((jwLowering k p)ᴴ * jwLowering k q)) := by
    rw [jwAnnihilate_eq_jwParity_mul_jwLowering, jwAnnihilate_eq_jwParity_mul_jwLowering,
      Matrix.conjTranspose_mul, jwParity_conjTranspose]
    calc
      ((jwLowering k p)ᴴ * jwParity k (Finset.univ.filter (· < p))) *
          (jwParity k (Finset.univ.filter (· < q)) * jwLowering k q)
        = jwParity k (Finset.univ.filter (· < p)) *
            ((jwLowering k p)ᴴ * jwParity k (Finset.univ.filter (· < q))) * jwLowering k q := by
          rw [jwLowering_conjTranspose_comm_jwParity_of_not_mem p _ hpnot]
          simp only [Matrix.mul_assoc]
      _ = -(jwParity k (Finset.univ.filter (· < p)) *
            jwParity k (Finset.univ.filter (· < q)) *
            ((jwLowering k p)ᴴ * jwLowering k q)) := by
          rw [jwLowering_conjTranspose_anticomm_jwParity_of_mem p _ hpmem]
          simp only [mul_neg, neg_mul, Matrix.mul_assoc]
  have h2 : jwAnnihilate k q * (jwAnnihilate k p)ᴴ =
      jwParity k (Finset.univ.filter (· < p)) * jwParity k (Finset.univ.filter (· < q)) *
        ((jwLowering k p)ᴴ * jwLowering k q) := by
    rw [jwAnnihilate_eq_jwParity_mul_jwLowering, jwAnnihilate_eq_jwParity_mul_jwLowering,
      Matrix.conjTranspose_mul, jwParity_conjTranspose]
    have stepA :
        (jwParity k (Finset.univ.filter (· < q)) * jwLowering k q) *
            ((jwLowering k p)ᴴ * jwParity k (Finset.univ.filter (· < p))) =
          jwParity k (Finset.univ.filter (· < q)) * (jwLowering k p)ᴴ *
            (jwLowering k q * jwParity k (Finset.univ.filter (· < p))) := by
      have hc := (jwLowering_conjTranspose_comm_of_ne hpq.ne).symm
      calc
        (jwParity k (Finset.univ.filter (· < q)) * jwLowering k q) *
            ((jwLowering k p)ᴴ * jwParity k (Finset.univ.filter (· < p)))
          = jwParity k (Finset.univ.filter (· < q)) *
              (jwLowering k q * (jwLowering k p)ᴴ) *
              jwParity k (Finset.univ.filter (· < p)) := by simp only [Matrix.mul_assoc]
        _ = jwParity k (Finset.univ.filter (· < q)) * (jwLowering k p)ᴴ *
              (jwLowering k q * jwParity k (Finset.univ.filter (· < p))) := by
              rw [hc]
              simp only [Matrix.mul_assoc]
    rw [stepA, jwLowering_comm_jwParity_of_not_mem q _ hqnot]
    calc
      jwParity k (Finset.univ.filter (· < q)) * (jwLowering k p)ᴴ *
          (jwParity k (Finset.univ.filter (· < p)) * jwLowering k q)
        = jwParity k (Finset.univ.filter (· < q)) *
            ((jwLowering k p)ᴴ * jwParity k (Finset.univ.filter (· < p))) *
            jwLowering k q := by simp only [Matrix.mul_assoc]
      _ = (jwParity k (Finset.univ.filter (· < q)) *
            jwParity k (Finset.univ.filter (· < p))) *
            ((jwLowering k p)ᴴ * jwLowering k q) := by
          rw [jwLowering_conjTranspose_comm_jwParity_of_not_mem p _ hpnot]
          simp only [Matrix.mul_assoc]
      _ = jwParity k (Finset.univ.filter (· < p)) * jwParity k (Finset.univ.filter (· < q)) *
            ((jwLowering k p)ᴴ * jwLowering k q) := by
          rw [jwParity_comm]
  rw [h1, h2, neg_add_cancel]

/-- Canonical anticommutation $\{a_p^\dagger, a_q\} = \delta_{pq} I$ for Jordan–Wigner modes. -/
theorem jwAnnihilate_conjTranspose_anticomm (k : ℕ) (p q : Fin k) :
    (jwAnnihilate k p)ᴴ * jwAnnihilate k q + jwAnnihilate k q * (jwAnnihilate k p)ᴴ =
      if p = q then 1 else 0 := by
  rcases lt_trichotomy p q with hpq | rfl | hqp
  · rw [ite_eq_right hpq.ne]
    exact jwAnnihilate_conjTranspose_anticomm_of_lt hpq
  · rw [ite_eq_left rfl, jwAnnihilate_eq_jwParity_mul_jwLowering, Matrix.conjTranspose_mul,
      jwParity_conjTranspose]
    have hpnot : p ∉ Finset.univ.filter (· < p) := by simp
    have h1 : ((jwLowering k p)ᴴ * jwParity k (Finset.univ.filter (· < p))) *
        (jwParity k (Finset.univ.filter (· < p)) * jwLowering k p) =
        (jwLowering k p)ᴴ * jwLowering k p := by
      rw [Matrix.mul_assoc (jwLowering k p)ᴴ, ← Matrix.mul_assoc (jwParity k _),
        jwParity_mul_self, one_mul]
    have h2 : (jwParity k (Finset.univ.filter (· < p)) * jwLowering k p) *
        ((jwLowering k p)ᴴ * jwParity k (Finset.univ.filter (· < p))) =
        jwLowering k p * (jwLowering k p)ᴴ := by
      have hcomm : jwParity k (Finset.univ.filter (· < p)) *
          (jwLowering k p * (jwLowering k p)ᴴ) =
          (jwLowering k p * (jwLowering k p)ᴴ) *
            jwParity k (Finset.univ.filter (· < p)) := by
        rw [jwLowering, ← QRegister.embedMatrix_conjTranspose, ← QRegister.embedMatrix_mul]
        exact jwParity_comm_embedMatrix_of_not_mem _ (QRegister.singleton p)
          (fun i ↦ by fin_cases i; exact hpnot) _
      calc
        (jwParity k (Finset.univ.filter (· < p)) * jwLowering k p) *
            ((jwLowering k p)ᴴ * jwParity k (Finset.univ.filter (· < p)))
          = (jwParity k (Finset.univ.filter (· < p)) *
              (jwLowering k p * (jwLowering k p)ᴴ)) *
              jwParity k (Finset.univ.filter (· < p)) := by
            simp only [Matrix.mul_assoc]
        _ = (jwLowering k p * (jwLowering k p)ᴴ) *
              (jwParity k (Finset.univ.filter (· < p)) *
                jwParity k (Finset.univ.filter (· < p))) := by
            rw [hcomm, Matrix.mul_assoc]
        _ = jwLowering k p * (jwLowering k p)ᴴ := by
            rw [jwParity_mul_self, mul_one]
    rw [h1, h2, jwLowering, ← QRegister.embedMatrix_conjTranspose, ← QRegister.embedMatrix_mul,
      ← QRegister.embedMatrix_mul, ← QRegister.embedMatrix_add, single01_conj_add,
      QRegister.embedMatrix_one]
  · rw [ite_eq_right hqp.ne']
    have h := congrArg Matrix.conjTranspose (jwAnnihilate_conjTranspose_anticomm_of_lt hqp)
    simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_zero] at h
    exact h

/-!
## Part 2: General Linear Fermionic Mode, Number Projector & Reflection Algebra
-/

/-- Linear combination $\sum_{p} u_p a_{\mathrm{emb}(p)}$ of Jordan–Wigner annihilation modes. -/
noncomputable def jwLinearMode {m k : ℕ} (emb : Fin m → Fin k) (u : Fin m → ℝ) :
    Operator (2 ^ k) :=
  ∑ p : Fin m, (u p : ℂ) • jwAnnihilate k (emb p)

theorem jwLinearMode_mul_self {m k : ℕ} (emb : Fin m → Fin k) (u : Fin m → ℝ) :
    jwLinearMode emb u * jwLinearMode emb u = 0 := by
  have hexp :
      jwLinearMode emb u * jwLinearMode emb u =
        ∑ p : Fin m, ∑ q : Fin m, ((u p : ℂ) * (u q : ℂ)) •
          (jwAnnihilate k (emb p) * jwAnnihilate k (emb q)) := by
    rw [jwLinearMode, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun q _ ↦ smul_mul_smul_comm _ _ _ _
  have hsum :
      (2 : ℂ) • (jwLinearMode emb u * jwLinearMode emb u) = 0 := by
    rw [two_smul]
    calc
      jwLinearMode emb u * jwLinearMode emb u + jwLinearMode emb u * jwLinearMode emb u
        = (∑ p : Fin m, ∑ q : Fin m, ((u p : ℂ) * (u q : ℂ)) •
            (jwAnnihilate k (emb p) * jwAnnihilate k (emb q))) +
          ∑ p : Fin m, ∑ q : Fin m, ((u q : ℂ) * (u p : ℂ)) •
            (jwAnnihilate k (emb q) * jwAnnihilate k (emb p)) := by
          rw [hexp]
          congr 1
          exact Finset.sum_comm
      _ = ∑ p : Fin m, ∑ q : Fin m, ((u p : ℂ) * (u q : ℂ)) •
            (jwAnnihilate k (emb p) * jwAnnihilate k (emb q) +
              jwAnnihilate k (emb q) * jwAnnihilate k (emb p)) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun q _ ↦ ?_
          rw [mul_comm (u q : ℂ) (u p : ℂ), ← smul_add]
      _ = 0 := by simp [jwAnnihilate_anticomm]
  exact (smul_eq_zero.mp hsum).resolve_left (by norm_num)

theorem jwLinearMode_conjTranspose_anticomm {m k : ℕ} {emb : Fin m → Fin k}
    (hemb : Function.Injective emb) (u v : Fin m → ℝ) :
    (jwLinearMode emb u)ᴴ * jwLinearMode emb v + jwLinearMode emb v * (jwLinearMode emb u)ᴴ =
      ((∑ p : Fin m, u p * v p : ℝ) : ℂ) • (1 : Operator (2 ^ k)) := by
  have hconj : (jwLinearMode emb u)ᴴ = ∑ p : Fin m, (u p : ℂ) • (jwAnnihilate k (emb p))ᴴ := by
    simp [jwLinearMode, Matrix.conjTranspose_sum]
  have hexp1 :
      (jwLinearMode emb u)ᴴ * jwLinearMode emb v =
        ∑ p : Fin m, ∑ q : Fin m, ((u p : ℂ) * (v q : ℂ)) •
          ((jwAnnihilate k (emb p))ᴴ * jwAnnihilate k (emb q)) := by
    rw [hconj, jwLinearMode, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun q _ ↦ smul_mul_smul_comm _ _ _ _
  have hexp2 :
      jwLinearMode emb v * (jwLinearMode emb u)ᴴ =
        ∑ p : Fin m, ∑ q : Fin m, ((u p : ℂ) * (v q : ℂ)) •
          (jwAnnihilate k (emb q) * (jwAnnihilate k (emb p))ᴴ) := by
    rw [hconj, jwLinearMode, Finset.sum_mul]
    trans ∑ q : Fin m, ∑ p : Fin m, ((u p : ℂ) * (v q : ℂ)) •
        (jwAnnihilate k (emb q) * (jwAnnihilate k (emb p))ᴴ)
    · refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [smul_mul_smul_comm, mul_comm (v q : ℂ) (u p : ℂ)]
    · exact Finset.sum_comm
  calc
    (jwLinearMode emb u)ᴴ * jwLinearMode emb v + jwLinearMode emb v * (jwLinearMode emb u)ᴴ
      = ∑ p : Fin m, ∑ q : Fin m, ((u p : ℂ) * (v q : ℂ)) •
          ((jwAnnihilate k (emb p))ᴴ * jwAnnihilate k (emb q) +
            jwAnnihilate k (emb q) * (jwAnnihilate k (emb p))ᴴ) := by
        rw [hexp1, hexp2, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun q _ ↦ (smul_add _ _ _).symm
    _ = ∑ p : Fin m, ((u p : ℂ) * (v p : ℂ)) • (1 : Operator (2 ^ k)) := by
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [Finset.sum_eq_single p]
        · simp [jwAnnihilate_conjTranspose_anticomm]
        · intro q _ hqp
          simp [jwAnnihilate_conjTranspose_anticomm, hemb.ne hqp.symm]
        · intro hp
          exact (hp (Finset.mem_univ p)).elim
    _ = ((∑ p : Fin m, u p * v p : ℝ) : ℂ) • (1 : Operator (2 ^ k)) := by
        rw [← Finset.sum_smul]
        push_cast
        rfl

theorem jwLinearMode_number_idempotent {m k : ℕ} {emb : Fin m → Fin k}
    (hemb : Function.Injective emb) {u : Fin m → ℝ} (hu : ∑ p, u p ^ 2 = 1) :
    ((jwLinearMode emb u)ᴴ * jwLinearMode emb u) *
      ((jwLinearMode emb u)ᴴ * jwLinearMode emb u) =
      (jwLinearMode emb u)ᴴ * jwLinearMode emb u := by
  set b := jwLinearMode emb u
  have hanti : bᴴ * b + b * bᴴ = 1 := by
    have h := jwLinearMode_conjTranspose_anticomm hemb u u
    simp_rw [← sq] at h
    simpa [b, hu] using h
  have htriple : b * bᴴ * b = b := by
    have hmul := congrArg (· * b) hanti
    rw [add_mul, one_mul, Matrix.mul_assoc bᴴ b b, jwLinearMode_mul_self, mul_zero, zero_add]
      at hmul
    exact hmul
  calc
    (bᴴ * b) * (bᴴ * b) = bᴴ * (b * bᴴ * b) := by simp only [Matrix.mul_assoc]
    _ = bᴴ * b := by rw [htriple]

/-- Generic reflection algebra: for an idempotent $P^2 = P$, $R = 1 - 2P$ is an involution. -/
theorem reflection_mul_self_of_idempotent {d : ℕ} {P : Operator d} (hP : P * P = P) :
    (1 - (2 : ℂ) • P) * (1 - (2 : ℂ) • P) = 1 := by
  simp only [sub_mul, mul_sub, mul_one, one_mul, smul_mul_assoc, mul_smul_comm, hP]
  ext i j
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- Hermitian involutory orbital reflection $R_{u,\sigma} = I - 2 \tilde{n}_{u,\sigma}$. -/
noncomputable def orbitalReflection (N : ℕ) (u : Fin N → ℝ) (σ : Fin 2) :
    Operator (2 ^ (2 * N)) :=
  1 - (2 : ℂ) • orbitalNumberOp N u σ

theorem spinOrbital_injective (N : ℕ) (σ : Fin 2) :
    Function.Injective (fun p : Fin N ↦ spinOrbital N p σ) := by
  intro p q hpq
  have hval := congrArg Fin.val hpq
  dsimp [spinOrbital] at hval
  exact Fin.ext (by omega)

theorem orbitalNumberOp_eq_jwLinearMode (N : ℕ) (u : Fin N → ℝ) (σ : Fin 2) :
    orbitalNumberOp N u σ =
      (jwLinearMode (fun p ↦ spinOrbital N p σ) u)ᴴ *
        jwLinearMode (fun p ↦ spinOrbital N p σ) u := rfl

@[simp]
theorem orbitalNumberOp_conjTranspose (N : ℕ) (u : Fin N → ℝ) (σ : Fin 2) :
    (orbitalNumberOp N u σ)ᴴ = orbitalNumberOp N u σ := by
  simp [orbitalNumberOp]

theorem orbitalNumberOp_mul_self (N : ℕ) {u : Fin N → ℝ} (hu : ∑ p, u p ^ 2 = 1) (σ : Fin 2) :
    orbitalNumberOp N u σ * orbitalNumberOp N u σ = orbitalNumberOp N u σ :=
  jwLinearMode_number_idempotent (spinOrbital_injective N σ) hu

@[simp]
theorem orbitalReflection_conjTranspose (N : ℕ) (u : Fin N → ℝ) (σ : Fin 2) :
    (orbitalReflection N u σ)ᴴ = orbitalReflection N u σ := by
  simp [orbitalReflection]

theorem orbitalReflection_mul_self (N : ℕ) {u : Fin N → ℝ} (hu : ∑ p, u p ^ 2 = 1) (σ : Fin 2) :
    orbitalReflection N u σ * orbitalReflection N u σ = 1 :=
  reflection_mul_self_of_idempotent (orbitalNumberOp_mul_self N hu σ)

@[simp]
theorem oneBodyHamiltonian_zero {N : ℕ} :
    oneBodyHamiltonian (0 : Matrix (Fin N) (Fin N) ℝ) = 0 := by
  simp [oneBodyHamiltonian]

theorem oneBodyHamiltonian_add {N : ℕ} (A B : Matrix (Fin N) (Fin N) ℝ) :
    oneBodyHamiltonian (A + B) = oneBodyHamiltonian A + oneBodyHamiltonian B := by
  simp only [oneBodyHamiltonian, Matrix.add_apply, Complex.ofReal_add, add_smul,
    Finset.sum_add_distrib]

theorem oneBodyHamiltonian_smul {N : ℕ} (c : ℝ) (A : Matrix (Fin N) (Fin N) ℝ) :
    oneBodyHamiltonian (c • A) = (c : ℂ) • oneBodyHamiltonian A := by
  simp only [oneBodyHamiltonian, Matrix.smul_apply, smul_eq_mul, Complex.ofReal_mul, mul_smul,
    Finset.smul_sum]

theorem oneBodyHamiltonian_neg {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) :
    oneBodyHamiltonian (-A) = -oneBodyHamiltonian A := by
  rw [← neg_one_smul ℝ A, oneBodyHamiltonian_smul]
  simp

theorem oneBodyHamiltonian_sub {N : ℕ} (A B : Matrix (Fin N) (Fin N) ℝ) :
    oneBodyHamiltonian (A - B) = oneBodyHamiltonian A - oneBodyHamiltonian B := by
  rw [sub_eq_add_neg, oneBodyHamiltonian_add, oneBodyHamiltonian_neg, sub_eq_add_neg]

theorem oneBodyHamiltonian_sum {N : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → Matrix (Fin N) (Fin N) ℝ) :
    oneBodyHamiltonian (∑ i ∈ s, f i) = ∑ i ∈ s, oneBodyHamiltonian (f i) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a t hat ih => rw [Finset.sum_cons, oneBodyHamiltonian_add, ih, Finset.sum_cons]

/-- Rank-1 bridge: `oneBodyHamiltonian (vecMulVec u u)` equals the spin-summed orbital number
operator `orbitalNumberOp N u 0 + orbitalNumberOp N u 1`. -/
theorem oneBodyHamiltonian_vecMulVec {N : ℕ} (u : Fin N → ℝ) :
    oneBodyHamiltonian (Matrix.vecMulVec u u) =
      orbitalNumberOp N u 0 + orbitalNumberOp N u 1 := by
  rw [oneBodyHamiltonian, Fin.sum_univ_two]
  have hspin (σ : Fin 2) :
      (∑ p : Fin N, ∑ q : Fin N, ((Matrix.vecMulVec u u p q : ℝ) : ℂ) •
          ((jwAnnihilate (2 * N) (spinOrbital N p σ))ᴴ *
            jwAnnihilate (2 * N) (spinOrbital N q σ))) =
        orbitalNumberOp N u σ := by
    dsimp only [orbitalNumberOp]
    rw [Matrix.conjTranspose_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    have hconj_p : ((u p : ℂ) • jwAnnihilate (2 * N) (spinOrbital N p σ))ᴴ =
        (u p : ℂ) • (jwAnnihilate (2 * N) (spinOrbital N p σ))ᴴ := by simp
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [Matrix.vecMulVec_apply, Complex.ofReal_mul, hconj_p, smul_mul_smul_comm]
  rw [hspin 0, hspin 1]

-- Adapted from DeepMind lean-discoveries a88de8f, TightGapDeep63Base.lean lines 3359 to 3943 (Apache 2.0)
private lemma mul_eq_one_symm {N : ℕ} {A B : Matrix (Fin N) (Fin N) ℝ} (h : A * B = 1) :
    B * A = 1 := by
  let f : (Fin N → ℝ) →ₗ[ℝ] (Fin N → ℝ) := Matrix.toLin' B
  have hinj : Function.Injective f := by
    intro u v huv
    have h1 : (A * B) *ᵥ u = (A * B) *ᵥ v := by
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      exact congrArg (A *ᵥ ·) huv
    simpa [h] using h1
  have hsurj : Function.Surjective f := LinearMap.injective_iff_surjective.mp hinj
  have hvec (w : Fin N → ℝ) : (B * A) *ᵥ w = w := by
    obtain ⟨u, rfl⟩ := hsurj w
    change (B * A) *ᵥ (B *ᵥ u) = B *ᵥ u
    rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, h, mul_one]
  ext i j
  have hij := congrFun (hvec (fun k ↦ if k = j then 1 else 0)) i
  simpa [mulVec, dotProduct, Matrix.one_apply] using hij

private lemma jwLinearMode_add {m k : ℕ} (emb : Fin m → Fin k) (u v : Fin m → ℝ) :
    jwLinearMode emb (u + v) = jwLinearMode emb u + jwLinearMode emb v := by
  simp only [jwLinearMode, Pi.add_apply, Complex.ofReal_add, add_smul, Finset.sum_add_distrib]

private lemma jwLinearMode_sub {m k : ℕ} (emb : Fin m → Fin k) (u v : Fin m → ℝ) :
    jwLinearMode emb (u - v) = jwLinearMode emb u - jwLinearMode emb v := by
  simp only [jwLinearMode, Pi.sub_apply, Complex.ofReal_sub, sub_smul, Finset.sum_sub_distrib]

private lemma jwLinearMode_smul {m k : ℕ} (emb : Fin m → Fin k) (c : ℝ) (u : Fin m → ℝ) :
    jwLinearMode emb (c • u) = (c : ℂ) • jwLinearMode emb u := by
  simp only [jwLinearMode, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul, mul_smul,
    Finset.smul_sum]

private lemma jwLinearMode_anticomm {m k : ℕ} (emb : Fin m → Fin k) (u v : Fin m → ℝ) :
    jwLinearMode emb u * jwLinearMode emb v + jwLinearMode emb v * jwLinearMode emb u = 0 := by
  have h1 := jwLinearMode_mul_self emb (u + v)
  rw [jwLinearMode_add, add_mul, mul_add, mul_add, jwLinearMode_mul_self, jwLinearMode_mul_self,
    zero_add, add_zero] at h1
  exact h1

private lemma orbitalReflection_conj_jwLinearMode_same {N : ℕ} {w : Fin N → ℝ}
    (hw : ∑ p : Fin N, w p ^ 2 = 1) (u : Fin N → ℝ) (σ : Fin 2) :
    orbitalReflection N w σ * jwLinearMode (fun p ↦ spinOrbital N p σ) u *
      orbitalReflection N w σ =
      jwLinearMode (fun p ↦ spinOrbital N p σ)
        (fun p ↦ u p - 2 * (∑ q : Fin N, w q * u q) * w p) := by
  set emb : Fin N → Fin (2 * N) := fun p ↦ spinOrbital N p σ
  set bw := jwLinearMode emb w
  set bu := jwLinearMode emb u
  set α : ℝ := ∑ q : Fin N, w q * u q
  have hemb :=
    spinOrbital_injective N σ
  have hanti_wu : bwᴴ * bu + bu * bwᴴ = (α : ℂ) • 1 :=
    jwLinearMode_conjTranspose_anticomm hemb w u
  have hanti_ww : bwᴴ * bw + bw * bwᴴ = 1 := by
    have h := jwLinearMode_conjTranspose_anticomm hemb w w
    simp_rw [← sq] at h
    simpa [bw, hw] using h
  have hbw_bu : bw * bu = -(bu * bw) := eq_neg_of_add_eq_zero_left (jwLinearMode_anticomm emb w u)
  have hbw_Nw : bw * (bwᴴ * bw) = bw := by
    have hmul := congrArg (· * bw) hanti_ww
    rw [add_mul, one_mul, Matrix.mul_assoc bwᴴ bw bw, jwLinearMode_mul_self, mul_zero, zero_add]
      at hmul
    exact (Matrix.mul_assoc bw bwᴴ bw).symm.trans hmul
  have hNw_bu : (bwᴴ * bw) * bu = bu * (bwᴴ * bw) - (α : ℂ) • bw := by
    have h1 : bwᴴ * bu = (α : ℂ) • 1 - bu * bwᴴ := eq_sub_of_add_eq hanti_wu
    calc
      (bwᴴ * bw) * bu = bwᴴ * (bw * bu) := Matrix.mul_assoc _ _ _
      _ = -(bwᴴ * (bu * bw)) := by rw [hbw_bu, mul_neg]
      _ = -((bwᴴ * bu) * bw) := by rw [Matrix.mul_assoc]
      _ = -(((α : ℂ) • 1 - bu * bwᴴ) * bw) := by rw [h1]
      _ = bu * (bwᴴ * bw) - (α : ℂ) • bw := by
        rw [sub_mul, smul_mul_assoc, one_mul, Matrix.mul_assoc, neg_sub]
  have hR_sq : orbitalReflection N w σ * orbitalReflection N w σ = 1 :=
    orbitalReflection_mul_self N hw σ
  have hbw_R : bw * orbitalReflection N w σ = -bw := by
    rw [orbitalReflection, orbitalNumberOp_eq_jwLinearMode, mul_sub, mul_one, mul_smul_comm,
      hbw_Nw]
    ext i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul]
    ring
  have hR_bu : orbitalReflection N w σ * bu =
      bu * orbitalReflection N w σ + ((2 * α : ℝ) : ℂ) • bw := by
    rw [orbitalReflection, orbitalNumberOp_eq_jwLinearMode, sub_mul, one_mul, smul_mul_assoc,
      hNw_bu, mul_sub, mul_one, mul_smul_comm, smul_sub, smul_smul]
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Complex.ofReal_mul, Complex.ofReal_ofNat]
    ring
  have hu' : (fun p ↦ u p - 2 * α * w p) = u - (2 * α) • w := by
    ext p; simp [Pi.sub_apply, Pi.smul_apply, mul_assoc]
  rw [hR_bu, add_mul, Matrix.mul_assoc bu, hR_sq, mul_one, smul_mul_assoc, hbw_R, smul_neg,
    ← sub_eq_add_neg, hu', jwLinearMode_sub, jwLinearMode_smul]

private lemma orbitalReflection_conj_orbitalNumberOp_same {N : ℕ} {w : Fin N → ℝ}
    (hw : ∑ p : Fin N, w p ^ 2 = 1) (u : Fin N → ℝ) (σ : Fin 2) :
    orbitalReflection N w σ * orbitalNumberOp N u σ * orbitalReflection N w σ =
      orbitalNumberOp N (fun p ↦ u p - 2 * (∑ q : Fin N, w q * u q) * w p) σ := by
  have hR_sq := orbitalReflection_mul_self N hw σ
  have hR_conj := orbitalReflection_conjTranspose N w σ
  have hmode := orbitalReflection_conj_jwLinearMode_same hw u σ
  rw [orbitalNumberOp_eq_jwLinearMode N (fun p ↦ u p - 2 * (∑ q : Fin N, w q * u q) * w p) σ,
    ← hmode, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hR_conj]
  calc
    orbitalReflection N w σ * orbitalNumberOp N u σ * orbitalReflection N w σ
      = orbitalReflection N w σ * (jwLinearMode (fun p ↦ spinOrbital N p σ) u)ᴴ *
          1 * jwLinearMode (fun p ↦ spinOrbital N p σ) u * orbitalReflection N w σ := by
        rw [orbitalNumberOp_eq_jwLinearMode]
        simp only [mul_one, Matrix.mul_assoc]
    _ = (orbitalReflection N w σ * ((jwLinearMode (fun p ↦ spinOrbital N p σ) u)ᴴ *
          orbitalReflection N w σ)) *
          (orbitalReflection N w σ * jwLinearMode (fun p ↦ spinOrbital N p σ) u *
            orbitalReflection N w σ) := by
        rw [← hR_sq]
        simp only [Matrix.mul_assoc]

private lemma spinOrbital_ne_of_spin_ne {N : ℕ} (p q : Fin N) {σ τ : Fin 2} (hστ : σ ≠ τ) :
    spinOrbital N p σ ≠ spinOrbital N q τ := by
  intro h
  have hv := congrArg Fin.val h
  dsimp [spinOrbital] at hv
  fin_cases σ <;> fin_cases τ
  · exact hστ rfl
  · dsimp at hv; omega
  · dsimp at hv; omega
  · exact hστ rfl

private lemma orbitalNumberOp_comm_diff {N : ℕ} (w u : Fin N → ℝ)
    {σ τ : Fin 2} (hστ : σ ≠ τ) :
    orbitalNumberOp N w σ * orbitalNumberOp N u τ =
      orbitalNumberOp N u τ * orbitalNumberOp N w σ := by
  set emb1 : Fin N → Fin (2 * N) := fun p ↦ spinOrbital N p σ
  set emb2 : Fin N → Fin (2 * N) := fun q ↦ spinOrbital N q τ
  set bw := jwLinearMode emb1 w
  set cu := jwLinearMode emb2 u
  have hbw_cu : bw * cu = -(cu * bw) := by
    apply eq_neg_of_add_eq_zero_left
    have h1 : bw * cu = ∑ p : Fin N, ∑ q : Fin N,
        ((w p : ℂ) * (u q : ℂ)) •
          (jwAnnihilate (2 * N) (emb1 p) * jwAnnihilate (2 * N) (emb2 q)) := by
      simp only [bw, cu, jwLinearMode, Finset.sum_mul, Finset.mul_sum, smul_mul_smul_comm]
      rw [Finset.sum_comm]
    have h2 : cu * bw = ∑ p : Fin N, ∑ q : Fin N,
        ((w p : ℂ) * (u q : ℂ)) •
          (jwAnnihilate (2 * N) (emb2 q) * jwAnnihilate (2 * N) (emb1 p)) := by
      have h2' : cu * bw = ∑ q : Fin N, ∑ p : Fin N,
          ((u q : ℂ) * (w p : ℂ)) •
            (jwAnnihilate (2 * N) (emb2 q) * jwAnnihilate (2 * N) (emb1 p)) := by
        simp only [bw, cu, jwLinearMode, Finset.sum_mul, Finset.mul_sum, smul_mul_smul_comm]
        rw [Finset.sum_comm]
      rw [h2', Finset.sum_comm]
      exact Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ by
        rw [mul_comm (u q : ℂ) (w p : ℂ)]
    rw [h1, h2, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun p _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun q _ ↦ ?_
    rw [← smul_add, jwAnnihilate_anticomm, smul_zero]
  have hbwH_cu : bwᴴ * cu = -(cu * bwᴴ) := by
    apply eq_neg_of_add_eq_zero_left
    have hconj : bwᴴ = ∑ p : Fin N, (w p : ℂ) • (jwAnnihilate (2 * N) (emb1 p))ᴴ := by
      simp [bw, jwLinearMode, Matrix.conjTranspose_sum]
    have h1 : bwᴴ * cu = ∑ p : Fin N, ∑ q : Fin N,
        ((w p : ℂ) * (u q : ℂ)) •
          ((jwAnnihilate (2 * N) (emb1 p))ᴴ * jwAnnihilate (2 * N) (emb2 q)) := by
      rw [hconj]
      simp only [cu, jwLinearMode, Finset.sum_mul, Finset.mul_sum, smul_mul_smul_comm]
      rw [Finset.sum_comm]
    have h2 : cu * bwᴴ = ∑ p : Fin N, ∑ q : Fin N,
        ((w p : ℂ) * (u q : ℂ)) •
          (jwAnnihilate (2 * N) (emb2 q) * (jwAnnihilate (2 * N) (emb1 p))ᴴ) := by
      have h2' : cu * bwᴴ = ∑ q : Fin N, ∑ p : Fin N,
          ((u q : ℂ) * (w p : ℂ)) •
            (jwAnnihilate (2 * N) (emb2 q) * (jwAnnihilate (2 * N) (emb1 p))ᴴ) := by
        rw [hconj]
        simp only [cu, jwLinearMode, Finset.sum_mul, Finset.mul_sum, smul_mul_smul_comm]
        rw [Finset.sum_comm]
      rw [h2', Finset.sum_comm]
      exact Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ by
        rw [mul_comm (u q : ℂ) (w p : ℂ)]
    rw [h1, h2, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun p _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun q _ ↦ ?_
    have hne : emb1 p ≠ emb2 q := spinOrbital_ne_of_spin_ne p q hστ
    rw [← smul_add, jwAnnihilate_conjTranspose_anticomm]
    simp only [hne, ↓reduceIte, smul_zero]
  have hNw_cu : (bwᴴ * bw) * cu = cu * (bwᴴ * bw) := by
    calc
      (bwᴴ * bw) * cu = bwᴴ * (bw * cu) := Matrix.mul_assoc _ _ _
      _ = -(bwᴴ * (cu * bw)) := by rw [hbw_cu, mul_neg]
      _ = -((bwᴴ * cu) * bw) := by rw [Matrix.mul_assoc]
      _ = cu * (bwᴴ * bw) := by rw [hbwH_cu, neg_mul, neg_neg, Matrix.mul_assoc]
  have hNw_cuH : (bwᴴ * bw) * cuᴴ = cuᴴ * (bwᴴ * bw) := by
    have h := congrArg Matrix.conjTranspose hNw_cu
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose] at h
    exact h.symm
  rw [orbitalNumberOp_eq_jwLinearMode N w σ, orbitalNumberOp_eq_jwLinearMode N u τ]
  change (bwᴴ * bw) * (cuᴴ * cu) = (cuᴴ * cu) * (bwᴴ * bw)
  rw [← Matrix.mul_assoc (bwᴴ * bw), hNw_cuH, Matrix.mul_assoc cuᴴ, hNw_cu, Matrix.mul_assoc]

private lemma orbitalReflection_comm_orbitalNumberOp_diff {N : ℕ} (w u : Fin N → ℝ)
    {σ τ : Fin 2} (hστ : σ ≠ τ) :
    orbitalReflection N w σ * orbitalNumberOp N u τ =
      orbitalNumberOp N u τ * orbitalReflection N w σ := by
  rw [orbitalReflection, sub_mul, mul_sub, one_mul, mul_one, smul_mul_assoc, mul_smul_comm,
    orbitalNumberOp_comm_diff w u hστ]

private noncomputable def householderMat {N : ℕ} (w : Fin N → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  1 - (2 : ℝ) • Matrix.vecMulVec w w

private lemma householderMat_transpose {N : ℕ} (w : Fin N → ℝ) :
    (householderMat w)ᵀ = householderMat w := by
  ext i j
  by_cases hij : i = j
  · subst hij; simp [householderMat, Matrix.vecMulVec_apply]
  · simp [householderMat, Matrix.vecMulVec_apply, hij, Ne.symm hij, mul_comm]

private lemma householderMat_mulVec {N : ℕ} (w u : Fin N → ℝ) :
    householderMat w *ᵥ u = fun p ↦ u p - 2 * (∑ q : Fin N, w q * u q) * w p := by
  ext p
  simp only [householderMat, mulVec, dotProduct, Matrix.sub_apply, Matrix.one_apply,
    Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul]
  have h1 : (∑ q : Fin N, ((if p = q then (1 : ℝ) else 0) - 2 * (w p * w q)) * u q) =
      (∑ q : Fin N, if p = q then u q else 0) - 2 * w p * (∑ q : Fin N, w q * u q) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    split_ifs with hpq <;> ring
  rw [h1]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  ring

private lemma householderMat_mul_self {N : ℕ} {w : Fin N → ℝ} (hw : ∑ p : Fin N, w p ^ 2 = 1) :
    householderMat w * householderMat w = 1 := by
  ext i j
  have hcol := congrFun (householderMat_mulVec w (fun p ↦ householderMat w p j)) i
  change (householderMat w * householderMat w) i j = _ at hcol
  rw [hcol]
  have hdot : (∑ q : Fin N, w q * householderMat w q j) = -w j := by
    have hterm : ∀ q : Fin N, w q * householderMat w q j =
        (if q = j then w q else 0) - 2 * w q ^ 2 * w j := by
      intro q
      simp only [householderMat, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply,
        Matrix.vecMulVec_apply, smul_eq_mul]
      split_ifs with hqj <;> ring
    simp_rw [hterm, Finset.sum_sub_distrib]
    have hsum2 : (∑ q : Fin N, 2 * w q ^ 2 * w j) = 2 * (∑ q : Fin N, w q ^ 2) * w j := by
      rw [Finset.mul_sum, Finset.sum_mul]
    rw [hsum2, hw]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    ring
  rw [hdot]
  simp only [householderMat, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply,
    Matrix.vecMulVec_apply, smul_eq_mul]
  ring

private noncomputable def fermionHouseholder {N : ℕ} (w : Fin N → ℝ) : Operator (2 ^ (2 * N)) :=
  orbitalReflection N w 0 * orbitalReflection N w 1

private lemma orbitalReflection_comm_diff {N : ℕ} (w : Fin N → ℝ) :
    orbitalReflection N w 0 * orbitalReflection N w 1 =
      orbitalReflection N w 1 * orbitalReflection N w 0 := by
  have hc := orbitalNumberOp_comm_diff w w (show (0 : Fin 2) ≠ 1 by decide)
  rw [orbitalReflection, orbitalReflection]
  simp only [sub_mul, mul_sub, one_mul, mul_one, smul_mul_smul_comm, hc]
  ext i j
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring

private lemma vecMulVec_isSymm {N : ℕ} (v : Fin N → ℝ) : (Matrix.vecMulVec v v).IsSymm := by
  ext i j
  simp [Matrix.vecMulVec_apply, mul_comm]

private lemma fermionHouseholder_comm_sector {N : ℕ} {w : Fin N → ℝ}
    (hw : ∑ p : Fin N, w p ^ 2 = 1) (η : ℕ) :
    fermionHouseholder w * electronSectorProjector (2 * N) η =
      electronSectorProjector (2 * N) η * fermionHouseholder w := by
  let thc₁ : THCFactorization N 0 := {
    h1eMod := Matrix.vecMulVec w w
    h1eMod_symm := vecMulVec_isSymm w
    chi := Fin.elim0
    chi_norm := fun μ ↦ Fin.elim0 μ
    zeta := 0
    zeta_symm := Matrix.isSymm_zero
  }
  let thc₂ : THCFactorization N 1 := {
    h1eMod := 0
    h1eMod_symm := Matrix.isSymm_zero
    chi := fun _ ↦ w
    chi_norm := fun _ ↦ hw
    zeta := fun _ _ ↦ 2
    zeta_symm := by ext i j; rfl
  }
  have hc1 := thcHamiltonian_comm_electronSectorProjector thc₁ η
  have hc2 := thcHamiltonian_comm_electronSectorProjector thc₂ η
  have hH1 : thcHamiltonian thc₁ = orbitalNumberOp N w 0 + orbitalNumberOp N w 1 := by
    simp [thcHamiltonian, thc₁, oneBodyHamiltonian_vecMulVec]
  have hH2 : thcHamiltonian thc₂ =
      (orbitalNumberOp N w 0 + orbitalNumberOp N w 1) +
        (2 : ℂ) • (orbitalNumberOp N w 0 * orbitalNumberOp N w 1) := by
    simp only [thcHamiltonian, thc₂, oneBodyHamiltonian_zero, zero_add, Fin.sum_univ_two,
      Fin.sum_univ_one, orbitalNumberOp_mul_self N hw 0, orbitalNumberOp_mul_self N hw 1,
      orbitalNumberOp_comm_diff w w (show (1 : Fin 2) ≠ 0 by decide)]
    ext i j
    simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
    norm_num
    ring
  have hFH : fermionHouseholder w =
      1 - (4 : ℂ) • thcHamiltonian thc₁ + (2 : ℂ) • thcHamiltonian thc₂ := by
    rw [hH1, hH2, fermionHouseholder, orbitalReflection, orbitalReflection]
    simp only [sub_mul, mul_sub, one_mul, mul_one, smul_mul_assoc, mul_smul_comm]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  rw [hFH]
  simp only [add_mul, sub_mul, one_mul, mul_add, mul_sub, mul_one,
    smul_mul_assoc, mul_smul_comm, hc1, hc2]

private lemma fermionHouseholder_props {N : ℕ} {w : Fin N → ℝ}
    (hw : ∑ p : Fin N, w p ^ 2 = 1) (η : ℕ) :
    (fermionHouseholder w)ᴴ = fermionHouseholder w ∧
    fermionHouseholder w * fermionHouseholder w = 1 ∧
    fermionHouseholder w * electronSectorProjector (2 * N) η =
      electronSectorProjector (2 * N) η * fermionHouseholder w ∧
    ∀ (u : Fin N → ℝ) (σ : Fin 2),
      (fermionHouseholder w)ᴴ * orbitalNumberOp N u σ * fermionHouseholder w =
        orbitalNumberOp N (householderMat w *ᵥ u) σ := by
  have hR0_sq := orbitalReflection_mul_self N hw 0
  have hR1_sq := orbitalReflection_mul_self N hw 1
  have hcomm := orbitalReflection_comm_diff w
  have hH : (fermionHouseholder w)ᴴ = fermionHouseholder w := by
    rw [fermionHouseholder, Matrix.conjTranspose_mul, orbitalReflection_conjTranspose,
      orbitalReflection_conjTranspose, hcomm.symm]
  have hsq : fermionHouseholder w * fermionHouseholder w = 1 := by
    calc
      (orbitalReflection N w 0 * orbitalReflection N w 1) *
          (orbitalReflection N w 0 * orbitalReflection N w 1)
        = orbitalReflection N w 0 * (orbitalReflection N w 1 * orbitalReflection N w 0) *
            orbitalReflection N w 1 := by simp only [Matrix.mul_assoc]
      _ = (orbitalReflection N w 0 * orbitalReflection N w 0) *
            (orbitalReflection N w 1 * orbitalReflection N w 1) := by
          rw [← hcomm]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hR0_sq, hR1_sq, mul_one]
  refine ⟨hH, hsq, fermionHouseholder_comm_sector hw η, fun u σ ↦ ?_⟩
  rw [hH, fermionHouseholder, householderMat_mulVec]
  fin_cases σ
  · change (orbitalReflection N w 0 * orbitalReflection N w 1) * orbitalNumberOp N u 0 *
        (orbitalReflection N w 0 * orbitalReflection N w 1) =
      orbitalNumberOp N (fun p ↦ u p - 2 * (∑ q : Fin N, w q * u q) * w p) 0
    have hc1 := orbitalReflection_comm_orbitalNumberOp_diff w u (show (1 : Fin 2) ≠ 0 by decide)
    calc
      (orbitalReflection N w 0 * orbitalReflection N w 1) * orbitalNumberOp N u 0 *
          (orbitalReflection N w 0 * orbitalReflection N w 1)
        = orbitalReflection N w 0 * (orbitalReflection N w 1 * orbitalNumberOp N u 0) *
            orbitalReflection N w 0 * orbitalReflection N w 1 := by simp only [Matrix.mul_assoc]
      _ = orbitalReflection N w 0 * orbitalNumberOp N u 0 *
            (orbitalReflection N w 1 * orbitalReflection N w 0) * orbitalReflection N w 1 := by
          rw [hc1]; simp only [Matrix.mul_assoc]
      _ = (orbitalReflection N w 0 * orbitalNumberOp N u 0 * orbitalReflection N w 0) *
            (orbitalReflection N w 1 * orbitalReflection N w 1) := by
          rw [← hcomm]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [hR1_sq, mul_one, orbitalReflection_conj_orbitalNumberOp_same hw u 0]
  · change (orbitalReflection N w 0 * orbitalReflection N w 1) * orbitalNumberOp N u 1 *
        (orbitalReflection N w 0 * orbitalReflection N w 1) =
      orbitalNumberOp N (fun p ↦ u p - 2 * (∑ q : Fin N, w q * u q) * w p) 1
    have hc0 := orbitalReflection_comm_orbitalNumberOp_diff w u (show (0 : Fin 2) ≠ 1 by decide)
    calc
      (orbitalReflection N w 0 * orbitalReflection N w 1) * orbitalNumberOp N u 1 *
          (orbitalReflection N w 0 * orbitalReflection N w 1)
        = orbitalReflection N w 0 * orbitalReflection N w 1 *
            (orbitalNumberOp N u 1 * orbitalReflection N w 0) * orbitalReflection N w 1 := by
          simp only [Matrix.mul_assoc]
      _ = (orbitalReflection N w 0 * orbitalReflection N w 1) *
            (orbitalReflection N w 0 * orbitalNumberOp N u 1) * orbitalReflection N w 1 := by
          rw [← hc0, Matrix.mul_assoc]
      _ = (orbitalReflection N w 0 * orbitalReflection N w 0) *
            (orbitalReflection N w 1 * orbitalNumberOp N u 1 * orbitalReflection N w 1) := by
          calc
            (orbitalReflection N w 0 * orbitalReflection N w 1) *
                (orbitalReflection N w 0 * orbitalNumberOp N u 1) * orbitalReflection N w 1
              = orbitalReflection N w 0 * (orbitalReflection N w 1 * orbitalReflection N w 0) *
                  orbitalNumberOp N u 1 * orbitalReflection N w 1 := by
                simp only [Matrix.mul_assoc]
            _ = (orbitalReflection N w 0 * orbitalReflection N w 0) *
                  (orbitalReflection N w 1 * orbitalNumberOp N u 1 * orbitalReflection N w 1) := by
                rw [← hcomm]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [hR0_sq, one_mul, orbitalReflection_conj_orbitalNumberOp_same hw u 1]

private lemma row_eq_one_of_col_eq_one {N : ℕ} {Q : Matrix (Fin N) (Fin N) ℝ}
    (hQ : Qᵀ * Q = 1) (k : Fin N)
    (hcol : ∀ i : Fin N, Q i k = (1 : Matrix (Fin N) (Fin N) ℝ) i k) :
    ∀ j : Fin N, Q k j = (1 : Matrix (Fin N) (Fin N) ℝ) k j := by
  have hQ_right : Q * Qᵀ = 1 := mul_eq_one_symm hQ
  have hdiag : ∑ j : Fin N, (Q k j) ^ 2 = 1 := by
    have h := congrFun (congrFun hQ_right k) k
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq, ← sq] at h
    exact h
  have hkk : Q k k = 1 := by simpa using hcol k
  have herase := (Finset.add_sum_erase Finset.univ (fun j ↦ (Q k j) ^ 2) (Finset.mem_univ k)).symm
  rw [hdiag, hkk, one_pow] at herase
  have hrest : ∑ j ∈ Finset.univ.erase k, (Q k j) ^ 2 = 0 := by linarith
  intro j
  by_cases hjk : j = k
  · subst hjk; simpa using hkk
  · have hmem : j ∈ Finset.univ.erase k := Finset.mem_erase.mpr ⟨hjk, Finset.mem_univ j⟩
    have hle := Finset.single_le_sum (fun x _ ↦ sq_nonneg (Q k x)) hmem
    have hsq0 : (Q k j) ^ 2 = 0 := le_antisymm (hle.trans hrest.le) (sq_nonneg _)
    have hj0 : Q k j = 0 := by nlinarith
    rw [hj0, Matrix.one_apply_ne (Ne.symm hjk)]

private lemma exists_fermionic_lift_aux {N : ℕ} (η : ℕ) :
    ∀ (m : ℕ), m ≤ N →
      ∀ (Q : Matrix (Fin N) (Fin N) ℝ),
        Qᵀ * Q = 1 →
        (∀ i j : Fin N, m ≤ i.val ∨ m ≤ j.val → Q i j = (1 : Matrix (Fin N) (Fin N) ℝ) i j) →
        ∃ U : Operator (2 ^ (2 * N)),
          Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧
          U * electronSectorProjector (2 * N) η = electronSectorProjector (2 * N) η * U ∧
          ∀ (u : Fin N → ℝ) (σ : Fin 2),
            Uᴴ * orbitalNumberOp N u σ * U = orbitalNumberOp N (Qᵀ *ᵥ u) σ
  | 0, _, Q, _, hfix => by
    have hQ1 : Q = 1 := by
      ext i j
      exact hfix i j (Or.inl (Nat.zero_le _))
    refine ⟨1, by simp, by simp, by simp, fun u σ ↦ ?_⟩
    subst hQ1
    simp
  | m + 1, hm, Q, hQ, hfix => by
    let k : Fin N := ⟨m, hm⟩
    by_cases hcol : ∀ i : Fin N, Q i k = (1 : Matrix (Fin N) (Fin N) ℝ) i k
    · have hrow := row_eq_one_of_col_eq_one hQ k hcol
      refine exists_fermionic_lift_aux η m (Nat.le_of_succ_le hm) Q hQ fun i j hij ↦ ?_
      rcases hij with hi | hj
      · rcases eq_or_lt_of_le hi with hik | hlt
        · have hik' : i = k := Fin.ext hik.symm
          subst hik'; exact hrow j
        · exact hfix i j (Or.inl hlt)
      · rcases eq_or_lt_of_le hj with hjk | hlt
        · have hjk' : j = k := Fin.ext hjk.symm
          subst hjk'; exact hcol i
        · exact hfix i j (Or.inr hlt)
    · rcases not_forall.mp hcol with ⟨i₀, hi₀⟩
      set e : Fin N → ℝ := fun i ↦ (1 : Matrix (Fin N) (Fin N) ℝ) i k
      set v : Fin N → ℝ := fun i ↦ Q i k - e i
      have hv_ne : v i₀ ≠ 0 := sub_ne_zero.mpr hi₀
      have hS_pos : 0 < ∑ i : Fin N, (v i) ^ 2 :=
        lt_of_lt_of_le (sq_pos_of_ne_zero hv_ne)
          (Finset.single_le_sum (fun x _ ↦ sq_nonneg (v x)) (Finset.mem_univ i₀))
      set S : ℝ := ∑ i : Fin N, (v i) ^ 2
      have hQ_col_norm : ∑ i : Fin N, (Q i k) ^ 2 = 1 := by
        have h := congrFun (congrFun hQ k) k
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq, ← sq] at h
        exact h
      have he_norm : ∑ i : Fin N, (e i) ^ 2 = 1 := by
        simp only [e, Matrix.one_apply]
        rw [Finset.sum_eq_single k]
        · simp
        · intro i _ hik; simp [hik]
        · intro hk; exact (hk (Finset.mem_univ k)).elim
      have hdot_ce : ∑ i : Fin N, Q i k * e i = Q k k := by
        simp only [e, Matrix.one_apply]
        rw [Finset.sum_eq_single k]
        · simp
        · intro i _ hik; simp [hik]
        · intro hk; exact (hk (Finset.mem_univ k)).elim
      have hS_eq : S = 2 * (1 - Q k k) := by
        have hexp : S = (∑ i : Fin N, (Q i k) ^ 2) - 2 * (∑ i : Fin N, Q i k * e i) +
            (∑ i : Fin N, (e i) ^ 2) := by
          dsimp only [S, v]
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun i _ ↦ by ring
        rw [hexp, hQ_col_norm, hdot_ce, he_norm]
        ring
      set sS : ℝ := √S
      have hsS_sq : sS ^ 2 = S := Real.sq_sqrt hS_pos.le
      set w : Fin N → ℝ := fun i ↦ v i / sS
      have hw_norm : ∑ i : Fin N, (w i) ^ 2 = 1 := by
        have : (∑ i : Fin N, (w i) ^ 2) = S / (sS ^ 2) := by
          dsimp only [w, S]
          simp_rw [div_pow]
          rw [← Finset.sum_div]
        rw [this, hsS_sq, div_self hS_pos.ne']
      have hw_zero : ∀ i : Fin N, m + 1 ≤ i.val → w i = 0 := by
        intro i hi
        have hQi : Q i k = e i := hfix i k (Or.inl hi)
        simp [w, v, hQi]
      set Q' : Matrix (Fin N) (Fin N) ℝ := householderMat w * Q
      have hQ'_orth : Q'ᵀ * Q' = 1 := by
        calc
          Q'ᵀ * Q' = Qᵀ * (householderMat w)ᵀ * (householderMat w * Q) := by
            rw [Matrix.transpose_mul]
          _ = Qᵀ * (householderMat w * householderMat w) * Q := by
            rw [householderMat_transpose]; simp only [Matrix.mul_assoc]
          _ = 1 := by rw [householderMat_mul_self hw_norm, mul_one, hQ]
      have hQ'_col_k : ∀ i : Fin N, Q' i k = (1 : Matrix (Fin N) (Fin N) ℝ) i k := by
        intro i
        have hmul := congrFun (householderMat_mulVec w (fun q ↦ Q q k)) i
        change Q' i k = _ at hmul
        rw [hmul]
        have hwc : (∑ q : Fin N, w q * Q q k) = (1 - Q k k) / sS := by
          have h1 : (∑ q : Fin N, v q * Q q k) = 1 - Q k k := by
            have : (∑ q : Fin N, v q * Q q k) =
                (∑ q : Fin N, (Q q k) ^ 2) - (∑ q : Fin N, Q q k * e q) := by
              dsimp only [v]
              rw [← Finset.sum_sub_distrib]
              exact Finset.sum_congr rfl fun q _ ↦ by ring
            rw [this, hQ_col_norm, hdot_ce]
          dsimp only [w]
          simp_rw [div_mul_eq_mul_div]
          rw [← Finset.sum_div, h1]
        rw [hwc]
        dsimp only [w, v, e]
        have hcalc : Q i k - 2 * ((1 - Q k k) / sS) * ((Q i k - (1 : Matrix _ _ ℝ) i k) / sS) =
            Q i k - (2 * (1 - Q k k) / (sS ^ 2)) * (Q i k - (1 : Matrix _ _ ℝ) i k) := by ring
        rw [hcalc, hsS_sq, ← hS_eq, div_self hS_pos.ne', one_mul, sub_sub_cancel]
      have hQ'_fix_hi : ∀ i j : Fin N, m + 1 ≤ i.val ∨ m + 1 ≤ j.val →
          Q' i j = (1 : Matrix (Fin N) (Fin N) ℝ) i j := by
        intro i j hij
        have hmul := congrFun (householderMat_mulVec w (fun q ↦ Q q j)) i
        change Q' i j = _ at hmul
        rw [hmul]
        rcases hij with hi | hj
        · rw [hw_zero i hi, mul_zero, sub_zero]
          exact hfix i j (Or.inl hi)
        · have hdot0 : (∑ q : Fin N, w q * Q q j) = 0 := by
            have hcolj : ∀ q : Fin N, Q q j = (1 : Matrix (Fin N) (Fin N) ℝ) q j :=
              fun q ↦ hfix q j (Or.inr hj)
            simp_rw [hcolj, Matrix.one_apply]
            rw [Finset.sum_eq_single j]
            · simp [hw_zero j hj]
            · intro q _ hqj; simp [hqj]
            · intro h; exact (h (Finset.mem_univ j)).elim
          rw [hdot0, mul_zero, zero_mul, sub_zero]
          exact hfix i j (Or.inr hj)
      have hQ'_row_k := row_eq_one_of_col_eq_one hQ'_orth k hQ'_col_k
      have hQ'_fix_m : ∀ i j : Fin N, m ≤ i.val ∨ m ≤ j.val →
          Q' i j = (1 : Matrix (Fin N) (Fin N) ℝ) i j := by
        intro i j hij
        rcases hij with hi | hj
        · rcases eq_or_lt_of_le hi with hik | hlt
          · have hik' : i = k := Fin.ext hik.symm
            subst hik'; exact hQ'_row_k j
          · exact hQ'_fix_hi i j (Or.inl hlt)
        · rcases eq_or_lt_of_le hj with hjk | hlt
          · have hjk' : j = k := Fin.ext hjk.symm
            subst hjk'; exact hQ'_col_k i
          · exact hQ'_fix_hi i j (Or.inr hlt)
      obtain ⟨U', hU'1, hU'2, hU'sec, hU'conj⟩ :=
        exists_fermionic_lift_aux η m (Nat.le_of_succ_le hm) Q' hQ'_orth hQ'_fix_m
      obtain ⟨hFH_H, hFH_sq, hFH_sec, hFH_conj⟩ := fermionHouseholder_props hw_norm η
      refine ⟨fermionHouseholder w * U', ?_, ?_, ?_, fun u σ ↦ ?_⟩
      · rw [Matrix.conjTranspose_mul, hFH_H]
        calc
          U'ᴴ * fermionHouseholder w * (fermionHouseholder w * U')
            = U'ᴴ * (fermionHouseholder w * fermionHouseholder w) * U' := by
              simp only [Matrix.mul_assoc]
          _ = 1 := by rw [hFH_sq, mul_one, hU'1]
      · rw [Matrix.conjTranspose_mul, hFH_H]
        calc
          fermionHouseholder w * U' * (U'ᴴ * fermionHouseholder w)
            = fermionHouseholder w * (U' * U'ᴴ) * fermionHouseholder w := by
              simp only [Matrix.mul_assoc]
          _ = 1 := by rw [hU'2, mul_one, hFH_sq]
      · rw [Matrix.mul_assoc, hU'sec, ← Matrix.mul_assoc, hFH_sec, Matrix.mul_assoc]
      · have hQ_eq : Q = householderMat w * Q' := by
          dsimp only [Q']
          rw [← Matrix.mul_assoc, householderMat_mul_self hw_norm, one_mul]
        have hQT_mulVec : Qᵀ *ᵥ u = Q'ᵀ *ᵥ (householderMat w *ᵥ u) := by
          rw [hQ_eq, Matrix.transpose_mul, householderMat_transpose, Matrix.mulVec_mulVec]
        rw [Matrix.conjTranspose_mul]
        calc
          U'ᴴ * (fermionHouseholder w)ᴴ * orbitalNumberOp N u σ * (fermionHouseholder w * U')
            = U'ᴴ * ((fermionHouseholder w)ᴴ * orbitalNumberOp N u σ * fermionHouseholder w) *
                U' := by simp only [Matrix.mul_assoc]
          _ = orbitalNumberOp N (Qᵀ *ᵥ u) σ := by rw [hFH_conj, hU'conj, hQT_mulVec]

lemma exists_fermionic_lift_of_orthogonal {N : ℕ} (η : ℕ) (Q : Matrix (Fin N) (Fin N) ℝ)
    (hQ : Qᵀ * Q = 1) :
    ∃ U : Operator (2 ^ (2 * N)),
      Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧
      U * electronSectorProjector (2 * N) η = electronSectorProjector (2 * N) η * U ∧
      ∀ (u : Fin N → ℝ) (σ : Fin 2),
        Uᴴ * orbitalNumberOp N u σ * U = orbitalNumberOp N (Qᵀ *ᵥ u) σ :=
  exists_fermionic_lift_aux η N le_rfl Q hQ fun i j hij ↦ by
    rcases hij with hi | hj
    · exact absurd i.isLt (not_lt.mpr hi)
    · exact absurd j.isLt (not_lt.mpr hj)

/-! ## Rotated THC data and conjugation of `thcHamiltonian` (QC14, generic `h1eMod`) -/

/-- Rotated THC data: `h' ↦ Qᵀ h' Q`, `χ^μ ↦ Qᵀ χ^μ`, `ζ` unchanged. -/
noncomputable def rotThcGen {N M : ℕ} (thc : THCFactorization N M) (Q : Matrix (Fin N) (Fin N) ℝ)
    (hQ : Qᵀ * Q = 1) : THCFactorization N M where
  h1eMod := Qᵀ * thc.h1eMod * Q
  h1eMod_symm := by
    have hs : thc.h1eModᵀ = thc.h1eMod := thc.h1eMod_symm
    change (Qᵀ * thc.h1eMod * Q)ᵀ = Qᵀ * thc.h1eMod * Q
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hs,
      Matrix.mul_assoc]
  chi := fun μ ↦ Qᵀ *ᵥ thc.chi μ
  chi_norm := fun μ ↦ by
    have hQQ : Q * Qᵀ = 1 := mul_eq_one_symm hQ
    have h1 : ∀ v : Fin N → ℝ, ∑ p, v p ^ 2 = v ⬝ᵥ v := fun v ↦ by
      simp [dotProduct, sq]
    rw [h1 (Qᵀ *ᵥ thc.chi μ), dotProduct_mulVec, vecMul_transpose, mulVec_mulVec, hQQ,
      one_mulVec, ← h1 (thc.chi μ), thc.chi_norm μ]
  zeta := thc.zeta
  zeta_symm := thc.zeta_symm

private lemma single_add_single_eq {N : ℕ} (p q : Fin N) :
    Matrix.single p q (1 : ℝ) + Matrix.single q p 1 =
      vecMulVec (Pi.single p 1 + Pi.single q 1) (Pi.single p 1 + Pi.single q 1) -
        vecMulVec (Pi.single p (1 : ℝ)) (Pi.single p 1) -
        vecMulVec (Pi.single q (1 : ℝ)) (Pi.single q 1) := by
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.single_apply, vecMulVec_apply,
    Pi.add_apply, Pi.single_apply]
  by_cases hip : i = p <;> by_cases hiq : i = q <;> by_cases hjp : j = p <;>
    by_cases hjq : j = q <;> simp_all [eq_comm]; norm_num

private lemma symm_eq_sum_single {N : ℕ} (h : Matrix (Fin N) (Fin N) ℝ) (hs : h.IsSymm) :
    h = ∑ p : Fin N, ∑ q : Fin N, (h p q / 2) • (Matrix.single p q 1 + Matrix.single q p 1) := by
  ext i j
  have hji : h j i = h i j := by
    have := congrFun (congrFun hs i) j
    simpa [Matrix.transpose_apply] using this
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.single_apply,
    smul_eq_mul, mul_add, Finset.sum_add_distrib]
  simp only [mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single i, Finset.sum_eq_single j]
  · simp only [and_self, ↓reduceIte]
    rw [Finset.sum_eq_single j, Finset.sum_eq_single i]
    · simp only [and_self, ↓reduceIte, hji]; ring
    all_goals first
      | (intro b _ hb; simp [hb])
      | (intro hb; exact (hb (Finset.mem_univ _)).elim)
  all_goals first
    | (intro b _ hb; simp [hb])
    | (intro hb; exact (hb (Finset.mem_univ _)).elim)

/-- Conjugation of a general symmetric one-body term by a lift of `Q` (polarization). -/
lemma conj_oneBodyHamiltonian_of_conj {N : ℕ} (Q : Matrix (Fin N) (Fin N) ℝ)
    (U : Operator (2 ^ (2 * N)))
    (hconj : ∀ (u : Fin N → ℝ) (σ : Fin 2),
      Uᴴ * orbitalNumberOp N u σ * U = orbitalNumberOp N (Qᵀ *ᵥ u) σ)
    (h : Matrix (Fin N) (Fin N) ℝ) (hs : h.IsSymm) :
    Uᴴ * oneBodyHamiltonian h * U = oneBodyHamiltonian (Qᵀ * h * Q) := by
  have hvv : ∀ v : Fin N → ℝ, Uᴴ * oneBodyHamiltonian (vecMulVec v v) * U =
      oneBodyHamiltonian (Qᵀ * vecMulVec v v * Q) := by
    intro v
    rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, ← Matrix.mulVec_transpose,
      oneBodyHamiltonian_vecMulVec, oneBodyHamiltonian_vecMulVec, mul_add, add_mul,
      hconj v 0, hconj v 1]
  have hpair : ∀ p q : Fin N,
      Uᴴ * oneBodyHamiltonian (Matrix.single p q 1 + Matrix.single q p 1) * U =
        oneBodyHamiltonian (Qᵀ * (Matrix.single p q 1 + Matrix.single q p 1) * Q) := by
    intro p q
    rw [single_add_single_eq]
    simp only [Matrix.mul_sub, Matrix.sub_mul, oneBodyHamiltonian_sub, hvv]
  conv_lhs => rw [symm_eq_sum_single h hs]
  conv_rhs => rw [symm_eq_sum_single h hs]
  simp only [Finset.mul_sum, Finset.sum_mul,
    oneBodyHamiltonian_sum, oneBodyHamiltonian_smul, mul_smul_comm, smul_mul_assoc, hpair]

/-- `Uᴴ H U` for a lift `U` of `Q` is the Hamiltonian of the rotated THC data. -/
lemma conj_thcHamiltonian_rotThcGen {N M : ℕ} (thc : THCFactorization N M)
    (Q : Matrix (Fin N) (Fin N) ℝ) (hQ : Qᵀ * Q = 1) (U : Operator (2 ^ (2 * N)))
    (hUU : U * Uᴴ = 1)
    (hconj : ∀ (u : Fin N → ℝ) (σ : Fin 2),
      Uᴴ * orbitalNumberOp N u σ * U = orbitalNumberOp N (Qᵀ *ᵥ u) σ) :
    Uᴴ * thcHamiltonian thc * U = thcHamiltonian (rotThcGen thc Q hQ) := by
  have h1 : Uᴴ * oneBodyHamiltonian thc.h1eMod * U =
      oneBodyHamiltonian (rotThcGen thc Q hQ).h1eMod :=
    conj_oneBodyHamiltonian_of_conj Q U hconj thc.h1eMod thc.h1eMod_symm
  -- Adapted from DeepMind lean-discoveries a88de8f, TightGapDeep63Base.lean lines 4034 to 4043 (Apache 2.0)
  have hpair (u v : Fin N → ℝ) (σ τ : Fin 2) :
      Uᴴ * (orbitalNumberOp N u σ * orbitalNumberOp N v τ) * U =
        orbitalNumberOp N (Qᵀ *ᵥ u) σ * orbitalNumberOp N (Qᵀ *ᵥ v) τ := by
    calc
      Uᴴ * (orbitalNumberOp N u σ * orbitalNumberOp N v τ) * U
        = Uᴴ * orbitalNumberOp N u σ * 1 * orbitalNumberOp N v τ * U := by
          simp only [mul_one, Matrix.mul_assoc]
      _ = (Uᴴ * orbitalNumberOp N u σ * U) * (Uᴴ * orbitalNumberOp N v τ * U) := by
          rw [← hUU]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [hconj u σ, hconj v τ]
  have h2 : Uᴴ * ((2 : ℂ)⁻¹ • ∑ σ : Fin 2, ∑ τ : Fin 2, ∑ μ : Fin M, ∑ ν : Fin M,
        (thc.zeta μ ν : ℂ) •
          (orbitalNumberOp N (thc.chi μ) σ * orbitalNumberOp N (thc.chi ν) τ)) * U =
      (2 : ℂ)⁻¹ • ∑ σ : Fin 2, ∑ τ : Fin 2, ∑ μ : Fin M, ∑ ν : Fin M,
        ((rotThcGen thc Q hQ).zeta μ ν : ℂ) •
          (orbitalNumberOp N ((rotThcGen thc Q hQ).chi μ) σ *
            orbitalNumberOp N ((rotThcGen thc Q hQ).chi ν) τ) := by
    simp only [Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc, hpair]
    rfl
  rw [thcHamiltonian, thcHamiltonian, mul_add, add_mul, h1, h2]

/-- Transfer of a normalized sector state of the rotated Hamiltonian through the lift. -/
lemma exists_state_of_rotThcGen {N M : ℕ} (thc : THCFactorization N M)
    (Q : Matrix (Fin N) (Fin N) ℝ) (hQ : Qᵀ * Q = 1) (η : ℕ) (ψ₀ : Fin (2 ^ (2 * N)) → ℂ)
    (hproj₀ : electronSectorProjector (2 * N) η *ᵥ ψ₀ = ψ₀)
    (hnorm₀ : ∑ i, Complex.normSq (ψ₀ i) = 1) :
    ∃ ψ : Fin (2 ^ (2 * N)) → ℂ,
      electronSectorProjector (2 * N) η *ᵥ ψ = ψ ∧
      (∑ i, Complex.normSq (ψ i) = 1) ∧
      star ψ ⬝ᵥ (thcHamiltonian thc *ᵥ ψ) =
        star ψ₀ ⬝ᵥ (thcHamiltonian (rotThcGen thc Q hQ) *ᵥ ψ₀) := by
  -- Adapted from DeepMind lean-discoveries a88de8f, TightGapDeep63Base.lean lines 4071 to 4100 (Apache 2.0)
  obtain ⟨U, hU1, hU2, hUsec, hUconj⟩ := exists_fermionic_lift_of_orthogonal η Q hQ
  let U_unit : 𝐔[Fin (2 ^ (2 * N))] :=
    ⟨U, Matrix.mem_unitaryGroup_iff'.mpr hU1⟩
  refine ⟨U *ᵥ ψ₀, ?_, ?_, ?_⟩
  · rw [mulVec_mulVec, ← hUsec, ← mulVec_mulVec, hproj₀]
  · exact (sum_normSq_unitary_mulVec U_unit ψ₀).trans hnorm₀
  · have hH := conj_thcHamiltonian_rotThcGen thc Q hQ U hU2 hUconj
    calc
      star (U *ᵥ ψ₀) ⬝ᵥ (thcHamiltonian thc *ᵥ (U *ᵥ ψ₀))
        = (star ψ₀ ᵥ* Uᴴ) ⬝ᵥ (thcHamiltonian thc *ᵥ (U *ᵥ ψ₀)) := by
            rw [Matrix.star_mulVec]
      _ = star ψ₀ ⬝ᵥ (Uᴴ *ᵥ (thcHamiltonian thc *ᵥ (U *ᵥ ψ₀))) :=
            (dotProduct_mulVec (star ψ₀) Uᴴ _).symm
      _ = star ψ₀ ⬝ᵥ ((Uᴴ * thcHamiltonian thc * U) *ᵥ ψ₀) := by
            simp only [mulVec_mulVec, Matrix.mul_assoc]
      _ = star ψ₀ ⬝ᵥ (thcHamiltonian (rotThcGen thc Q hQ) *ᵥ ψ₀) := by rw [hH]

end QC14.E8
