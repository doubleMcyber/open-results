/-
Copyright 2026 QC14 contributors. Licensed under the Apache License, Version 2.0.
-/
module

public import QuantumSolutions.Arithmetic.ControlledAddConstant
public import QuantumComputationSpecs.Primitives.THCFactorization

/-!
# Phase-gradient catalyst: bridge and exact phase kick (QC14 milestone A1)

`RealizesCatalyticSubroutine` (THC spec) asks, for every `V` whose first column is
`phaseGradientState b`, that `V; P; V⁻¹` be a clean subroutine on scratch ++ catalyst. This file
reduces that to a ket condition on the vectors `catalystKet rCat β` (the basis ket `β` with the
catalyst bits replaced by the phase-gradient state), states it for Kraus lower bounds of Google's
Arcsin step framework, and derives the exact phase kick: a reversible step list that adds
`f(target)` into the catalyst modulo `2^b` multiplies by `exp(2πi f / 2^b)`. QC9's controlled
constant adder instantiates it as a single-qubit phase `diag(1, exp(2πi a / 2^b))`.
-/

@[expose] public section

namespace QC14.Catalytic

open QuantumComputation QuantumComputation.Specs Matrix
open QuantumComputation.Specs.ArcsinImpl
open Operator QProg Function
open scoped Matrix ComplexOrder MatrixOrder

variable {n : ℕ}

/-! ### Clean-subroutine bridge

Adapted from `CleanSubroutineBridge` in `QuantumSolutions/BlockEncoding/PreparePauliLCU.lean`
(this lane's copy of the QC5 solution), restated for `ArcsinImpl.LowerKraus`. -/

section Bridge

open HermitianMat

/-- An embedded unitary on a register disjoint from `rA` commutes with the clean projector of
`rA`. -/
theorem embed_comm_proj {k m : ℕ} (rT : QRegister k n) (rA : QRegister m n)
    (hd : rT.DisjointWires rA) (U : Unitary (2 ^ k)) :
    rA.basisOutcomeProjector 0 * (rT.embedUnitary U).1 =
      (rT.embedUnitary U).1 * rA.basisOutcomeProjector 0 := by
  apply matrix_ext_ket
  intro β
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, basisOutcomeProjector_mulVec_ket,
    QRegister.embedUnitary_val, embedMatrix_mulVec_ket]
  by_cases h0 : localIdx rA β = 0
  · rw [if_pos h0, embedMatrix_mulVec_ket, Matrix.mulVec_sum]
    simp only [Matrix.mulVec_smul, basisOutcomeProjector_mulVec_ket,
      localIdx_writeReg_of_disjoint β rT rA hd, h0, if_true]
  · rw [if_neg h0, Matrix.mulVec_zero]
    simp only [Matrix.mulVec_sum, Matrix.mulVec_smul, basisOutcomeProjector_mulVec_ket,
      localIdx_writeReg_of_disjoint β rT rA hd, h0, if_false, smul_zero,
      Finset.sum_const_zero]

/-- If `R` is a Kraus lower bound of `P` that agrees with the embedded unitary on every basis ket
whose `rA` bits are all zero, then `P` realizes `U` as a clean subroutine. -/
theorem realizesCleanSubroutine_of_lowerKraus_ket {Var : Type} [DecidableEq Var] {k m : ℕ}
    [NeZero (2 ^ n)] (rT : QRegister k n) (rA : QRegister m n) (hd : rT.DisjointWires rA)
    (U : Unitary (2 ^ k)) {P : QProg Var (2 ^ n)}
    {R : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ} (hP : LowerKraus P R)
    (hkey : ∀ β, localIdx rA β = 0 → R *ᵥ ket β = (rT.embedUnitary U).1 *ᵥ ket β) :
    RealizesCleanSubroutine rT rA hd U P := by
  set Q0 := rA.basisOutcomeProjector 0 with hQ
  set E := (rT.embedUnitary U).1 with hE
  have hcomm : Q0 * E = E * Q0 := embed_comm_proj rT rA hd U
  have hQh : Q0ᴴ = Q0 := QRegister.basisOutcomeProjector_conjTranspose _ _
  have hQQ : Q0 * Q0 = Q0 := QRegister.basisOutcomeProjector_mul_self _ _
  have hEE : Eᴴ * E = 1 := by
    have h := Unitary.coe_star_mul_self (rT.embedUnitary U)
    rw [Matrix.star_eq_conjTranspose] at h
    exact h
  have hEE' : E * Eᴴ = 1 := by
    have h := Unitary.coe_mul_star_self (rT.embedUnitary U)
    rw [Unitary.coe_star, Matrix.star_eq_conjTranspose] at h
    exact h
  have hRQ : R * Q0 = E * Q0 := by
    apply matrix_ext_ket
    intro β
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hQ, basisOutcomeProjector_mulVec_ket]
    by_cases h0 : localIdx rA β = 0
    · rw [if_pos h0]; exact hkey β h0
    · rw [if_neg h0, Matrix.mulVec_zero, Matrix.mulVec_zero]
  have hiso : Q0 * (Rᴴ * R) * Q0 = Q0 := by
    have h1 : (R * Q0)ᴴ * (R * Q0) = (E * Q0)ᴴ * (E * Q0) := by rw [hRQ]
    simp only [Matrix.conjTranspose_mul, hQh] at h1
    calc Q0 * (Rᴴ * R) * Q0 = Q0 * (Rᴴ * (R * Q0)) := by simp only [Matrix.mul_assoc]
      _ = Q0 * (Eᴴ * (E * Q0)) := by simpa only [Matrix.mul_assoc] using h1
      _ = Q0 := by rw [← Matrix.mul_assoc Eᴴ, hEE, Matrix.one_mul, hQQ]
  have hpsd : (1 - Rᴴ * R).PosSemidef := by
    have h := hP.conj_le_one 1
    have := (HermitianMat.le_iff.mp h)
    simpa [HermitianMat.conj_apply_mat, Matrix.mul_assoc] using this
  have hzero : Q0ᴴ * ((1 - Rᴴ * R) * Q0) = 0 := by
    rw [hQh, ← Matrix.mul_assoc, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hiso, hQQ,
      sub_self]
  have hDQ : (1 - Rᴴ * R) * Q0 = 0 := by
    apply matrix_ext_ket
    intro β
    rw [Matrix.zero_mulVec, ← Matrix.mulVec_mulVec]
    set y := Q0 *ᵥ ket β with hy
    refine (hpsd.dotProduct_mulVec_zero_iff).mp ?_
    have h3 : star y ⬝ᵥ ((1 - Rᴴ * R) *ᵥ y) =
        star (ket β) ⬝ᵥ ((Q0ᴴ * ((1 - Rᴴ * R) * Q0)) *ᵥ ket β) := by
      rw [hy, Matrix.star_mulVec, Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul]
      simp only [Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
        Matrix.mul_assoc]
    rw [h3, hzero, Matrix.zero_mulVec, dotProduct_zero]
  have hRRQ : Rᴴ * R * Q0 = Q0 := by
    rw [Matrix.sub_mul, Matrix.one_mul, sub_eq_zero] at hDQ
    exact hDQ.symm
  have hQE : E * Q0 * Eᴴ = Q0 := by
    rw [← hcomm, Matrix.mul_assoc, hEE', Matrix.mul_one]
  have hcomm' : Q0 * Eᴴ = Eᴴ * Q0 := by
    have := congrArg Matrix.conjTranspose hcomm
    simpa [Matrix.conjTranspose_mul, hQh] using this.symm
  have hRH : Rᴴ * Q0 = Q0 * Eᴴ := by
    calc Rᴴ * Q0 = Rᴴ * (E * Q0 * Eᴴ) := by rw [hQE]
      _ = Rᴴ * (R * Q0) * Eᴴ := by rw [← hRQ, ← Matrix.mul_assoc]
      _ = (Rᴴ * R * Q0) * Eᴴ := by simp only [Matrix.mul_assoc]
      _ = Q0 * Eᴴ := by rw [hRRQ]
  have hR : Q0 * R = Q0 * E * Q0 := by
    have := congrArg Matrix.conjTranspose hRH
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hQh] at this
    rw [this, Matrix.mul_assoc, ← hcomm, ← Matrix.mul_assoc, hQQ]
  exact realizesCleanSubroutine_of_lowerKraus rT rA hd U hP hR

end Bridge

/-! ### Register helpers -/

theorem localIdx_eq_zero_of_forall {k : ℕ} (r : QRegister k n) (β : BitAssignment n)
    (h : ∀ i, β (r i) = 0) : localIdx r β = 0 := by
  apply Fin.ext
  rw [localIdx_val]
  simp [h]

theorem localIdx_one (r : QRegister 1 n) (β : BitAssignment n) :
    (localIdx r β : ℕ) = (β (r 0)).val := by
  rw [localIdx_val]
  simp

theorem writeReg_localIdx_self {k : ℕ} (β : BitAssignment n) (r : QRegister k n) :
    writeReg β r (basisBits k (localIdx r β)) = β := by
  simp only [localIdx, basisBits_basisBitsEquiv_symm, writeReg_self]

theorem disjoint_cat {k m b : ℕ} (rT : QRegister k n) (rS : QRegister m n) (rCat : QRegister b n)
    (hsc : rS.DisjointWires rCat) (hdisj : rT.DisjointWires (rS.concat rCat hsc)) :
    rT.DisjointWires rCat ∧ rT.DisjointWires rS := by
  rw [QRegister.disjoint_iff] at hdisj
  refine ⟨QRegister.disjoint_iff.mpr fun i j ↦ ?_, QRegister.disjoint_iff.mpr fun i j ↦ ?_⟩
  · have := hdisj i (Fin.natAdd m j)
    rwa [QRegister.concat_apply_right] at this
  · have := hdisj i (Fin.castAdd b j)
    rwa [QRegister.concat_apply_left] at this

theorem localIdx_concat_zero {m b : ℕ} (rS : QRegister m n) (rCat : QRegister b n)
    (hsc : rS.DisjointWires rCat) (β : BitAssignment n)
    (h : localIdx (rS.concat rCat hsc) β = 0) :
    localIdx rS β = 0 ∧ localIdx rCat β = 0 := by
  have hz := eq_zero_of_localIdx_eq_zero _ β h
  refine ⟨localIdx_eq_zero_of_forall _ _ fun i ↦ ?_, localIdx_eq_zero_of_forall _ _ fun i ↦ ?_⟩
  · have := hz (Fin.castAdd b i)
    rwa [QRegister.concat_apply_left] at this
  · have := hz (Fin.natAdd m i)
    rwa [QRegister.concat_apply_right] at this

/-- The basis ket `β` with the catalyst bits replaced by `phaseGradientState b`. -/
noncomputable def catalystKet {b : ℕ} (rCat : QRegister b n) (β : BitAssignment n) :
    Fin (2 ^ n) → ℂ :=
  ∑ y : Fin (2 ^ b), phaseGradientState b y • ket (writeReg β rCat (basisBits b y))

/-- Bridge to the spec's catalytic predicate. -/
theorem catalytic_of_lowerKraus_phi {Var : Type} [DecidableEq Var] [NeZero (2 ^ n)]
    {k m b : ℕ} (rT : QRegister k n) (rS : QRegister m n) (rCat : QRegister b n)
    (hsc : rS.DisjointWires rCat) (hdisj : rT.DisjointWires (rS.concat rCat hsc))
    (U : Unitary (2 ^ k)) {P : QProg Var (2 ^ n)} {R : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ}
    (hP : LowerKraus P R)
    (hkey : ∀ β, localIdx (rS.concat rCat hsc) β = 0 →
      R *ᵥ catalystKet rCat β = (rT.embedUnitary U).1 *ᵥ catalystKet rCat β) :
    RealizesCatalyticSubroutine rT rS rCat hsc hdisj U P := by
  intro V hV
  have hTC : rT.DisjointWires rCat := (disjoint_cat rT rS rCat hsc hdisj).1
  have hcat : ∀ β, localIdx rCat β = 0 →
      (rCat.embedUnitary V).1 *ᵥ ket β = catalystKet rCat β := by
    intro β h0
    rw [QRegister.embedUnitary_val, embedMatrix_mulVec_ket, h0]
    unfold catalystKet
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [hV y]
  have hinv : (rCat.embedUnitary V⁻¹).1 * (rCat.embedUnitary V).1 = 1 := by
    have h := congrArg Subtype.val
      (show rCat.embedUnitary V⁻¹ * rCat.embedUnitary V = 1 by
        rw [← QRegister.embedUnitary_mul, inv_mul_cancel, QRegister.embedUnitary_one])
    exact h
  have hcomm : (rCat.embedUnitary V⁻¹).1 * (rT.embedUnitary U).1 =
      (rT.embedUnitary U).1 * (rCat.embedUnitary V⁻¹).1 :=
    QRegister.embedMatrix_comm_of_disjoint rCat rT (QRegister.disjoint_comm.mp hTC) _ _
  have hLK := (lowerKraus_qAssign (Var := Var) (rCat.embedUnitary V)).qSeq
    (hP.qSeq (lowerKraus_qAssign (Var := Var) (rCat.embedUnitary V⁻¹)))
  refine realizesCleanSubroutine_of_lowerKraus_ket rT (rS.concat rCat hsc) hdisj U hLK ?_
  intro β hβ
  have hβC := (localIdx_concat_zero rS rCat hsc β hβ).2
  have hV' : (rCat.embedUnitary V⁻¹).1 *ᵥ catalystKet rCat β = ket β := by
    rw [← hcat β hβC, Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec]
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hcat β hβC, hkey β hβ,
    Matrix.mulVec_mulVec, hcomm, ← Matrix.mulVec_mulVec, hV']

/-! ### The phase unitary -/

theorem phase_mul_star (x : ℝ) :
    Complex.exp (x * Complex.I) * star (Complex.exp (x * Complex.I)) = 1 := by
  rw [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
  simp [Complex.conj_ofReal]

theorem phase_entry_norm (b : ℕ) (m : ℕ) :
    Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) / 2 ^ b) *
      star (Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) / 2 ^ b)) = 1 := by
  have : (2 * Real.pi * Complex.I * (m : ℂ) / 2 ^ b) =
      ((2 * Real.pi * (m : ℝ) / 2 ^ b : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [this]
  exact phase_mul_star _

theorem phase_diag_mem (k b : ℕ) (f : Fin (2 ^ k) → ℕ) :
    Matrix.diagonal (fun j : Fin (2 ^ k) ↦
      Complex.exp (2 * Real.pi * Complex.I * (f j : ℂ) / 2 ^ b)) ∈
      Matrix.unitaryGroup (Fin (2 ^ k)) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
    Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext j
  exact phase_entry_norm b (f j)

/-- Diagonal phase `|j⟩ ↦ exp(2πi f(j) / 2^b) |j⟩` on `k` qubits. -/
noncomputable def phaseUnitary (k b : ℕ) (f : Fin (2 ^ k) → ℕ) : Unitary (2 ^ k) :=
  ⟨Matrix.diagonal fun j ↦ Complex.exp (2 * Real.pi * Complex.I * (f j : ℂ) / 2 ^ b), by
    exact phase_diag_mem k b f⟩

theorem phaseUnitary_val (k b : ℕ) (f : Fin (2 ^ k) → ℕ) :
    (phaseUnitary k b f).1 =
      Matrix.diagonal fun j ↦ Complex.exp (2 * Real.pi * Complex.I * (f j : ℂ) / 2 ^ b) := rfl

/-- Adding `s` to the index multiplies the phase-gradient amplitude by `exp(2πi s / 2^b)`. -/
theorem phaseGradient_shift (b : ℕ) (y z : Fin (2 ^ b)) (s : ℕ)
    (h : (z : ℕ) = ((y : ℕ) + s) % 2 ^ b) :
    phaseGradientState b y =
      Complex.exp (2 * Real.pi * Complex.I * (s : ℂ) / 2 ^ b) * phaseGradientState b z := by
  unfold phaseGradientState
  have hq : (y : ℕ) + s = z + 2 ^ b * (((y : ℕ) + s) / 2 ^ b) := by
    rw [h]; exact (Nat.mod_add_div _ _).symm
  set q := ((y : ℕ) + s) / 2 ^ b with hqdef
  have hqC : (y : ℂ) + s = z + 2 ^ b * q := by exact_mod_cast hq
  have hu : (2 : ℂ) ^ b ≠ 0 := pow_ne_zero _ two_ne_zero
  have h1 : (2 : ℂ) ^ b * ((2 : ℂ) ^ b)⁻¹ = 1 := mul_inv_cancel₀ hu
  have e1 : Complex.exp (2 * Real.pi * Complex.I * (s : ℂ) / 2 ^ b) *
      Complex.exp (-(2 * Real.pi * Complex.I * (z : ℂ)) / 2 ^ b) =
      Complex.exp (-(2 * Real.pi * Complex.I * (y : ℂ)) / 2 ^ b) := by
    rw [← Complex.exp_add]
    have : 2 * Real.pi * Complex.I * (s : ℂ) / 2 ^ b + -(2 * Real.pi * Complex.I * (z : ℂ)) / 2 ^ b =
        (q : ℂ) * (2 * Real.pi * Complex.I) + -(2 * Real.pi * Complex.I * (y : ℂ)) / 2 ^ b := by
      linear_combination (2 * Real.pi * Complex.I * ((2 : ℂ) ^ b)⁻¹) * hqC +
        (2 * Real.pi * Complex.I * (q : ℂ)) * h1
    rw [this, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, one_mul]
  rw [← e1]
  ring

/-! ### Generic exact phase kick -/

/-- Kraus-witness form of the generic exact phase kick (QC14 A2): the step list's Kraus lower
bound acts as `phaseUnitary k b f` on every catalyst ket with clean scratch. -/
theorem catKet_kick_compileList {Var : Type} [DecidableEq Var] [NeZero (2 ^ n)]
    {k m b : ℕ} (v : Var) (ss : List (Step n))
    (rT : QRegister k n) (rS : QRegister m n) (rCat : QRegister b n)
    (hsc : rS.DisjointWires rCat) (hdisj : rT.DisjointWires (rS.concat rCat hsc))
    (f : Fin (2 ^ k) → ℕ)
    (hrun : ∀ β, localIdx rS β = 0 → runList ss β = some (writeReg β rCat (basisBits b
        ⟨(localIdx rCat β + f (localIdx rT β)) % 2 ^ b, Nat.mod_lt _ (by positivity)⟩))) :
    ∃ R : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ, LowerKraus (compileList v ss).compile R ∧
      ∀ β, localIdx (rS.concat rCat hsc) β = 0 →
        R *ᵥ catalystKet rCat β = (rT.embedUnitary (phaseUnitary k b f)).1 *ᵥ catalystKet rCat β := by
  obtain ⟨R, hR, hRrun, -⟩ := exists_lowerKraus_compileList v ss
  refine ⟨R, hR, ?_⟩
  intro β hβ
  obtain ⟨hTC, -⟩ := disjoint_cat rT rS rCat hsc hdisj
  have hCT : rCat.DisjointWires rT := QRegister.disjoint_comm.mp hTC
  have hCS : rCat.DisjointWires rS := QRegister.disjoint_comm.mp hsc
  have hS := (localIdx_concat_zero rS rCat hsc β hβ).1
  set t := localIdx rT β with ht
  have hL : R *ᵥ catalystKet rCat β = ∑ y : Fin (2 ^ b), phaseGradientState b y •
      ket (writeReg β rCat (basisBits b
        ⟨((y : ℕ) + f t) % 2 ^ b, Nat.mod_lt _ (by positivity)⟩)) := by
    unfold catalystKet
    rw [Matrix.mulVec_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [Matrix.mulVec_smul]
    congr 1
    apply hRrun
    have h1 : localIdx rS (writeReg β rCat (basisBits b y)) = 0 := by
      rw [localIdx_writeReg_of_disjoint β rCat rS hCS, hS]
    have e1 : localIdx rCat (writeReg β rCat (basisBits b y)) = y := by
      rw [localIdx_writeReg, basisBitsEquiv_symm_basisBits]
    have e2 : localIdx rT (writeReg β rCat (basisBits b y)) = t :=
      localIdx_writeReg_of_disjoint β rCat rT hCT _
    rw [hrun _ h1]
    simp only [e1, e2, writeReg_writeReg]
  have hE : ∀ γ : BitAssignment n, (rT.embedUnitary (phaseUnitary k b f)).1 *ᵥ ket γ =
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
  have hR2 : (rT.embedUnitary (phaseUnitary k b f)).1 *ᵥ catalystKet rCat β =
      ∑ y : Fin (2 ^ b), phaseGradientState b y • (e • ket (writeReg β rCat (basisBits b y))) := by
    unfold catalystKet
    rw [Matrix.mulVec_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [Matrix.mulVec_smul, hE, localIdx_writeReg_of_disjoint β rCat rT hCT]
  rw [hL, hR2]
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

/-- Generic exact phase kick: a step list that, on clean scratch, adds `f(target)` into the
catalyst modulo `2^b` and leaves every other wire unchanged realizes `phaseUnitary k b f`
catalytically. -/
theorem catalytic_kick_compileList {Var : Type} [DecidableEq Var] [NeZero (2 ^ n)]
    {k m b : ℕ} (v : Var) (ss : List (Step n))
    (rT : QRegister k n) (rS : QRegister m n) (rCat : QRegister b n)
    (hsc : rS.DisjointWires rCat) (hdisj : rT.DisjointWires (rS.concat rCat hsc))
    (f : Fin (2 ^ k) → ℕ)
    (hrun : ∀ β, localIdx rS β = 0 → runList ss β = some (writeReg β rCat (basisBits b
        ⟨(localIdx rCat β + f (localIdx rT β)) % 2 ^ b, Nat.mod_lt _ (by positivity)⟩))) :
    RealizesCatalyticSubroutine rT rS rCat hsc hdisj (phaseUnitary k b f)
      (compileList v ss).compile := by
  obtain ⟨R, hR, hk⟩ := catKet_kick_compileList v ss rT rS rCat hsc hdisj f hrun
  exact catalytic_of_lowerKraus_phi rT rS rCat hsc hdisj (phaseUnitary k b f) hR hk

/-! ### The constant kick -/

/-- The data register `rCat` (least significant first) followed by the wire of `rT`, as a
`(1 + b)`-wire register. -/
def dataReg {b : ℕ} (rCat : QRegister b n) (rT : QRegister 1 n) (h : rCat.DisjointWires rT) :
    QRegister (1 + b) n :=
  (rCat.concat rT h).compose ⟨⟨Fin.cast (Nat.add_comm 1 b), Fin.cast_injective _⟩⟩

theorem dataReg_apply_lt {b : ℕ} (rCat : QRegister b n) (rT : QRegister 1 n)
    (h : rCat.DisjointWires rT) (i : Fin (1 + b)) (hi : i.val < b) :
    dataReg rCat rT h i = rCat ⟨i, hi⟩ :=
  QRegister.concat_apply_left rCat rT h ⟨i, hi⟩

theorem dataReg_apply_ctrl {b : ℕ} (rCat : QRegister b n) (rT : QRegister 1 n)
    (h : rCat.DisjointWires rT) (i : Fin (1 + b)) (hi : i.val = b) :
    dataReg rCat rT h i = rT 0 := by
  show (rCat.concat rT h) (Fin.cast (Nat.add_comm 1 b) i) = _
  rw [show Fin.cast (Nat.add_comm 1 b) i = Fin.natAdd b 0 from Fin.ext (by simp [hi])]
  exact QRegister.concat_apply_right rCat rT h 0

theorem dataReg_slice_low {b : ℕ} (rCat : QRegister b n) (rT : QRegister 1 n)
    (h : rCat.DisjointWires rT) :
    (dataReg rCat rT h).slice 0 b (by omega) = rCat := by
  apply QRegister.ext
  apply Function.Embedding.ext
  intro i
  exact (dataReg_apply_lt rCat rT h ⟨0 + i.val, by omega⟩ (by simp)).trans
    (congrArg rCat (Fin.ext (by simp)))

theorem dataReg_disjoint {b : ℕ} (rCat : QRegister b n) (rT : QRegister 1 n)
    (rS : QRegister (2 * b) n) (hcT : rCat.DisjointWires rT) (hsc : rS.DisjointWires rCat)
    (hdisj : rT.DisjointWires (rS.concat rCat hsc)) :
    (dataReg rCat rT hcT).DisjointWires rS := by
  obtain ⟨-, hTS⟩ := disjoint_cat rT rS rCat hsc hdisj
  rw [QRegister.disjoint_iff]
  intro i j
  by_cases hi : i.val < b
  · rw [dataReg_apply_lt rCat rT hcT i hi]
    exact (hsc.ne j ⟨i, hi⟩).symm
  · rw [dataReg_apply_ctrl rCat rT hcT i (by omega)]
    exact hTS.ne 0 j

/-- Phase-kick program for a classical constant `a`: QC9's controlled constant adder with the
catalyst `rCat` as its `b` target wires (least significant first) and the single wire of `rT` as
its control, scratch `rS`. The data register is `rCat` followed by the wire of `rT`. -/
noncomputable def kickConstProgram {Var : Type} (v : Var) (b : ℕ) (a : Fin (2 ^ b))
    (rT : QRegister 1 n) (rS : QRegister (2 * b) n) (rCat : QRegister b n)
    (hcT : rCat.DisjointWires rT) : DynamicCircuit Var n :=
  compileList v
    (ControlledAddConstantImpl.controlledAddConstantSteps b a (dataReg rCat rT hcT) rS)

theorem kickConst_run {b : ℕ} (a : Fin (2 ^ b)) (rT : QRegister 1 n)
    (rS : QRegister (2 * b) n) (rCat : QRegister b n) (hcT : rCat.DisjointWires rT)
    (hsc : rS.DisjointWires rCat) (hdisj : rT.DisjointWires (rS.concat rCat hsc))
    (β : BitAssignment n) (hβ : localIdx rS β = 0) :
    runList (ControlledAddConstantImpl.controlledAddConstantSteps b a (dataReg rCat rT hcT) rS)
        β =
      some (writeReg β rCat (basisBits b
        ⟨(localIdx rCat β + (localIdx rT β).val * a.val) % 2 ^ b,
          Nat.mod_lt _ (by positivity)⟩)) := by
  have hDS := dataReg_disjoint rCat rT rS hcT hsc hdisj
  cases b with
  | zero =>
    have hw : ∀ γ : BitAssignment 0, writeReg β rCat γ = β := fun γ ↦ by
      rw [show γ = fun i ↦ β (rCat i) from funext fun i ↦ i.elim0]
      exact writeReg_self β rCat
    rw [ControlledAddConstantImpl.controlledAddConstantSteps, runList_nil, hw]
  | succ K =>
    rw [ControlledAddConstantImpl.runList_controlledAddConstantSteps (K + 1) a
      (dataReg rCat rT hcT) rS hDS (tableAddPerm (controlledConstant a))
      (ControlledAddConstantImpl.tableAddPerm_controlledConstant_val a) β hβ]
    refine congrArg some ?_
    have hj := localIdx_val_split (dataReg rCat rT hcT) (K + 1) 1 (by omega) β
    have h0 : localIdx ((dataReg rCat rT hcT).slice 0 (K + 1) (by omega)) β =
        localIdx rCat β := by rw [dataReg_slice_low]
    have hw : (localIdx ((dataReg rCat rT hcT).slice (K + 1) 1 (by omega)) β : ℕ) =
        (localIdx rT β : ℕ) := by
      rw [localIdx_one, localIdx_one]
      congr 1
      exact congrArg β (dataReg_apply_ctrl rCat rT hcT ⟨K + 1, by omega⟩ rfl)
    have key := ControlledAddConstantImpl.writeReg_low_eq K (dataReg rCat rT hcT) β
      ⟨(localIdx rCat β + (localIdx rT β).val * a.val) % 2 ^ (K + 1),
        Nat.mod_lt _ (by positivity)⟩
      (tableAddPerm (controlledConstant a) (localIdx (dataReg rCat rT hcT) β)) (by
        rw [ControlledAddConstantImpl.tableAddPerm_controlledConstant_val]
        rw [h0, hw] at hj
        rw [hj]
        have hU := (localIdx rCat β).isLt
        have hT := (localIdx rT β).isLt
        simp only [pow_one] at hT
        dsimp only
        generalize (localIdx rCat β : ℕ) = U at *
        generalize (localIdx rT β : ℕ) = T at *
        have e1 : (U + 2 ^ (K + 1) * T) % 2 ^ (K + 1) = U := by
          rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hU]
        have e2 : (U + 2 ^ (K + 1) * T) / 2 ^ (K + 1) = T := by
          rw [Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hU, zero_add]
        rw [e1, e2]
        rcases (by omega : T = 0 ∨ T = 1) with h | h <;> simp [h] <;>
          first
          | exact hw.trans h
          | exact Fin.ext (by rw [hw, h]; rfl))
    rw [dataReg_slice_low] at key
    exact key.symm

/-- The constant kick realizes `diag(1, exp(2πi a / 2^b))` on the control qubit. -/
theorem kickConst_catalytic {Var : Type} [DecidableEq Var] [NeZero (2 ^ n)] (v : Var) (b : ℕ)
    (a : Fin (2 ^ b)) (rT : QRegister 1 n) (rS : QRegister (2 * b) n) (rCat : QRegister b n)
    (hcT : rCat.DisjointWires rT) (hsc : rS.DisjointWires rCat)
    (hdisj : rT.DisjointWires (rS.concat rCat hsc)) :
    RealizesCatalyticSubroutine rT rS rCat hsc hdisj
      (phaseUnitary 1 b fun j ↦ j.val * a.val)
      (kickConstProgram v b a rT rS rCat hcT).compile :=
  catalytic_kick_compileList v _ rT rS rCat hsc hdisj (fun j ↦ j.val * a.val)
    (fun β hβ ↦ kickConst_run a rT rS rCat hcT hsc hdisj β hβ)

/-- Cost of the constant kick: QC9's bound, no `TOFF`. -/
theorem kickConst_count {Var : Type} (v : Var) (b : ℕ) (a : Fin (2 ^ b))
    (rT : QRegister 1 n) (rS : QRegister (2 * b) n) (rCat : QRegister b n)
    (hcT : rCat.DisjointWires rT) :
    (kickConstProgram v b a rT rS rCat hcT).count PrimitiveGate.TOFF = 0 ∧
      (kickConstProgram v b a rT rS rCat hcT).count PrimitiveGate.T ≤ 4 * (b - 1) := by
  unfold kickConstProgram
  refine ⟨count_TOFF_compileList v _, ?_⟩
  have h := count_T_compileList v
    (ControlledAddConstantImpl.controlledAddConstantSteps b a (dataReg rCat rT hcT) rS)
  exact h.trans (le_of_eq (congrArg (4 * ·)
    (ControlledAddConstantImpl.andCount_controlledAddConstantSteps b a _ _)))

end QC14.Catalytic
