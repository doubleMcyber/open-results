/-
Copyright 2026 doubleMcyber. Licensed under the Apache License, Version 2.0.
-/
module

public import THC.Catalytic
public import THC.RouteA.Engine.SpinSegregationGivens

/-!
# One Givens plane through the phase-gradient catalyst (QC14 milestone A2)

`CatKet` is the composable form of the catalytic predicate of `THC/Catalytic.lean`: a Kraus lower
bound whose action on every catalyst ket `catalystKet rCat β` (scratch and catalyst bits zero) is
the embedded target unitary. It implies the spec's `RealizesCatalyticSubroutine`
(`catalytic_of_lowerKraus_phi`), it is closed under sequencing and under restriction to a
sub-register, and Clifford circuits on the target satisfy it.

The two-qubit Givens rotation `givensPlaneMatrix φ` (Google, `THC/Reuse/SpinSegregationGivens.lean`)
equals `C⁻¹ · diag-phase(-φ on wire 0, +φ on wire 1) · C` for the fixed Clifford
`C = S₀ ; CNOT(0→1) ; H₀ ; CNOT(0→1)` (circuit order), with no global phase: it is
`exp(iφ(X₀Y₁ − Y₀X₁)/2)`, a product of two commuting Pauli rotations whose global phases cancel.
At the angles of `givensLeaf` (`φ = 2·2πk/2^b`) each phase is an exact catalyst kick with constant
`±2k mod 2^b` (A1, QC9's controlled constant adder), so one plane costs `T ≤ 8(b − 1)`, no `TOFF`.
-/

@[expose] public section

namespace QC14.GivensPlane

open QuantumComputation QuantumComputation.Specs Matrix
open QuantumComputation.Specs.ArcsinImpl
open QC14.Catalytic
open QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution.GivensOps
open Operator QProg Function
open scoped Matrix ComplexOrder MatrixOrder

variable {n : ℕ}

/-! ## The composable catalytic predicate -/

/-- `P` has a Kraus lower bound acting as `U` on `rT` on every catalyst ket with clean scratch. -/
def CatKet {Var : Type} [DecidableEq Var] {k m b : ℕ} (rT : QRegister k n) (rS : QRegister m n)
    (rCat : QRegister b n) (hsc : rS.DisjointWires rCat) (P : QProg Var (2 ^ n))
    (U : Unitary (2 ^ k)) : Prop :=
  ∃ R : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ, LowerKraus P R ∧
    ∀ β, localIdx (rS.concat rCat hsc) β = 0 →
      R *ᵥ catalystKet rCat β = (rT.embedUnitary U).1 *ᵥ catalystKet rCat β

theorem CatKet.catalytic {Var : Type} [DecidableEq Var] [NeZero (2 ^ n)] {k m b : ℕ}
    {rT : QRegister k n} {rS : QRegister m n} {rCat : QRegister b n}
    {hsc : rS.DisjointWires rCat} {P : QProg Var (2 ^ n)} {U : Unitary (2 ^ k)}
    (h : CatKet rT rS rCat hsc P U) (hdisj : rT.DisjointWires (rS.concat rCat hsc)) :
    RealizesCatalyticSubroutine rT rS rCat hsc hdisj U P := by
  obtain ⟨R, hR, hk⟩ := h
  exact catalytic_of_lowerKraus_phi rT rS rCat hsc hdisj U hR hk

/-- Writes on two disjoint registers commute. -/
theorem writeReg_comm_of_disjoint {k j : ℕ} (β : BitAssignment n) (r : QRegister k n)
    (r' : QRegister j n) (hd : r.DisjointWires r') (γ : BitAssignment k)
    (γ' : BitAssignment j) :
    writeReg (writeReg β r γ) r' γ' = writeReg (writeReg β r' γ') r γ := by
  funext w
  by_cases h1 : w ∈ Set.range r.wires
  · obtain ⟨i, rfl⟩ := h1
    have hn : r.wires i ∉ Set.range r'.wires := fun hw ↦ Set.disjoint_left.1 hd ⟨i, rfl⟩ hw
    rw [writeReg_apply_of_not_mem _ r' _ _ hn, writeReg_apply_reg, writeReg_apply_reg]
  · by_cases h2 : w ∈ Set.range r'.wires
    · obtain ⟨i, rfl⟩ := h2
      rw [writeReg_apply_reg, writeReg_apply_of_not_mem _ r _ _ h1, writeReg_apply_reg]
    · rw [writeReg_apply_of_not_mem _ r' _ _ h2, writeReg_apply_of_not_mem _ r _ _ h1,
        writeReg_apply_of_not_mem _ r _ _ h1, writeReg_apply_of_not_mem _ r' _ _ h2]

/-- An embedded unitary on `rT` acts on a catalyst ket as a linear combination of catalyst kets
with the `rT` bits rewritten. -/
theorem embed_catalystKet {k b : ℕ} (rT : QRegister k n) (rCat : QRegister b n)
    (hTC : rT.DisjointWires rCat) (U : Unitary (2 ^ k)) (β : BitAssignment n) :
    (rT.embedUnitary U).1 *ᵥ catalystKet rCat β =
      ∑ l : Fin (2 ^ k), U.1 l (localIdx rT β) •
        catalystKet rCat (writeReg β rT (basisBits k l)) := by
  have hCT : rCat.DisjointWires rT := QRegister.disjoint_comm.mp hTC
  unfold catalystKet
  rw [QRegister.embedUnitary_val, Matrix.mulVec_sum]
  calc ∑ y : Fin (2 ^ b), rT.embedMatrix U.1 *ᵥ
          (phaseGradientState b y • ket (writeReg β rCat (basisBits b y)))
      = ∑ y : Fin (2 ^ b), ∑ l : Fin (2 ^ k),
          (phaseGradientState b y * U.1 l (localIdx rT β)) •
            ket (writeReg (writeReg β rT (basisBits k l)) rCat (basisBits b y)) := by
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        rw [Matrix.mulVec_smul, embedMatrix_mulVec_ket,
          localIdx_writeReg_of_disjoint β rCat rT hCT, Finset.smul_sum]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [smul_smul, writeReg_comm_of_disjoint β rCat rT hCT]
    _ = ∑ l : Fin (2 ^ k), ∑ y : Fin (2 ^ b),
          (phaseGradientState b y * U.1 l (localIdx rT β)) •
            ket (writeReg (writeReg β rT (basisBits k l)) rCat (basisBits b y)) :=
        Finset.sum_comm
    _ = _ := by
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        rw [smul_smul, mul_comm]

/-- Sequencing: run `P₁` then `P₂`. -/
theorem CatKet.seq {Var : Type} [DecidableEq Var] [NeZero (2 ^ n)] {k m b : ℕ}
    {rT : QRegister k n} {rS : QRegister m n} {rCat : QRegister b n}
    {hsc : rS.DisjointWires rCat} (hdisj : rT.DisjointWires (rS.concat rCat hsc))
    {P₁ P₂ : QProg Var (2 ^ n)} {U₁ U₂ : Unitary (2 ^ k)}
    (h₁ : CatKet rT rS rCat hsc P₁ U₁) (h₂ : CatKet rT rS rCat hsc P₂ U₂) :
    CatKet rT rS rCat hsc (.qSeq P₁ P₂) (U₂ * U₁) := by
  obtain ⟨R₁, hR₁, hk₁⟩ := h₁
  obtain ⟨R₂, hR₂, hk₂⟩ := h₂
  refine ⟨R₂ * R₁, hR₁.qSeq hR₂, fun β hβ ↦ ?_⟩
  obtain ⟨hTC, -⟩ := disjoint_cat rT rS rCat hsc hdisj
  have hcl : ∀ l : Fin (2 ^ k),
      localIdx (rS.concat rCat hsc) (writeReg β rT (basisBits k l)) = 0 := fun l ↦ by
    rw [localIdx_writeReg_of_disjoint β rT _ hdisj]; exact hβ
  rw [← Matrix.mulVec_mulVec, hk₁ β hβ, embed_catalystKet rT rCat hTC U₁ β, Matrix.mulVec_sum]
  rw [QRegister.embedUnitary_mul]
  change _ = ((rT.embedUnitary U₂).1 * (rT.embedUnitary U₁).1) *ᵥ _
  rw [← Matrix.mulVec_mulVec, embed_catalystKet rT rCat hTC U₁ β, Matrix.mulVec_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [Matrix.mulVec_smul, Matrix.mulVec_smul, hk₂ _ (hcl l)]

/-- A program acting on a sub-register acts on the outer register by the embedded unitary. -/
theorem CatKet.compose {Var : Type} [DecidableEq Var] {k j m b : ℕ}
    {outer : QRegister k n} (inner : QRegister j k) {rS : QRegister m n} {rCat : QRegister b n}
    {hsc : rS.DisjointWires rCat} {P : QProg Var (2 ^ n)} {U : Unitary (2 ^ j)}
    (h : CatKet (outer.compose inner) rS rCat hsc P U) :
    CatKet outer rS rCat hsc P (inner.embedUnitary U) := by
  obtain ⟨R, hR, hk⟩ := h
  refine ⟨R, hR, fun β hβ ↦ ?_⟩
  rw [hk β hβ, QRegister.embedUnitary_compose]

/-- A plain circuit placed on the target. -/
theorem CatKet.circuit {Var : Type} [DecidableEq Var] [NeZero (2 ^ n)] {k m b : ℕ}
    (rT : QRegister k n) (rS : QRegister m n) (rCat : QRegister b n)
    (hsc : rS.DisjointWires rCat) (c : Circuit k) :
    CatKet rT rS rCat hsc ((c.onRegister rT).compile (Var := Var)) c.eval := by
  refine ⟨_, lowerKraus_circuit (Var := Var) (c.onRegister rT), fun β _ ↦ ?_⟩
  rw [Circuit.eval_onRegister]

/-- The constant kick of A1 in composable form. -/
theorem kickConst_catKet {Var : Type} [DecidableEq Var] [NeZero (2 ^ n)] (v : Var) (b : ℕ)
    (a : Fin (2 ^ b)) (rT : QRegister 1 n) (rS : QRegister (2 * b) n) (rCat : QRegister b n)
    (hcT : rCat.DisjointWires rT) (hsc : rS.DisjointWires rCat)
    (hdisj : rT.DisjointWires (rS.concat rCat hsc)) :
    CatKet rT rS rCat hsc (kickConstProgram v b a rT rS rCat hcT).compile
      (phaseUnitary 1 b fun j ↦ j.val * a.val) := by
  obtain ⟨R, hR, hk⟩ := catKet_kick_compileList v _ rT rS rCat hsc hdisj
    (fun j ↦ j.val * a.val) (fun β hβ ↦ kickConst_run a rT rS rCat hcT hsc hdisj β hβ)
  exact ⟨R, hR, hk⟩

/-! ## The Givens plane as Clifford and phases -/

/-- `C = S₀ ; CNOT(0→1) ; H₀ ; CNOT(0→1)` in circuit order (first gate applied first). -/
def planeClifford : Circuit 2 :=
  .seq (Circuit.S 0) (.seq (Circuit.CNOT 0 1 (by decide))
    (.seq (Circuit.H 0) (Circuit.CNOT 0 1 (by decide))))

/-- Phase `α` on wire 0 and `γ` on wire 1 of a two-qubit register. -/
noncomputable def phasePair (α γ : ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  (QRegister.singleton (0 : Wire 2)).embedMatrix
      (diagonal ![1, Complex.exp (α * Complex.I)]) *
    (QRegister.singleton (1 : Wire 2)).embedMatrix
      (diagonal ![1, Complex.exp (γ * Complex.I)])

/-! ### Explicit 4×4 forms (little-endian, local index `bit0 + 2·bit1`) -/

private theorem extractIndex_singleton0 (x : Fin 4) :
    (QRegister.singleton (0 : Wire 2)).extractIndex x = ⟨x.val % 2, Nat.mod_lt _ (by decide)⟩ := by
  fin_cases x <;> apply Fin.ext <;> rw [extractIndex_singleton_val, basisBits_eq_div_mod] <;>
    decide

private theorem extractIndex_singleton1 (x : Fin 4) :
    (QRegister.singleton (1 : Wire 2)).extractIndex x =
      ⟨(x.val / 2) % 2, Nat.mod_lt _ (by decide)⟩ := by
  fin_cases x <;> apply Fin.ext <;> rw [extractIndex_singleton_val, basisBits_eq_div_mod] <;>
    decide

private theorem env_singleton0_iff (i j : Fin 4) :
    (((QRegister.singleton (0 : Wire 2)).basisSplitEquiv i).2 =
      ((QRegister.singleton (0 : Wire 2)).basisSplitEquiv j).2) ↔
      i.val / 2 = j.val / 2 := by
  rw [QRegister.singleton_zero_basisSplit_environment_eq_iff]
  fin_cases i <;> fin_cases j <;> decide

private theorem env_singleton1_iff (i j : Fin 4) :
    (((QRegister.singleton (1 : Wire 2)).basisSplitEquiv i).2 =
      ((QRegister.singleton (1 : Wire 2)).basisSplitEquiv j).2) ↔
      i.val % 2 = j.val % 2 := by
  rw [QRegister.singleton_one_basisSplit_environment_eq_iff]
  fin_cases i <;> fin_cases j <;> decide

theorem singleton0_embedMatrix_apply' (A : Operator 2) (i j : Fin (2 ^ 2)) :
    (QRegister.singleton (0 : Wire 2)).embedMatrix A i j =
      if i.val / 2 = j.val / 2 then
        A ⟨i.val % 2, Nat.mod_lt _ (by decide)⟩ ⟨j.val % 2, Nat.mod_lt _ (by decide)⟩
      else 0 := by
  rw [QRegister.embedMatrix_apply, extractIndex_singleton0 i, extractIndex_singleton0 j]
  by_cases h : ((QRegister.singleton (0 : Wire 2)).basisSplitEquiv i).2 =
      ((QRegister.singleton (0 : Wire 2)).basisSplitEquiv j).2
  · simp only [h, (env_singleton0_iff i j).mp h, ↓reduceIte, mul_one]
  · have h' : ¬ (i.val / 2 = j.val / 2) := mt (env_singleton0_iff i j).mpr h
    simp only [h, h', ↓reduceIte, mul_zero]

theorem singleton1_embedMatrix_apply' (A : Operator 2) (i j : Fin (2 ^ 2)) :
    (QRegister.singleton (1 : Wire 2)).embedMatrix A i j =
      if i.val % 2 = j.val % 2 then
        A ⟨(i.val / 2) % 2, Nat.mod_lt _ (by decide)⟩ ⟨(j.val / 2) % 2, Nat.mod_lt _ (by decide)⟩
      else 0 := by
  rw [QRegister.embedMatrix_apply, extractIndex_singleton1 i, extractIndex_singleton1 j]
  by_cases h : ((QRegister.singleton (1 : Wire 2)).basisSplitEquiv i).2 =
      ((QRegister.singleton (1 : Wire 2)).basisSplitEquiv j).2
  · simp only [h, (env_singleton1_iff i j).mp h, ↓reduceIte, mul_one]
  · have h' : ¬ (i.val % 2 = j.val % 2) := mt (env_singleton1_iff i j).mpr h
    simp only [h, h', ↓reduceIte, mul_zero]

/-- `1/√2` as a complex number. -/
noncomputable def sqrtHalf : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹

theorem S0_val :
    (QRegister.singleton (0 : Wire 2)).embedMatrix (PrimitiveGate.eval .s).1 =
      !![1, 0, 0, 0; 0, Complex.I, 0, 0; 0, 0, 1, 0; 0, 0, 0, Complex.I] := by
  ext i j
  rw [singleton0_embedMatrix_apply']
  fin_cases i <;> fin_cases j <;> simp [PrimitiveGate.eval, Qubit.S]

theorem H0_val :
    (QRegister.singleton (0 : Wire 2)).embedMatrix (PrimitiveGate.eval .h).1 =
      !![sqrtHalf, sqrtHalf, 0, 0; sqrtHalf, -sqrtHalf, 0, 0;
         0, 0, sqrtHalf, sqrtHalf; 0, 0, sqrtHalf, -sqrtHalf] := by
  ext i j
  rw [singleton0_embedMatrix_apply']
  fin_cases i <;> fin_cases j <;> simp [PrimitiveGate.eval, Qubit.H, Complex.real_smul, sqrtHalf]

theorem CN_val :
    (QRegister.pair (0 : Wire 2) 1 (by decide)).embedMatrix (PrimitiveGate.eval .cnot).1 =
      !![1, 0, 0, 0; 0, 0, 0, 1; 0, 0, 1, 0; 0, 1, 0, 0] := by
  rw [QRegister.pair_zero_one_eq_whole, QRegister.whole_embedMatrix]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [PrimitiveGate.eval_cnot_val, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply,
      Equiv.swap_apply_def]

/-- Reduce the ring identities of this section: `I² = -1`, everything else by `ring`. -/
macro "plane_ring" : tactic =>
  `(tactic| first
    | ring1
    | (ring_nf; try simp only [Complex.I_sq]; try ring_nf))

theorem planeClifford_eval_val :
    planeClifford.eval.1 =
      !![sqrtHalf, 0, 0, Complex.I * sqrtHalf;
         0, -(Complex.I * sqrtHalf), sqrtHalf, 0;
         0, Complex.I * sqrtHalf, sqrtHalf, 0;
         sqrtHalf, 0, 0, -(Complex.I * sqrtHalf)] := by
  have e : planeClifford.eval.1 =
      (((QRegister.pair (0 : Wire 2) 1 (by decide)).embedMatrix (PrimitiveGate.eval .cnot).1 *
        (QRegister.singleton (0 : Wire 2)).embedMatrix (PrimitiveGate.eval .h).1) *
        (QRegister.pair (0 : Wire 2) 1 (by decide)).embedMatrix (PrimitiveGate.eval .cnot).1) *
        (QRegister.singleton (0 : Wire 2)).embedMatrix (PrimitiveGate.eval .s).1 := rfl
  rw [e, CN_val, H0_val, S0_val]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_four] <;> ring

theorem P0_val (a : ℂ) :
    (QRegister.singleton (0 : Wire 2)).embedMatrix (diagonal ![1, a]) =
      diagonal ![1, a, 1, a] := by
  ext i j
  rw [singleton0_embedMatrix_apply']
  fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal_apply]

theorem P1_val (a : ℂ) :
    (QRegister.singleton (1 : Wire 2)).embedMatrix (diagonal ![1, a]) =
      diagonal ![1, 1, a, a] := by
  ext i j
  rw [singleton1_embedMatrix_apply']
  fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal_apply]

theorem phasePair_val (α γ : ℝ) :
    phasePair α γ = diagonal ![1, Complex.exp (α * Complex.I), Complex.exp (γ * Complex.I),
      Complex.exp (α * Complex.I) * Complex.exp (γ * Complex.I)] := by
  unfold phasePair
  rw [P0_val, P1_val, Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  fin_cases i <;> simp

theorem exp_real_mul_I (φ : ℝ) :
    Complex.exp (φ * Complex.I) = (Real.cos φ : ℂ) + (Real.sin φ : ℂ) * Complex.I := by
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]

theorem exp_neg_real_mul_I (φ : ℝ) :
    Complex.exp (((-φ : ℝ) : ℂ) * Complex.I) = (Real.cos φ : ℂ) - (Real.sin φ : ℂ) * Complex.I := by
  rw [exp_real_mul_I, Real.cos_neg, Real.sin_neg]
  push_cast
  ring

/-- The Givens plane identity, exact, no global phase. -/
theorem givensPlaneMatrix_eq_clifford (φ : ℝ) :
    givensPlaneMatrix φ =
      (planeClifford.eval.1)ᴴ * phasePair (-φ) φ * planeClifford.eval.1 := by
  have hcs : (Real.cos φ : ℂ) ^ 2 + (Real.sin φ : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq φ
  have h3 : ((Real.cos φ : ℂ) - (Real.sin φ : ℂ) * Complex.I) *
      ((Real.cos φ : ℂ) + (Real.sin φ : ℂ) * Complex.I) = 1 := by
    linear_combination hcs + (-(Real.sin φ : ℂ) ^ 2) * Complex.I_sq
  have hD : phasePair (-φ) φ =
      diagonal ![1, (Real.cos φ : ℂ) - (Real.sin φ : ℂ) * Complex.I,
        (Real.cos φ : ℂ) + (Real.sin φ : ℂ) * Complex.I, 1] := by
    rw [phasePair_val, exp_neg_real_mul_I, exp_real_mul_I, h3]
  have hCG : planeClifford.eval.1 * givensPlaneMatrix φ =
      phasePair (-φ) φ * planeClifford.eval.1 := by
    rw [hD, planeClifford_eval_val]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, givensPlaneMatrix] <;> plane_ring
  have hU : (planeClifford.eval.1)ᴴ * planeClifford.eval.1 = 1 := by
    have := Unitary.coe_star_mul_self planeClifford.eval
    rwa [Matrix.star_eq_conjTranspose] at this
  calc givensPlaneMatrix φ
      = ((planeClifford.eval.1)ᴴ * planeClifford.eval.1) * givensPlaneMatrix φ := by
        rw [hU, Matrix.one_mul]
    _ = (planeClifford.eval.1)ᴴ * (planeClifford.eval.1 * givensPlaneMatrix φ) := by
        rw [Matrix.mul_assoc]
    _ = (planeClifford.eval.1)ᴴ * (phasePair (-φ) φ * planeClifford.eval.1) := by rw [hCG]
    _ = _ := by rw [Matrix.mul_assoc]

/-! ### The kick constant -/

theorem kickConst_lt (b : ℕ) (s : ℤ) : (s % (2 ^ b : ℤ)).toNat < 2 ^ b := by
  have h0 : (0 : ℤ) < 2 ^ b := by positivity
  have h1 := Int.emod_lt_of_pos s h0
  have h2 := Int.emod_nonneg s h0.ne'
  have h3 : ((s % (2 ^ b : ℤ)).toNat : ℤ) < ((2 ^ b : ℕ) : ℤ) := by
    rw [Int.toNat_of_nonneg h2]; push_cast; exact h1
  exact_mod_cast h3

/-- Kick constant for the phase `exp(2πi·s/2^b)`, `s` an integer. -/
def kickConst (b : ℕ) (s : ℤ) : Fin (2 ^ b) :=
  ⟨(s % (2 ^ b : ℤ)).toNat, kickConst_lt b s⟩

theorem kickConst_val_int (b : ℕ) (s : ℤ) : ((kickConst b s).val : ℤ) = s % 2 ^ b := by
  have h0 : (0 : ℤ) < 2 ^ b := by positivity
  exact Int.toNat_of_nonneg (Int.emod_nonneg s h0.ne')

theorem exp_kickConst (b : ℕ) (s : ℤ) :
    Complex.exp (2 * Real.pi * Complex.I * ((kickConst b s).val : ℂ) / 2 ^ b) =
      Complex.exp (2 * Real.pi * Complex.I * (s : ℂ) / 2 ^ b) := by
  have hq : (((kickConst b s).val : ℕ) : ℂ) = (s : ℂ) - 2 ^ b * ((s / 2 ^ b : ℤ) : ℂ) := by
    have h := kickConst_val_int b s
    rw [Int.emod_def] at h
    have h' : (((kickConst b s).val : ℤ) : ℂ) = ((s - 2 ^ b * (s / 2 ^ b) : ℤ) : ℂ) := by
      rw [h]
    push_cast at h'
    exact_mod_cast h'
  have hu : (2 : ℂ) ^ b ≠ 0 := pow_ne_zero _ two_ne_zero
  have e : 2 * Real.pi * Complex.I * (((kickConst b s).val : ℕ) : ℂ) / 2 ^ b =
      2 * Real.pi * Complex.I * (s : ℂ) / 2 ^ b +
        ((-(s / 2 ^ b : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    rw [hq]
    push_cast
    field_simp
    ring
  rw [e, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

theorem phaseUnitary_kick_val (b : ℕ) (s : ℤ) (α : ℝ)
    (hα : (α : ℂ) = 2 * Real.pi * (s : ℂ) / 2 ^ b) :
    (phaseUnitary 1 b fun j ↦ j.val * (kickConst b s).val).1 =
      diagonal ![1, Complex.exp (α * Complex.I)] := by
  rw [phaseUnitary_val]
  refine congrArg Matrix.diagonal (funext fun j ↦ ?_)
  fin_cases j
  · simp
  · show Complex.exp (2 * Real.pi * Complex.I * (((1 : ℕ) * (kickConst b s).val : ℕ) : ℂ) /
        2 ^ b) = Complex.exp (α * Complex.I)
    rw [Nat.one_mul, exp_kickConst, hα]
    congr 1
    ring

/-- One Givens plane on the two-wire target `r2` at angle `2·2πk/2^b`. -/
noncomputable def planeProgram {Var : Type} (v : Var) (b : ℕ) (k : ℤ) (r2 : QRegister 2 n)
    (rS : QRegister (2 * b) n) (rCat : QRegister b n) (hcT : rCat.DisjointWires r2) :
    DynamicCircuit Var n :=
  .seq (.circuit (planeClifford.onRegister r2))
    (.seq (kickConstProgram v b (kickConst b (-(2 * k))) (r2.compose (QRegister.singleton 0))
        rS rCat (hcT.compose_right _))
      (.seq (kickConstProgram v b (kickConst b (2 * k)) (r2.compose (QRegister.singleton 1))
          rS rCat (hcT.compose_right _))
        (.circuit (planeClifford.inverse.onRegister r2))))

/-- The product of the four unitaries of `planeProgram` is the Givens plane. -/
theorem planeProgram_unitary (b : ℕ) (k : ℤ) :
    ((planeClifford.inverse.eval *
        (QRegister.singleton (1 : Wire 2)).embedUnitary
          (phaseUnitary 1 b fun j ↦ j.val * (kickConst b (2 * k)).val)) *
        (QRegister.singleton (0 : Wire 2)).embedUnitary
          (phaseUnitary 1 b fun j ↦ j.val * (kickConst b (-(2 * k))).val)) *
      planeClifford.eval =
      givensPlaneUnitary (2 * (2 * Real.pi * (k : ℝ) / 2 ^ b)) := by
  set φ : ℝ := 2 * (2 * Real.pi * (k : ℝ) / 2 ^ b) with hφ
  have h0 := phaseUnitary_kick_val b (-(2 * k)) (-φ) (by rw [hφ]; push_cast; ring)
  have h1 := phaseUnitary_kick_val b (2 * k) φ (by rw [hφ]; push_cast; ring)
  have hcomm := QRegister.embedMatrix_comm_of_disjoint (QRegister.singleton (1 : Wire 2))
    (QRegister.singleton (0 : Wire 2)) (QRegister.singleton_disjoint (by decide))
    (diagonal ![1, Complex.exp (φ * Complex.I)])
    (diagonal ![1, Complex.exp (((-φ : ℝ) : ℂ) * Complex.I)])
  apply Subtype.ext
  change ((planeClifford.inverse.eval.1 *
      (QRegister.singleton (1 : Wire 2)).embedMatrix
        (phaseUnitary 1 b fun j ↦ j.val * (kickConst b (2 * k)).val).1) *
      (QRegister.singleton (0 : Wire 2)).embedMatrix
        (phaseUnitary 1 b fun j ↦ j.val * (kickConst b (-(2 * k))).val).1) *
      planeClifford.eval.1 = givensPlaneMatrix φ
  rw [h0, h1, Matrix.mul_assoc _ ((QRegister.singleton (1 : Wire 2)).embedMatrix _), hcomm,
    Circuit.eval_inverse, givensPlaneMatrix_eq_clifford φ, phasePair, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc]
  rfl

theorem planeProgram_catKet {Var : Type} [DecidableEq Var] [NeZero (2 ^ n)] (v : Var) (b : ℕ)
    (k : ℤ) (r2 : QRegister 2 n) (rS : QRegister (2 * b) n) (rCat : QRegister b n)
    (hcT : rCat.DisjointWires r2) (hsc : rS.DisjointWires rCat)
    (hdisj : r2.DisjointWires (rS.concat rCat hsc)) :
    CatKet r2 rS rCat hsc (planeProgram v b k r2 rS rCat hcT).compile
      (givensPlaneUnitary (2 * (2 * Real.pi * (k : ℝ) / 2 ^ b))) := by
  have h1 := CatKet.circuit (Var := Var) r2 rS rCat hsc planeClifford
  have hp0 := CatKet.compose (outer := r2) (QRegister.singleton (0 : Wire 2))
    (kickConst_catKet v b (kickConst b (-(2 * k))) (r2.compose (QRegister.singleton (0 : Wire 2)))
      rS rCat (hcT.compose_right _) hsc (hdisj.compose_left _))
  have hp1 := CatKet.compose (outer := r2) (QRegister.singleton (1 : Wire 2))
    (kickConst_catKet v b (kickConst b (2 * k)) (r2.compose (QRegister.singleton (1 : Wire 2)))
      rS rCat (hcT.compose_right _) hsc (hdisj.compose_left _))
  have h4 := CatKet.circuit (Var := Var) r2 rS rCat hsc planeClifford.inverse
  have h := CatKet.seq hdisj h1 (CatKet.seq hdisj hp0 (CatKet.seq hdisj hp1 h4))
  rw [← planeProgram_unitary b k]
  exact h

/-! ### Cost -/

theorem planeClifford_count_T : planeClifford.count PrimitiveGate.T = 0 := by
  rfl

theorem planeClifford_count_TOFF : planeClifford.count PrimitiveGate.TOFF = 0 := by
  rfl

theorem planeProgram_count {Var : Type} (v : Var) (b : ℕ) (k : ℤ) (r2 : QRegister 2 n)
    (rS : QRegister (2 * b) n) (rCat : QRegister b n) (hcT : rCat.DisjointWires r2) :
    (planeProgram v b k r2 rS rCat hcT).count PrimitiveGate.TOFF = 0 ∧
      (planeProgram v b k r2 rS rCat hcT).count PrimitiveGate.T ≤ 8 * (b - 1) := by
  obtain ⟨a0, a1⟩ := kickConst_count v b (kickConst b (-(2 * k)))
    (r2.compose (QRegister.singleton (0 : Wire 2))) rS rCat (hcT.compose_right _)
  obtain ⟨c0, c1⟩ := kickConst_count v b (kickConst b (2 * k))
    (r2.compose (QRegister.singleton (1 : Wire 2))) rS rCat (hcT.compose_right _)
  have iT : planeClifford.inverse.count PrimitiveGate.T = 0 := by
    rw [Circuit.count_inverse_of_ne _ (by simp) (by simp)]
    exact planeClifford_count_T
  have iTOFF : planeClifford.inverse.count PrimitiveGate.TOFF = 0 := by
    rw [Circuit.count_inverse_of_ne _ (by simp) (by simp)]
    exact planeClifford_count_TOFF
  unfold planeProgram
  simp only [DynamicCircuit.count, Circuit.count_onRegister, iT, iTOFF, planeClifford_count_T,
    planeClifford_count_TOFF, a0, c0]
  exact ⟨trivial, by omega⟩

end QC14.GivensPlane
