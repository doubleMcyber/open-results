/-
Copyright 2026 QC14 contributors. Licensed under the Apache License, Version 2.0.
-/
module

public import THC.SpinBlock
public import QuantumSolutions.BlockEncoding.PreparePauliLCU

/-!
# One SELECT row: an orbital reflection controlled by the index register (QC14 milestone B, B3)

Target register `rTI` = system (`2N` spin-orbital wires) then index (`bI` wires). Scratch is the
unary-iteration chain `rA` (`bI + 1` wires) followed by the kick scratch `rK` (`2 beth` wires);
`rCat` is the phase-gradient catalyst.

The row program for row value `r`, spin `σ`, angles `k` and sign bit `s` is

  parityFix_σ ; G_k ; D_r ; G_k⁻¹ ; parityFix_σ

where `G_k` is milestone A's uncontrolled catalytic Givens cascade on the spin-`σ` wires and
`D_r` is QC5's unary-iteration term (`Wires.term`): compute the flag `index = r` with an AND
ladder on the chain, apply `Z` on system wire `σ` controlled by the flag (plus `Z` on the flag
when `s`), uncompute. On clean-chain kets `D_r` acts as
`1 + P_r (±Z_σ - 1)` with `P_r` the projector on index value `r`, and `P_r` commutes with
everything on the system wires, so the row realizes `1 + P_r (sys(±R_{kσ}) - 1)`, with
`R_{kσ} = orbitalReflection N (givensLeaf beth k) σ`. All the T gates sit in the uncontrolled
cascade; the control costs one AND ladder.
-/

@[expose] public section

namespace QC14.RowProgram

open QuantumComputation QuantumComputation.Specs Matrix
open QuantumComputation.Specs.ArcsinImpl
open Operator QProg Function
open QC14.Catalytic QC14.GivensPlane QC14.GivensCascade QC14.SpinBlock
open QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution.GivensOps
open QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution.OrbitalBridge
  (orbitalReflection)
open QuantumComputation.Specs.SelectPauliImpl (Wires mkWires bitsZ)
open scoped Matrix

variable {n : ℕ}

/-! ## Registers inside the target -/

/-- The system wires `0 .. 2N-1` of system ++ index. -/
def sysReg (N bI : ℕ) : QRegister (2 * N) (2 * N + bI) := QRegister.block 0 (2 * N) (by omega)

/-- The index wires `2N .. 2N+bI-1` of system ++ index. -/
def idxReg (N bI : ℕ) : QRegister bI (2 * N + bI) := QRegister.block (2 * N) bI le_rfl

/-- Projector on index value `r`. -/
noncomputable def idxProj (N bI r : ℕ) (hr : r < 2 ^ bI) : Operator (2 ^ (2 * N + bI)) :=
  (idxReg N bI).basisOutcomeProjector ⟨r, hr⟩

/-- `Z` on spin-orbital wire `σ` (orbital 0) of the `2N` system wires, with sign `(-1)^s`. -/
noncomputable def signedZ (N : ℕ) [NeZero N] (s : Bool) (σ : Fin 2) : Operator (2 ^ (2 * N)) :=
  (if s then (-1 : ℂ) else 1) •
    (QRegister.singleton (⟨σ.val, by have := NeZero.pos N; omega⟩ : Wire (2 * N))).embedMatrix
      Qubit.Z.1

/-- Index-controlled operator `1 + P_r (sys(A) - 1)` on system ++ index. -/
noncomputable def ctrlOp (N bI r : ℕ) (hr : r < 2 ^ bI) (A : Operator (2 ^ (2 * N))) :
    Operator (2 ^ (2 * N + bI)) :=
  1 + idxProj N bI r hr * ((sysReg N bI).embedMatrix A - 1)

/-! ## Local helpers (copies of private lemmas of `THC/SpinBlock.lean`) -/

private def dzv (x : Fin (2 ^ 1)) : ℂ := (-1 : ℂ) ^ x.val

private theorem rbit1_val (x : Fin (2 ^ 1)) : (basisBits 1 x 0).val = x.val := by
  have h := x.isLt
  norm_num at h
  rw [basisBits_eq_div_mod, ZMod.val_natCast]
  simp only [Fin.val_zero, pow_zero, Nat.div_one]
  omega

private theorem rextract_val (a : Wire n) (i : Fin (2 ^ n)) :
    ((QRegister.singleton a).extractIndex i).val = (basisBits n i a).val := by
  rw [← rbit1_val, QRegister.basisBits_extractIndex]
  rfl

private theorem remb_diag (a : Wire n) (d : Fin (2 ^ 1) → ℂ) :
    (QRegister.singleton a).embedMatrix (diagonal d) =
      diagonal fun i ↦ d ((QRegister.singleton a).extractIndex i) :=
  QRegister.embedMatrix_diagonal _ _

private theorem dzv_eq : Qubit.Z.1 = diagonal dzv := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Qubit.Z, Matrix.diagonal_apply, dzv]

private theorem dzv_extract (a : Wire n) (i : Fin (2 ^ n)) :
    dzv ((QRegister.singleton a).extractIndex i) = if basisBits n i a = 0 then 1 else -1 := by
  show (-1 : ℂ) ^ ((QRegister.singleton a).extractIndex i).val = _
  rw [rextract_val]
  rcases (by decide : ∀ b : ZMod 2, b = 0 ∨ b = 1) (basisBits n i a) with h0 | h1
  · rw [h0] <;> simp
  · have hv : (1 : ZMod 2).val = 1 := rfl
    have hne : ¬ ((1 : ZMod 2) = 0) := by decide
    rw [h1, hv, if_neg hne] <;> simp

private theorem rsq_neg_one_pow (e : ℕ) : ((-1 : ℂ) ^ e) * (-1 : ℂ) ^ e = 1 := by
  rw [← mul_pow]; norm_num

private theorem rsign_mul_self (N : ℕ) (σ : Fin 2) :
    diagonal (parityFixSign N σ) * diagonal (parityFixSign N σ) = 1 := by
  rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext i
  exact rsq_neg_one_pow _

private theorem rczGate_count {a : ℕ} (g : PrimitiveGate a)
    (h1 : (⟨1, PrimitiveGate.h⟩ : Σ b, PrimitiveGate b) ≠ ⟨a, g⟩)
    (h2 : (⟨2, PrimitiveGate.cnot⟩ : Σ b, PrimitiveGate b) ≠ ⟨a, g⟩) (x : Wire n × Wire n) :
    (czGate x.1 x.2).count g = 0 := by
  unfold czGate
  split_ifs <;> simp [Circuit.count, h1, h2]

private theorem rczCircuit_count {a : ℕ} (g : PrimitiveGate a)
    (h1 : (⟨1, PrimitiveGate.h⟩ : Σ b, PrimitiveGate b) ≠ ⟨a, g⟩)
    (h2 : (⟨2, PrimitiveGate.cnot⟩ : Σ b, PrimitiveGate b) ≠ ⟨a, g⟩)
    (l : List (Wire n × Wire n)) : (czCircuit l).count g = 0 := by
  induction l with
  | nil => simp [czCircuit]
  | cons x xs ih =>
    simp only [czCircuit, Circuit.count, rczGate_count g h1 h2 x, ih]

/-! ## The controlled `Z` is a diagonal -/

/-- `Z` on system wire `σ`. -/
def zWire (N : ℕ) [NeZero N] (σ : Fin 2) : Wire (2 * N) :=
  ⟨σ.val, by have := NeZero.pos N; omega⟩

private theorem sysReg_apply (N bI : ℕ) (q : Fin (2 * N)) :
    sysReg N bI q = ⟨q.val, by omega⟩ :=
  Fin.ext (by change 0 + q.val = q.val; omega)

private theorem idxReg_apply (N bI : ℕ) (i : Fin bI) :
    idxReg N bI i = ⟨2 * N + i.val, by omega⟩ :=
  Fin.ext rfl

/-- The diagonal of `ctrlOp (c • Z_w)`. -/
noncomputable def midDiag (N bI r : ℕ) (hr : r < 2 ^ bI) (c : ℂ) (w : Wire (2 * N))
    (i : Fin (2 ^ (2 * N + bI))) : ℂ :=
  1 + (if (idxReg N bI).extractIndex i = ⟨r, hr⟩ then 1 else 0) *
    (c * (if basisBits (2 * N + bI) i (sysReg N bI w) = 0 then 1 else -1) - 1)

private theorem one_add_diag_mul {m : ℕ} (f g : Fin m → ℂ) :
    (1 : Matrix (Fin m) (Fin m) ℂ) + diagonal f * (diagonal g - 1) =
      diagonal (fun i ↦ 1 + f i * (g i - 1)) := by
  rw [← Matrix.diagonal_one]
  have h1 : (diagonal g - diagonal (fun _ : Fin m ↦ (1 : ℂ))) = diagonal (fun i ↦ g i - 1) := by
    ext i j
    by_cases hij : i = j <;> simp [Matrix.diagonal_apply, hij]
  rw [h1, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_add]

private theorem ctrlOp_Z_diag (N bI r : ℕ) (hr : r < 2 ^ bI) (c : ℂ) (w : Wire (2 * N)) :
    ctrlOp N bI r hr (c • (QRegister.singleton w).embedMatrix Qubit.Z.1) =
      diagonal (midDiag N bI r hr c w) := by
  have e : (sysReg N bI).compose (QRegister.singleton w) =
      QRegister.singleton (sysReg N bI w) := rfl
  unfold ctrlOp idxProj
  rw [QRegister.embedMatrix_smul, ← QRegister.embedMatrix_compose, e, dzv_eq, remb_diag,
    ← Matrix.diagonal_smul, QRegister.basisOutcomeProjector_eq_diagonal, one_add_diag_mul]
  refine congrArg diagonal ?_
  funext i
  simp only [midDiag, Pi.smul_apply, smul_eq_mul, dzv_extract]

private theorem midDiag_unit (N bI r : ℕ) (hr : r < 2 ^ bI) (c : ℂ) (hc : c = 1 ∨ c = -1)
    (w : Wire (2 * N)) (i : Fin (2 ^ (2 * N + bI))) :
    midDiag N bI r hr c w i * star (midDiag N bI r hr c w i) = 1 := by
  unfold midDiag
  rcases hc with rfl | rfl <;> split_ifs <;> norm_num

theorem ctrlOp_signedZ_mem (N : ℕ) [NeZero N] (bI r : ℕ) (hr : r < 2 ^ bI) (s : Bool)
    (σ : Fin 2) : ctrlOp N bI r hr (signedZ N s σ) ∈ Matrix.unitaryGroup (Fin (2 ^ (2 * N + bI))) ℂ := by
  have hc : (if s then (-1 : ℂ) else 1) = 1 ∨ (if s then (-1 : ℂ) else 1) = -1 := by
    cases s <;> simp
  unfold signedZ
  rw [ctrlOp_Z_diag, Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
    Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  refine congrArg diagonal ?_
  funext i
  exact midDiag_unit N bI r hr _ hc _ i

private theorem signedZ_eq (N : ℕ) [NeZero N] (s : Bool) (σ : Fin 2) :
    signedZ N s σ = (if s then (-1 : ℂ) else 1) •
      (QRegister.singleton (zWire N σ)).embedMatrix Qubit.Z.1 := rfl

private theorem ctrl_signedZ_diag (N : ℕ) [NeZero N] (bI r : ℕ) (hr : r < 2 ^ bI) (s : Bool)
    (σ : Fin 2) :
    ctrlOp N bI r hr (signedZ N s σ) =
      diagonal (midDiag N bI r hr (if s then (-1 : ℂ) else 1) (zWire N σ)) := by
  rw [signedZ_eq]
  exact ctrlOp_Z_diag N bI r hr _ (zWire N σ)

private theorem embed_diag_ket {k : ℕ} (r : QRegister k n) (d : Fin (2 ^ k) → ℂ)
    (β : BitAssignment n) :
    r.embedMatrix (diagonal d) *ᵥ ket β = d (localIdx r β) • ket β := by
  rw [embedMatrix_mulVec_ket, Finset.sum_eq_single (localIdx r β)]
  · rw [Matrix.diagonal_apply_eq, writeReg_localIdx_self]
  · intro l _ hl
    rw [Matrix.diagonal_apply_ne _ hl, zero_smul]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- The middle unitary `1 + P_r (±Z_σ - 1)`. -/
noncomputable def midU (N : ℕ) [NeZero N] (bI r : ℕ) (hr : r < 2 ^ bI) (s : Bool) (σ : Fin 2) :
    Unitary (2 ^ (2 * N + bI)) :=
  ⟨ctrlOp N bI r hr (signedZ N s σ), ctrlOp_signedZ_mem N bI r hr s σ⟩

/-! ## Glue for `CatKet` -/

/-- A larger clean scratch register keeps `CatKet` (fewer kets to check). -/
theorem catKet_mono_scratch {Var : Type} [DecidableEq Var] {k m m' b : ℕ}
    {rT : QRegister k n} {rS : QRegister m n} {rS' : QRegister m' n} {rCat : QRegister b n}
    {hsc : rS.DisjointWires rCat} {hsc' : rS'.DisjointWires rCat} {P : QProg Var (2 ^ n)}
    {U : Unitary (2 ^ k)}
    (hsub : ∀ β, localIdx (rS'.concat rCat hsc') β = 0 → localIdx (rS.concat rCat hsc) β = 0)
    (h : CatKet rT rS rCat hsc P U) : CatKet rT rS' rCat hsc' P U := by
  obtain ⟨R, hR, hk⟩ := h
  exact ⟨R, hR, fun β hβ ↦ hk β (hsub β hβ)⟩

/-- A global circuit that acts as `U` on the target on every basis ket with clean scratch. -/
theorem catKet_circuit_ket {Var : Type} [DecidableEq Var] [NeZero (2 ^ n)] {k m b : ℕ}
    (rT : QRegister k n) (rS : QRegister m n) (rCat : QRegister b n)
    (hsc : rS.DisjointWires rCat) (c : Circuit n) (U : Unitary (2 ^ k))
    (h : ∀ β, localIdx rS β = 0 → c.eval.1 *ᵥ ket β = (rT.embedUnitary U).1 *ᵥ ket β) :
    CatKet rT rS rCat hsc ((DynamicCircuit.circuit (Var := Var) c).compile) U := by
  refine ⟨c.eval.1, lowerKraus_circuit (Var := Var) c, fun β hβ ↦ ?_⟩
  have h0 := (localIdx_concat_zero rS rCat hsc β hβ).1
  have hCS := QRegister.disjoint_comm.mp hsc
  unfold catalystKet
  rw [Matrix.mulVec_sum, Matrix.mulVec_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [Matrix.mulVec_smul, Matrix.mulVec_smul,
    h (writeReg β rCat (basisBits b y))
      (by rw [localIdx_writeReg_of_disjoint β rCat rS hCS]; exact h0)]

/-! ## The middle term -/

/-- `Z` on system wire `σ`, identity elsewhere, as a QC5 Pauli row. -/
def zRow (N : ℕ) (σ : Fin 2) : Fin (2 * N) → SelectPauli.Pauli :=
  fun q ↦ if q.val = σ.val then .Z else .I

/-- The flag-controlled middle `D_r` (QC5's unary-iteration term with the row `zRow`). -/
def midCircuit {N bI : ℕ} (rTI : QRegister (2 * N + bI) n) (rA : QRegister (bI + 1) n)
    (hTA : ∀ i j, rTI i ≠ rA j) (r : ℕ) (s : Bool) (σ : Fin 2) : Circuit n :=
  (mkWires rTI rA hTA).term (bitsZ bI r) s (zRow N σ)

private theorem zRow_self (N : ℕ) [NeZero N] (σ : Fin 2) :
    zRow N σ (zWire N σ) = SelectPauli.Pauli.Z := by
  simp [zRow, zWire]

private theorem zRow_ne (N : ℕ) [NeZero N] (σ : Fin 2) {q : Fin (2 * N)} (hq : q ≠ zWire N σ) :
    zRow N σ q = SelectPauli.Pauli.I := by
  have : q.val ≠ σ.val := fun h ↦ hq (Fin.ext h)
  simp [zRow, this]

/-- `midCircuit_ket` for an abstract wire placement. -/
private theorem midCircuit_ket_aux {N bI : ℕ} [NeZero N] (W : Wires bI (2 * N) n)
    (rTI : QRegister (2 * N + bI) n)
    (hsw : ∀ q, W.sw q = rTI (sysReg N bI q)) (hxw : ∀ i, W.xw i = rTI (idxReg N bI i))
    (r : ℕ) (hr : r < 2 ^ bI) (s : Bool) (σ : Fin 2) (β : BitAssignment n)
    (hc : ∀ k, β (W.aw k) = 0) :
    (W.term (SelectPauliImpl.bitsZ bI r) s (zRow N σ)).eval.1 *ᵥ ket β =
      (rTI.embedUnitary (midU N bI r hr s σ)).1 *ᵥ ket β := by
  have hbx : ∀ w, β (rTI w) = basisBits (2 * N + bI) (localIdx rTI β) w := fun w ↦ by
    simp only [localIdx, Equiv.apply_symm_apply]
  have hβx : ∀ i, β (W.xw i) =
      SelectPauliImpl.bitsZ bI ((idxReg N bI).extractIndex (localIdx rTI β)).val i := fun i ↦
    (congrArg β (hxw i)).trans ((hbx _).trans
      ((QRegister.basisBits_extractIndex (idxReg N bI) (localIdx rTI β) i).symm.trans
        (basisBits_eq_div_mod bI _ i)))
  have hR : (rTI.embedUnitary (midU N bI r hr s σ)).1 *ᵥ ket β =
      midDiag N bI r hr (if s then (-1 : ℂ) else 1) (zWire N σ) (localIdx rTI β) • ket β := by
    rw [QRegister.embedUnitary_val]
    change rTI.embedMatrix (ctrlOp N bI r hr (signedZ N s σ)) *ᵥ ket β = _
    rw [ctrl_signedZ_diag, embed_diag_ket]
  rw [hR]
  unfold midDiag
  set j := (idxReg N bI).extractIndex (localIdx rTI β) with hjdef
  by_cases hE : ∀ i, β (W.xw i) = SelectPauliImpl.bitsZ bI r i
  · have hj : j.val = r :=
      SelectPauliImpl.bitsZ_inj j.2 hr (funext fun i ↦ (hβx i).symm.trans (hE i))
    have hjeq : j = ⟨r, hr⟩ := Fin.ext hj
    refine (W.term_ket_one (SelectPauliImpl.bitsZ bI r) s (zRow N σ) β hc
      (W.flag_one_of_eq r β hE)).trans ?_
    have hsys : W.sysAdd (zRow N σ) = 0 := by
      unfold SelectPauliImpl.Wires.sysAdd
      refine Finset.sum_eq_zero fun q _ ↦ ?_
      have : SelectPauliImpl.pf (zRow N σ q) = 0 := by
        unfold zRow; split_ifs <;> rfl
      rw [this, Pi.single_zero]
    have hprod : (List.map (fun q ↦ SelectPauliImpl.pc (zRow N σ q) (β (W.sw q)))
        (List.finRange (2 * N))).prod =
        (if basisBits (2 * N + bI) (localIdx rTI β) (sysReg N bI (zWire N σ)) = 0
          then 1 else -1) := by
      rw [← Fin.prod_univ_def, Finset.prod_eq_single (zWire N σ)]
      · rw [zRow_self, hsw, hbx] <;> rfl
      · intro q _ hq
        rw [zRow_ne N σ hq] <;> rfl
      · intro h
        exact absurd (Finset.mem_univ _) h
    rw [hsys, add_zero, hprod, if_pos hjeq]
    congr 1
    ring
  · have hne : r ≠ j.val := fun h ↦ hE (fun i ↦ by rw [hβx i, h])
    have hjne : j ≠ ⟨r, hr⟩ := fun h ↦ hne (congrArg Fin.val h).symm
    refine (W.term_ket_zero (SelectPauliImpl.bitsZ bI r) s (zRow N σ) β hc
      (W.flag_zero_of_ne r j.val hr j.2 hne β hβx)).trans ?_
    rw [if_neg hjne, zero_mul, add_zero, one_smul]

/-- On kets with a clean chain, `D_r` acts as `midU` on the target. -/
theorem midCircuit_ket {N bI : ℕ} [NeZero N] (rTI : QRegister (2 * N + bI) n)
    (rA : QRegister (bI + 1) n) (hTA : ∀ i j, rTI i ≠ rA j) (r : ℕ) (hr : r < 2 ^ bI) (s : Bool)
    (σ : Fin 2) (β : BitAssignment n) (hc : ∀ i, β (rA i) = 0) :
    (midCircuit rTI rA hTA r s σ).eval.1 *ᵥ ket β =
      (rTI.embedUnitary (midU N bI r hr s σ)).1 *ᵥ ket β := by
  refine midCircuit_ket_aux (mkWires rTI rA hTA) rTI (fun q ↦ ?_) (fun i ↦ ?_) r hr s σ β
    (fun k ↦ hc k)
  · exact congrArg (fun w ↦ rTI w) (sysReg_apply N bI q).symm
  · exact congrArg (fun w ↦ rTI w) (idxReg_apply N bI i).symm

theorem midCircuit_count {N bI : ℕ} (rTI : QRegister (2 * N + bI) n)
    (rA : QRegister (bI + 1) n) (hTA : ∀ i j, rTI i ≠ rA j) (r : ℕ) (s : Bool) (σ : Fin 2) :
    (midCircuit rTI rA hTA r s σ).count PrimitiveGate.TOFF = 0 ∧
      (midCircuit rTI rA hTA r s σ).count PrimitiveGate.T ≤ 8 * bI := by
  have := (mkWires rTI rA hTA).count_term (SelectPauliImpl.bitsZ bI r) s (zRow N σ)
  exact ⟨this.2, this.1⟩

/-! ## The row program -/

/-- The spin-`σ` wires of the system part of the target. -/
def spinTI (N bI : ℕ) (σ : Fin 2) (rTI : QRegister (2 * N + bI) n) : QRegister N n :=
  (rTI.compose (sysReg N bI)).compose (spinReg N σ)

/-- `parityFix_σ ; G_k ; D_r ; G_k⁻¹ ; parityFix_σ`. -/
noncomputable def rowProgram {Var : Type} (v : Var) (beth : ℕ) {N bI : ℕ} [NeZero N]
    (k : Fin N → ℤ) (σ : Fin 2) (r : ℕ) (s : Bool) (rTI : QRegister (2 * N + bI) n)
    (rA : QRegister (bI + 1) n) (rK : QRegister (2 * beth) n) (rCat : QRegister beth n)
    (hTA : ∀ i j, rTI i ≠ rA j) (hcT : rCat.DisjointWires rTI) : DynamicCircuit Var n :=
  .seq (.circuit ((parityFix N σ).onRegister (rTI.compose (sysReg N bI))))
    (.seq (cascadeProgram v beth k (spinTI N bI σ rTI) rK rCat
        ((hcT.compose_right _).compose_right _) (N - 1)
        (Nat.sub_lt (Nat.pos_of_ne_zero (NeZero.ne N)) Nat.zero_lt_one))
      (.seq (.circuit (midCircuit rTI rA hTA r s σ))
        (.seq (cascadeInvProgram v beth k (spinTI N bI σ rTI) rK rCat
            ((hcT.compose_right _).compose_right _) (N - 1)
            (Nat.sub_lt (Nat.pos_of_ne_zero (NeZero.ne N)) Nat.zero_lt_one))
          (.circuit ((parityFix N σ).onRegister (rTI.compose (sysReg N bI)))))))

private theorem rdisjoint_concat {k m b : ℕ} {r : QRegister k n} {s : QRegister m n}
    {t : QRegister b n} (hst : s.DisjointWires t) (h1 : r.DisjointWires s)
    (h2 : r.DisjointWires t) : r.DisjointWires (s.concat t hst) := by
  rw [QRegister.disjoint_iff]
  intro i j
  induction j using Fin.addCases with
  | left a =>
      rw [QRegister.concat_apply_left]
      exact QRegister.disjoint_iff.mp h1 i a
  | right c =>
      rw [QRegister.concat_apply_right]
      exact QRegister.disjoint_iff.mp h2 i c

/-- Conjugating the controlled operator by a system operator pair with `Y X = 1`. -/
private theorem ctrlOp_conj (N bI r : ℕ) (hr : r < 2 ^ bI) (X Y B : Operator (2 ^ (2 * N)))
    (hYX : Y * X = 1) :
    (sysReg N bI).embedMatrix Y * ctrlOp N bI r hr B * (sysReg N bI).embedMatrix X =
      ctrlOp N bI r hr (Y * B * X) := by
  have hSI : (sysReg N bI).DisjointWires (idxReg N bI) :=
    QRegister.block_disjoint_of_le 0 (2 * N) (2 * N) bI (by omega) le_rfl (by omega)
  have hcY : (sysReg N bI).embedMatrix Y * idxProj N bI r hr =
      idxProj N bI r hr * (sysReg N bI).embedMatrix Y := by
    unfold idxProj QRegister.basisOutcomeProjector
    exact QRegister.embedMatrix_comm_of_disjoint _ _ hSI _ _
  have hAA : (sysReg N bI).embedMatrix Y * (sysReg N bI).embedMatrix X = 1 := by
    rw [← QRegister.embedMatrix_mul, hYX, QRegister.embedMatrix_one]
  have key : (sysReg N bI).embedMatrix Y * (idxProj N bI r hr *
        ((sysReg N bI).embedMatrix B - 1)) * (sysReg N bI).embedMatrix X =
      idxProj N bI r hr * ((sysReg N bI).embedMatrix Y * (sysReg N bI).embedMatrix B *
        (sysReg N bI).embedMatrix X - 1) := by
    calc (sysReg N bI).embedMatrix Y * (idxProj N bI r hr *
          ((sysReg N bI).embedMatrix B - 1)) * (sysReg N bI).embedMatrix X
        = ((sysReg N bI).embedMatrix Y * idxProj N bI r hr) *
            ((sysReg N bI).embedMatrix B - 1) * (sysReg N bI).embedMatrix X := by
          simp only [Matrix.mul_assoc]
      _ = idxProj N bI r hr * ((sysReg N bI).embedMatrix Y *
            ((sysReg N bI).embedMatrix B - 1) * (sysReg N bI).embedMatrix X) := by
          rw [hcY]; simp only [Matrix.mul_assoc]
      _ = idxProj N bI r hr * ((sysReg N bI).embedMatrix Y * (sysReg N bI).embedMatrix B *
            (sysReg N bI).embedMatrix X - (sysReg N bI).embedMatrix Y *
              (sysReg N bI).embedMatrix X) := by
          congr 1
          simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_assoc]
      _ = _ := by rw [hAA]
  unfold ctrlOp
  rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hAA, key, QRegister.embedMatrix_mul,
    QRegister.embedMatrix_mul]

set_option maxHeartbeats 800000 in
/-- The row realizes `1 + P_r (sys((-1)^s R_{kσ}) - 1)` exactly, catalyst restored, chain and
kick scratch clean. -/
theorem row_catKet {Var : Type} [DecidableEq Var] [NeZero (2 ^ n)] (v : Var) (beth : ℕ)
    {N bI : ℕ} [NeZero N] (k : Fin N → ℤ) (σ : Fin 2) (r : ℕ) (hr : r < 2 ^ bI) (s : Bool)
    (rTI : QRegister (2 * N + bI) n) (rA : QRegister (bI + 1) n) (rK : QRegister (2 * beth) n)
    (rCat : QRegister beth n) (hTA : ∀ i j, rTI i ≠ rA j) (hcT : rCat.DisjointWires rTI)
    (hAK : rA.DisjointWires rK) (hsc : (rA.concat rK hAK).DisjointWires rCat)
    (hdisj : rTI.DisjointWires ((rA.concat rK hAK).concat rCat hsc)) :
    ∃ U : Unitary (2 ^ (2 * N + bI)),
      U.1 = ctrlOp N bI r hr ((if s then (-1 : ℂ) else 1) • orbitalReflection N (givensLeaf beth k) σ) ∧
      CatKet rTI (rA.concat rK hAK) rCat hsc
        (rowProgram v beth k σ r s rTI rA rK rCat hTA hcT).compile U := by
  have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have hN1 : N - 1 < N := Nat.sub_lt hN Nat.zero_lt_one
  obtain ⟨hTC, hTS⟩ := disjoint_cat rTI (rA.concat rK hAK) rCat hsc hdisj
  have hKc : rK.DisjointWires rCat := by
    rw [QRegister.disjoint_iff]
    intro i j
    have := QRegister.disjoint_iff.mp hsc (Fin.natAdd (bI + 1) i) j
    rwa [QRegister.concat_apply_right] at this
  have hTK : rTI.DisjointWires rK := by
    rw [QRegister.disjoint_iff]
    intro i j
    have := QRegister.disjoint_iff.mp hTS i (Fin.natAdd (bI + 1) j)
    rwa [QRegister.concat_apply_right] at this
  have hcT' : rCat.DisjointWires (spinTI N bI σ rTI) := (hcT.compose_right _).compose_right _
  have hdisjK : (spinTI N bI σ rTI).DisjointWires (rK.concat rCat hKc) :=
    rdisjoint_concat hKc ((hTK.compose_left (sysReg N bI)).compose_left (spinReg N σ))
      ((hTC.compose_left (sysReg N bI)).compose_left (spinReg N σ))
  have hsubK : ∀ β, localIdx ((rA.concat rK hAK).concat rCat hsc) β = 0 →
      localIdx (rK.concat rCat hKc) β = 0 := by
    intro β hβ
    have hz := eq_zero_of_localIdx_eq_zero _ β hβ
    refine localIdx_eq_zero_of_forall _ _ fun i ↦ ?_
    induction i using Fin.addCases with
    | left a =>
        have h1 := hz (Fin.castAdd beth (Fin.natAdd (bI + 1) a))
        rw [QRegister.concat_apply_left, QRegister.concat_apply_right] at h1
        rw [QRegister.concat_apply_left]
        exact h1
    | right c =>
        have h1 := hz (Fin.natAdd (bI + 1 + 2 * beth) c)
        rw [QRegister.concat_apply_right] at h1
        rw [QRegister.concat_apply_right]
        exact h1
  have hAclean : ∀ β, localIdx (rA.concat rK hAK) β = 0 → ∀ i, β (rA i) = 0 := by
    intro β hβ i
    have h1 := eq_zero_of_localIdx_eq_zero _ β hβ (Fin.castAdd (2 * beth) i)
    rw [QRegister.concat_apply_left] at h1
    exact h1
  -- the pieces
  have hF : CatKet rTI (rA.concat rK hAK) rCat hsc
      ((parityFix N σ).onRegister (rTI.compose (sysReg N bI))).compile
      ((sysReg N bI).embedUnitary (parityFix N σ).eval) :=
    CatKet.compose (outer := rTI) (sysReg N bI)
      (CatKet.circuit (Var := Var) (rTI.compose (sysReg N bI)) (rA.concat rK hAK) rCat hsc
        (parityFix N σ))
  have hG := cascadeProgram_catKet v beth k (spinTI N bI σ rTI) rK rCat hcT' hKc hdisjK
    (N - 1) hN1
  have hGi := cascadeInvProgram_catKet v beth k (spinTI N bI σ rTI) rK rCat hcT' hKc hdisjK
    (N - 1) hN1
  have hGc : CatKet rTI (rA.concat rK hAK) rCat hsc
      (cascadeProgram v beth k (spinTI N bI σ rTI) rK rCat hcT' (N - 1) hN1).compile
      ((sysReg N bI).embedUnitary ((spinReg N σ).embedUnitary
        (QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution.GivensOps.givensCascadePrefix N (givensLeafAngle N beth k) (N - 1) hN1))) :=
    catKet_mono_scratch hsubK (CatKet.compose (outer := rTI) (sysReg N bI)
      (CatKet.compose (outer := rTI.compose (sysReg N bI)) (spinReg N σ) hG))
  have hGic : CatKet rTI (rA.concat rK hAK) rCat hsc
      (cascadeInvProgram v beth k (spinTI N bI σ rTI) rK rCat hcT' (N - 1) hN1).compile
      ((sysReg N bI).embedUnitary ((spinReg N σ).embedUnitary
        ((QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution.GivensOps.givensCascadePrefix N (givensLeafAngle N beth k) (N - 1) hN1)⁻¹))) :=
    catKet_mono_scratch hsubK (CatKet.compose (outer := rTI) (sysReg N bI)
      (CatKet.compose (outer := rTI.compose (sysReg N bI)) (spinReg N σ) hGi))
  have hMid := catKet_circuit_ket (Var := Var) rTI (rA.concat rK hAK) rCat hsc
    (midCircuit rTI rA hTA r s σ) (midU N bI r hr s σ)
    (fun β hβ ↦ midCircuit_ket rTI rA hTA r hr s σ β
      (hAclean β hβ))
  have h := CatKet.seq hdisj hF (CatKet.seq hdisj hGc
    (CatKet.seq hdisj hMid (CatKet.seq hdisj hGic hF)))
  refine ⟨((((sysReg N bI).embedUnitary (parityFix N σ).eval *
      (sysReg N bI).embedUnitary ((spinReg N σ).embedUnitary
        (QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution.GivensOps.givensCascadePrefix N (givensLeafAngle N beth k) (N - 1) hN1)⁻¹)) *
      midU N bI r hr s σ) *
      (sysReg N bI).embedUnitary ((spinReg N σ).embedUnitary
        (QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution.GivensOps.givensCascadePrefix N (givensLeafAngle N beth k) (N - 1) hN1))) *
      (sysReg N bI).embedUnitary (parityFix N σ).eval, ?val, ?cat⟩
  case cat =>
    simp only [rowProgram, DynamicCircuit.compile_seq, DynamicCircuit.compile_circuit]
    exact h
  -- the value
  have hz := givensCascadeUnitary_conj_pauliZ0 N beth k
  simp only at hz
  change (sysReg N bI).embedMatrix (parityFix N σ).eval.1 *
      (sysReg N bI).embedMatrix ((spinReg N σ).embedMatrix (star (givensCascadeUnitary N beth k).1)) *
      ctrlOp N bI r hr (signedZ N s σ) *
      (sysReg N bI).embedMatrix ((spinReg N σ).embedMatrix (givensCascadeUnitary N beth k).1) *
      (sysReg N bI).embedMatrix (parityFix N σ).eval.1 = _
  rw [parityFix_eval]
  have hSG : (spinReg N σ).embedMatrix (star (givensCascadeUnitary N beth k).1) * (spinReg N σ).embedMatrix (givensCascadeUnitary N beth k).1 = 1 := by
    rw [← QRegister.embedMatrix_mul, (givensCascadeUnitary N beth k).2.1,
      QRegister.embedMatrix_one]
  have hYX : (diagonal (parityFixSign N σ) * (spinReg N σ).embedMatrix (star (givensCascadeUnitary N beth k).1)) *
      ((spinReg N σ).embedMatrix (givensCascadeUnitary N beth k).1 * diagonal (parityFixSign N σ)) = 1 := by
    calc _ = diagonal (parityFixSign N σ) * ((spinReg N σ).embedMatrix (star (givensCascadeUnitary N beth k).1) *
            (spinReg N σ).embedMatrix (givensCascadeUnitary N beth k).1) * diagonal (parityFixSign N σ) := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hSG, Matrix.mul_one, rsign_mul_self]
  have hw : spinReg N σ (⟨0, hN⟩ : Wire N) = zWire N σ := Fin.ext (by change 2 * 0 + σ.val = σ.val; omega)
  have e1 : (spinReg N σ).compose (QRegister.singleton (⟨0, hN⟩ : Wire N)) =
      QRegister.singleton (spinReg N σ (⟨0, hN⟩ : Wire N)) := rfl
  have hZ : (QRegister.singleton (zWire N σ)).embedMatrix Qubit.Z.1 =
      (spinReg N σ).embedMatrix ((QRegister.singleton (⟨0, hN⟩ : Wire N)).embedMatrix Qubit.Z.1) := by
    rw [← QRegister.embedMatrix_compose, e1, hw]
  have hconj : (diagonal (parityFixSign N σ) * (spinReg N σ).embedMatrix (star (givensCascadeUnitary N beth k).1)) *
      signedZ N s σ * ((spinReg N σ).embedMatrix (givensCascadeUnitary N beth k).1 * diagonal (parityFixSign N σ)) =
      (if s then (-1 : ℂ) else 1) • orbitalReflection N (givensLeaf beth k) σ := by
    calc (diagonal (parityFixSign N σ) * (spinReg N σ).embedMatrix (star (givensCascadeUnitary N beth k).1)) *
          signedZ N s σ * ((spinReg N σ).embedMatrix (givensCascadeUnitary N beth k).1 * diagonal (parityFixSign N σ))
        = (if s then (-1 : ℂ) else 1) • (diagonal (parityFixSign N σ) *
            (spinReg N σ).embedMatrix (star (givensCascadeUnitary N beth k).1 * (QRegister.singleton (⟨0, hN⟩ : Wire N)).embedMatrix Qubit.Z.1 * (givensCascadeUnitary N beth k).1) *
              diagonal (parityFixSign N σ)) := by
          rw [signedZ_eq, hZ, QRegister.embedMatrix_mul, QRegister.embedMatrix_mul]
          simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
      _ = _ := by
          rw [orbitalReflection_eq_parityFix, ← hz, Matrix.star_eq_conjTranspose]
  calc _ = (sysReg N bI).embedMatrix (diagonal (parityFixSign N σ) *
          (spinReg N σ).embedMatrix (star (givensCascadeUnitary N beth k).1)) * ctrlOp N bI r hr (signedZ N s σ) *
        (sysReg N bI).embedMatrix ((spinReg N σ).embedMatrix (givensCascadeUnitary N beth k).1 * diagonal (parityFixSign N σ)) := by
        rw [QRegister.embedMatrix_mul, QRegister.embedMatrix_mul]
        simp only [Matrix.mul_assoc]
    _ = ctrlOp N bI r hr ((diagonal (parityFixSign N σ) * (spinReg N σ).embedMatrix (star (givensCascadeUnitary N beth k).1)) *
          signedZ N s σ * ((spinReg N σ).embedMatrix (givensCascadeUnitary N beth k).1 * diagonal (parityFixSign N σ))) :=
        ctrlOp_conj N bI r hr _ _ _ hYX
    _ = _ := by rw [hconj]

theorem row_count {Var : Type} (v : Var) (beth : ℕ) {N bI : ℕ} [NeZero N] (k : Fin N → ℤ)
    (σ : Fin 2) (r : ℕ) (s : Bool) (rTI : QRegister (2 * N + bI) n) (rA : QRegister (bI + 1) n)
    (rK : QRegister (2 * beth) n) (rCat : QRegister beth n) (hTA : ∀ i j, rTI i ≠ rA j)
    (hcT : rCat.DisjointWires rTI) :
    (rowProgram v beth k σ r s rTI rA rK rCat hTA hcT).count PrimitiveGate.TOFF = 0 ∧
      (rowProgram v beth k σ r s rTI rA rK rCat hTA hcT).count PrimitiveGate.T ≤
        16 * (N - 1) * (beth - 1) + 8 * bI := by
  have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have hN1 : N - 1 < N := Nat.sub_lt hN Nat.zero_lt_one
  obtain ⟨a, c⟩ := cascadeProgram_count v beth k (spinTI N bI σ rTI) rK rCat
    ((hcT.compose_right _).compose_right _) (N - 1) hN1
  obtain ⟨a', c'⟩ := cascadeInvProgram_count v beth k (spinTI N bI σ rTI) rK rCat
    ((hcT.compose_right _).compose_right _) (N - 1) hN1
  obtain ⟨m1, m2⟩ := midCircuit_count rTI rA hTA r s σ
  have hO : ((parityFix N σ).onRegister (rTI.compose (sysReg N bI))).count
      PrimitiveGate.TOFF = 0 := by
    rw [Circuit.count_onRegister]; exact rczCircuit_count _ (by decide) (by decide) _
  have hT : ((parityFix N σ).onRegister (rTI.compose (sysReg N bI))).count
      PrimitiveGate.T = 0 := by
    rw [Circuit.count_onRegister]; exact rczCircuit_count _ (by decide) (by decide) _
  have e : 16 * (N - 1) * (beth - 1) = 8 * (N - 1) * (beth - 1) + 8 * (N - 1) * (beth - 1) := by
    ring
  simp only [rowProgram, DynamicCircuit.count, hO, hT]
  rw [e]
  exact ⟨by omega, by omega⟩

end QC14.RowProgram
