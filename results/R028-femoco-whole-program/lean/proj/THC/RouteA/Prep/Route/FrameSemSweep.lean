/-
QC14 route A, unit U5 phase D. Original work for the Li outer PREPARE.
-/
module

public import THC.RouteA.Prep.Route.FrameSem

/-!
# Li outer PREPARE, phase D: measured sweeps in family form (QC14 route A, unit U5)

`FamWp` is the matrix-level form of `FamTR`: the restricted weakest precondition of a program on a
code family equals conjugation by some matrix `V` that sends member `c y` to `±(d y)`. Unlike
`FamTR` it needs no unitary witness, so it composes through X-basis measurements, whose Kraus
operators are not unitary. `FamWp.mxr1` and `FamWp.mxrb` are the generic one-wire and multi-wire
measured X-unload steps, proved by induction over the measured wires.
-/

@[expose] public section

namespace QC14.RouteA.Prep.Route
open QuantumComputationSpecs QuantumComputationSpecs.Algorithms
  QuantumComputationSpecs.Algorithms.P450GroundEnergy
  QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution
open QuantumComputation.Specs QuantumComputation.Specs.P450
open QC14.RouteA.Select QC14.RouteA.Prep
open Operator QProg Matrix Circuit HermitianMat Real
open scoped Matrix BigOperators ComplexOrder MatrixOrder Matrix.Norms.L2Operator Circuit.Notation
open _root_.Function (update update_of_ne update_self update_eq_self update_idem)

local instance (priority := 1000000) instNeZeroTwoPowRouteFrameSemSweep (k : ℕ) :
    NeZero (2 ^ k) :=
  ⟨(Nat.two_pow_pos k).ne'⟩

open Solution.SelectSwapQROM (bitSign bitSign_add bitSign_mul_self measureXReset1AndBranch
  measureXResetAndBranch count_measureXReset1AndBranch_toff sqrtHalf sqrtHalf_mul_sqrtHalf)

/-! ## Family matrix lemmas -/

theorem famMap_coef {n K : ℕ} (V : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) (c d : Fin K → ℕ)
    (a : Fin K → ℂ)
    (h : ∀ y, V.mulVec (SelectSwapQROM.ket (toBA (c y))) =
      a y • SelectSwapQROM.ket (toBA (d y))) :
    GroupUnary.predProj (famPred d) * V * GroupUnary.predProj (famPred c) =
      V * GroupUnary.predProj (famPred c) := by
  refine SelectSwapQROM.matrix_ext_ket fun β ↦ ?_
  simp only [← Matrix.mulVec_mulVec, predProj_mulVec_ket]
  by_cases hb : famPred c β = true
  · obtain ⟨y, rfl⟩ := (famPred_iff c β).1 hb
    rw [if_pos hb, h y, Matrix.mulVec_smul, predProj_mulVec_ket, if_pos (famPred_self d y)]
  · rw [if_neg hb, Matrix.mulVec_zero, Matrix.mulVec_zero]

theorem famAdj_coef {n K : ℕ} (V : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) (c d : Fin K → ℕ)
    (a : Fin K → ℂ)
    (h : ∀ y, V.mulVec (SelectSwapQROM.ket (toBA (c y))) =
      a y • SelectSwapQROM.ket (toBA (d y))) :
    GroupUnary.predProj (famPred c) * Vᴴ * GroupUnary.predProj (famPred d) =
      GroupUnary.predProj (famPred c) * Vᴴ := by
  have h' := congrArg Matrix.conjTranspose (famMap_coef V c d a h)
  simpa only [Matrix.conjTranspose_mul, GroupUnary.predProj_conjTranspose, Matrix.mul_assoc]
    using h'

theorem famEq_coef {n K : ℕ} (V W : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) (c d : Fin K → ℕ)
    (a : Fin K → ℂ)
    (hV : ∀ y, V.mulVec (SelectSwapQROM.ket (toBA (c y))) =
      a y • SelectSwapQROM.ket (toBA (d y)))
    (hW : ∀ y, W.mulVec (SelectSwapQROM.ket (toBA (c y))) =
      a y • SelectSwapQROM.ket (toBA (d y))) :
    V * GroupUnary.predProj (famPred c) = W * GroupUnary.predProj (famPred c) := by
  refine SelectSwapQROM.matrix_ext_ket fun β ↦ ?_
  simp only [← Matrix.mulVec_mulVec, predProj_mulVec_ket]
  by_cases hb : famPred c β = true
  · obtain ⟨y, rfl⟩ := (famPred_iff c β).1 hb
    rw [if_pos hb, hV y, hW y]
  · rw [if_neg hb, Matrix.mulVec_zero, Matrix.mulVec_zero]

/-! ## Matrix-level family transport -/

/-- `P` acts on the family `c` as conjugation by a matrix sending `c y` to `±(d y)`. -/
structure FamWp {Var : Type} [Fintype Var] [DecidableEq Var] {n K : ℕ} (v : Var)
    (c d : Fin K → ℕ) (s : Fin K → ZMod 2) (P : DynamicCircuit Var n) : Prop where
  toff : P.count .TOFF = 0
  upd : ∀ Θ : QCAssertion Var (2 ^ n), (∀ σ val, Θ (update σ v val) = Θ σ) →
    ∀ σ val, wp P.compile Θ (update σ v val) = wp P.compile Θ σ
  wpf : ∃ V : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ,
    (∀ y, V.mulVec (SelectSwapQROM.ket (toBA (c y))) =
      bitSign (s y) • SelectSwapQROM.ket (toBA (d y))) ∧
    ∀ Θ : QCAssertion Var (2 ^ n), (∀ σ val, Θ (update σ v val) = Θ σ) → ∀ σ,
      (wp P.compile Θ σ).1.conj (GroupUnary.predProj (famPred c)) =
        (Θ σ).1.conj (GroupUnary.predProj (famPred c) * Vᴴ)

section FamWp
variable {Var : Type} [Fintype Var] [DecidableEq Var] {n K : ℕ} {v : Var}

theorem FamWp.ofFamTR {c d : Fin K → ℕ} {s : Fin K → ZMod 2} {P : DynamicCircuit Var n}
    (h : FamTR v c d s P) : FamWp v c d s P := by
  obtain ⟨U, hU, hk⟩ := h
  refine ⟨hU.toff_zero, hU.update_self, U.1, hk, fun Θ hΘ σ ↦ ?_⟩
  have h1 := congrArg (fun F ↦ (F σ).1) (hU.wp_eq Θ hΘ)
  simpa only [GroupUnary.restrictPred_coe, qcWpQAssign, qcQAssignObsMap, Observable.conj_coe,
    Unitary.coe_star, Matrix.star_eq_conjTranspose, conj_conj] using h1

theorem FamWp.congr {c d d' : Fin K → ℕ} {s s' : Fin K → ZMod 2} {P : DynamicCircuit Var n}
    (hd : ∀ y, d y = d' y) (hs : ∀ y, s y = s' y) (h : FamWp v c d s P) : FamWp v c d' s' P := by
  have hd' : d = d' := funext hd
  have hs' : s = s' := funext hs
  subst hd' hs'; exact h

theorem FamWp.congr_pre {c c' d : Fin K → ℕ} {s : Fin K → ZMod 2} {P : DynamicCircuit Var n}
    (hc : ∀ y, c y = c' y) (h : FamWp v c d s P) : FamWp v c' d s P := by
  have hc' : c = c' := funext hc
  subst hc'; exact h

theorem FamWp.seq {c d e : Fin K → ℕ} {s t : Fin K → ZMod 2} {P₁ P₂ : DynamicCircuit Var n}
    (h₁ : FamWp v c d s P₁) (h₂ : FamWp v d e t P₂) :
    FamWp v c e (fun y ↦ s y + t y) (P₁.seq P₂) := by
  obtain ⟨V₁, hV₁, hw₁⟩ := h₁.wpf
  obtain ⟨V₂, hV₂, hw₂⟩ := h₂.wpf
  refine ⟨by simp [h₁.toff, h₂.toff],
    fun Θ hΘ σ val ↦ h₁.upd (wp P₂.compile Θ) (h₂.upd Θ hΘ) σ val, V₂ * V₁, fun y ↦ ?_,
    fun Θ hΘ σ ↦ ?_⟩
  · rw [← Matrix.mulVec_mulVec, hV₁, Matrix.mulVec_smul, hV₂, smul_smul, bitSign_add, mul_comm]
  · have hadj := famAdj_coef V₁ c d (fun y ↦ bitSign (s y)) hV₁
    change (wp P₁.compile (wp P₂.compile Θ) σ).1.conj _ = _
    rw [hw₁ (wp P₂.compile Θ) (h₂.upd Θ hΘ) σ, ← hadj, ← conj_conj, hw₂ Θ hΘ σ, conj_conj]
    congr 1
    rw [Matrix.conjTranspose_mul, ← Matrix.mul_assoc, hadj, Matrix.mul_assoc]

/-- From `FamWp` and any unitary with the same family action, the `TransRealizes` contract. -/
theorem FamWp.toTR {c d : Fin K → ℕ} {s : Fin K → ZMod 2} {P : DynamicCircuit Var n}
    (h : FamWp v c d s P) (U : Unitary (2 ^ n))
    (hU : ∀ y, U.1.mulVec (SelectSwapQROM.ket (toBA (c y))) =
      bitSign (s y) • SelectSwapQROM.ket (toBA (d y))) :
    TransRealizes v (famPred c) (famPred d) U P where
  toff_zero := h.toff
  map_proj := mapProj_of_fam U c d s hU
  update_self := h.upd
  wp_eq Θ hΘ := by
    obtain ⟨V, hV, hw⟩ := h.wpf
    have hE := famEq_coef V U.1 c d (fun y ↦ bitSign (s y)) hV hU
    have hadj : GroupUnary.predProj (famPred c) * Vᴴ =
        GroupUnary.predProj (famPred c) * U.1ᴴ := by
      have h' := congrArg Matrix.conjTranspose hE
      simpa only [Matrix.conjTranspose_mul, GroupUnary.predProj_conjTranspose] using h'
    funext σ; apply Subtype.ext
    simp only [GroupUnary.restrictPred_coe, qcWpQAssign, qcQAssignObsMap, Observable.conj_coe,
      Unitary.coe_star, Matrix.star_eq_conjTranspose, conj_conj]
    rw [hw Θ hΘ σ, hadj]

end FamWp

/-! ## One measured X-unload step -/

private theorem wp_mxr1_apply' {Var : Type} [Finite Var] [DecidableEq Var]
    {N : ℕ} [NeZero (2 ^ N)] (v : Var) (w : Wire N) (k₀ k₁ : DynamicCircuit Var N)
    (Θ : QCAssertion Var (2 ^ N)) (σ : Store Var) :
    let P₀ := (QRegister.singleton w).basisOutcomeProjector 0
    let P₁ := (QRegister.singleton w).basisOutcomeProjector 1
    let L₀ := P₀ * (Circuit.H w).eval.1
    let L₁ := (Circuit.X w).eval.1 * P₁ * (Circuit.H w).eval.1
    (wp (measureXReset1AndBranch v w k₀ k₁).compile Θ σ).1 =
      (wp k₀.compile Θ (Function.update σ v 0)).1.conj L₀ᴴ +
        (wp k₁.compile Θ (Function.update σ v 1)).1.conj L₁ᴴ := by
  have := Fintype.ofFinite Var
  intro P₀ P₁ L₀ L₁
  let U := Circuit.H w
  let Xw := Circuit.X w
  have hmeas_apply :
      (wp (.qSeq (QProg.measureRegister v (QRegister.singleton w))
          (qcQIf (fun σ'' ↦ σ'' v) (.qSeq Xw.compile k₁.compile) k₀.compile)) Θ σ).1 =
        (wp k₀.compile Θ (Function.update σ v 0)).1.conj P₀ᴴ +
          ((wp k₁.compile Θ (Function.update σ v 1)).1.conj Xw.eval.1ᴴ).conj P₁ᴴ := by
    have hsubst0 : σ.subst v 0 = Function.update σ v 0 := by
      funext y; simp [Store.subst, Function.update]
    have hsubst1 : σ.subst v 1 = Function.update σ v 1 := by
      funext y; simp [Store.subst, Function.update]
    simp only [wp_qSeq, wp_qIf, qc_wp_qMeasure', QProg.measureRegister, qc_wp_qMeasure_apply,
      qc_qMeasure_obs_map_coe,
      QCAssertion.subst_apply]
    change ∑ o : Fin 2, _ = _
    rw [Fin.sum_univ_two]
    simp [qc_qMeasure_outcome_herm_eq_conj, hsubst0, hsubst1,
      qcWpQAssign, qcQAssignObsMap, Observable.conj_coe, Unitary.coe_star,
      Matrix.star_eq_conjTranspose, QRegister.computationalBasisMeasurement_apply, P₀, P₁, Xw]
  change (wp U.compile
      (wp (.qSeq (QProg.measureRegister v (QRegister.singleton w))
        (qcQIf (fun σ'' ↦ σ'' v) (.qSeq Xw.compile k₁.compile) k₀.compile)) Θ) σ).1 = _
  rw [DynamicCircuit.qc_wp_circuit_compile]
  simp only [qcWpQAssign, qcQAssignObsMap, Observable.conj_coe, Unitary.coe_star,
    Matrix.star_eq_conjTranspose]
  rw [hmeas_apply, map_add, conj_conj, conj_conj, conj_conj]
  dsimp only [L₀, L₁, U, Xw]
  simp only [Matrix.mul_assoc, conjTranspose_mul]

/-- Kraus form of one measured X-reset with branching (restated from `SelectSwapQROM`). -/
theorem wp_mxr1_apply {Var : Type} [Finite Var] [DecidableEq Var]
    {N : ℕ} (v : Var) (w : Wire N) (k₀ k₁ : DynamicCircuit Var N)
    (Θ : QCAssertion Var (2 ^ N)) (σ : Store Var) :
    (wp (measureXReset1AndBranch v w k₀ k₁).compile Θ σ).1 =
      (wp k₀.compile Θ (Function.update σ v 0)).1.conj
          ((QRegister.singleton w).basisOutcomeProjector 0 * (Circuit.H w).eval.1)ᴴ +
        (wp k₁.compile Θ (Function.update σ v 1)).1.conj
          ((Circuit.X w).eval.1 * (QRegister.singleton w).basisOutcomeProjector 1 *
            (Circuit.H w).eval.1)ᴴ :=
  wp_mxr1_apply' v w k₀ k₁ Θ σ

theorem ket_L0_code {n : ℕ} (w : Wire n) (x : ℕ) :
    ((QRegister.singleton w).basisOutcomeProjector 0 * (Circuit.H w).eval.1).mulVec
        (SelectSwapQROM.ket (toBA x)) =
      sqrtHalf • SelectSwapQROM.ket (toBA (clearCode w.val x)) := by
  rw [← Matrix.mulVec_mulVec, SelectSwapQROM.ket_H, Matrix.mulVec_smul, Matrix.mulVec_add,
    Matrix.mulVec_smul, SelectSwapQROM.singleton_projector_zero_mulVec_ket,
    SelectSwapQROM.singleton_projector_zero_mulVec_ket, update_self, update_self,
    if_pos rfl, if_neg (by decide : (1 : ZMod 2) ≠ 0), smul_zero, add_zero, toBA_clearCode]

theorem ket_L1_code {n : ℕ} (w : Wire n) (x : ℕ) :
    ((Circuit.X w).eval.1 * (QRegister.singleton w).basisOutcomeProjector 1 *
        (Circuit.H w).eval.1).mulVec (SelectSwapQROM.ket (toBA x)) =
      (sqrtHalf * bitSign ((toBA x : BitAssignment n) w)) •
        SelectSwapQROM.ket (toBA (clearCode w.val x)) := by
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  have h01 : ¬ ((0 : ZMod 2) = 1) := by decide
  simp only [← Matrix.mulVec_mulVec, SelectSwapQROM.ket_H, Matrix.mulVec_smul, Matrix.mulVec_add,
    SelectSwapQROM.singleton_projector_one_mulVec_ket, update_self, h01, if_false,
    if_true, zero_add, SelectSwapQROM.ket_X, update_idem, h11, toBA_clearCode, smul_smul,
    smul_zero, Matrix.mulVec_zero]

section Mxr
variable {Var : Type} [Fintype Var] [DecidableEq Var] {n K : ℕ} {v : Var}

/-- Generic one-wire measured X-unload: measuring the code bit `w` and branching cancels it, if
branch `1` carries the extra sign `(-1)^(c y)_w`. -/
theorem FamWp.mxr1 (w : Wire n) {c d : Fin K → ℕ} {s : Fin K → ZMod 2}
    {k₀ k₁ : DynamicCircuit Var n}
    (h₀ : FamWp v (fun y ↦ clearCode w.val (c y)) d s k₀)
    (h₁ : FamWp v (fun y ↦ clearCode w.val (c y)) d
      (fun y ↦ s y + (toBA (c y) : BitAssignment n) w) k₁) :
    FamWp v c d s (measureXReset1AndBranch v w k₀ k₁) := by
  obtain ⟨V₀, hV₀, hw₀⟩ := h₀.wpf
  obtain ⟨V₁, hV₁, hw₁⟩ := h₁.wpf
  obtain ⟨L₀, hL₀⟩ : ∃ L, L = (QRegister.singleton w).basisOutcomeProjector 0 *
    (Circuit.H w).eval.1 := ⟨_, rfl⟩
  obtain ⟨L₁, hL₁⟩ : ∃ L, L = (Circuit.X w).eval.1 *
    (QRegister.singleton w).basisOutcomeProjector 1 * (Circuit.H w).eval.1 := ⟨_, rfl⟩
  obtain ⟨Pc, hPc⟩ : ∃ P, P = GroupUnary.predProj (famPred c : BitAssignment n → Bool) := ⟨_, rfl⟩
  have hL0 : ∀ y, L₀.mulVec (SelectSwapQROM.ket (toBA (c y))) =
      sqrtHalf • SelectSwapQROM.ket (toBA (clearCode w.val (c y))) := fun y ↦ by
    rw [hL₀]; exact ket_L0_code w _
  have hL1 : ∀ y, L₁.mulVec (SelectSwapQROM.ket (toBA (c y))) =
      (sqrtHalf * bitSign ((toBA (c y) : BitAssignment n) w)) •
        SelectSwapQROM.ket (toBA (clearCode w.val (c y))) := fun y ↦ by
    rw [hL₁]; exact ket_L1_code w _
  let V : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ := ((2 : ℂ) * sqrtHalf) • (V₀ * L₀)
  have hV : ∀ y, V.mulVec (SelectSwapQROM.ket (toBA (c y))) =
      bitSign (s y) • SelectSwapQROM.ket (toBA (d y)) := by
    intro y
    change (((2 : ℂ) * sqrtHalf) • (V₀ * L₀)).mulVec _ = _
    rw [Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, hL0, Matrix.mulVec_smul, hV₀ y,
      smul_smul, smul_smul]
    congr 1
    linear_combination (2 * bitSign (s y)) * sqrtHalf_mul_sqrtHalf
  have key0 : V₀ * L₀ * Pc = sqrtHalf • (V * Pc) := by
    refine SelectSwapQROM.matrix_ext_ket fun β ↦ ?_
    rw [Matrix.smul_mulVec]
    simp only [← Matrix.mulVec_mulVec, hPc, predProj_mulVec_ket]
    by_cases hb : famPred c β = true
    · obtain ⟨y, rfl⟩ := (famPred_iff c β).1 hb
      rw [if_pos hb, hL0, Matrix.mulVec_smul, hV₀ y, hV y]
    · rw [if_neg hb, Matrix.mulVec_zero, Matrix.mulVec_zero, Matrix.mulVec_zero, smul_zero]
  have key1 : V₁ * L₁ * Pc = sqrtHalf • (V * Pc) := by
    refine SelectSwapQROM.matrix_ext_ket fun β ↦ ?_
    rw [Matrix.smul_mulVec]
    simp only [← Matrix.mulVec_mulVec, hPc, predProj_mulVec_ket]
    by_cases hb : famPred c β = true
    · obtain ⟨y, rfl⟩ := (famPred_iff c β).1 hb
      rw [if_pos hb, hL1, Matrix.mulVec_smul, hV₁ y, hV y, smul_smul,
        smul_smul, bitSign_add]
      congr 1
      linear_combination (sqrtHalf * bitSign (s y)) *
        bitSign_mul_self ((toBA (c y) : BitAssignment n) w)
    · rw [if_neg hb, Matrix.mulVec_zero, Matrix.mulVec_zero, Matrix.mulVec_zero, smul_zero]
  have a0 := famAdj_coef L₀ c (fun y ↦ clearCode w.val (c y)) (fun _ ↦ sqrtHalf) hL0
  have a1 := famAdj_coef L₁ c (fun y ↦ clearCode w.val (c y))
    (fun y ↦ sqrtHalf * bitSign ((toBA (c y) : BitAssignment n) w)) hL1
  rw [← hPc] at a0 a1
  have adj0 : Pc * L₀ᴴ * V₀ᴴ = (V₀ * L₀ * Pc)ᴴ := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hPc,
      GroupUnary.predProj_conjTranspose, Matrix.mul_assoc]
  have adj1 : Pc * L₁ᴴ * V₁ᴴ = (V₁ * L₁ * Pc)ᴴ := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hPc,
      GroupUnary.predProj_conjTranspose, Matrix.mul_assoc]
  refine ⟨?_, ?_, V, hV, fun Θ hΘ σ ↦ ?_⟩
  · rw [count_measureXReset1AndBranch_toff, h₀.toff, h₁.toff]; rfl
  · intro Θ hΘ σ val
    apply Subtype.ext
    rw [wp_mxr1_apply, wp_mxr1_apply, update_idem, update_idem]
  · rw [wp_mxr1_apply, ← hL₀, ← hL₁, ← hPc, h₀.upd Θ hΘ σ 0, h₁.upd Θ hΘ σ 1, map_add,
      conj_conj, conj_conj]
    have t0 : (wp k₀.compile Θ σ).1.conj (Pc * L₀ᴴ) =
        (Θ σ).1.conj (sqrtHalf • (V * Pc))ᴴ := by
      rw [← a0, ← conj_conj, hw₀ Θ hΘ σ, conj_conj, ← Matrix.mul_assoc, a0, adj0, key0]
    have t1 : (wp k₁.compile Θ σ).1.conj (Pc * L₁ᴴ) =
        (Θ σ).1.conj (sqrtHalf • (V * Pc))ᴴ := by
      rw [← a1, ← conj_conj, hw₁ Θ hΘ σ, conj_conj, ← Matrix.mul_assoc, a1, adj1, key1]
    rw [t0, t1, conj_sqrtHalf_add_self, Matrix.conjTranspose_mul, hPc,
      GroupUnary.predProj_conjTranspose]

/-- Code with the register's wires cleared, in the order `measureXResetAndBranch` measures them. -/
def clearRegCode {n : ℕ} : (b : ℕ) → QRegister b n → ℕ → ℕ
  | 0, _, x => x
  | b + 1, r, x => clearRegCode b (r.subregister (Fin.castLEEmb (Nat.le_succ b)))
      (clearCode (r ⟨b, Nat.lt_succ_self b⟩).val x)

/-- Sign of outcome `m` on a code: the parity of `m ∧ (register bits)`. -/
noncomputable def mxPhase {n : ℕ} (b : ℕ) (r : QRegister b n) (m x : ℕ) : ZMod 2 :=
  ∑ i : Fin b, if m.testBit i.val then (toBA x : BitAssignment n) (r i) else 0

theorem mxPhase_succ {n : ℕ} (b : ℕ) (r : QRegister (b + 1) n) (m x : ℕ) :
    mxPhase (b + 1) r m x =
      mxPhase b (r.subregister (Fin.castLEEmb (Nat.le_succ b))) m
          (clearCode (r ⟨b, Nat.lt_succ_self b⟩).val x) +
        if m.testBit b then (toBA x : BitAssignment n) (r ⟨b, Nat.lt_succ_self b⟩) else 0 := by
  unfold mxPhase
  rw [Fin.sum_univ_castSucc]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hne : r (Fin.castSucc i) ≠ r ⟨b, Nat.lt_succ_self b⟩ := by
    intro e
    have := r.wires.injective e
    simp [Fin.ext_iff] at this
    omega
  change _ = if m.testBit i.val then (toBA (clearCode (r ⟨b, Nat.lt_succ_self b⟩).val x) :
    BitAssignment n) (r (Fin.castSucc i)) else 0
  rw [toBA_clearCode, update_of_ne hne]
  rfl

theorem mxPhase_lo {n : ℕ} (b : ℕ) (r : QRegister b n) (m x : ℕ) (hm : m < 2 ^ b) :
    mxPhase b r (2 ^ b + m) x = mxPhase b r m x := by
  unfold mxPhase
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Nat.testBit_two_pow_add_gt i.isLt]

/-- Generic multi-wire measured X-unload, by induction over the measured wires: if every leaf
`k m` carries the outcome sign `mxPhase m`, the sweep transports `c` to `d` with sign `s`. -/
theorem FamWp.mxrb : ∀ (b : ℕ) (r : QRegister b n) (k : Fin (2 ^ b) → DynamicCircuit Var n)
    (c d : Fin K → ℕ) (s : Fin K → ZMod 2),
    (∀ m : Fin (2 ^ b), FamWp v (fun y ↦ clearRegCode b r (c y)) d
      (fun y ↦ s y + mxPhase b r m.val (c y)) (k m)) →
    FamWp v c d s (measureXResetAndBranch v b r k)
  | 0, r, k, c, d, s, hk => by
    simp only [measureXResetAndBranch]
    exact ((hk ⟨0, by simp⟩).congr_pre (fun _ ↦ rfl)).congr (fun _ ↦ rfl)
      (fun y ↦ by simp [mxPhase])
  | b + 1, r, k, c, d, s, hk => by
    simp only [measureXResetAndBranch]
    refine FamWp.mxr1 (r ⟨b, Nat.lt_succ_self b⟩)
      (FamWp.mxrb b _ _ _ d s fun mLo ↦ ?_) (FamWp.mxrb b _ _ _ d _ fun mLo ↦ ?_)
    · refine ((hk _).congr_pre (fun _ ↦ rfl)).congr (fun _ ↦ rfl) (fun y ↦ ?_)
      change s y + mxPhase (b + 1) r mLo.val (c y) = _
      rw [mxPhase_succ, Nat.testBit_lt_two_pow mLo.isLt, if_neg (by simp), add_zero]
    · refine ((hk _).congr_pre (fun _ ↦ rfl)).congr (fun _ ↦ rfl) (fun y ↦ ?_)
      change s y + mxPhase (b + 1) r (2 ^ b + mLo.val) (c y) = _
      rw [mxPhase_succ, Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow mLo.isLt,
        mxPhase_lo b _ _ _ mLo.isLt]
      simp only [Bool.not_false, if_true]
      ring

end Mxr

end QC14.RouteA.Prep.Route
