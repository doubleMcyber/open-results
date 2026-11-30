/-
Copyright 2026 Google LLC

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.

QC14 route A, unit U6 phase 5.

Modified 2026 (QC14 route A, unit U6 phase 5): `liEmbedMux` is a copy of `passWit_embed_mux`
of QC14 Select/PassWitMux; the matrix computation in `liHalf_conj` is copied from
`eval_ctrlH` of QC14 Engine/AliasBase.
-/
module

public import THC.RouteA.Prep.Inner.Legs.Load
public import THC.RouteA.Prep.Inner.Legs.ReduceA

/-!
# Li inner PREP, phase 5: mux and controlled-`H` helpers for the forward leg
-/

@[expose] public section

namespace QC14.RouteA.Prep.Inner
open QuantumComputationSpecs QuantumComputationSpecs.Algorithms
  QuantumComputationSpecs.Algorithms.P450GroundEnergy
  QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution
open QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution.SelectSwapQROM hiding czCircuit
open QC14.RouteA.Select.Prefix (ketMapOp SubspaceStepU mul_ketMapOp ketMapOp_congr)
open QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution.BlockEncodingCore
  (muxUnitary muxUnitary_mulVec_of_proj)
open QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution.CoherentAlias
  (ctrlH ctrlHHalf conjCnot01 mul_mat2)
open Operator Matrix QProg
open scoped Matrix ComplexOrder MatrixOrder Circuit.Notation

local instance (priority := 1000000) instNeZeroTwoPowP13U6E2O (k : ℕ) : NeZero (2 ^ k) :=
  ⟨(Nat.two_pow_pos k).ne'⟩

/-! ## Muxes -/

/-- Embedding a mux composes its control and target registers. -/
theorem liEmbedMux {n m kC kT : ℕ} (outer : QRegister m n) (rC : QRegister kC m)
    (rT : QRegister kT m) (h : rC.DisjointWires rT) (F : Fin (2 ^ kC) → Unitary (2 ^ kT)) :
    outer.embedUnitary (muxUnitary rC rT h F) =
      muxUnitary (outer.compose rC) (outer.compose rT) (liCompose_disj outer h) F := by
  apply Subtype.ext
  rw [QRegister.embedUnitary_val]
  change outer.embedMatrix (∑ c, rC.basisOutcomeProjector c * rT.embedMatrix (F c).1) =
    ∑ c, (outer.compose rC).basisOutcomeProjector c * (outer.compose rT).embedMatrix (F c).1
  rw [QRegister.embedMatrix_sum]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [QRegister.embedMatrix_mul]
  simp only [QRegister.basisOutcomeProjector, QRegister.embedMatrix_compose]

/-- A mux whose family is embedded on a sub-register. -/
theorem liMux_inner {n m kC kT : ℕ} (rC : QRegister kC n) (rT : QRegister m n)
    (hd : rC.DisjointWires rT) (s : QRegister kT m) (G : Fin (2 ^ kC) → Unitary (2 ^ kT)) :
    muxUnitary rC rT hd (fun c ↦ s.embedUnitary (G c)) =
      muxUnitary rC (rT.compose s) (hd.compose_right s) G := by
  apply Subtype.ext
  show ∑ c, rC.basisOutcomeProjector c * rT.embedMatrix (s.embedUnitary (G c)).1 =
    ∑ c, rC.basisOutcomeProjector c * (rT.compose s).embedMatrix (G c).1
  simp only [QRegister.embedUnitary_val, QRegister.embedMatrix_compose]

/-- A mux on a basis ket applies the family member selected by the control bits. -/
theorem liMux_ket {n kC kT : ℕ} (rC : QRegister kC n) (rT : QRegister kT n)
    (hd : rC.DisjointWires rT) (F : Fin (2 ^ kC) → Unitary (2 ^ kT)) (β : BitAssignment n) :
    (muxUnitary rC rT hd F).1 *ᵥ XMeasCircuit.ket β =
      rT.embedMatrix (F ((basisBits kC).symm fun i ↦ β (rC i))).1 *ᵥ XMeasCircuit.ket β := by
  refine muxUnitary_mulVec_of_proj rC rT hd F _ _ fun g hg ↦ ?_
  have hne : g ≠ (basisBits n).symm β := by
    rintro rfl
    exact hg (by simp [QRegister.extractIndex])
  simp [XMeasCircuit.ket, basisState, Pi.single_apply, hne]

/-- Conjugating a mux by a target embedding conjugates each family member. -/
theorem liMux_conj {n kC kT : ℕ} (rC : QRegister kC n) (rT : QRegister kT n)
    (hd : rC.DisjointWires rT) (F : Fin (2 ^ kC) → Unitary (2 ^ kT)) (V : Unitary (2 ^ kT)) :
    rT.embedUnitary V⁻¹ * muxUnitary rC rT hd F * rT.embedUnitary V =
      muxUnitary rC rT hd (fun c ↦ V⁻¹ * F c * V) := by
  rw [← liMux_const rC rT hd V⁻¹, ← liMux_const rC rT hd V, liMux_mul, liMux_mul]

/-- `U⁻¹ U = 1` through an embedding. -/
theorem liEmbU_inv_mul {N k : ℕ} (r : QRegister k N) (U : Unitary (2 ^ k)) :
    r.embedUnitary U⁻¹ * r.embedUnitary U = 1 := by
  apply Subtype.ext
  simp only [Submonoid.coe_mul, Submonoid.coe_one, QRegister.embedUnitary_val]
  rw [← QRegister.embedMatrix_mul,
    show (U⁻¹).1 * U.1 = 1 from congrArg Subtype.val (inv_mul_cancel U), QRegister.embedMatrix_one]

/-- `U U⁻¹ = 1` through an embedding. -/
theorem liEmbU_mul_inv {N k : ℕ} (r : QRegister k N) (U : Unitary (2 ^ k)) :
    r.embedUnitary U * r.embedUnitary U⁻¹ = 1 := by
  apply Subtype.ext
  simp only [Submonoid.coe_mul, Submonoid.coe_one, QRegister.embedUnitary_val]
  rw [← QRegister.embedMatrix_mul,
    show U.1 * (U⁻¹).1 = 1 from congrArg Subtype.val (mul_inv_cancel U), QRegister.embedMatrix_one]

/-! ## Payload XOR as `addPaysA` -/

theorem liLdPay_inj (k j : Fin 14) : ldPay k = ldPay j ↔ k = j := by
  constructor
  · intro h
    have h' := congrArg Fin.val h
    rw [ldPay_val, ldPay_val] at h'
    exact Fin.ext (by omega)
  · rintro rfl
    rfl

/-- A register XOR on the payload wires is `addPaysA`. -/
theorem addPaysA_xor {N : ℕ} (Pl : QRegister 797 N) (R : QRegister 14 N)
    (hR : ∀ k, Pl (ldPay k) = R k) (word : Fin 14 → Bool) (γ : BitAssignment N) :
    addPaysA Pl (fun k ↦ bz (word k)) (List.finRange 14) γ =
      SelectSwapQROM.xorRegBits γ R word := by
  funext q
  unfold SelectSwapQROM.xorRegBits
  by_cases h : ∃ j, R j = q
  · rw [dif_pos h]
    have spec := Classical.choose_spec h
    generalize Classical.choose h = j₀ at spec ⊢
    subst spec
    rw [← hR j₀]
    have hres := congrFun (liRes_addPaysA Pl (fun k ↦ bz (word k)) (List.finRange 14) γ) (ldPay j₀)
    unfold liRes at hres
    rw [hres, addPays_apply, ← Fin.sum_univ_def]
    simp only [liLdPay_inj]
    rw [Finset.sum_ite_eq', if_pos (Finset.mem_univ _)]
    rfl
  · rw [dif_neg h]
    exact addPaysA_off Pl _ q (fun k hk ↦ h ⟨k, (hR k).symm.trans hk⟩) _ γ

/-! ## Controlled `H` as a conjugated `CNOT` -/

theorem liReg1 (U : Unitary (2 ^ 1)) :
    ((QRegister.singleton (0 : Wire 1)).embedUnitary U).1 = U.1 := by
  have h0 : QRegister.singleton (0 : Wire 1) = QRegister.whole 1 := by
    ext i; fin_cases i; rfl
  rw [h0, QRegister.whole_embedUnitary]

theorem liH_eval : (Circuit.H (0 : Wire 1)).eval = Qubit.H := by
  apply Subtype.ext
  simp only [Circuit.H, Circuit.eval_single, liReg1]
  try rfl

/-- The half word conjugates `X` to `H`. -/
theorem liHalf_conj : ctrlHHalf.eval⁻¹ * Qubit.X * ctrlHHalf.eval = Qubit.H := by
  rw [mul_assoc, inv_mul_eq_iff_eq_mul]
  apply Subtype.ext
  let r2 : ℂ := ((√2 : ℝ) : ℂ)⁻¹
  have hr2_sq : r2 ^ 2 = 1 / 2 := by
    dsimp [r2]
    rw [inv_pow]
    have hsq : ((√2 : ℝ) : ℂ) ^ 2 = 2 := by norm_cast; exact Real.sq_sqrt (by norm_num)
    rw [hsq]; ring
  have hs_mat : (PrimitiveGate.eval (k := 1) .s).1 = !![1, 0; 0, Complex.I] := by
    rw [PrimitiveGate.eval_s_val]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hz_mat : (PrimitiveGate.eval (k := 1) .z).1 = !![1, 0; 0, -1] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [PrimitiveGate.eval, Qubit.Z]
  have hh_mat : (PrimitiveGate.eval (k := 1) .h).1 = !![r2, r2; r2, -r2] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [PrimitiveGate.eval, Qubit.H, Complex.real_smul, r2]
  have ht_mat : (PrimitiveGate.eval (k := 1) .t).1 = !![1, 0; 0, (1 + Complex.I) * r2] := by
    rw [PrimitiveGate.eval_t_val]
    ext i j; fin_cases i <;> fin_cases j <;> simp [r2, div_eq_mul_inv]
  have hx_mat : Qubit.X.1 = !![(0 : ℂ), 1; 1, 0] := rfl
  have hH_mat : Qubit.H.1 = !![r2, r2; r2, -r2] := hh_mat
  simp only [ctrlHHalf, Circuit.eval_seq, Submonoid.coe_mul,
    Circuit.S, Circuit.Z, Circuit.H, Circuit.T, Circuit.eval_single, liReg1,
    hs_mat, hz_mat, hh_mat, ht_mat, hx_mat, hH_mat]
  repeat rw [mul_mat2]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  all_goals
    ring_nf
    try rw [Complex.I_sq]
    try rw [show Complex.I ^ 3 = Complex.I * Complex.I ^ 2 by ring, Complex.I_sq]
    ring_nf
    try rw [hr2_sq]
    try rw [show r2 ^ 3 = r2 * r2 ^ 2 by ring, hr2_sq]
    try rw [show r2 ^ 4 = (r2 ^ 2) ^ 2 by ring, hr2_sq]
    ring

theorem liPair_one {N : ℕ} (a b : Wire N) (hab : a ≠ b) :
    (QRegister.pair a b hab).compose (QRegister.singleton (1 : Wire 2)) =
      QRegister.singleton b := by
  ext i; fin_cases i; rfl

theorem liPair_cnot {N : ℕ} (a b : Wire N) (hab : a ≠ b) :
    (Circuit.CNOT (0 : Wire 2) 1 (by decide)).onRegister (QRegister.pair a b hab) =
      Circuit.CNOT a b hab := by
  simp only [Circuit.CNOT, Circuit.onRegister_relocates_gate]
  congr 1
  ext i; fin_cases i <;> rfl

/-- `ctrlH` on `(a, b)` is `CNOT a b` conjugated by the half word on `b`. -/
theorem liSpin_eval {N : ℕ} (a b : Wire N) (hab : a ≠ b) :
    (ctrlH.onRegister (QRegister.pair a b hab)).eval =
      (QRegister.singleton b).embedUnitary ctrlHHalf.eval⁻¹ * (Circuit.CNOT a b hab).eval *
        (QRegister.singleton b).embedUnitary ctrlHHalf.eval := by
  simp only [ctrlH, conjCnot01, Circuit.onRegister_seq, Circuit.eval_seq,
    Circuit.onRegister_compose, liPair_one, liPair_cnot, Circuit.eval_onRegister,
    Circuit.eval_inverse, mul_assoc]

end QC14.RouteA.Prep.Inner
