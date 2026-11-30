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

Modified 2026 (QC14 route A): new Li prefix decoder modelled on DeepMind lean-discoveries a88de8f, Balanced160Core145.lean.
The `ketPredProj` / `ketMapOp` / `SubspaceStepU` lemmas are copied from that file (lines 245-1085) with
`OneHotSimulates.ket` and `CircuitModular` ket lemmas replaced by the `XMeasCircuit` / `SelectSwapQROM` copies.
-/
module

public import THC.RouteA.Select.PrefixSpec

/-!
# Subspace-step toolkit and partial node assignments for the prefix tree
-/

@[expose] public section

namespace QC14.RouteA.Select.Prefix
open QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution
open Operator Matrix QProg HermitianMat
open scoped Matrix ComplexOrder MatrixOrder Circuit.Notation

/-! ## DeepMind toolkit (copied) -/

theorem ketPredProj_mulVec_ket {n : ℕ} (S : BitAssignment n → Prop) [DecidablePred S]
    (β : BitAssignment n) :
    (ketPredProj S).mulVec (XMeasCircuit.ket β) = if S β then XMeasCircuit.ket β else 0 := by
  classical
  have hket : XMeasCircuit.ket β = Pi.single ((basisBits n).symm β) 1 := rfl
  rw [ketPredProj, hket, Matrix.diagonal_mulVec_single, mul_one,
    XMeasCircuit.basisBits_basisBitsEquiv_symm]
  by_cases h : S β <;> simp [h]

theorem ketMapOp_mulVec_ket {n : ℕ} (S : BitAssignment n → Prop) [DecidablePred S]
    (f : BitAssignment n → (Fin (2 ^ n) → ℂ)) (β : BitAssignment n) :
    (ketMapOp S f).mulVec (XMeasCircuit.ket β) = if S β then f β else 0 := by
  classical
  ext i
  have h1 : (ketMapOp S f).mulVec (XMeasCircuit.ket β) i =
      ketMapOp S f i ((basisBits n).symm β) := by
    simp [XMeasCircuit.ket, basisState]
  rw [h1]
  simp only [ketMapOp, Matrix.of_apply, XMeasCircuit.basisBits_basisBitsEquiv_symm]
  split_ifs <;> simp

theorem ketMapOp_eq_ketPredProj {n : ℕ} (S : BitAssignment n → Prop) :
    ketMapOp S XMeasCircuit.ket = ketPredProj S := by
  classical
  refine XMeasCircuit.matrix_ext_ket fun β ↦ ?_
  rw [ketMapOp_mulVec_ket, ketPredProj_mulVec_ket]

theorem mul_ketMapOp {n : ℕ} (A : Operator (2 ^ n)) (S : BitAssignment n → Prop)
    (f : BitAssignment n → (Fin (2 ^ n) → ℂ)) :
    A * ketMapOp S f = ketMapOp S (fun β ↦ A.mulVec (f β)) := by
  classical
  refine XMeasCircuit.matrix_ext_ket fun β ↦ ?_
  rw [← Matrix.mulVec_mulVec, ketMapOp_mulVec_ket, ketMapOp_mulVec_ket]
  split_ifs <;> simp

theorem ketMapOp_congr {n : ℕ} {S : BitAssignment n → Prop}
    {f g : BitAssignment n → (Fin (2 ^ n) → ℂ)} (h : ∀ β, S β → f β = g β) :
    ketMapOp S f = ketMapOp S g := by
  classical
  refine XMeasCircuit.matrix_ext_ket fun β ↦ ?_
  rw [ketMapOp_mulVec_ket, ketMapOp_mulVec_ket]
  by_cases hS : S β
  · simp [hS, h β hS]
  · simp [hS]

theorem SubspaceStepU.congr {Var : Type} [Fintype Var] [DecidableEq Var] {n : ℕ}
    {R₀ R₀' R₁ R₁' : Operator (2 ^ n)} {d : DynamicCircuit Var n}
    (h₀ : R₀ = R₀') (h₁ : R₁ = R₁') (h : SubspaceStepU R₀ R₁ d) :
    SubspaceStepU R₀' R₁' d := by
  subst h₀; subst h₁; exact h

theorem SubspaceStepU.seq {Var : Type} [Fintype Var] [DecidableEq Var] {n : ℕ}
    {R₀ R₁ R₂ : Operator (2 ^ n)} {d₁ d₂ : DynamicCircuit Var n}
    (h₁ : SubspaceStepU R₀ R₁ d₁) (h₂ : SubspaceStepU R₁ R₂ d₂) :
    SubspaceStepU R₀ R₂ (.seq d₁ d₂) := fun M ↦ by
  obtain ⟨M₂, hwp₂, heq₂⟩ := h₂ M
  obtain ⟨M₁, hwp₁, heq₁⟩ := h₁ M₂
  refine ⟨M₁, ?_, heq₁.trans heq₂⟩
  rw [DynamicCircuit.compile_seq, wp_qSeq, hwp₂, hwp₁]

theorem SubspaceStepU.of_circuit {Var : Type} [Fintype Var] [DecidableEq Var] {n : ℕ}
    {R₀ R₁ : Operator (2 ^ n)} (c : Circuit n) (hc : c.eval.1 * R₀ = R₁) :
    SubspaceStepU (Var := Var) R₀ R₁ (.circuit c) := fun M ↦ by
  refine ⟨qcQAssignObsMap c.eval M, ?_, ?_⟩
  · funext σ
    rw [DynamicCircuit.compile_circuit, DynamicCircuit.qc_wp_circuit_compile (Var := Var),
      qcWpQAssign]
  · have hM : (qcQAssignObsMap c.eval M).1.1 = c.eval.1ᴴ * M.1.1 * c.eval.1 := by
      simp [qcQAssignObsMap, Matrix.star_eq_conjTranspose]
    have hadj : R₀ᴴ * c.eval.1ᴴ = R₁ᴴ := by
      simpa only [Matrix.conjTranspose_mul] using congrArg (·ᴴ) hc
    rw [hM]
    calc R₀ᴴ * (c.eval.1ᴴ * M.1.1 * c.eval.1) * R₀
        = (R₀ᴴ * c.eval.1ᴴ) * M.1.1 * (c.eval.1 * R₀) := by simp only [Matrix.mul_assoc]
      _ = R₁ᴴ * M.1.1 * R₁ := by rw [hadj, hc]

theorem SubspaceStepU.identity {Var : Type} [Fintype Var] [DecidableEq Var] {n : ℕ}
    (R : Operator (2 ^ n)) : SubspaceStepU (Var := Var) R R .identity :=
  SubspaceStepU.of_circuit _ (by rw [Circuit.eval_identity, Submonoid.coe_one, Matrix.one_mul])

theorem SubspaceStepU.remeasure {Var : Type} [Fintype Var] [DecidableEq Var] {n : ℕ}
    {R₀ R₁ : Operator (2 ^ n)} (v : Var) (q : Wire n) (onOne : DynamicCircuit Var n)
    (h0 : (QRegister.singleton q).basisOutcomeProjector 0 * R₀ = XMeasCircuit.sqrtHalf • R₁)
    (h1 : SubspaceStepU ((QRegister.singleton q).basisOutcomeProjector 1 * R₀)
      (XMeasCircuit.sqrtHalf • R₁) onOne) :
    SubspaceStepU R₀ R₁ (XMeasCircuit.remeasureIfDyn v q onOne) := fun M ↦ by
  obtain ⟨M₁, hwp₁, heq₁⟩ := h1 M
  let P₀ := (QRegister.singleton q).basisOutcomeProjector 0
  let P₁ := (QRegister.singleton q).basisOutcomeProjector 1
  let d := XMeasCircuit.remeasureIfDyn v q onOne
  let σ₀ : Store Var := fun _ ↦ 0
  let M' : Observable (Fin (2 ^ n)) := wp d.compile (fun _ ↦ M) σ₀
  have hval (σ : Store Var) :
      (wp d.compile (fun _ ↦ M) σ).1 = M.1.conj P₀ + M₁.1.conj P₁ := by
    rw [XMeasCircuit.wp_remeasureIfDyn_apply, hwp₁]
  refine ⟨M', ?_, ?_⟩
  · funext σ; apply Subtype.ext; exact (hval σ).trans (hval σ₀).symm
  · have hM' : M'.1.1 = P₀ * M.1.1 * P₀ᴴ + P₁ * M₁.1.1 * P₁ᴴ := by
      change (wp d.compile (fun _ ↦ M) σ₀).1.1 = _
      rw [hval σ₀]; rfl
    have hP₀h : P₀ᴴ = P₀ := QRegister.basisOutcomeProjector_conjTranspose _ 0
    have hP₁h : P₁ᴴ = P₁ := QRegister.basisOutcomeProjector_conjTranspose _ 1
    have h0Eq : (P₀ * R₀)ᴴ * M.1.1 * (P₀ * R₀) =
        (XMeasCircuit.sqrtHalf • R₁)ᴴ * M.1.1 * (XMeasCircuit.sqrtHalf • R₁) := by rw [h0]
    have hsum : R₀ᴴ * M'.1.1 * R₀ =
        (P₀ * R₀)ᴴ * M.1.1 * (P₀ * R₀) + (P₁ * R₀)ᴴ * M₁.1.1 * (P₁ * R₀) := by
      rw [hM', hP₀h, hP₁h, Matrix.mul_add, Matrix.add_mul]
      simp only [Matrix.conjTranspose_mul, hP₀h, hP₁h, Matrix.mul_assoc]
    rw [hsum, h0Eq, heq₁]
    simp only [Matrix.conjTranspose_smul, XMeasCircuit.star_sqrtHalf, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul, ← add_smul, XMeasCircuit.sqrtHalf_mul_sqrtHalf]
    norm_num

theorem SubspaceStepU.xMeasUnload_circuit {Var : Type} [Fintype Var] [DecidableEq Var]
    {n : ℕ} {R₁ : Operator (2 ^ n)} (v : Var) (q : Wire n)
    (f : BitAssignment n → ZMod 2) (hf : ∀ β b, f (Function.update β q b) = f β)
    (cFix : Circuit n) (hcFix : cFix.eval = XMeasCircuit.phaseFlipUnitary f)
    (hClean : XMeasCircuit.cleanFinsetProj {q} * R₁ = R₁) :
    SubspaceStepU ((XMeasCircuit.xorWireUnitary q f hf).1 * R₁) R₁
      (XMeasCircuit.xMeasUnloadWireDyn v q (.circuit cFix)) := by
  let Uxor := (XMeasCircuit.xorWireUnitary q f hf).1
  let Hq := (Circuit.H q).eval.1
  let Xq := (Circuit.X q).eval.1
  let P₀ := (QRegister.singleton q).basisOutcomeProjector 0
  let P₁ := (QRegister.singleton q).basisOutcomeProjector 1
  have hmem : q ∈ ({q} : Finset (Wire n)) := Finset.mem_singleton_self q
  refine SubspaceStepU.seq (SubspaceStepU.of_circuit (Var := Var) (Circuit.H q) rfl)
    (SubspaceStepU.remeasure v q _ ?_ ?_)
  · calc P₀ * (Hq * (Uxor * R₁))
        = ((P₀ * Hq) * Uxor * XMeasCircuit.cleanFinsetProj {q}) * R₁ := by
            nth_rw 1 [← hClean]; simp only [Matrix.mul_assoc]
      _ = (XMeasCircuit.sqrtHalf • XMeasCircuit.cleanFinsetProj {q}) * R₁ := by
            rw [XMeasCircuit.xMeas_kraus_zero q {q} hmem f hf]
      _ = XMeasCircuit.sqrtHalf • R₁ := by rw [Matrix.smul_mul, hClean]
  · refine SubspaceStepU.seq (SubspaceStepU.of_circuit (Var := Var) (Circuit.X q) rfl)
      (SubspaceStepU.of_circuit (Var := Var) cFix ?_)
    have hkr1 : (Xq * P₁ * Hq) * Uxor * XMeasCircuit.cleanFinsetProj {q} =
        XMeasCircuit.sqrtHalf • (XMeasCircuit.cleanFinsetProj {q} *
          (XMeasCircuit.phaseFlipUnitary f).1) :=
      XMeasCircuit.xMeas_kraus_one q {q} hmem f hf
    have hsq : (XMeasCircuit.phaseFlipUnitary f).1 * (XMeasCircuit.phaseFlipUnitary f).1 = 1 :=
      congrArg Subtype.val (XMeasCircuit.phaseFlipUnitary_mul_self f)
    calc cFix.eval.1 * (Xq * (P₁ * (Hq * (Uxor * R₁))))
        = cFix.eval.1 * (((Xq * P₁ * Hq) * Uxor * XMeasCircuit.cleanFinsetProj {q}) * R₁) := by
            nth_rw 1 [← hClean]; simp only [Matrix.mul_assoc]
      _ = (XMeasCircuit.phaseFlipUnitary f).1 *
            ((XMeasCircuit.sqrtHalf • (XMeasCircuit.cleanFinsetProj {q} *
              (XMeasCircuit.phaseFlipUnitary f).1)) * R₁) := by rw [hcFix, hkr1]
      _ = XMeasCircuit.sqrtHalf •
            (((XMeasCircuit.phaseFlipUnitary f).1 *
              (XMeasCircuit.cleanFinsetProj {q} * (XMeasCircuit.phaseFlipUnitary f).1)) * R₁) := by
            rw [Matrix.smul_mul, Matrix.mul_smul, ← Matrix.mul_assoc]
      _ = XMeasCircuit.sqrtHalf • R₁ := by
            rw [← Matrix.mul_assoc (XMeasCircuit.phaseFlipUnitary f).1,
              XMeasCircuit.phaseFlipUnitary_comm_cleanFinsetProj f {q},
              Matrix.mul_assoc (XMeasCircuit.cleanFinsetProj {q}), hsq, Matrix.mul_one, hClean]

theorem SubspaceStepU.of_andCompute {Var : Type} [Fintype Var] [DecidableEq Var]
    {n : ℕ} {R₀ : Operator (2 ^ n)} (c₁ c₂ anc : Wire n)
    (h₁₂ : c₁ ≠ c₂) (h₁a : c₁ ≠ anc) (h₂a : c₂ ≠ anc)
    (hClean : (QRegister.singleton anc).basisOutcomeProjector 0 * R₀ = R₀) :
    SubspaceStepU (Var := Var) R₀ ((Circuit.TOFF c₁ c₂ anc h₁₂ h₁a h₂a).eval.1 * R₀)
      (.circuit (Circuit.andCompute c₁ c₂ anc h₁a h₂a)) := fun M ↦ by
  let P₀ := (QRegister.singleton anc).basisOutcomeProjector 0
  have hPherm : P₀ᴴ = P₀ := QRegister.basisOutcomeProjector_conjTranspose _ 0
  have hadj : R₀ᴴ * P₀ = R₀ᴴ := by
    have hc : P₀ * R₀ = R₀ := hClean
    simpa only [Matrix.conjTranspose_mul, hPherm] using congrArg (·ᴴ) hc
  have hrest := congrArg (fun x : Observable (Fin (2 ^ n)) ↦ x.1)
    (congrFun (DynamicCircuit.qc_wp_qAssign_andCompute (Var := Var)
      c₁ c₂ anc h₁₂ h₁a h₂a (fun _ ↦ M)) (fun _ ↦ 0))
  simp only [restrictAssertionToZeroAncilla_coe, qcWpQAssign, qcQAssignObsMap,
    Observable.conj_coe, Unitary.coe_star, Matrix.star_eq_conjTranspose] at hrest
  refine ⟨qcQAssignObsMap (Circuit.andCompute c₁ c₂ anc h₁a h₂a).eval M, ?_, ?_⟩
  · funext σ
    rw [DynamicCircuit.compile_circuit, DynamicCircuit.qc_wp_circuit_compile (Var := Var),
      qcWpQAssign]
  · generalize (Circuit.andCompute c₁ c₂ anc h₁a h₂a).eval = U₁,
      (Circuit.TOFF c₁ c₂ anc h₁₂ h₁a h₂a).eval = U₂ at hrest ⊢
    have hmat : P₀ * (U₁.1ᴴ * M.1.1 * U₁.1) * P₀ = P₀ * (U₂.1ᴴ * M.1.1 * U₂.1) * P₀ := by
      have hv : (M.1.conj U₁.1ᴴ).conj P₀ = (M.1.conj U₂.1ᴴ).conj P₀ := hrest
      have hv1 := congrArg Subtype.val hv
      change P₀ * (U₁.1ᴴ * M.1.1 * U₁.1ᴴᴴ) * P₀ᴴ =
        P₀ * (U₂.1ᴴ * M.1.1 * U₂.1ᴴᴴ) * P₀ᴴ at hv1
      simpa only [Matrix.conjTranspose_conjTranspose, hPherm] using hv1
    have hM : (qcQAssignObsMap U₁ M).1.1 = U₁.1ᴴ * M.1.1 * U₁.1 := by
      simp [qcQAssignObsMap, Matrix.star_eq_conjTranspose]
    rw [hM]
    calc R₀ᴴ * (U₁.1ᴴ * M.1.1 * U₁.1) * R₀
        = (R₀ᴴ * P₀) * (U₁.1ᴴ * M.1.1 * U₁.1) * (P₀ * R₀) := by rw [hadj, hClean]
      _ = R₀ᴴ * (P₀ * (U₁.1ᴴ * M.1.1 * U₁.1) * P₀) * R₀ := by simp only [Matrix.mul_assoc]
      _ = R₀ᴴ * (P₀ * (U₂.1ᴴ * M.1.1 * U₂.1) * P₀) * R₀ := by rw [hmat]
      _ = (R₀ᴴ * P₀) * U₂.1ᴴ * M.1.1 * U₂.1 * (P₀ * R₀) := by simp only [Matrix.mul_assoc]
      _ = (U₂.1 * R₀)ᴴ * M.1.1 * (U₂.1 * R₀) := by
            rw [hadj, hClean, Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]

theorem ket_CNOT {n : ℕ} (c t : Wire n) (h : c ≠ t) (β : BitAssignment n) :
    (Circuit.CNOT c t h).eval.1.mulVec (XMeasCircuit.ket β) =
      XMeasCircuit.ket (Function.update β t (β t + β c)) :=
  SelectSwapQROM.ket_CNOT c t h β

theorem ket_TOFF {n : ℕ} (c₁ c₂ t : Wire n) (h₁₂ : c₁ ≠ c₂)
    (h₁t : c₁ ≠ t) (h₂t : c₂ ≠ t) (β : BitAssignment n) :
    (Circuit.TOFF c₁ c₂ t h₁₂ h₁t h₂t).eval.1.mulVec (XMeasCircuit.ket β) =
      XMeasCircuit.ket (Function.update β t (β t + β c₁ * β c₂)) :=
  SelectSwapQROM.ket_TOFF c₁ c₂ t h₁₂ h₁t h₂t β

theorem eval_seq_mulVec {n : ℕ} (c₁ c₂ : Circuit n) (ψ : Fin (2 ^ n) → ℂ) :
    (c₁ ;;ᶜ c₂).eval.1.mulVec ψ = c₂.eval.1.mulVec (c₁.eval.1.mulVec ψ) := by
  rw [Circuit.eval_seq, Submonoid.coe_mul, ← Matrix.mulVec_mulVec]

theorem czCircuit_eval_eq_phaseFlip {n : ℕ} (w₁ w₂ : Wire n) (h : w₁ ≠ w₂) :
    (SelectSwapQROM.czCircuit w₁ w₂ h).eval =
      XMeasCircuit.phaseFlipUnitary (fun β ↦ β w₁ * β w₂) := by
  apply Subtype.ext; refine SelectSwapQROM.matrix_ext_ket fun β ↦ ?_
  have hket : SelectSwapQROM.ket β = XMeasCircuit.ket β := rfl
  have hbs : SelectSwapQROM.bitSign (β w₁ * β w₂) = XMeasCircuit.bitSign (β w₁ * β w₂) := by
    generalize β w₁ * β w₂ = x; fin_cases x <;> rfl
  rw [SelectSwapQROM.ket_czCircuit w₁ w₂ h β, hket, hbs,
    ← XMeasCircuit.phaseFlipUnitary_mulVec_ket (fun β ↦ β w₁ * β w₂) β]

/-! ## Partial node assignments -/

/-- Indicator bit of prefix value `j` at depth `d + 1`. -/
def ind {n w : ℕ} (L : PrefixLayout n w) (β : BitAssignment n) (d j : ℕ) : ZMod 2 :=
  if prefixVal L β (d + 1) = j then 1 else 0

/-- Assignment with the nodes selected by `S` set to their indicator bits and every other wire
unchanged. -/
noncomputable def setNodes {n w : ℕ} (L : PrefixLayout n w) (β : BitAssignment n)
    (S : ℕ → ℕ → Prop) : BitAssignment n :=
  open Classical in
  fun q ↦
    if h : ∃ d : Fin w, ∃ j : Fin (2 ^ (d.val + 1)), L.node d j = q ∧ S d.val j.val then
      ind L β h.choose.val h.choose_spec.choose.val
    else β q

open Classical in
theorem setNodes_node {n w : ℕ} (L : PrefixLayout n w) (β : BitAssignment n)
    (S : ℕ → ℕ → Prop) (d : Fin w) (j : Fin (2 ^ (d.val + 1))) :
    setNodes L β S (L.node d j) = if S d.val j.val then ind L β d.val j.val else β (L.node d j) := by
  classical
  unfold setNodes
  by_cases hS : S d.val j.val
  · have hex : ∃ d' : Fin w, ∃ j' : Fin (2 ^ (d'.val + 1)), L.node d' j' = L.node d j ∧
        S d'.val j'.val := ⟨d, j, rfl, hS⟩
    rw [dif_pos hex, if_pos hS]
    have hc := hex.choose_spec.choose_spec.1
    have := L.node_inj _ _ _ _ hc
    exact congrArg₂ (ind L β) (congrArg Fin.val this.1) this.2
  · have hex : ¬ ∃ d' : Fin w, ∃ j' : Fin (2 ^ (d'.val + 1)), L.node d' j' = L.node d j ∧
        S d'.val j'.val := by
      rintro ⟨d', j', he, hS'⟩
      have := L.node_inj _ _ _ _ he
      exact hS (this.1 ▸ this.2 ▸ hS')
    rw [dif_neg hex, if_neg hS]

theorem setNodes_of_not_node {n w : ℕ} (L : PrefixLayout n w) (β : BitAssignment n)
    (S : ℕ → ℕ → Prop) (q : Wire n) (hq : ∀ (d : Fin w) (j : Fin (2 ^ (d.val + 1))), L.node d j ≠ q) :
    setNodes L β S q = β q := by
  classical
  unfold setNodes
  rw [dif_neg]
  rintro ⟨d, j, he, -⟩; exact hq d j he

theorem setNodes_addr {n w : ℕ} (L : PrefixLayout n w) (β : BitAssignment n)
    (S : ℕ → ℕ → Prop) (i : Fin w) : setNodes L β S (L.addr i) = β (L.addr i) :=
  setNodes_of_not_node L β S _ fun d j h ↦ L.addr_ne_node i d j h.symm

/-- Extensionality for assignments over the layout. -/
theorem assign_ext {n w : ℕ} (L : PrefixLayout n w) {γ₁ γ₂ : BitAssignment n}
    (hnode : ∀ (d : Fin w) (j : Fin (2 ^ (d.val + 1))), γ₁ (L.node d j) = γ₂ (L.node d j))
    (hrest : ∀ q, (∀ (d : Fin w) (j : Fin (2 ^ (d.val + 1))), L.node d j ≠ q) → γ₁ q = γ₂ q) :
    γ₁ = γ₂ := by
  funext q
  by_cases h : ∃ (d : Fin w) (j : Fin (2 ^ (d.val + 1))), L.node d j = q
  · obtain ⟨d, j, rfl⟩ := h; exact hnode d j
  · push_neg at h; exact hrest q h

theorem prefixVal_congr {n w : ℕ} (L : PrefixLayout n w) {β γ : BitAssignment n}
    (h : ∀ i, γ (L.addr i) = β (L.addr i)) : ∀ d, prefixVal L γ d = prefixVal L β d
  | 0 => rfl
  | d + 1 => by
      simp only [prefixVal, prefixVal_congr L h d]
      split_ifs with hd
      · rw [h]
      · rfl

theorem ind_setNodes {n w : ℕ} (L : PrefixLayout n w) (β : BitAssignment n) (S : ℕ → ℕ → Prop)
    (d j : ℕ) : ind L (setNodes L β S) d j = ind L β d j := by
  unfold ind; rw [prefixVal_congr L (setNodes_addr L β S)]

theorem setNodes_false {n w : ℕ} (L : PrefixLayout n w) (β : BitAssignment n) :
    setNodes L β (fun _ _ ↦ False) = β :=
  assign_ext L (fun d j ↦ by rw [setNodes_node, if_neg not_false])
    (fun q hq ↦ setNodes_of_not_node L β _ q hq)

theorem setNodes_congr {n w : ℕ} (L : PrefixLayout n w) (β : BitAssignment n)
    {S S' : ℕ → ℕ → Prop} (h : ∀ (d : Fin w) (j : Fin (2 ^ (d.val + 1))), S d.val j.val ↔ S' d.val j.val) :
    setNodes L β S = setNodes L β S' :=
  assign_ext L (fun d j ↦ by
      classical
      rw [setNodes_node, setNodes_node]; by_cases hs : S d.val j.val
      · rw [if_pos hs, if_pos ((h d j).1 hs)]
      · rw [if_neg hs, if_neg (fun h' ↦ hs ((h d j).2 h'))])
    (fun q hq ↦ by rw [setNodes_of_not_node L β _ q hq, setNodes_of_not_node L β _ q hq])

/-- Updating node `(d, j)` of a partial assignment to its indicator (or back to `β`) adds (or
removes) `(d, j)` from the selected set. -/
theorem update_setNodes {n w : ℕ} (L : PrefixLayout n w) (β : BitAssignment n)
    (S S' : ℕ → ℕ → Prop) (d : Fin w) (j : Fin (2 ^ (d.val + 1)))
    (hS : ∀ (d' : Fin w) (j' : Fin (2 ^ (d'.val + 1))), ¬ (d'.val = d.val ∧ j'.val = j.val) →
      (S' d'.val j'.val ↔ S d'.val j'.val)) (x : ZMod 2)
    (hx : x = setNodes L β S' (L.node d j)) :
    Function.update (setNodes L β S) (L.node d j) x = setNodes L β S' := by
  classical
  refine assign_ext L (fun d' j' ↦ ?_) (fun q hq ↦ ?_)
  · by_cases he : L.node d' j' = L.node d j
    · rw [he, Function.update_self, hx]
    · rw [Function.update_of_ne he, setNodes_node, setNodes_node]
      have hne : ¬ (d'.val = d.val ∧ j'.val = j.val) := by
        rintro ⟨h1, h2⟩
        apply he
        have hd : d' = d := Fin.ext h1
        subst hd
        rw [Fin.ext h2]
      by_cases hs : S d'.val j'.val
      · rw [if_pos hs, if_pos ((hS d' j' hne).2 hs)]
      · rw [if_neg hs, if_neg (fun h' ↦ hs ((hS d' j' hne).1 h'))]
  · rw [Function.update_of_ne (fun h ↦ hq d j h.symm), setNodes_of_not_node L β _ q hq,
      setNodes_of_not_node L β _ q hq]

/-! ## Prefix bit arithmetic -/

theorem prefixVal_succ_of_lt {n w : ℕ} (L : PrefixLayout n w) (β : BitAssignment n) (d : ℕ)
    (hd : d < w) :
    prefixVal L β (d + 1) = 2 * prefixVal L β d + (β (L.addr ⟨d, hd⟩)).val := by
  simp [prefixVal, hd]

theorem zmod2_cases (u : ZMod 2) : u = 0 ∨ u = 1 := by
  revert u; decide

theorem zmod2_val_one : (1 : ZMod 2).val = 1 := rfl

/-- Child indicators: `ind (d+1) (2j+1) = ind d j * u` and `ind (d+1) (2j) = ind d j + ind d j * u`. -/
theorem ind_child_one {n w : ℕ} (L : PrefixLayout n w) (β : BitAssignment n) (d j : ℕ)
    (hd : d + 1 < w) :
    ind L β (d + 1) (2 * j + 1) = ind L β d j * β (L.addr ⟨d + 1, hd⟩) := by
  unfold ind
  rw [prefixVal_succ_of_lt L β (d + 1) hd]
  generalize prefixVal L β (d + 1) = p
  generalize β (L.addr ⟨d + 1, hd⟩) = u
  rcases zmod2_cases u with rfl | rfl
  · rw [ZMod.val_zero, mul_zero, if_neg (show ¬ (2 * p + 0 = 2 * j + 1) by omega)]
  · rw [zmod2_val_one, mul_one]
    by_cases hp : p = j
    · rw [if_pos (show 2 * p + 1 = 2 * j + 1 by omega), if_pos hp]
    · rw [if_neg (show ¬ (2 * p + 1 = 2 * j + 1) by omega), if_neg hp]

theorem ind_child_zero {n w : ℕ} (L : PrefixLayout n w) (β : BitAssignment n) (d j : ℕ)
    (hd : d + 1 < w) :
    ind L β (d + 1) (2 * j) = ind L β d j + ind L β d j * β (L.addr ⟨d + 1, hd⟩) := by
  unfold ind
  rw [prefixVal_succ_of_lt L β (d + 1) hd]
  generalize prefixVal L β (d + 1) = p
  generalize β (L.addr ⟨d + 1, hd⟩) = u
  rcases zmod2_cases u with rfl | rfl
  · simp only [ZMod.val_zero, mul_zero, add_zero]
    by_cases hp : p = j
    · rw [if_pos (show 2 * p = 2 * j by omega), if_pos hp]
    · rw [if_neg (show ¬ (2 * p = 2 * j) by omega), if_neg hp]
  · rw [zmod2_val_one, mul_one, if_neg (show ¬ (2 * p + 1 = 2 * j) by omega)]
    by_cases hp : p = j
    · rw [if_pos hp]; decide
    · rw [if_neg hp]; decide

theorem ind_root {n w : ℕ} (L : PrefixLayout n w) (β : BitAssignment n) (hw : 0 < w) :
    ind L β 0 1 = β (L.addr ⟨0, hw⟩) ∧ ind L β 0 0 = β (L.addr ⟨0, hw⟩) + 1 := by
  unfold ind
  rw [prefixVal_succ_of_lt L β 0 hw]
  simp only [prefixVal, mul_zero, zero_add]
  generalize β (L.addr ⟨0, hw⟩) = u
  rcases zmod2_cases u with rfl | rfl <;> decide

end QC14.RouteA.Select.Prefix
