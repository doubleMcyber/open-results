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

Modified 2026 (QC14 route A, unit U6 phase 5): `liStep_mul_left` follows the pattern of
`SubspaceStepU.of_circuit` (QC14 Select/PrefixStep); the support lemma for the X-measured
unload follows QC14 Select/PrefixCirc.
-/
module

public import THC.RouteA.Prep.Inner.Spec5
public import THC.RouteA.Select.BellCommute

/-!
# Li inner PREP, phase 5: generic bridge lemmas

Kets under register embeddings, `writeReg` algebra, supports of the bank circuits, and the
left-factor rule for subspace steps (a circuit on wires the dynamic circuit never touches).
-/

@[expose] public section

namespace QC14.RouteA.Prep.Inner
open QuantumComputationSpecs QuantumComputationSpecs.Algorithms
  QuantumComputationSpecs.Algorithms.P450GroundEnergy
  QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution
open QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution.SelectSwapQROM hiding czCircuit
open QC14.RouteA.Select.Prefix (ketMapOp SubspaceStepU mul_ketMapOp ketMapOp_congr)
open Operator Matrix QProg
open scoped Matrix ComplexOrder MatrixOrder Circuit.Notation

local instance (priority := 1000000) instNeZeroTwoPowP13U6E2B (k : ℕ) : NeZero (2 ^ k) :=
  ⟨(Nat.two_pow_pos k).ne'⟩

/-! ## `writeReg` -/

section
variable {N m : ℕ}

theorem liWr_self (β : BitAssignment N) (P : QRegister m N) :
    CoherentAlias.writeReg β P (fun i ↦ β (P i)) = β := by
  funext w
  by_cases hw : w ∈ Set.range P.wires
  · obtain ⟨i, rfl⟩ := hw
    exact CoherentAlias.writeReg_apply_reg _ _ _ i
  · exact CoherentAlias.writeReg_apply_of_not_mem _ _ _ _ hw

theorem liWr_comp (β : BitAssignment N) (P : QRegister m N) (δ : BitAssignment m) :
    (fun i ↦ CoherentAlias.writeReg β P δ (P i)) = δ := by
  funext i
  exact CoherentAlias.writeReg_apply_reg _ _ _ i

theorem liWr_update (β : BitAssignment N) (P : QRegister m N) (δ : BitAssignment m) (i : Fin m)
    (y : ZMod 2) :
    CoherentAlias.writeReg β P (Function.update δ i y) =
      Function.update (CoherentAlias.writeReg β P δ) (P i) y := by
  funext w
  by_cases hw : w ∈ Set.range P.wires
  · obtain ⟨j, rfl⟩ := hw
    rw [show P.wires j = P j from rfl, CoherentAlias.writeReg_apply_reg]
    by_cases hij : j = i
    · subst hij
      rw [Function.update_self, Function.update_self]
    · rw [Function.update_of_ne hij, Function.update_of_ne (fun h ↦ hij (P.wires.injective h)),
        CoherentAlias.writeReg_apply_reg]
  · have hne : w ≠ P i := fun h ↦ hw ⟨i, h.symm⟩
    rw [CoherentAlias.writeReg_apply_of_not_mem _ _ _ _ hw, Function.update_of_ne hne,
      CoherentAlias.writeReg_apply_of_not_mem _ _ _ _ hw]

theorem liWr_wr (β : BitAssignment N) (P : QRegister m N) (δ δ' : BitAssignment m) :
    CoherentAlias.writeReg (CoherentAlias.writeReg β P δ) P δ' = CoherentAlias.writeReg β P δ' := by
  funext w
  by_cases hw : w ∈ Set.range P.wires
  · obtain ⟨j, rfl⟩ := hw
    rw [show P.wires j = P j from rfl, CoherentAlias.writeReg_apply_reg,
      CoherentAlias.writeReg_apply_reg]
  · rw [CoherentAlias.writeReg_apply_of_not_mem _ _ _ _ hw,
      CoherentAlias.writeReg_apply_of_not_mem _ _ _ _ hw,
      CoherentAlias.writeReg_apply_of_not_mem _ _ _ _ hw]

theorem liWr_off (β : BitAssignment N) (P : QRegister m N) (δ : BitAssignment m) (w : Wire N)
    (hw : ∀ i, P i ≠ w) : CoherentAlias.writeReg β P δ w = β w :=
  CoherentAlias.writeReg_apply_of_not_mem _ _ _ _ fun ⟨i, hi⟩ ↦ hw i hi

/-! ## Kets under embeddings -/

theorem liEmbed_ket (P : QRegister m N) (A : Operator (2 ^ m)) (β : BitAssignment N) (s : ℂ)
    (γ : BitAssignment m)
    (h : A *ᵥ XMeasCircuit.ket (fun i ↦ β (P i)) = s • XMeasCircuit.ket γ) :
    P.embedMatrix A *ᵥ XMeasCircuit.ket β = s • XMeasCircuit.ket (CoherentAlias.writeReg β P γ) := by
  have hcol : ∀ l, A l (CoherentAlias.localIdx P β) = (s • XMeasCircuit.ket γ) l := by
    intro l
    rw [← h]
    simp [CoherentAlias.localIdx, XMeasCircuit.ket, basisState, Matrix.mulVec, dotProduct,
      Pi.single_apply]
  rw [CoherentAlias.embedMatrix_mulVec_ket, Finset.sum_eq_single ((basisBits m).symm γ)]
  · rw [hcol]
    simp [XMeasCircuit.ket, CoherentAlias.ket, basisState]
  · intro l _ hl
    rw [hcol]
    simp [XMeasCircuit.ket, basisState, Pi.single_apply, hl]
  · simp

theorem liEmbedU_ket (P : QRegister m N) (U : Unitary (2 ^ m)) (β : BitAssignment N) (s : ℂ)
    (γ : BitAssignment m)
    (h : U.1 *ᵥ XMeasCircuit.ket (fun i ↦ β (P i)) = s • XMeasCircuit.ket γ) :
    (P.embedUnitary U).1 *ᵥ XMeasCircuit.ket β =
      s • XMeasCircuit.ket (CoherentAlias.writeReg β P γ) :=
  liEmbed_ket P U.1 β s γ h

theorem liEmbed_phase (P : QRegister m N) (f : BitAssignment m → ZMod 2) :
    P.embedUnitary (XMeasCircuit.phaseFlipUnitary f) =
      XMeasCircuit.phaseFlipUnitary (fun β ↦ f (fun i ↦ β (P i))) := by
  apply Subtype.ext
  refine XMeasCircuit.matrix_ext_ket fun β ↦ ?_
  rw [liEmbedU_ket P _ β _ _ (XMeasCircuit.phaseFlipUnitary_mulVec_ket f _), liWr_self,
    XMeasCircuit.phaseFlipUnitary_mulVec_ket]

theorem liCircuit_onRegister_ket (P : QRegister m N) (c : Circuit m) (β : BitAssignment N)
    (γ : BitAssignment m)
    (h : c.eval.1 *ᵥ XMeasCircuit.ket (fun i ↦ β (P i)) = XMeasCircuit.ket γ) :
    (c.onRegister P).eval.1 *ᵥ XMeasCircuit.ket β =
      XMeasCircuit.ket (CoherentAlias.writeReg β P γ) := by
  rw [Circuit.eval_onRegister]
  have := liEmbedU_ket P c.eval β 1 γ (by rw [h, one_smul])
  rwa [one_smul] at this

end

/-! ## Onregister of the X-measured unload -/

theorem liXMeas_onRegister {Var : Type} {m N : ℕ} (P : QRegister m N) (v : Var) (q : Wire m)
    (fix : DynamicCircuit Var m) :
    (XMeasCircuit.xMeasUnloadWireDyn v q fix).onRegister P =
      XMeasCircuit.xMeasUnloadWireDyn v (P q) (fix.onRegister P) := by
  have hs : P.compose (QRegister.singleton q) = QRegister.singleton (P q) := by
    ext i; fin_cases i; rfl
  have hq : ∀ t f : DynamicCircuit Var m, (qcQIf (fun σ ↦ σ v) t f).onRegister P =
      qcQIf (fun σ ↦ σ v) (t.onRegister P) (f.onRegister P) :=
    fun t f ↦ DynamicCircuit.onRegister_qIf P
      (@QCIfCoreBridge.ofExpr _ _ qcActiveIfBridge Var (fun σ ↦ σ v)) t f
  simp only [XMeasCircuit.xMeasUnloadWireDyn, XMeasCircuit.remeasureIfDyn,
    DynamicCircuit.onRegister_seq, DynamicCircuit.onRegister_circuit,
    DynamicCircuit.onRegister_measure, DynamicCircuit.onRegister_identity, hq, hs]
  all_goals simp [Circuit.H, Circuit.X, Circuit.single, Circuit.onRegister, hs]

/-! ## Left factors -/

theorem liWpQAssign_one {Var : Type} [Fintype Var] {N : ℕ} (Θ : QCAssertion Var (2 ^ N)) :
    qcWpQAssign (1 : Unitary (2 ^ N)) Θ = Θ := by
  funext σ
  apply Subtype.ext
  simp [qcWpQAssign]

theorem liStep_mul_left {Var : Type} [Fintype Var] [DecidableEq Var] {n : ℕ}
    {R₀ R₁ : Operator (2 ^ n)} {d : DynamicCircuit Var n} (u : Circuit n)
    (hd : Disjoint d.support u.support) (h : SubspaceStepU R₀ R₁ d) :
    SubspaceStepU (u.eval.1 * R₀) (u.eval.1 * R₁) d := fun M ↦ by
  obtain ⟨M₁, hw, hm⟩ := h (qcQAssignObsMap u.eval M)
  refine ⟨qcQAssignObsMap (star u.eval) M₁, ?_, ?_⟩
  · have hc := Select.wp_qAssign_comm_wp_of_disjoint u d hd (fun _ ↦ M)
    have h2 : wp d.compile (fun _ ↦ M) =
        qcWpQAssign (star u.eval) (qcWpQAssign u.eval (wp d.compile (fun _ ↦ M))) := by
      rw [qc_wp_qAssign_comp]
      simp [liWpQAssign_one]
    rw [h2, hc]
    show qcWpQAssign (star u.eval) (wp d.compile (fun _ ↦ qcQAssignObsMap u.eval M)) = _
    rw [hw]
    rfl
  · have e1 : (qcQAssignObsMap (star u.eval) M₁).1.1 = u.eval.1 * M₁.1.1 * u.eval.1ᴴ := by
      simp [qcQAssignObsMap, Matrix.star_eq_conjTranspose]
    have e2 : (qcQAssignObsMap u.eval M).1.1 = u.eval.1ᴴ * M.1.1 * u.eval.1 := by
      simp [qcQAssignObsMap, Matrix.star_eq_conjTranspose]
    have hu : u.eval.1ᴴ * u.eval.1 = 1 := by
      simpa only [Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self u.eval
    rw [e2] at hm
    rw [e1, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul]
    calc R₀ᴴ * u.eval.1ᴴ * (u.eval.1 * M₁.1.1 * u.eval.1ᴴ) * (u.eval.1 * R₀)
        = R₀ᴴ * (u.eval.1ᴴ * u.eval.1) * M₁.1.1 * (u.eval.1ᴴ * u.eval.1) * R₀ := by
          simp only [Matrix.mul_assoc]
      _ = R₀ᴴ * M₁.1.1 * R₀ := by rw [hu, Matrix.mul_one, Matrix.mul_one]
      _ = R₁ᴴ * (u.eval.1ᴴ * M.1.1 * u.eval.1) * R₁ := hm
      _ = R₁ᴴ * u.eval.1ᴴ * M.1.1 * (u.eval.1 * R₁) := by simp only [Matrix.mul_assoc]

/-! ## Supports -/

section
variable {Var : Type} {n : ℕ}

theorem liSupp_xMeas (v : Var) (q : Wire n) (fix : DynamicCircuit Var n) (S : Finset (Wire n))
    (hq : q ∈ S) (hf : fix.support ⊆ S) :
    (XMeasCircuit.xMeasUnloadWireDyn v q fix).support ⊆ S := by
  simp [XMeasCircuit.xMeasUnloadWireDyn, XMeasCircuit.remeasureIfDyn, QRegister.image_singleton,
    Finset.insert_subset_iff, Finset.union_subset_iff, Circuit.support_single, hq, hf]

/-- Wires of a bank: the address and every slot. -/
def liAvoid (b : Wire n) : Finset (Wire n) := Finset.univ.erase b

theorem liAvoid_mem {b q : Wire n} : q ∈ liAvoid b ↔ q ≠ b := by
  simp [liAvoid]

variable {w : ℕ} (A : Fin w → Wire n) (S : ℕ → Wire n) (b : Wire n) (hA : ∀ i, A i ≠ b)
  (hS : ∀ k, S k ≠ b)
include hA hS

theorem liSupp_rootC : (bankRootC A S).support ⊆ liAvoid b := by
  unfold bankRootC
  split_ifs <;> simp [Circuit.support_cnot, Circuit.support_single, Circuit.X,
    Finset.insert_subset_iff, liAvoid_mem, hA, hS]

theorem liSupp_rootUnC : (bankRootUnC A S).support ⊆ liAvoid b := by
  unfold bankRootUnC
  split_ifs <;> simp [Circuit.support_cnot, Circuit.support_single, Circuit.X,
    Finset.insert_subset_iff, liAvoid_mem, hA, hS]

theorem liSupp_splitsEnc : ∀ (r : ℕ) (l : List (ℕ × ℕ × ℕ)),
    (splitsEnc (Var := Var) A S r l).support ⊆ liAvoid b
  | _, [] => by simp [splitsEnc]
  | r, (p, d, _) :: t => by
    simp only [splitsEnc, DynamicCircuit.support_seq, Finset.union_subset_iff]
    refine ⟨?_, liSupp_splitsEnc (r + 2) t⟩
    unfold splitDyn
    split_ifs <;> simp [Circuit.support_cnot, Circuit.support_andCompute,
      Finset.insert_subset_iff, liAvoid_mem, hA, hS]

theorem liSupp_splitsDec (v : Var) : ∀ (r : ℕ) (l : List (ℕ × ℕ × ℕ)),
    (splitsDec v A S r l).support ⊆ liAvoid b
  | _, [] => by simp [splitsDec]
  | r, (p, d, _) :: t => by
    simp only [splitsDec, DynamicCircuit.support_seq, Finset.union_subset_iff]
    refine ⟨liSupp_splitsDec v (r + 2) t, ?_⟩
    unfold unsplitDyn
    split_ifs
    · simp only [DynamicCircuit.support_seq, DynamicCircuit.support_circuit, Circuit.support_seq,
        Circuit.support_cnot, Finset.union_subset_iff, Finset.insert_subset_iff,
        Finset.singleton_subset_iff, liAvoid_mem]
      refine ⟨⟨⟨hS _, hS _⟩, hS _, hS _⟩, liSupp_xMeas v _ _ _ (liAvoid_mem.2 (hS _)) ?_⟩
      simp [SelectSwapQROM.czCircuit, Circuit.support_cnot, Circuit.support_single, Circuit.H,
        Finset.insert_subset_iff, liAvoid_mem, hA, hS]
    · simp
    · simp

theorem liSupp_xorSlots (k : ℕ) : ∀ l : List ℕ, (xorSlotsC S k l).support ⊆ liAvoid b
  | [] => by simp [xorSlotsC]
  | s :: l => by
    simp only [xorSlotsC, Circuit.support_seq, Finset.union_subset_iff]
    refine ⟨?_, liSupp_xorSlots k l⟩
    split_ifs <;> simp [Circuit.support_cnot, Finset.insert_subset_iff, liAvoid_mem, hS]

theorem liSupp_xsEnc : ∀ (k : ℕ) (ls : List (List ℕ)), (xsEncC S k ls).support ⊆ liAvoid b
  | _, [] => by simp [xsEncC]
  | k, l :: ls => by
    simp only [xsEncC, Circuit.support_seq, Finset.union_subset_iff]
    exact ⟨liSupp_xorSlots A S b hA hS k l, liSupp_xsEnc (k + 1) ls⟩

theorem liSupp_xsDec : ∀ (k : ℕ) (ls : List (List ℕ)), (xsDecC S k ls).support ⊆ liAvoid b
  | _, [] => by simp [xsDecC]
  | k, l :: ls => by
    simp only [xsDecC, Circuit.support_seq, Finset.union_subset_iff]
    exact ⟨liSupp_xsDec (k + 1) ls, liSupp_xorSlots A S b hA hS k l⟩

omit hA in
theorem liSupp_encDyn_aux (B : ClassBank) (A' : Fin B.w → Wire n) (hA' : ∀ i, A' i ≠ b) :
    (B.encDyn (Var := Var) A' S).support ⊆ liAvoid b := by
  simp only [ClassBank.encDyn, DynamicCircuit.support_seq, DynamicCircuit.support_circuit,
    Finset.union_subset_iff]
  exact ⟨liSupp_rootC A' S b hA' hS, liSupp_splitsEnc A' S b hA' hS 2 B.splits,
    liSupp_xsEnc A' S b hA' hS B.nTree B.xs⟩

omit hA in
theorem liSupp_decDyn_aux (v : Var) (B : ClassBank) (A' : Fin B.w → Wire n)
    (hA' : ∀ i, A' i ≠ b) : (B.decDyn v A' S).support ⊆ liAvoid b := by
  simp only [ClassBank.decDyn, DynamicCircuit.support_seq, DynamicCircuit.support_circuit,
    Finset.union_subset_iff]
  exact ⟨liSupp_xsDec A' S b hA' hS B.nTree B.xs, liSupp_splitsDec A' S b hA' hS v 2 B.splits,
    liSupp_rootUnC A' S b hA' hS⟩

end

theorem liDisj_avoid {Var : Type} {n : ℕ} {d : DynamicCircuit Var n} (b : Wire n)
    (hd : d.support ⊆ liAvoid b) (c : Circuit 1) :
    Disjoint d.support (c.onRegister (QRegister.singleton b)).support := by
  refine Finset.disjoint_of_subset_right (Circuit.support_onRegister_subset _ _) ?_
  rw [Finset.disjoint_iff_ne]
  intro x hx y hy hxy
  rw [QRegister.image_singleton, Finset.mem_singleton] at hy
  subst hy hxy
  exact liAvoid_mem.1 (hd hx) rfl

end QC14.RouteA.Prep.Inner
