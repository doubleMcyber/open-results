/-
Copyright 2026 QC14 contributors. Licensed under the Apache License, Version 2.0.
-/
module

public import THC.AssemblyCG
public import QuantumSpecs.BlockEncoding.QubitizedWalk

/-!
# P5 T3(a): the qubitization walk operator of the accepted THC block encoding

FROZEN STATEMENTS (lead, 2026-11-26). Workers fill the proofs and the body of `walkProgCG` only.

`walkOperator U = (2 P - 1) U` and `walkAuxZeroProjector` are the definitions of the program's
statement-only spec `QuantumSpecs.BlockEncoding.QubitizedWalk` (copied from <project-source>
86ec570, sha256 f6a68d43...). For a self-inverse `(α, m)`-block encoding `U` of `A` and a vector
`x` with `P x = x` and `A x = E x`, the span of `x` and `U x` is invariant under `W`, and `W` has
eigenvalues `exp(± i arccos(E/α))` there (Low and Chuang 2019, Lemma 8; Babbush et al. 2018).
Instantiated with the accepted P4.10 encoding `uG`: eigenvectors of `thcHamiltonian thc` with
eigenvalue `E` give walk eigenphases `± arccos((E - c)/α)`, `c = offsetCS`, `α = alphaCS`.
One walk step (the accepted program, then the reflection on the block ancillas) is a program in
the spec's cost model with no `TOFF` and at most `stepTCG + 8 m` `T` gates.
-/

@[expose] public section

namespace QC14.CoreWalk

open QuantumComputation QuantumComputation.Specs Matrix Operator QProg
open QC14.AssemblyCG QC14.AssemblyC QC14.AssemblyG QC14.WeightsC
open scoped Matrix

variable {k m n : ℕ}

/-- The system embedding `sysA` of `IsQubitizedBlockEncodingUnitary`. -/
noncomputable abbrev sysEmbed (k m : ℕ) (A : Operator (2 ^ k)) : Operator (2 ^ (k + m)) :=
  (QRegister.block 0 k (by omega) : QRegister k (k + m)).embedMatrix A

/-- Candidate walk eigenvector `x - exp(-iθ) U x`. -/
noncomputable def walkEigvec (U : Unitary (2 ^ (k + m))) (x : Fin (2 ^ (k + m)) → ℂ) (θ : ℝ) :
    Fin (2 ^ (k + m)) → ℂ :=
  x - Complex.exp (-((θ : ℂ) * Complex.I)) • (U.1 *ᵥ x)

/-- The two-dimensional relations: `P U x = (E/α) x`, `W x = 2(E/α) x - U x`, `W (U x) = x`. -/
theorem walk_pair {α : ℝ} {A : Operator (2 ^ k)} {U : Unitary (2 ^ (k + m))}
    (hU : IsQubitizedBlockEncodingUnitary α A U) (x : Fin (2 ^ (k + m)) → ℂ) (E : ℝ)
    (hPx : walkAuxZeroProjector k m *ᵥ x = x) (hAx : sysEmbed k m A *ᵥ x = (E : ℂ) • x) :
    walkAuxZeroProjector k m *ᵥ (U.1 *ᵥ x) = ((E / α : ℝ) : ℂ) • x ∧
      (walkOperator U).1 *ᵥ x = (2 * ((E / α : ℝ) : ℂ)) • x - U.1 *ᵥ x ∧
      (walkOperator U).1 *ᵥ (U.1 *ᵥ x) = x := by
  have hblock : walkAuxZeroProjector k m * U.1 * walkAuxZeroProjector k m =
      (α : ℂ)⁻¹ • (walkAuxZeroProjector k m * sysEmbed k m A * walkAuxZeroProjector k m) :=
    hU.2.2
  have hp := congrArg (fun B : Operator (2 ^ (k + m)) ↦ B *ᵥ x) hblock
  have hpy : walkAuxZeroProjector k m *ᵥ (U.1 *ᵥ x) = ((E / α : ℝ) : ℂ) • x := by
    simp only [← Matrix.mulVec_mulVec, Matrix.smul_mulVec, hPx, hAx, Matrix.mulVec_smul,
      smul_smul] at hp
    simpa only [Complex.ofReal_div, div_eq_mul_inv, mul_comm (α : ℂ)⁻¹, Complex.ofReal_mul,
      Complex.ofReal_inv] using hp
  have huu : U.1 * U.1 = 1 := by
    calc
      U.1 * U.1 = U.1ᴴ * U.1 := by rw [hU.2.1]
      _ = 1 := U.2.1
  refine ⟨hpy, ?_, ?_⟩
  · rw [walkOperator_val, ← Matrix.mulVec_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec,
      Matrix.one_mulVec, hpy, smul_smul]
  · rw [walkOperator_val, ← Matrix.mulVec_mulVec, Matrix.mulVec_mulVec x U.1 U.1, huu,
      Matrix.one_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hPx]
    module

/-- `|E/α| ≤ 1` for a nonzero such `x`. -/
theorem walk_abs_le {α : ℝ} {A : Operator (2 ^ k)} {U : Unitary (2 ^ (k + m))}
    (hU : IsQubitizedBlockEncodingUnitary α A U) (x : Fin (2 ^ (k + m)) → ℂ) (E : ℝ)
    (hPx : walkAuxZeroProjector k m *ᵥ x = x) (hAx : sysEmbed k m A *ᵥ x = (E : ℂ) • x)
    (hx : x ≠ 0) : |E / α| ≤ 1 := by
  classical
  let c := E / α
  let y := U.1 *ᵥ x
  have hp : walkAuxZeroProjector k m *ᵥ y = (c : ℂ) • x := (walk_pair hU x E hPx hAx).1
  have hbound : ∑ i, Complex.normSq (((c : ℂ) • x) i) ≤ ∑ i, Complex.normSq (x i) := by
    rw [← hp, ← sum_normSq_unitary_mulVec U x]
    apply Finset.sum_le_sum
    intro i _
    unfold walkAuxZeroProjector
    rw [QRegister.basisOutcomeProjector_mulVec]
    split_ifs
    · exact le_rfl
    · simpa only [Complex.normSq_zero] using Complex.normSq_nonneg (y i)
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
    by_contra! h
    exact hx (funext h)
  have hpos : 0 < ∑ j, Complex.normSq (x j) := Finset.sum_pos'
    (fun j _ ↦ Complex.normSq_nonneg _) ⟨i, Finset.mem_univ _, Complex.normSq_pos.mpr hi⟩
  simp only [Pi.smul_apply, smul_eq_mul, Complex.normSq_mul, Complex.normSq_ofReal,
    ← Finset.mul_sum] at hbound
  have hsq : c * c ≤ 1 := (le_of_mul_le_mul_right
    (hbound.trans_eq (one_mul _).symm) hpos)
  change |c| ≤ 1
  exact (sq_le_one_iff_abs_le_one c).mp (by simpa only [pow_two] using hsq)

/-- Qubitization: `W v = exp(iθ) v` for `θ = ± arccos(E/α)` and `v = walkEigvec U x θ`. -/
theorem walk_eigen {α : ℝ} {A : Operator (2 ^ k)} {U : Unitary (2 ^ (k + m))}
    (hU : IsQubitizedBlockEncodingUnitary α A U) (x : Fin (2 ^ (k + m)) → ℂ) (E : ℝ)
    (hPx : walkAuxZeroProjector k m *ᵥ x = x) (hAx : sysEmbed k m A *ᵥ x = (E : ℂ) • x)
    (hle : |E / α| ≤ 1) (s : ℝ) (hs : s = 1 ∨ s = -1) :
    (walkOperator U).1 *ᵥ walkEigvec U x (s * Real.arccos (E / α)) =
      Complex.exp (((s * Real.arccos (E / α) : ℝ) : ℂ) * Complex.I) •
        walkEigvec U x (s * Real.arccos (E / α)) := by
  let θ := s * Real.arccos (E / α)
  let z := Complex.exp ((θ : ℂ) * Complex.I)
  let w := Complex.exp (-((θ : ℂ) * Complex.I))
  have hc : Real.cos θ = E / α := by
    rcases hs with rfl | rfl <;> simpa [θ] using
      (Real.cos_arccos (abs_le.mp hle).1 (abs_le.mp hle).2)
  have hsum : z + w = 2 * ((E / α : ℝ) : ℂ) := by
    rw [← hc, Complex.ofReal_cos]
    dsimp only [z, w, Complex.cos]
    rw [neg_mul]
    ring
  have hprod : z * w = 1 := by
    simp only [z, w, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  obtain ⟨_, hWx, hWy⟩ := walk_pair hU x E hPx hAx
  change (walkOperator U).1 *ᵥ (x - w • (U.1 *ᵥ x)) = z • (x - w • (U.1 *ᵥ x))
  rw [Matrix.mulVec_sub, Matrix.mulVec_smul, hWx, hWy, smul_sub, smul_smul, hprod,
    one_smul, ← hsum, add_smul]
  abel

/-- The eigenvectors are nonzero when `|E/α| < 1` (`P v = (1 - exp(-iθ) cos θ) x ≠ 0`). -/
theorem walkEigvec_ne_zero {α : ℝ} {A : Operator (2 ^ k)} {U : Unitary (2 ^ (k + m))}
    (hU : IsQubitizedBlockEncodingUnitary α A U) (x : Fin (2 ^ (k + m)) → ℂ) (E : ℝ)
    (hPx : walkAuxZeroProjector k m *ᵥ x = x) (hAx : sysEmbed k m A *ᵥ x = (E : ℂ) • x)
    (hx : x ≠ 0) (hlt : |E / α| < 1) (s : ℝ) (hs : s = 1 ∨ s = -1) :
    walkEigvec U x (s * Real.arccos (E / α)) ≠ 0 := by
  let θ := s * Real.arccos (E / α)
  let w := Complex.exp (-((θ : ℂ) * Complex.I))
  let c : ℂ := ((E / α : ℝ) : ℂ)
  have hw : ‖w‖ = 1 := by
    simpa only [w, ← neg_mul, ← Complex.ofReal_neg] using
      (Complex.norm_exp_ofReal_mul_I (-θ))
  have hc : ‖w * c‖ < 1 := by
    simpa only [norm_mul, hw, one_mul, c, Complex.norm_real, Real.norm_eq_abs] using hlt
  have hsc : (1 : ℂ) - w * c ≠ 0 := by
    intro h
    rw [← sub_eq_zero.mp h, norm_one] at hc
    exact lt_irrefl _ hc
  intro hv
  change x - w • (U.1 *ᵥ x) = 0 at hv
  have hp := congrArg (fun v ↦ walkAuxZeroProjector k m *ᵥ v) hv
  have hpy : walkAuxZeroProjector k m *ᵥ (U.1 *ᵥ x) = c • x := (walk_pair hU x E hPx hAx).1
  simp only [Matrix.mulVec_sub, Matrix.mulVec_smul, hPx, hpy, smul_smul, Matrix.mulVec_zero] at hp
  exact (smul_ne_zero hsc hx) (by simpa only [sub_smul, one_smul] using hp)

/-- The accepted P4.10 encoding: an eigenvector of `thcHamiltonian thc` with eigenvalue `E`
(on the system wires, block ancillas in `|0⟩`) gives walk eigenphases `± arccos((E - c)/α)`. -/
theorem thc_walk_eigen {N M : ℕ} (thc : THCFactorization N M) (aleph beth : ℕ) (lamMax : ℝ)
    (hround : thc.IsRounded aleph beth lamMax)
    (x : Fin (2 ^ (2 * N + blockAncC N M aleph)) → ℂ) (E : ℝ)
    (hPx : walkAuxZeroProjector (2 * N) (blockAncC N M aleph) *ᵥ x = x)
    (hAx : sysEmbed (2 * N) (blockAncC N M aleph) (thcHamiltonian thc) *ᵥ x = (E : ℂ) • x)
    (hx : x ≠ 0) (s : ℝ) (hs : s = 1 ∨ s = -1) :
    |(E - offsetCS thc aleph beth lamMax) / alphaCS thc aleph beth lamMax| ≤ 1 ∧
      (walkOperator (uG thc aleph beth lamMax)).1 *ᵥ
          walkEigvec (uG thc aleph beth lamMax) x
            (s * Real.arccos ((E - offsetCS thc aleph beth lamMax) /
              alphaCS thc aleph beth lamMax)) =
        Complex.exp (((s * Real.arccos ((E - offsetCS thc aleph beth lamMax) /
            alphaCS thc aleph beth lamMax) : ℝ) : ℂ) * Complex.I) •
          walkEigvec (uG thc aleph beth lamMax) x
            (s * Real.arccos ((E - offsetCS thc aleph beth lamMax) /
              alphaCS thc aleph beth lamMax)) := by
  let c := offsetCS thc aleph beth lamMax
  let r := (QRegister.block 0 (2 * N) (by omega) :
    QRegister (2 * N) (2 * N + blockAncC N M aleph))
  have hshift : sysEmbed (2 * N) (blockAncC N M aleph)
      (thcHamiltonian thc - (c : ℂ) • 1) *ᵥ x = ((E - c : ℝ) : ℂ) • x := by
    change r.embedMatrix (thcHamiltonian thc - (c : ℂ) • 1) *ᵥ x = _
    have he := r.embedMatrix_add (thcHamiltonian thc - (c : ℂ) • 1) ((c : ℂ) • 1)
    rw [sub_add_cancel, QRegister.embedMatrix_smul, QRegister.embedMatrix_one] at he
    rw [show r.embedMatrix (thcHamiltonian thc - (c : ℂ) • 1) =
      r.embedMatrix (thcHamiltonian thc) - (c : ℂ) • 1 from eq_sub_of_add_eq he.symm,
      Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Complex.ofReal_sub, sub_smul]
    change sysEmbed (2 * N) (blockAncC N M aleph) (thcHamiltonian thc) *ᵥ x - _ = _
    rw [hAx]
  have hU := block_G thc hround
  have hle := walk_abs_le hU x (E - c) hPx hshift hx
  exact ⟨hle, walk_eigen hU x (E - c) hPx hshift hle s hs⟩

open QuantumComputation.Specs.ArcsinImpl
open QC14.Catalytic QC14.GivensPlane QC14.RowProgram QC14.PairProgramQ
open QC14.AssemblyP QC14.AssemblyW

/-- Separate the low auxiliary bit from the remaining equality controls. The chain
uses one clean seed and one clean target per control. -/
def reflectionWires {b : ℕ} (r w : QRegister (b + 1) n) (hd : r.DisjointWires w) :
    SelectPauliImpl.Wires b 1 n where
  sw _ := r 0
  xw i := r i.succ
  aw i := w i
  sw_inj := fun _ _ _ ↦ Subsingleton.elim _ _
  xw_inj := fun _ _ h ↦ Fin.succ_injective _ (r.wires.injective h)
  aw_inj := w.wires.injective
  sx _ i h := Fin.succ_ne_zero i (r.wires.injective h).symm
  sa _ j := QRegister.disjoint_iff.mp hd 0 j
  xa i j := QRegister.disjoint_iff.mp hd i.succ j

def minusId (q : Wire n) : Circuit n :=
  .seq (.X q) (.seq (.Z q) (.seq (.X q) (.Z q)))

theorem minusId_ket (q : Wire n) (β : BitAssignment n) :
    (minusId q).eval.1 *ᵥ ket β = (-1 : ℂ) • ket β := by
  simp only [minusId, SelectPauliSteps.eval_seq_mulVec, SelectPauliSteps.ket_X,
    SelectPauliSteps.ket_Z, Matrix.mulVec_smul, Function.update_self, Function.update_idem,
    add_assoc, SelectPauliSteps.one_add_one_zmod2, add_zero, Function.update_eq_self, smul_smul]
  rcases SelectPauliSteps.bit_cases (β q) with h | h <;>
    simp [SelectPauliSteps.bitSign, h, SelectPauliSteps.one_add_one_zmod2]

/-- Match zero on the upper bits. On a match apply signed Z to the low bit.
Only the all-zero word acquires a minus sign, which the final global sign reverses. -/
def reflectionSucc {b : ℕ} (r w : QRegister (b + 1) n) (hd : r.DisjointWires w) :
    Circuit n :=
  .seq ((reflectionWires r w hd).term (fun _ ↦ 0) true (fun _ ↦ .Z)) (minusId (r 0))

open Classical in
noncomputable def reflectionCircuit : {m : ℕ} → QRegister m n → QRegister m n → Circuit n
  | 0, _, _ => .identity
  | _ + 1, r, w => if hd : r.DisjointWires w then reflectionSucc r w hd else .identity

theorem reflectionSucc_ket {b : ℕ} (r w : QRegister (b + 1) n) (hd : r.DisjointWires w)
    (β : BitAssignment n) (hw : localIdx w β = 0) :
    (reflectionSucc r w hd).eval.1 *ᵥ ket β =
      (if localIdx r β = 0 then (1 : ℂ) else -1) • ket β := by
  classical
  let W := reflectionWires r w hd
  have hclean : ∀ j, β (W.aw j) = 0 := TableLookupSteps.eq_zero_of_localIdx_eq_zero w β hw
  have hz : localIdx r β = 0 ↔ β (r 0) = 0 ∧ ∀ i : Fin b, β (r i.succ) = 0 := by
    constructor
    · intro h
      have hall := TableLookupSteps.eq_zero_of_localIdx_eq_zero r β h
      exact ⟨hall 0, fun i ↦ hall i.succ⟩
    · rintro ⟨h0, hs⟩
      exact localIdx_eq_zero_of_forall _ _ (Fin.cases h0 hs)
  have hf : W.aval (fun _ ↦ 0) β b = 1 ↔ ∀ i : Fin b, β (r i.succ) = 0 := by
    constructor
    · intro h i
      exact ((W.aval_eq_one_iff _ β b le_rfl).mp h) i i.isLt
    · intro h
      exact (W.aval_eq_one_iff _ β b le_rfl).mpr fun i _ ↦ h i
  change (Circuit.seq (W.term (fun _ ↦ 0) true (fun _ ↦ .Z)) (minusId (r 0))).eval.1 *ᵥ _ = _
  rw [SelectPauliSteps.eval_seq_mulVec]
  by_cases htail : ∀ i : Fin b, β (r i.succ) = 0
  · have hterm := W.term_ket_one (fun _ ↦ 0) true (fun _ ↦ .Z) β hclean (hf.mpr htail)
    have hadd : W.sysAdd (fun _ ↦ .Z) = 0 := by
      simp [SelectPauliImpl.Wires.sysAdd, SelectPauliImpl.pf]
    rw [hadd, add_zero, ← Fin.prod_univ_def, Fin.prod_univ_one] at hterm
    rw [hterm, Matrix.mulVec_smul, minusId_ket, smul_smul]
    change ((SelectPauliSteps.bitSign (β (r 0)) * (-1)) * (-1)) • ket β = _
    by_cases h0 : β (r 0) = 0 <;> simp [SelectPauliSteps.bitSign, hz, htail, h0]
  · have hflag : W.aval (fun _ ↦ 0) β b = 0 :=
      (W.aval_zero_or_one (fun _ ↦ 0) β b).resolve_right (fun h ↦ htail (hf.mp h))
    rw [W.term_ket_zero (fun _ ↦ 0) true (fun _ ↦ .Z) β hclean hflag, minusId_ket,
      if_neg (fun h ↦ htail (hz.mp h).2)]

theorem reflectionCircuit_ket (r w : QRegister m n) (hd : r.DisjointWires w)
    (β : BitAssignment n) (hw : localIdx w β = 0) :
    (reflectionCircuit r w).eval.1 *ᵥ ket β =
      (if localIdx r β = 0 then (1 : ℂ) else -1) • ket β := by
  classical
  cases m with
  | zero =>
    have hz : localIdx r β = 0 := localIdx_eq_zero_of_forall _ _ (fun i ↦ Fin.elim0 i)
    rw [if_pos hz, one_smul]
    exact Matrix.one_mulVec _
  | succ b =>
    simpa only [reflectionCircuit, dif_pos hd] using reflectionSucc_ket r w hd β hw

theorem reflectionCircuit_count (r w : QRegister m n) :
    (reflectionCircuit r w).count PrimitiveGate.TOFF = 0 ∧
      (reflectionCircuit r w).count PrimitiveGate.T ≤ 8 * m := by
  classical
  cases m with
  | zero => exact ⟨rfl, Nat.le_refl 0⟩
  | succ b =>
    by_cases hd : r.DisjointWires w
    · have hc := (reflectionWires r w hd).count_term (fun _ ↦ 0) true (fun _ ↦ .Z)
      have ho : (minusId (r 0)).count PrimitiveGate.TOFF = 0 := rfl
      have ht : (minusId (r 0)).count PrimitiveGate.T = 0 := rfl
      simp only [reflectionCircuit, dif_pos hd, reflectionSucc, Circuit.count_seq, ht, ho, add_zero]
      exact ⟨hc.2, by omega⟩
    · simp [reflectionCircuit, hd, Circuit.count_identity]

theorem embeddedReflection_ket (r : QRegister (k + m) n) (β : BitAssignment n) :
    (r.embedUnitary (walkReflection k m)).1 *ᵥ ket β =
      (if localIdx (r.slice k m le_rfl) β = 0 then (1 : ℂ) else -1) • ket β := by
  have hP : r.embedMatrix (walkAuxZeroProjector k m) =
      (r.slice k m le_rfl).basisOutcomeProjector 0 :=
    (QRegister.embedMatrix_compose r (QRegister.block k m le_rfl) (compProj 0)).symm
  have hsub (A B : Operator (2 ^ (k + m))) :
      r.embedMatrix (A - B) = r.embedMatrix A - r.embedMatrix B := by
    rw [sub_eq_add_neg, ← neg_one_smul ℂ B, r.embedMatrix_add, r.embedMatrix_smul,
      neg_one_smul, ← sub_eq_add_neg]
  change r.embedMatrix ((2 : ℂ) • walkAuxZeroProjector k m - 1) *ᵥ ket β = _
  rw [hsub, r.embedMatrix_smul, r.embedMatrix_one, hP, Matrix.sub_mulVec, Matrix.smul_mulVec,
    Matrix.one_mulVec, SelectPauliSteps.basisOutcomeProjector_mulVec_ket]
  split_ifs <;> simp <;> module

/-- One walk step: `progCG` on the first `scratchCG` scratch wires, then the reflection
`2 |0⟩⟨0| - 1` on the block ancillas, using the last `blockAncC` scratch wires (the worker
defines the body). -/
noncomputable def walkProgCG {Var : Type} (v : Var) {N M : ℕ} (thc : THCFactorization N M)
    (aleph beth : ℕ) (lam : ℝ) (rActive : QRegister (2 * N + blockAncC N M aleph) n)
    (rScratch : QRegister (scratchCG N M aleph beth + blockAncC N M aleph) n)
    (rCat : QRegister beth n) : DynamicCircuit Var n :=
  .seq (progCG v thc aleph beth lam rActive
    (rScratch.slice 0 (scratchCG N M aleph beth) (by omega)) rCat)
    (.circuit (reflectionCircuit (rActive.slice (2 * N) (blockAncC N M aleph) le_rfl)
      (rScratch.slice (scratchCG N M aleph beth) (blockAncC N M aleph) le_rfl)))

theorem subsetPlacement {j a a' b : ℕ} {d : QRegister j n} {r : QRegister a n}
    {part : QRegister a' n} {c : QRegister b n} {hsc : r.DisjointWires c}
    (hd : d.DisjointWires (r.concat c hsc)) (hw : ∀ i, ∃ j, part i = r j)
    (hs : part.DisjointWires c) : d.DisjointWires (part.concat c hs) := by
  obtain ⟨hdc, hdr⟩ := disjoint_cat d r c hsc hd
  apply QRegister.disjoint_iff.mpr
  intro i j
  induction j using Fin.addCases with
  | left a =>
    obtain ⟨q, hq⟩ := hw a
    rw [QRegister.concat_apply_left, hq]
    exact hdr.ne i q
  | right b =>
    rw [QRegister.concat_apply_right]
    exact hdc.ne i b

theorem catKet_retype {Var : Type} [DecidableEq Var] {a a' j b : ℕ} (e : a = a')
    {d : QRegister j n} {r : QRegister a n} {c : QRegister b n}
    {hs : r.DisjointWires c} {hs' : (pwRe e r).DisjointWires c}
    {P : QProg Var (2 ^ n)} {U : Unitary (2 ^ j)}
    (h : CatKet d (pwRe e r) c hs' P U) : CatKet d r c hs P U := by
  subst a'
  exact h

open QC14.AliasProgram QC14.PairBlock QC14.PairPrep QC14.SpatialAlias QC14.PairProgramCG

/-- The composable ket witness underlying the fallback branch of the accepted encoding. -/
theorem fallbackKet {Var : Type} [DecidableEq Var] [NeZero (2 ^ n)] (v : Var) {N M : ℕ}
    (thc : THCFactorization N M) (a b : ℕ) (lam : ℝ) (hf : ¬ (N ≠ 0 ∧ 2 ≤ b))
    (d : QRegister (2 * N + blockAncC N M a) n) (r : QRegister (scratchG N M a b) n)
    (c : QRegister b n) (hs : r.DisjointWires c) (hd : d.DisjointWires (r.concat c hs)) :
    CatKet d r c hs (progP v thc a b lam d r c).compile (uG thc a b lam) := by
  classical
  by_cases hN : N = 0
  · have hn : ¬ (N ≠ 0 ∧ ∃ h : r.DisjointWires c, d.DisjointWires (r.concat c h)) :=
      fun h ↦ h.1 hN
    simp only [progP, dif_neg hn, uG, dif_neg hf, uC, dif_pos hN]
    exact catKet_circuit_ket d r c hs Circuit.identity 1 (fun β _ ↦ by simp)
  haveI : NeZero N := ⟨hN⟩
  have hb : ¬ 2 ≤ b := fun h ↦ hf ⟨hN, h⟩
  have hg : N ≠ 0 ∧ ∃ h : r.DisjointWires c, d.DisjointWires (r.concat c h) :=
    ⟨hN, hs, hd⟩
  simp only [progP, dif_pos hg, if_neg hb, progG, uG, dif_neg hf, uC, dif_neg hN]
  let A := r.slice 0 (ancP N M a) (scratchG_anc N M a b)
  let K := r.slice (ancP N M a) (2 * b) (scratchG_kick N M a b)
  have hAK : A.DisjointWires K := QRegister.slice_disjoint_of_le r 0 (ancP N M a)
    (ancP N M a) (2 * b) (scratchG_anc N M a b) (scratchG_kick N M a b) (by omega)
  have hw : ∀ i, ∃ j, A.concat K hAK i = r j :=
    pqConcat_wires (pqSlice_wires _ _ _ _) (pqSlice_wires _ _ _ _)
  have hsc := pqDisj_sub hw hs
  have hdisj := subsetPlacement hd hw hsc
  obtain ⟨S, hS, hcat⟩ := pair_catKetA (Var := Var) v b thc (cData thc a b lam) a d A K c
    (fun i j ↦ (disjoint_cat d r c hs hd).2.ne i _) (QRegister.disjoint_comm.mp
      (disjoint_cat d r c hs hd).1) hAK hsc hdisj
  obtain rfl : S = pairSelU (cData thc a b lam) b := Subtype.ext hS
  exact pqCatKet_sub hw hcat

theorem encodingKet {Var : Type} [DecidableEq Var] [NeZero (2 ^ n)] (v : Var) {N M : ℕ}
    (thc : THCFactorization N M) (a b : ℕ) (lam : ℝ)
    (d : QRegister (2 * N + blockAncC N M a) n) (r : QRegister (scratchCG N M a b) n)
    (c : QRegister b n) (hs : r.DisjointWires c) (hd : d.DisjointWires (r.concat c hs)) :
    CatKet d r c hs (progCG v thc a b lam d r c).compile (uG thc a b lam) := by
  classical
  unfold progCG
  by_cases hb : N ≠ 0 ∧ 2 ≤ b
  · haveI : NeZero N := ⟨hb.1⟩
    have hs' := pwRe_disj (cgFast_eq hb) r c hs
    have hd' := pwRe_disj2 (cgFast_eq hb) d r c hs hd hs'
    rw [dif_pos hb, dif_pos hs', dif_pos hd']
    obtain ⟨S, hS, hcat⟩ := pair_catKetCG (Var := Var) v b hb.2 thc (cData thc a b lam) a
      (pqBIC_pos hb.1) d (pwRe (cgFast_eq hb) r) c hs' hd'
    obtain rfl : S = pairSelU (cData thc a b lam) b := Subtype.ext hS
    rw [uG, dif_pos hb]
    exact catKet_retype (cgFast_eq hb) hcat
  · have hs' := pwRe_disj (cgFallback_eq hb) r c hs
    have hd' := pwRe_disj2 (cgFallback_eq hb) d r c hs hd hs'
    rw [dif_neg hb]
    exact catKet_retype (cgFallback_eq hb)
      (fallbackKet v thc a b lam hb d (pwRe (cgFallback_eq hb) r) c hs' hd')

theorem walk_realizes_CG {Var : Type} [DecidableEq Var] (v : Var) {N M : ℕ}
    (thc : THCFactorization N M) (aleph beth : ℕ) (lam : ℝ)
    (rActive : QRegister (2 * N + blockAncC N M aleph) n)
    (rScratch : QRegister (scratchCG N M aleph beth + blockAncC N M aleph) n)
    (rCat : QRegister beth n)
    (hsc : rScratch.DisjointWires rCat) (hdisj : rActive.DisjointWires (rScratch.concat rCat hsc)) :
    RealizesCatalyticSubroutine rActive rScratch rCat hsc hdisj
      (walkOperator (uG thc aleph beth lam))
      (walkProgCG v thc aleph beth lam rActive rScratch rCat).compile := by
  haveI : NeZero (2 ^ n) := ⟨by positivity⟩
  let a := scratchCG N M aleph beth
  let m := blockAncC N M aleph
  let r := rScratch.slice 0 a (by dsimp [a]; omega)
  let w := rScratch.slice a m le_rfl
  let aux := rActive.slice (2 * N) m le_rfl
  have h0 : ∀ i, ∃ j, r i = rScratch j := pqSlice_wires _ _ _ _
  have hr := pqDisj_sub h0 hsc
  have he := encodingKet v thc aleph beth lam rActive r rCat hr (subsetPlacement hdisj h0 hr)
  have haux : aux.DisjointWires w :=
    ((disjoint_cat rActive rScratch rCat hsc hdisj).2.compose_left _).compose_right _
  refine CatKet.catalytic ?_ hdisj
  unfold walkProgCG walkOperator
  rw [DynamicCircuit.compile_seq]
  refine CatKet.seq hdisj (pqCatKet_sub h0 he) ?_
  apply catKet_circuit_ket
  intro β hβ
  have hw : localIdx w β = 0 := QC14.localIdx_slice_zero rScratch a m le_rfl β hβ
  exact (reflectionCircuit_ket aux w haux β hw).trans (embeddedReflection_ket rActive β).symm

theorem walk_count_CG {Var : Type} (v : Var) {N M : ℕ} (thc : THCFactorization N M)
    (aleph beth : ℕ) (lam : ℝ) (rActive : QRegister (2 * N + blockAncC N M aleph) n)
    (rScratch : QRegister (scratchCG N M aleph beth + blockAncC N M aleph) n)
    (rCat : QRegister beth n) :
    (walkProgCG v thc aleph beth lam rActive rScratch rCat).count PrimitiveGate.TOFF = 0 ∧
      (walkProgCG v thc aleph beth lam rActive rScratch rCat).count PrimitiveGate.T ≤
        stepTCG N M aleph beth + 8 * blockAncC N M aleph := by
  have hcg := count_CG v thc aleph beth lam rActive
    (rScratch.slice 0 (scratchCG N M aleph beth) (by omega)) rCat
  have hr := reflectionCircuit_count (rActive.slice (2 * N) (blockAncC N M aleph) le_rfl)
    (rScratch.slice (scratchCG N M aleph beth) (blockAncC N M aleph) le_rfl)
  simp only [walkProgCG, DynamicCircuit.count]
  exact ⟨by rw [hcg.1, hr.1], Nat.add_le_add hcg.2 hr.2⟩

end QC14.CoreWalk
