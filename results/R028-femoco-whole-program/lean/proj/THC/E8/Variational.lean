/-
Copyright 2026 Google LLC (DeepMind lean-discoveries); adaptations 2026 doubleMcyber.
Licensed under the Apache License, Version 2.0.
-/
module

public import Mathlib.Analysis.Matrix.Spectrum
public import QuantumComputation.Maths.LinearAlgebra
public import QuantumComputationSpecs.Primitives.THCFactorization

/-!
# Variational bridge, Hermiticity and sector commutation of `thcHamiltonian` (QC14 P8, E8)

Generic in `N` and `M`. Copied from DeepMind's P450 proof with the namespace changed.
-/

@[expose] public section

namespace QC14.E8

open Matrix Operator QuantumComputation.Specs
open scoped Matrix

local instance (priority := 100000) instNeZeroTwoPowE8V (k : ℕ) : NeZero (2 ^ k) :=
  ⟨Nat.pos_iff_ne_zero.mp (Nat.two_pow_pos k)⟩

-- Adapted from DeepMind lean-discoveries a88de8f, TightGapDeep63Base.lean lines 72 to 392 (Apache 2.0)
lemma star_dotProduct_self_eq_sum_normSq {d : ℕ} (v : Fin d → ℂ) :
    star v ⬝ᵥ v = ((∑ i : Fin d, Complex.normSq (v i) : ℝ) : ℂ) := by
  simp only [dotProduct, Pi.star_apply, RCLike.star_def, ← Complex.normSq_eq_conj_mul_self,
    Complex.ofReal_sum]

/-- Variational Rayleigh–Ritz principle on an invariant projector subspace:
if `H` and `P` are commuting Hermitian matrices with `P² = P`, and `ψ` is a unit vector in the
`+1` eigenspace of `P` with Rayleigh quotient at most `E_var`, then `H` has an actual unit
eigenvector `φ₀` in the `+1` eigenspace of `P` with eigenvalue `E₀ ≤ E_var`. -/
theorem exists_eigen_of_variational {d : ℕ} {H P : Operator d} {E_var : ℝ} {ψ : Fin d → ℂ}
    (hH : H.IsHermitian) (hP : P.IsHermitian) (hP2 : P * P = P) (hHP : H * P = P * H)
    (hψP : P *ᵥ ψ = ψ) (hψ1 : ∑ i, Complex.normSq (ψ i) = 1)
    (hvar : (star ψ ⬝ᵥ (H *ᵥ ψ)).re ≤ E_var) :
    ∃ (E₀ : ℝ) (φ₀ : Fin d → ℂ),
      H *ᵥ φ₀ = (E₀ : ℂ) • φ₀ ∧ P *ᵥ φ₀ = φ₀ ∧ φ₀ ≠ 0 ∧
        ∑ i, Complex.normSq (φ₀ i) = 1 ∧ E₀ ≤ E_var := by
  let C : ℝ := E_var + 1
  let B : Operator d := P * (H - (C : ℂ) • 1) * P
  have hB : B.IsHermitian := by
    change Bᴴ = B
    simp only [B, conjTranspose_mul, conjTranspose_sub, conjTranspose_smul, conjTranspose_one,
      hH.eq, hP.eq, RCLike.star_def, Complex.conj_ofReal, Matrix.mul_assoc]
  have hP_dot (v : Fin d → ℂ) : star ψ ⬝ᵥ (P *ᵥ v) = star ψ ⬝ᵥ v := by
    rw [dotProduct_mulVec, ← hP.eq, ← Matrix.star_mulVec, hψP]
  have hBψ : B *ᵥ ψ = P *ᵥ (H *ᵥ ψ - (C : ℂ) • ψ) := by
    simp only [B, Matrix.mul_assoc, ← mulVec_mulVec, hψP, sub_mulVec, smul_mulVec, one_mulVec]
  have hBre : (star ψ ⬝ᵥ (B *ᵥ ψ)).re ≤ -1 := by
    rw [hBψ, hP_dot, dotProduct_sub, dotProduct_smul, star_dotProduct_self_eq_sum_normSq, hψ1]
    simp only [C, smul_eq_mul, Complex.ofReal_one, mul_one, Complex.sub_re, Complex.ofReal_re]
    linarith
  let U : 𝐔[Fin d] := hB.eigenvectorUnitary
  let w : Fin d → ℂ := (star U : 𝐔[Fin d]).1 *ᵥ ψ
  have hw_norm : ∑ j : Fin d, Complex.normSq (w j) = 1 :=
    (sum_normSq_unitary_mulVec (star U) ψ).trans hψ1
  have hB_spec :
      (star ψ ⬝ᵥ (B *ᵥ ψ)).re = ∑ j : Fin d, hB.eigenvalues j * Complex.normSq (w j) := by
    have hspec := hB.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at hspec
    change B = U.1 * diagonal (RCLike.ofReal ∘ hB.eigenvalues) * (star U : 𝐔[Fin d]).1 at hspec
    have hBw : B *ᵥ ψ = U.1 *ᵥ (diagonal (RCLike.ofReal ∘ hB.eigenvalues) *ᵥ w) := by
      conv_lhs => rw [hspec]
      simp only [Matrix.mul_assoc, ← mulVec_mulVec, w]
    have hUstar : star w = star ψ ᵥ* U.1 := by
      have h1 : (star U : 𝐔[Fin d]).1 = U.1ᴴ := Matrix.star_eq_conjTranspose U.1
      calc
        star w = star (U.1ᴴ *ᵥ ψ) := by rw [← h1]
        _ = star ψ ᵥ* (U.1ᴴ)ᴴ := Matrix.star_mulVec _ _
        _ = star ψ ᵥ* U.1 := by rw [conjTranspose_conjTranspose]
    rw [hBw, dotProduct_mulVec, ← hUstar]
    have hdiag :
        star w ⬝ᵥ (diagonal (RCLike.ofReal ∘ hB.eigenvalues) *ᵥ w) =
          ∑ j : Fin d, ((hB.eigenvalues j * Complex.normSq (w j) : ℝ) : ℂ) := by
      simp only [dotProduct, mulVec_diagonal, Pi.star_apply, RCLike.star_def, Function.comp_apply,
        RCLike.ofReal_eq_complex_ofReal]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← mul_assoc, mul_comm (starRingEnd ℂ (w j)), mul_assoc,
        ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_mul]
    rw [hdiag, ← Complex.ofReal_sum, Complex.ofReal_re]
  have hex : ∃ j₀ : Fin d, hB.eigenvalues j₀ ≤ -1 := by
    by_contra! hgt
    have hj_nonneg : ∀ j : Fin d, 0 ≤ Complex.normSq (w j) := fun j ↦ Complex.normSq_nonneg _
    have hex_pos : ∃ j₁ : Fin d, 0 < Complex.normSq (w j₁) := by
      by_contra! hall0
      have h0 : ∑ j : Fin d, Complex.normSq (w j) = 0 :=
        Finset.sum_eq_zero fun j _ ↦ le_antisymm (hall0 j) (hj_nonneg j)
      linarith
    obtain ⟨j₁, hj₁⟩ := hex_pos
    have hlt :
        ∑ j : Fin d, (-1 : ℝ) * Complex.normSq (w j) <
          ∑ j : Fin d, hB.eigenvalues j * Complex.normSq (w j) := by
      refine Finset.sum_lt_sum (fun j _ ↦ ?_) ⟨j₁, Finset.mem_univ j₁, ?_⟩
      · exact mul_le_mul_of_nonneg_right (hgt j).le (hj_nonneg j)
      · exact mul_lt_mul_of_pos_right (hgt j₁) hj₁
    rw [← Finset.mul_sum, hw_norm, mul_one, ← hB_spec] at hlt
    linarith
  obtain ⟨j₀, hj₀⟩ := hex
  let μ₀ : ℝ := hB.eigenvalues j₀
  let φ₀ : Fin d → ℂ := ⇑(hB.eigenvectorBasis j₀)
  have hPB_left : P * B = B := by simp only [B, ← Matrix.mul_assoc, hP2]
  have hBφ : B *ᵥ φ₀ = (μ₀ : ℂ) • φ₀ := by
    have h := hB.mulVec_eigenvectorBasis j₀
    ext i
    simpa [μ₀, φ₀, Complex.real_smul] using congrFun h i
  have hPφ : P *ᵥ φ₀ = φ₀ := by
    have hμ_ne : (μ₀ : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (by change hB.eigenvalues j₀ ≠ 0; linarith)
    have h1 : (μ₀ : ℂ) • (P *ᵥ φ₀) = (μ₀ : ℂ) • φ₀ := by
      rw [← mulVec_smul, ← hBφ, mulVec_mulVec, hPB_left, hBφ]
    calc
      P *ᵥ φ₀ = (μ₀ : ℂ)⁻¹ • ((μ₀ : ℂ) • (P *ᵥ φ₀)) := (inv_smul_smul₀ hμ_ne _).symm
      _ = (μ₀ : ℂ)⁻¹ • ((μ₀ : ℂ) • φ₀) := by rw [h1]
      _ = φ₀ := inv_smul_smul₀ hμ_ne _
  refine ⟨μ₀ + C, φ₀, ?_, hPφ, ?_, ?_, ?_⟩
  · have hPB_eq : B = (H - (C : ℂ) • 1) * P := by
      calc
        B = (P * H - P * ((C : ℂ) • 1)) * P := by simp [B, mul_sub]
        _ = (H * P - (C : ℂ) • P) * P := by rw [← hHP, mul_smul_comm, mul_one]
        _ = (H - (C : ℂ) • 1) * (P * P) := by
          simp only [sub_mul, Matrix.mul_assoc, smul_mul_assoc, one_mul]
        _ = (H - (C : ℂ) • 1) * P := by rw [hP2]
    have hBφ2 : B *ᵥ φ₀ = H *ᵥ φ₀ - (C : ℂ) • φ₀ := by
      rw [hPB_eq, ← mulVec_mulVec, hPφ, sub_mulVec, smul_mulVec, one_mulVec]
    rw [hBφ2] at hBφ
    calc
      H *ᵥ φ₀ = (H *ᵥ φ₀ - (C : ℂ) • φ₀) + (C : ℂ) • φ₀ := (sub_add_cancel _ _).symm
      _ = (μ₀ : ℂ) • φ₀ + (C : ℂ) • φ₀ := by rw [hBφ]
      _ = ((μ₀ + C : ℝ) : ℂ) • φ₀ := by rw [← add_smul]; dsimp only [C]; push_cast; rfl
  · have hφ_norm : ∑ i : Fin d, Complex.normSq (φ₀ i) = 1 := by
      have hcol : U.1 *ᵥ Pi.single j₀ 1 = φ₀ := hB.eigenvectorUnitary_mulVec j₀
      rw [← hcol, sum_normSq_unitary_mulVec]
      simp [Pi.single_apply]
    intro h0
    rw [h0] at hφ_norm
    simp at hφ_norm
  · have hcol : U.1 *ᵥ Pi.single j₀ 1 = φ₀ := hB.eigenvectorUnitary_mulVec j₀
    rw [← hcol, sum_normSq_unitary_mulVec]
    simp [Pi.single_apply]
  · change hB.eigenvalues j₀ + (E_var + 1) ≤ E_var
    linarith

/-! ## Part 2: Hermiticity and Sector Commutation of `thcHamiltonian` -/

private def bitWeight (k : ℕ) (i : Fin (2 ^ k)) : ℕ :=
  ∑ q : Fin k, (basisBits k i q).val

private def ShiftsWeight (k : ℕ) (δ : ℤ) (A : Operator (2 ^ k)) : Prop :=
  ∀ r c : Fin (2 ^ k), A r c ≠ 0 → (bitWeight k r : ℤ) = (bitWeight k c : ℤ) + δ

private lemma shiftsWeight_zero_diag {k : ℕ} (d : Fin (2 ^ k) → ℂ) :
    ShiftsWeight k 0 (Matrix.diagonal d) := by
  intro r c hne
  by_cases hrc : r = c
  · subst hrc; omega
  · exfalso; exact hne (Matrix.diagonal_apply_ne _ hrc)

private lemma shiftsWeight_conjTranspose {k : ℕ} {δ : ℤ} {A : Operator (2 ^ k)}
    (hA : ShiftsWeight k δ A) : ShiftsWeight k (-δ) Aᴴ := by
  intro r c hne
  have hcr : A c r ≠ 0 := by
    intro h0; apply hne; simp [Matrix.conjTranspose_apply, h0]
  have h := hA c r hcr
  omega

private lemma shiftsWeight_mul {k : ℕ} {δ₁ δ₂ : ℤ} {A B : Operator (2 ^ k)}
    (hA : ShiftsWeight k δ₁ A) (hB : ShiftsWeight k δ₂ B) :
    ShiftsWeight k (δ₁ + δ₂) (A * B) := by
  intro r c hne
  rw [Matrix.mul_apply] at hne
  obtain ⟨m, _, hm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  have h1 := hA r m (left_ne_zero_of_mul hm)
  have h2 := hB m c (right_ne_zero_of_mul hm)
  omega

private lemma shiftsWeight_add {k : ℕ} {δ : ℤ} {A B : Operator (2 ^ k)}
    (hA : ShiftsWeight k δ A) (hB : ShiftsWeight k δ B) :
    ShiftsWeight k δ (A + B) := by
  intro r c hne
  rw [Matrix.add_apply] at hne
  by_cases h : A r c ≠ 0
  · exact hA r c h
  · rw [not_not] at h
    rw [h, zero_add] at hne
    exact hB r c hne

private lemma shiftsWeight_smul {k : ℕ} {δ : ℤ} (α : ℂ) {A : Operator (2 ^ k)}
    (hA : ShiftsWeight k δ A) : ShiftsWeight k δ (α • A) := by
  intro r c hne
  rw [Matrix.smul_apply, smul_eq_mul] at hne
  exact hA r c (right_ne_zero_of_mul hne)

private lemma shiftsWeight_sum {ι : Type*} {k : ℕ} {δ : ℤ} (s : Finset ι)
    (f : ι → Operator (2 ^ k)) (hf : ∀ x ∈ s, ShiftsWeight k δ (f x)) :
    ShiftsWeight k δ (∑ x ∈ s, f x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro r c hne
    simp at hne
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact shiftsWeight_add (hf a (Finset.mem_insert_self a s))
      (ih fun x hx ↦ hf x (Finset.mem_insert_of_mem hx))

private lemma basisBits_one_val_sbtg (x : Fin (2 ^ 1)) :
    (basisBits 1 x 0).val = x.val := by
  fin_cases x <;> decide

private lemma singleton_extractIndex_val_sbtg {k : ℕ} (q : Fin k) (i : Fin (2 ^ k)) :
    ((QRegister.singleton q).extractIndex i).val = (basisBits k i q).val := by
  rw [← basisBits_one_val_sbtg ((QRegister.singleton q).extractIndex i),
    QRegister.basisBits_extractIndex, QRegister.singleton_apply]

private lemma jwAnnihilate_shiftsWeight (k : ℕ) (j : Fin k) :
    ShiftsWeight k (-1) (jwAnnihilate k j) := by
  rw [jwAnnihilate]
  have h1 := shiftsWeight_zero_diag
    (fun i : Fin (2 ^ k) ↦ (-1 : ℂ) ^ ∑ q ∈ Finset.univ.filter (· < j), (basisBits k i q).val)
  suffices h2 : ShiftsWeight k (-1)
      ((QRegister.singleton j).embedMatrix (Matrix.single (0 : Fin 2) (1 : Fin 2) 1)) by
    simpa using shiftsWeight_mul h1 h2
  intro r c hne
  rw [QRegister.embedMatrix_apply_of_agreeOutside] at hne
  have h_agree : (QRegister.singleton j).AgreeOutside r c := by
    by_contra hna
    simp [hna] at hne
  have h_loc : Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ℂ)
      ((QRegister.singleton j).extractIndex r) ((QRegister.singleton j).extractIndex c) ≠ 0 :=
    left_ne_zero_of_mul hne
  have hr0 : ((QRegister.singleton j).extractIndex r).val = 0 := by
    rcases hxr : (QRegister.singleton j).extractIndex r with ⟨v, hv⟩
    interval_cases v
    · rfl
    · exfalso; apply h_loc; simp [hxr]
  have hc1 : ((QRegister.singleton j).extractIndex c).val = 1 := by
    rcases hxc : (QRegister.singleton j).extractIndex c with ⟨v, hv⟩
    interval_cases v
    · exfalso; apply h_loc; simp [hxc]
    · rfl
  rw [singleton_extractIndex_val_sbtg] at hr0 hc1
  have h_rest :
      ∑ q ∈ Finset.univ.erase j, (basisBits k r q).val =
        ∑ q ∈ Finset.univ.erase j, (basisBits k c q).val := by
    refine Finset.sum_congr rfl fun q hq ↦ ?_
    have hqne : q ≠ j := Finset.ne_of_mem_erase hq
    have hout : q ∉ Set.range (QRegister.singleton j).wires := by
      rintro ⟨x, hx⟩
      fin_cases x
      exact hqne hx.symm
    rw [h_agree q hout]
  have hwr : bitWeight k r =
      (basisBits k r j).val + ∑ q ∈ Finset.univ.erase j, (basisBits k r q).val := by
    rw [bitWeight, ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
  have hwc : bitWeight k c =
      (basisBits k c j).val + ∑ q ∈ Finset.univ.erase j, (basisBits k c q).val := by
    rw [bitWeight, ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
  rw [hwr, hwc, hr0, hc1, h_rest]
  omega

private lemma shiftsWeight_zero_comm_electronSectorProjector {k : ℕ} (η : ℕ)
    {A : Operator (2 ^ k)} (hA : ShiftsWeight k 0 A) :
    A * electronSectorProjector k η = electronSectorProjector k η * A := by
  ext r c
  rw [electronSectorProjector, Matrix.mul_diagonal, Matrix.diagonal_mul]
  by_cases h0 : A r c = 0
  · simp [h0]
  · have hw : bitWeight k r = bitWeight k c := by
      have h := hA r c h0
      omega
    change A r c * (if bitWeight k c = η then 1 else 0) =
      (if bitWeight k r = η then 1 else 0) * A r c
    rw [hw, mul_comm]

theorem electronSectorProjector_isHermitian (k η : ℕ) :
    (electronSectorProjector k η).IsHermitian := by
  change (electronSectorProjector k η)ᴴ = electronSectorProjector k η
  rw [electronSectorProjector, Matrix.diagonal_conjTranspose]
  congr 1; ext i
  by_cases hi : (∑ q, (basisBits k i q).val) = η <;> simp [hi]

theorem electronSectorProjector_mul_self (k η : ℕ) :
    electronSectorProjector k η * electronSectorProjector k η = electronSectorProjector k η := by
  rw [electronSectorProjector, Matrix.diagonal_mul_diagonal]
  congr 1; ext i
  by_cases hi : (∑ q, (basisBits k i q).val) = η <;> simp [hi]

lemma orbitalNumberOp_isHermitian {N : ℕ} (χ : Fin N → ℝ) (σ : Fin 2) :
    (orbitalNumberOp N χ σ).IsHermitian := by
  change (orbitalNumberOp N χ σ)ᴴ = orbitalNumberOp N χ σ
  simp [orbitalNumberOp, Matrix.conjTranspose_mul]

private lemma oneBodyHamiltonian_isHermitian {N : ℕ} {h : Matrix (Fin N) (Fin N) ℝ}
    (hh : h.IsSymm) : (oneBodyHamiltonian h).IsHermitian := by
  change (oneBodyHamiltonian h)ᴴ = oneBodyHamiltonian h
  simp only [oneBodyHamiltonian, conjTranspose_sum, conjTranspose_smul, conjTranspose_mul,
    conjTranspose_conjTranspose, RCLike.star_def, Complex.conj_ofReal]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
  rw [hh.apply q p]

theorem thcHamiltonian_isHermitian {N M : ℕ} (thc : THCFactorization N M) :
    (thcHamiltonian thc).IsHermitian := by
  change (thcHamiltonian thc)ᴴ = thcHamiltonian thc
  rw [thcHamiltonian, conjTranspose_add, (oneBodyHamiltonian_isHermitian thc.h1eMod_symm).eq,
    conjTranspose_smul]
  congr 1
  have h2 : star (2 : ℂ)⁻¹ = (2 : ℂ)⁻¹ := by simp
  rw [h2]
  congr 1
  simp only [conjTranspose_sum, conjTranspose_smul, conjTranspose_mul,
    (orbitalNumberOp_isHermitian _ _).eq, RCLike.star_def, Complex.conj_ofReal]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun τ _ ↦ Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ν _ ↦ Finset.sum_congr rfl fun μ _ ↦ ?_
  rw [thc.zeta_symm.apply ν μ]

theorem thcHamiltonian_comm_electronSectorProjector {N M : ℕ} (thc : THCFactorization N M)
    (η : ℕ) :
    thcHamiltonian thc * electronSectorProjector (2 * N) η =
      electronSectorProjector (2 * N) η * thcHamiltonian thc := by
  apply shiftsWeight_zero_comm_electronSectorProjector
  have hob : ShiftsWeight (2 * N) 0 (oneBodyHamiltonian thc.h1eMod) := by
    refine shiftsWeight_sum _ _ fun σ _ ↦ shiftsWeight_sum _ _ fun p _ ↦
      shiftsWeight_sum _ _ fun q _ ↦ shiftsWeight_smul _ ?_
    simpa using shiftsWeight_mul
      (shiftsWeight_conjTranspose (jwAnnihilate_shiftsWeight (2 * N) (spinOrbital N p σ)))
      (jwAnnihilate_shiftsWeight (2 * N) (spinOrbital N q σ))
  have horb (χ : Fin N → ℝ) (σ : Fin 2) : ShiftsWeight (2 * N) 0 (orbitalNumberOp N χ σ) := by
    have hb : ShiftsWeight (2 * N) (-1)
        (∑ p : Fin N, (χ p : ℂ) • jwAnnihilate (2 * N) (spinOrbital N p σ)) :=
      shiftsWeight_sum _ _ fun p _ ↦
        shiftsWeight_smul _ (jwAnnihilate_shiftsWeight (2 * N) (spinOrbital N p σ))
    simpa [orbitalNumberOp] using shiftsWeight_mul (shiftsWeight_conjTranspose hb) hb
  refine shiftsWeight_add hob (shiftsWeight_smul _ ?_)
  exact shiftsWeight_sum _ _ fun σ _ ↦ shiftsWeight_sum _ _ fun τ _ ↦
    shiftsWeight_sum _ _ fun μ _ ↦ shiftsWeight_sum _ _ fun ν _ ↦
      shiftsWeight_smul _ (by simpa using shiftsWeight_mul (horb _ _) (horb _ _))


end QC14.E8
