/-
Copyright 2026 Google LLC (DeepMind lean-discoveries); adaptations 2026 doubleMcyber.
Licensed under the Apache License, Version 2.0.
-/
module

public import THC.E8.Variational

/-!
# Basis Slater determinant expectation of `thcHamiltonian` (QC14 P8, E8)

Generic in `N` and `M`. Part 3 of DeepMind's P450 proof, plus a one-body expectation for a general
matrix `h` (DeepMind used an eigen decomposition of its specific `h1eMod`).
-/

@[expose] public section

namespace QC14.E8

open Matrix Operator QuantumComputation.Specs
open scoped Matrix

local instance (priority := 100000) instNeZeroTwoPowE8D (k : ℕ) : NeZero (2 ^ k) :=
  ⟨Nat.pos_iff_ne_zero.mp (Nat.two_pow_pos k)⟩

-- Adapted from DeepMind lean-discoveries a88de8f, TightGapDeep63Base.lean lines 257 to 264 (Apache 2.0)
private lemma basisBits_one_val_df (x : Fin (2 ^ 1)) :
    (basisBits 1 x 0).val = x.val := by
  fin_cases x <;> decide

private lemma singleton_extractIndex_val_df {k : ℕ} (q : Fin k) (i : Fin (2 ^ k)) :
    ((QRegister.singleton q).extractIndex i).val = (basisBits k i q).val := by
  rw [← basisBits_one_val_df ((QRegister.singleton q).extractIndex i),
    QRegister.basisBits_extractIndex, QRegister.singleton_apply]

-- Adapted from DeepMind lean-discoveries a88de8f, TightGapDeep63Base.lean lines 393 to 906 (Apache 2.0)
/-! ## Part 3: Computational-Basis Slater Determinant Expectation Formula -/

/-- Basis state index in `Fin (2 ^ k)` whose bit string is `b`. -/
noncomputable def detIdx {k : ℕ} (b : Fin k → Bool) : Fin (2 ^ k) :=
  (basisBits k).symm (fun q ↦ if b q then 1 else 0)

/-- Computational-basis unit vector `|b⟩` in `Fin (2 ^ k) → ℂ`. -/
noncomputable def detVec {k : ℕ} (b : Fin k → Bool) : Fin (2 ^ k) → ℂ :=
  Pi.single (detIdx b) 1

private lemma basisBits_detIdx {k : ℕ} (b : Fin k → Bool) (q : Fin k) :
    basisBits k (detIdx b) q = if b q then 1 else 0 :=
  congrFun ((basisBits k).apply_symm_apply _) q

private lemma basisBits_detIdx_val {k : ℕ} (b : Fin k → Bool) (q : Fin k) :
    (basisBits k (detIdx b) q).val = if b q then 1 else 0 := by
  rw [basisBits_detIdx]
  split_ifs <;> decide

lemma detIdx_injective {k : ℕ} : Function.Injective (@detIdx k) := by
  intro b₁ b₂ h
  have hbits := congrArg (basisBits k) h
  ext q
  have hq := congrFun hbits q
  rw [basisBits_detIdx, basisBits_detIdx] at hq
  cases hb₁ : b₁ q <;> cases hb₂ : b₂ q <;> simp_all

lemma detVec_normSq_sum {k : ℕ} (b : Fin k → Bool) :
    ∑ i : Fin (2 ^ k), Complex.normSq (detVec b i) = 1 := by
  simp [detVec, Pi.single_apply]

lemma star_detVec_dotProduct_detVec {k : ℕ} (b₁ b₂ : Fin k → Bool) :
    star (detVec b₁) ⬝ᵥ detVec b₂ = if b₁ = b₂ then 1 else 0 := by
  by_cases h : b₁ = b₂
  · subst h; simp [detVec, dotProduct, Pi.single_apply]
  · have hne : detIdx b₂ ≠ detIdx b₁ := fun heq ↦ h (detIdx_injective heq.symm)
    simp [detVec, dotProduct, Pi.single_apply, h, hne]

lemma electronSectorProjector_mulVec_detVec {k η : ℕ} (b : Fin k → Bool)
    (hwt : (∑ q : Fin k, if b q then 1 else 0) = η) :
    electronSectorProjector k η *ᵥ detVec b = detVec b := by
  rw [electronSectorProjector, detVec, Matrix.diagonal_mulVec_single]
  have hbw : (∑ q : Fin k, (basisBits k (detIdx b) q).val) = η := by
    simp_rw [basisBits_detIdx_val]
    exact hwt
  simp [hbw]

/-- Jordan-Wigner parity sign `(-1)^{∑_{q < j} b_q}` at wire `j`. -/
def jwSign {k : ℕ} (b : Fin k → Bool) (j : Fin k) : ℂ :=
  (-1 : ℂ) ^ ∑ q ∈ Finset.univ.filter (· < j), (if b q then 1 else 0)

lemma star_jwSign {k : ℕ} (b : Fin k → Bool) (j : Fin k) :
    star (jwSign b j) = jwSign b j := by
  simp [jwSign]

lemma jwSign_mul_self {k : ℕ} (b : Fin k → Bool) (j : Fin k) :
    jwSign b j * jwSign b j = 1 := by
  rw [jwSign, ← pow_add, ← two_mul, pow_mul]
  norm_num

private lemma singleton_replaceIndex_detIdx {k : ℕ} (b : Fin k → Bool) (j : Fin k)
    (v : Bool) :
    (QRegister.singleton j).replaceIndex (detIdx b) (if v then 1 else 0) =
      detIdx (Function.update b j v) := by
  apply (basisBits k).injective
  ext q
  rw [basisBits_detIdx]
  by_cases hqj : q = j
  · subst hqj
    have h0 := (QRegister.singleton q).basisBits_replaceIndex_apply (detIdx b)
      (if v then 1 else 0) 0
    rw [QRegister.singleton_apply] at h0
    rw [h0, Function.update_self]
    cases v <;> decide
  · have hout : q ∉ Set.range (QRegister.singleton j).wires := by
      rintro ⟨x, hx⟩; fin_cases x; exact hqj hx.symm
    rw [(QRegister.singleton j).basisBits_replaceIndex_of_not_mem _ _ q hout,
      basisBits_detIdx, Function.update_of_ne hqj]

private lemma singleton_extractIndex_detIdx {k : ℕ} (b : Fin k → Bool) (j : Fin k) :
    (QRegister.singleton j).extractIndex (detIdx b) = if b j then 1 else 0 := by
  apply Fin.ext
  rw [singleton_extractIndex_val_df, basisBits_detIdx_val]
  cases b j <;> rfl

private lemma single01_mulVec_single (x : Fin (2 ^ 1)) :
    Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ℂ) *ᵥ Pi.single x 1 =
      if x = 1 then Pi.single 0 1 else 0 := by
  fin_cases x <;> ext y <;> fin_cases y <;>
    simp [Matrix.mulVec, dotProduct, Matrix.single_apply, Pi.single_apply]

private lemma single10_mulVec_single (x : Fin (2 ^ 1)) :
    (Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ℂ))ᴴ *ᵥ Pi.single x 1 =
      if x = 0 then Pi.single 1 1 else 0 := by
  fin_cases x <;> ext y <;> fin_cases y <;>
    simp [Matrix.mulVec, dotProduct, Matrix.single_apply, Pi.single_apply]

lemma jwAnnihilate_mulVec_detVec {k : ℕ} (b : Fin k → Bool) (j : Fin k) :
    jwAnnihilate k j *ᵥ detVec b =
      if b j then jwSign b j • detVec (Function.update b j false) else 0 := by
  rw [jwAnnihilate, ← mulVec_mulVec, detVec, QRegister.embedMatrix_mulVec_single_factors,
    singleton_extractIndex_detIdx, single01_mulVec_single]
  cases hbj : b j
  · simp
  · simp only [↓reduceIte]
    rw [(QRegister.singleton j).tensorState_single_replaceIndex]
    have hrep := singleton_replaceIndex_detIdx b j false
    simp only [Bool.false_eq_true, ↓reduceIte] at hrep
    rw [hrep, Matrix.diagonal_mulVec_single]
    have hexp :
        (∑ q ∈ Finset.univ.filter (· < j),
          (basisBits k (detIdx (Function.update b j false)) q).val) =
          ∑ q ∈ Finset.univ.filter (· < j), (if b q then 1 else 0) := by
      refine Finset.sum_congr rfl fun q hq ↦ ?_
      have hne : q ≠ j := (Finset.mem_filter.mp hq).2.ne
      rw [basisBits_detIdx_val, Function.update_of_ne hne]
    rw [hexp, mul_one]
    ext x; simp [detVec, jwSign, Pi.single_apply]

lemma jwAnnihilate_conjTranspose_mulVec_detVec {k : ℕ} (b : Fin k → Bool) (j : Fin k) :
    (jwAnnihilate k j)ᴴ *ᵥ detVec b =
      if b j then 0 else jwSign b j • detVec (Function.update b j true) := by
  have hdiag :
      (Matrix.diagonal fun i : Fin (2 ^ k) ↦
        (-1 : ℂ) ^ ∑ q ∈ Finset.univ.filter (· < j), (basisBits k i q).val)ᴴ =
      Matrix.diagonal fun i : Fin (2 ^ k) ↦
        (-1 : ℂ) ^ ∑ q ∈ Finset.univ.filter (· < j), (basisBits k i q).val := by
    rw [Matrix.diagonal_conjTranspose]; congr 1; ext i; simp
  rw [jwAnnihilate, conjTranspose_mul, hdiag, ← (QRegister.singleton j).embedMatrix_conjTranspose,
    ← mulVec_mulVec, detVec, Matrix.diagonal_mulVec_single]
  have hexp :
      (∑ q ∈ Finset.univ.filter (· < j), (basisBits k (detIdx b) q).val) =
        ∑ q ∈ Finset.univ.filter (· < j), (if b q then 1 else 0) := by
    refine Finset.sum_congr rfl fun q _ ↦ basisBits_detIdx_val b q
  have hps :
      Pi.single (detIdx b)
        ((-1 : ℂ) ^ (∑ q ∈ Finset.univ.filter (· < j), (basisBits k (detIdx b) q).val) * 1) =
      jwSign b j • Pi.single (detIdx b) 1 := by
    rw [hexp, mul_one]
    ext x; simp [jwSign, Pi.single_apply]
  rw [hps, mulVec_smul, QRegister.embedMatrix_mulVec_single_factors,
    singleton_extractIndex_detIdx, single10_mulVec_single]
  cases hbj : b j
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [(QRegister.singleton j).tensorState_single_replaceIndex]
    have hrep := singleton_replaceIndex_detIdx b j true
    simp only [↓reduceIte] at hrep
    rw [hrep]; rfl
  · simp

lemma spinOrbital_pair_injective {N : ℕ} :
    Function.Injective (fun ps : Fin N × Fin 2 ↦ spinOrbital N ps.1 ps.2) := by
  rintro ⟨p₁, σ₁⟩ ⟨p₂, σ₂⟩ h
  have hv := congrArg Fin.val h
  dsimp [spinOrbital] at hv
  have hσ₁ : σ₁.val < 2 := σ₁.isLt
  have hσ₂ : σ₂.val < 2 := σ₂.isLt
  ext <;> dsimp <;> omega

lemma spinOrbital_ne_of_ne {N : ℕ} {p q : Fin N} (σ : Fin 2) (hpq : p ≠ q) :
    spinOrbital N p σ ≠ spinOrbital N q σ :=
  fun h ↦ hpq (Prod.mk.inj (spinOrbital_pair_injective h)).1

/-- Occupied-orbital overlap `∑_{q : b(q,σ)} u_q v_q` for spin `σ`. -/
def occDot {N : ℕ} (b : Fin (2 * N) → Bool) (σ : Fin 2) (u v : Fin N → ℝ) : ℝ :=
  ∑ q : Fin N, if b (spinOrbital N q σ) then u q * v q else 0

/-- Virtual-orbital overlap `∑_{p : !b(p,σ)} u_p v_p` for spin `σ`. -/
def virtDot {N : ℕ} (b : Fin (2 * N) → Bool) (σ : Fin 2) (u v : Fin N → ℝ) : ℝ :=
  ∑ p : Fin N, if !b (spinOrbital N p σ) then u p * v p else 0

/-- Single-excitation occupation bitstring moving an electron from `wHole` to `wPart`. -/
def excite {k : ℕ} (b : Fin k → Bool) (wHole wPart : Fin k) : Fin k → Bool :=
  Function.update (Function.update b wHole false) wPart true

/-- Fermionic Jordan-Wigner sign of exciting from `wHole` to `wPart` on `b`. -/
def exciteSign {k : ℕ} (b : Fin k → Bool) (wHole wPart : Fin k) : ℂ :=
  jwSign b wHole * jwSign (Function.update b wHole false) wPart

lemma excite_ne_self {k : ℕ} {b : Fin k → Bool} {wHole wPart : Fin k}
    (hp : b wPart = false) : excite b wHole wPart ≠ b := by
  intro heq
  have h1 := congrFun heq wPart
  simp [excite, hp] at h1

lemma excite_eq_iff {k : ℕ} {b : Fin k → Bool} {h₁ p₁ h₂ p₂ : Fin k}
    (hh₁ : b h₁ = true) (hp₁ : b p₁ = false)
    (hh₂ : b h₂ = true) (hp₂ : b p₂ = false) :
    excite b h₁ p₁ = excite b h₂ p₂ ↔ h₁ = h₂ ∧ p₁ = p₂ := by
  constructor
  · intro heq
    have hne₁ : p₁ ≠ h₁ := by intro h; subst h; simp [hh₁] at hp₁
    have hne₂ : p₂ ≠ h₂ := by intro h; subst h; simp [hh₂] at hp₂
    have hp_eq : p₁ = p₂ := by
      by_contra hne_p
      have hv := congrFun heq p₁
      simp only [excite, Function.update_self] at hv
      rw [Function.update_of_ne hne_p] at hv
      by_cases hp₁h₂ : p₁ = h₂
      · subst hp₁h₂; simp [hh₂] at hp₁
      · rw [Function.update_of_ne hp₁h₂, hp₁] at hv
        exact Bool.noConfusion hv
    subst hp_eq
    refine ⟨?_, rfl⟩
    by_contra hne_h
    have hv := congrFun heq h₁
    simp only [excite, Function.update_of_ne hne₁.symm, Function.update_self] at hv
    rw [Function.update_of_ne hne_h] at hv
    rw [hh₁] at hv
    exact Bool.noConfusion hv
  · rintro ⟨rfl, rfl⟩; rfl

lemma star_exciteSign_mul_self {k : ℕ} (b : Fin k → Bool) (wHole wPart : Fin k) :
    star (exciteSign b wHole wPart) * exciteSign b wHole wPart = 1 := by
  simp only [exciteSign, star_mul', star_jwSign]
  calc
    (jwSign b wHole * jwSign (Function.update b wHole false) wPart) *
        (jwSign b wHole * jwSign (Function.update b wHole false) wPart)
      = (jwSign b wHole * jwSign b wHole) *
          (jwSign (Function.update b wHole false) wPart *
            jwSign (Function.update b wHole false) wPart) := by ring
    _ = 1 := by rw [jwSign_mul_self, jwSign_mul_self, mul_one]

lemma orbitalNumberOp_mulVec_detVec {N : ℕ} (b : Fin (2 * N) → Bool)
    (u : Fin N → ℝ) (σ : Fin 2) :
    orbitalNumberOp N u σ *ᵥ detVec b =
      (occDot b σ u u : ℂ) • detVec b +
      ∑ q : Fin N, ∑ p : Fin N,
        if b (spinOrbital N q σ) && !b (spinOrbital N p σ) then
          (((u p * u q : ℝ) : ℂ) * exciteSign b (spinOrbital N q σ) (spinOrbital N p σ)) •
            detVec (excite b (spinOrbital N q σ) (spinOrbital N p σ))
        else 0 := by
  rw [orbitalNumberOp, ← mulVec_mulVec]
  have hstep1 :
      (∑ q : Fin N, (u q : ℂ) • jwAnnihilate (2 * N) (spinOrbital N q σ)) *ᵥ detVec b =
        ∑ q : Fin N, if b (spinOrbital N q σ) then
          ((u q : ℂ) * jwSign b (spinOrbital N q σ)) •
            detVec (Function.update b (spinOrbital N q σ) false)
        else 0 := by
    rw [sum_mulVec]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [smul_mulVec, jwAnnihilate_mulVec_detVec]
    split_ifs <;> simp [smul_smul]
  rw [hstep1, conjTranspose_sum, mulVec_sum]
  have hinner (q : Fin N) :
      (∑ p : Fin N, ((u p : ℂ) • jwAnnihilate (2 * N) (spinOrbital N p σ))ᴴ) *ᵥ
          (if b (spinOrbital N q σ) then
            ((u q : ℂ) * jwSign b (spinOrbital N q σ)) •
              detVec (Function.update b (spinOrbital N q σ) false)
          else 0) =
        (if b (spinOrbital N q σ) then ((u q * u q : ℝ) : ℂ) • detVec b else 0) +
        ∑ p : Fin N,
          if b (spinOrbital N q σ) && !b (spinOrbital N p σ) then
            (((u p * u q : ℝ) : ℂ) * exciteSign b (spinOrbital N q σ) (spinOrbital N p σ)) •
              detVec (excite b (spinOrbital N q σ) (spinOrbital N p σ))
          else 0 := by
    cases hbq : b (spinOrbital N q σ)
    · simp
    · simp only [Bool.true_and, ↓reduceIte, sum_mulVec]
      have hsplit : ∀ p : Fin N,
          ((u p : ℂ) • jwAnnihilate (2 * N) (spinOrbital N p σ))ᴴ *ᵥ
              (((u q : ℂ) * jwSign b (spinOrbital N q σ)) •
                detVec (Function.update b (spinOrbital N q σ) false)) =
            (if p = q then ((u q * u q : ℝ) : ℂ) • detVec b else 0) +
            (if !b (spinOrbital N p σ) then
              (((u p * u q : ℝ) : ℂ) * exciteSign b (spinOrbital N q σ) (spinOrbital N p σ)) •
                detVec (excite b (spinOrbital N q σ) (spinOrbital N p σ))
            else 0) := by
        intro p
        rw [conjTranspose_smul, RCLike.star_def, Complex.conj_ofReal, smul_mulVec, mulVec_smul,
          jwAnnihilate_conjTranspose_mulVec_detVec]
        by_cases hpq : p = q
        · subst hpq
          simp only [Function.update_self, Bool.false_eq_true, ↓reduceIte, hbq, Bool.not_true,
            add_zero, smul_smul]
          have hupd : Function.update (Function.update b (spinOrbital N p σ) false)
              (spinOrbital N p σ) true = b := by
            rw [Function.update_idem, Function.update_eq_self_iff]
            exact hbq.symm
          have hsign_eq :
              jwSign (Function.update b (spinOrbital N p σ) false) (spinOrbital N p σ) =
                jwSign b (spinOrbital N p σ) := by
            simp only [jwSign]
            congr 1
            refine Finset.sum_congr rfl fun x hx ↦ ?_
            rw [Function.update_of_ne (Finset.mem_filter.mp hx).2.ne]
          rw [hupd, hsign_eq]
          congr 1
          push_cast
          calc
            (u p : ℂ) * ((u p : ℂ) * jwSign b (spinOrbital N p σ) * jwSign b (spinOrbital N p σ))
              = (u p : ℂ) * (u p : ℂ) *
                  (jwSign b (spinOrbital N p σ) * jwSign b (spinOrbital N p σ)) := by ring
            _ = (u p : ℂ) * (u p : ℂ) := by rw [jwSign_mul_self, mul_one]
        · have hwne : spinOrbital N p σ ≠ spinOrbital N q σ := spinOrbital_ne_of_ne σ hpq
          simp only [hpq, ↓reduceIte, zero_add, Function.update_of_ne hwne]
          cases hbp : b (spinOrbital N p σ)
          · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, smul_smul]
            congr 1
            push_cast [exciteSign]
            ring
          · simp
      simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  simp_rw [hinner, Finset.sum_add_distrib]
  congr 1
  rw [occDot, Complex.ofReal_sum, Finset.sum_smul]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  split_ifs <;> simp

lemma dotProduct_orbitalNumberOp_detVec {N : ℕ} (b : Fin (2 * N) → Bool)
    (u : Fin N → ℝ) (σ : Fin 2) :
    star (detVec b) ⬝ᵥ (orbitalNumberOp N u σ *ᵥ detVec b) = (occDot b σ u u : ℂ) := by
  rw [orbitalNumberOp_mulVec_detVec, dotProduct_add, dotProduct_smul,
    star_detVec_dotProduct_detVec]
  simp only [↓reduceIte, smul_eq_mul, mul_one]
  suffices h0 : star (detVec b) ⬝ᵥ
      (∑ q : Fin N, ∑ p : Fin N,
        if b (spinOrbital N q σ) && !b (spinOrbital N p σ) then
          (((u p * u q : ℝ) : ℂ) * exciteSign b (spinOrbital N q σ) (spinOrbital N p σ)) •
            detVec (excite b (spinOrbital N q σ) (spinOrbital N p σ))
        else 0) = 0 by
    rw [h0, add_zero]
  rw [dotProduct_sum]
  refine Finset.sum_eq_zero fun q _ ↦ ?_
  rw [dotProduct_sum]
  refine Finset.sum_eq_zero fun p _ ↦ ?_
  split_ifs with hcond
  · obtain ⟨_, hnp⟩ := Bool.and_eq_true_iff.mp hcond
    have hp : b (spinOrbital N p σ) = false := by
      cases h : b (spinOrbital N p σ) <;> simp_all
    have hne : b ≠ excite b (spinOrbital N q σ) (spinOrbital N p σ) :=
      (excite_ne_self hp).symm
    rw [dotProduct_smul, star_detVec_dotProduct_detVec]
    simp [hne]
  · simp

lemma dotProduct_orbitalNumberOp_mul_detVec {N : ℕ} (b : Fin (2 * N) → Bool)
    (u v : Fin N → ℝ) (σ τ : Fin 2) :
    star (detVec b) ⬝ᵥ ((orbitalNumberOp N u σ * orbitalNumberOp N v τ) *ᵥ detVec b) =
      ((occDot b σ u u * occDot b τ v v +
        if σ = τ then occDot b σ u v * virtDot b σ u v else 0 : ℝ) : ℂ) := by
  have hherm : star (detVec b) ⬝ᵥ ((orbitalNumberOp N u σ * orbitalNumberOp N v τ) *ᵥ detVec b) =
      star (orbitalNumberOp N u σ *ᵥ detVec b) ⬝ᵥ (orbitalNumberOp N v τ *ᵥ detVec b) := by
    calc
      star (detVec b) ⬝ᵥ ((orbitalNumberOp N u σ * orbitalNumberOp N v τ) *ᵥ detVec b)
        = (star (detVec b) ᵥ* orbitalNumberOp N u σ) ⬝ᵥ (orbitalNumberOp N v τ *ᵥ detVec b) := by
            rw [← mulVec_mulVec, dotProduct_mulVec]
      _ = (star (detVec b) ᵥ* (orbitalNumberOp N u σ)ᴴ) ⬝ᵥ
            (orbitalNumberOp N v τ *ᵥ detVec b) := by
            rw [(orbitalNumberOp_isHermitian u σ).eq]
      _ = star (orbitalNumberOp N u σ *ᵥ detVec b) ⬝ᵥ (orbitalNumberOp N v τ *ᵥ detVec b) := by
            rw [Matrix.star_mulVec]
  rw [hherm, orbitalNumberOp_mulVec_detVec b u σ, orbitalNumberOp_mulVec_detVec b v τ]
  let Y₁ := ∑ q : Fin N, ∑ p : Fin N,
    if b (spinOrbital N q σ) && !b (spinOrbital N p σ) then
      (((u p * u q : ℝ) : ℂ) * exciteSign b (spinOrbital N q σ) (spinOrbital N p σ)) •
        detVec (excite b (spinOrbital N q σ) (spinOrbital N p σ))
    else 0
  let Y₂ := ∑ q : Fin N, ∑ p : Fin N,
    if b (spinOrbital N q τ) && !b (spinOrbital N p τ) then
      (((v p * v q : ℝ) : ℂ) * exciteSign b (spinOrbital N q τ) (spinOrbital N p τ)) •
        detVec (excite b (spinOrbital N q τ) (spinOrbital N p τ))
    else 0
  change star ((occDot b σ u u : ℂ) • detVec b + Y₁) ⬝ᵥ
      ((occDot b τ v v : ℂ) • detVec b + Y₂) = _
  rw [star_add, add_dotProduct, dotProduct_add, dotProduct_add]
  have h_diag :
      star ((occDot b σ u u : ℂ) • detVec b) ⬝ᵥ ((occDot b τ v v : ℂ) • detVec b) =
        ((occDot b σ u u * occDot b τ v v : ℝ) : ℂ) := by
    rw [star_smul, smul_dotProduct, dotProduct_smul, star_detVec_dotProduct_detVec]
    simp [RCLike.star_def]
  have h_cross1 : star ((occDot b σ u u : ℂ) • detVec b) ⬝ᵥ Y₂ = 0 := by
    rw [star_smul, smul_dotProduct, smul_eq_mul, mul_eq_zero]
    right
    simp only [Y₂, dotProduct_sum]
    refine Finset.sum_eq_zero fun q _ ↦ Finset.sum_eq_zero fun p _ ↦ ?_
    split_ifs with hcond
    · obtain ⟨_, hnp⟩ := Bool.and_eq_true_iff.mp hcond
      have hp : b (spinOrbital N p τ) = false := by
        cases h : b (spinOrbital N p τ) <;> simp_all
      have hne : b ≠ excite b (spinOrbital N q τ) (spinOrbital N p τ) :=
        (excite_ne_self hp).symm
      rw [dotProduct_smul, star_detVec_dotProduct_detVec]
      simp [hne]
    · simp
  have h_cross2 : star Y₁ ⬝ᵥ ((occDot b τ v v : ℂ) • detVec b) = 0 := by
    rw [dotProduct_smul, smul_eq_mul, mul_eq_zero]
    right
    simp only [Y₁, star_sum, sum_dotProduct]
    refine Finset.sum_eq_zero fun q _ ↦ Finset.sum_eq_zero fun p _ ↦ ?_
    split_ifs with hcond
    · obtain ⟨_, hnp⟩ := Bool.and_eq_true_iff.mp hcond
      have hp : b (spinOrbital N p σ) = false := by
        cases h : b (spinOrbital N p σ) <;> simp_all
      have hne : excite b (spinOrbital N q σ) (spinOrbital N p σ) ≠ b :=
        excite_ne_self hp
      rw [star_smul, smul_dotProduct, star_detVec_dotProduct_detVec]
      simp [hne]
    · simp
  have h_off : star Y₁ ⬝ᵥ Y₂ =
      ((if σ = τ then occDot b σ u v * virtDot b σ u v else 0 : ℝ) : ℂ) := by
    simp only [Y₁, Y₂, star_sum, sum_dotProduct]
    by_cases hστ : σ = τ
    · subst hστ
      simp only [↓reduceIte]
      have hterm (q p : Fin N) :
          star (if b (spinOrbital N q σ) && !b (spinOrbital N p σ) then
              (((u p * u q : ℝ) : ℂ) * exciteSign b (spinOrbital N q σ) (spinOrbital N p σ)) •
                detVec (excite b (spinOrbital N q σ) (spinOrbital N p σ))
            else 0) ⬝ᵥ
            (∑ q' : Fin N, ∑ p' : Fin N,
              if b (spinOrbital N q' σ) && !b (spinOrbital N p' σ) then
                (((v p' * v q' : ℝ) : ℂ) * exciteSign b (spinOrbital N q' σ) (spinOrbital N p' σ)) •
                  detVec (excite b (spinOrbital N q' σ) (spinOrbital N p' σ))
              else 0) =
            if b (spinOrbital N q σ) && !b (spinOrbital N p σ) then
              (((u q * v q) * (u p * v p) : ℝ) : ℂ)
            else 0 := by
        split_ifs with hcond
        · obtain ⟨hq, hnp⟩ := Bool.and_eq_true_iff.mp hcond
          have hp : b (spinOrbital N p σ) = false := by
            cases h : b (spinOrbital N p σ) <;> simp_all
          rw [dotProduct_sum]
          have hq' (q' : Fin N) :
              star ((((u p * u q : ℝ) : ℂ) * exciteSign b (spinOrbital N q σ) (spinOrbital N p σ)) •
                  detVec (excite b (spinOrbital N q σ) (spinOrbital N p σ))) ⬝ᵥ
                (∑ p' : Fin N,
                  if b (spinOrbital N q' σ) && !b (spinOrbital N p' σ) then
                    (((v p' * v q' : ℝ) : ℂ) *
                      exciteSign b (spinOrbital N q' σ) (spinOrbital N p' σ)) •
                      detVec (excite b (spinOrbital N q' σ) (spinOrbital N p' σ))
                  else 0) =
                if q' = q then (((u q * v q) * (u p * v p) : ℝ) : ℂ) else 0 := by
            rw [dotProduct_sum]
            have hp' (p' : Fin N) :
                star ((((u p * u q : ℝ) : ℂ) *
                    exciteSign b (spinOrbital N q σ) (spinOrbital N p σ)) •
                    detVec (excite b (spinOrbital N q σ) (spinOrbital N p σ))) ⬝ᵥ
                  (if b (spinOrbital N q' σ) && !b (spinOrbital N p' σ) then
                    (((v p' * v q' : ℝ) : ℂ) *
                      exciteSign b (spinOrbital N q' σ) (spinOrbital N p' σ)) •
                      detVec (excite b (spinOrbital N q' σ) (spinOrbital N p' σ))
                  else 0) =
                if q' = q ∧ p' = p then (((u q * v q) * (u p * v p) : ℝ) : ℂ) else 0 := by
              by_cases heq_qp : q' = q ∧ p' = p
              · rcases heq_qp with ⟨hq_eq, hp_eq⟩
                subst q'; subst p'
                simp only [hcond, and_self, ↓reduceIte]
                rw [star_smul, smul_dotProduct, dotProduct_smul, star_detVec_dotProduct_detVec]
                simp only [↓reduceIte, smul_eq_mul, mul_one, star_mul', RCLike.star_def,
                  Complex.conj_ofReal]
                calc
                  ((u p * u q : ℝ) : ℂ) *
                      star (exciteSign b (spinOrbital N q σ) (spinOrbital N p σ)) *
                      (((v p * v q : ℝ) : ℂ) *
                        exciteSign b (spinOrbital N q σ) (spinOrbital N p σ))
                    = ((u p * u q : ℝ) : ℂ) * ((v p * v q : ℝ) : ℂ) *
                        (star (exciteSign b (spinOrbital N q σ) (spinOrbital N p σ)) *
                          exciteSign b (spinOrbital N q σ) (spinOrbital N p σ)) := by ring
                  _ = (((u q * v q) * (u p * v p) : ℝ) : ℂ) := by
                        rw [star_exciteSign_mul_self, mul_one]; push_cast; ring
              · simp only [heq_qp, ↓reduceIte]
                split_ifs with hc'
                · obtain ⟨hq'', hnp''⟩ := Bool.and_eq_true_iff.mp hc'
                  have hp'' : b (spinOrbital N p' σ) = false := by
                    cases h : b (spinOrbital N p' σ) <;> simp_all
                  have hneq : excite b (spinOrbital N q σ) (spinOrbital N p σ) ≠
                      excite b (spinOrbital N q' σ) (spinOrbital N p' σ) := by
                    intro hex
                    have ⟨hw₁, hw₂⟩ := (excite_eq_iff hq hp hq'' hp'').mp hex
                    exact heq_qp ⟨(Prod.mk.inj (spinOrbital_pair_injective hw₁)).1.symm,
                      (Prod.mk.inj (spinOrbital_pair_injective hw₂)).1.symm⟩
                  rw [star_smul, smul_dotProduct, dotProduct_smul, star_detVec_dotProduct_detVec]
                  simp [hneq]
                · simp
            simp_rw [hp']
            by_cases hqq : q' = q
            · subst hqq; simp
            · simp [hqq]
          simp_rw [hq', Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        · simp
      simp_rw [hterm]
      rw [occDot, virtDot, Finset.sum_mul]
      push_cast
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      cases b (spinOrbital N q σ) <;> cases b (spinOrbital N p σ) <;> simp
    · simp only [hστ, ↓reduceIte, Complex.ofReal_zero]
      refine Finset.sum_eq_zero fun q _ ↦ Finset.sum_eq_zero fun p _ ↦ ?_
      split_ifs with hcond
      · obtain ⟨hq, hnp⟩ := Bool.and_eq_true_iff.mp hcond
        have hp : b (spinOrbital N p σ) = false := by
          cases h : b (spinOrbital N p σ) <;> simp_all
        rw [dotProduct_sum]
        refine Finset.sum_eq_zero fun q' _ ↦ ?_
        rw [dotProduct_sum]
        refine Finset.sum_eq_zero fun p' _ ↦ ?_
        split_ifs with hc'
        · obtain ⟨hq', hnp'⟩ := Bool.and_eq_true_iff.mp hc'
          have hp' : b (spinOrbital N p' τ) = false := by
            cases h : b (spinOrbital N p' τ) <;> simp_all
          have hneq : excite b (spinOrbital N q σ) (spinOrbital N p σ) ≠
              excite b (spinOrbital N q' τ) (spinOrbital N p' τ) := by
            intro hex
            have ⟨hw₁, _⟩ := (excite_eq_iff hq hp hq' hp').mp hex
            exact hστ (Prod.mk.inj (spinOrbital_pair_injective hw₁)).2
          rw [star_smul, smul_dotProduct, dotProduct_smul, star_detVec_dotProduct_detVec]
          simp [hneq]
        · simp
      · simp
  rw [h_diag, h_cross1, h_cross2, h_off]
  push_cast
  ring

/-! ## One-body expectation for a general matrix (QC14) -/

lemma star_detVec_dotProduct_conjTranspose_mul {k : ℕ} (b : Fin k → Bool)
    (A B : Operator (2 ^ k)) :
    star (detVec b) ⬝ᵥ ((Aᴴ * B) *ᵥ detVec b) = star (A *ᵥ detVec b) ⬝ᵥ (B *ᵥ detVec b) := by
  rw [← mulVec_mulVec, dotProduct_mulVec, Matrix.star_mulVec]

lemma dotProduct_hop_detVec {k : ℕ} (b : Fin k → Bool) (j l : Fin k) :
    star (detVec b) ⬝ᵥ (((jwAnnihilate k j)ᴴ * jwAnnihilate k l) *ᵥ detVec b) =
      if j = l ∧ b j = true then 1 else 0 := by
  rw [star_detVec_dotProduct_conjTranspose_mul, jwAnnihilate_mulVec_detVec,
    jwAnnihilate_mulVec_detVec]
  by_cases hjl : j = l
  · subst hjl
    cases hb : b j
    · simp
    · simp only [↓reduceIte, and_self, star_smul, smul_dotProduct, dotProduct_smul,
        star_detVec_dotProduct_detVec, smul_eq_mul, mul_one, star_jwSign]
      exact jwSign_mul_self b j
  · have hne : ¬ (j = l ∧ b j = true) := fun h ↦ hjl h.1
    simp only [hne, ↓reduceIte]
    cases hbj : b j
    · simp
    · cases hbl : b l
      · simp
      · have hupd : Function.update b j false ≠ Function.update b l false := by
          intro h
          have h' := congrFun h j
          rw [Function.update_self, Function.update_of_ne hjl, hbj] at h'
          exact Bool.noConfusion h'
        simp only [↓reduceIte, star_smul, smul_dotProduct, dotProduct_smul,
          star_detVec_dotProduct_detVec, hupd, smul_zero]

lemma dotProduct_oneBodyHamiltonian_detVec {N : ℕ} (b : Fin (2 * N) → Bool)
    (h : Matrix (Fin N) (Fin N) ℝ) :
    star (detVec b) ⬝ᵥ (oneBodyHamiltonian h *ᵥ detVec b) =
      ((∑ σ : Fin 2, ∑ p : Fin N, if b (spinOrbital N p σ) then h p p else 0 : ℝ) : ℂ) := by
  simp only [oneBodyHamiltonian, sum_mulVec, dotProduct_sum, smul_mulVec, dotProduct_smul,
    dotProduct_hop_detVec, smul_eq_mul]
  rw [Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Finset.sum_eq_single p]
  · cases b (spinOrbital N p σ) <;> simp
  · intro q _ hqp
    have hne : spinOrbital N p σ ≠ spinOrbital N q σ := spinOrbital_ne_of_ne σ (Ne.symm hqp)
    simp [hne]
  · intro hp; exact (hp (Finset.mem_univ p)).elim

/-- Generic basis-determinant energy of `thcHamiltonian` for any symmetric `h1eMod`. -/
lemma re_thcHamiltonian_detVec_any {N M : ℕ} (thc : THCFactorization N M)
    (b : Fin (2 * N) → Bool) :
    (star (detVec b) ⬝ᵥ (thcHamiltonian thc *ᵥ detVec b)).re =
      (∑ σ : Fin 2, ∑ p : Fin N, if b (spinOrbital N p σ) then thc.h1eMod p p else 0) +
      2⁻¹ * ∑ σ : Fin 2, ∑ τ : Fin 2, ∑ μ : Fin M, ∑ ν : Fin M,
        thc.zeta μ ν *
          (occDot b σ (thc.chi μ) (thc.chi μ) * occDot b τ (thc.chi ν) (thc.chi ν) +
            if σ = τ then occDot b σ (thc.chi μ) (thc.chi ν) *
              virtDot b σ (thc.chi μ) (thc.chi ν) else 0) := by
  rw [thcHamiltonian, add_mulVec, dotProduct_add, dotProduct_oneBodyHamiltonian_detVec]
  -- Adapted from DeepMind lean-discoveries a88de8f, TightGapDeep63Base.lean lines 1089 to 1102 (Apache 2.0)
  have h2 :
      star (detVec b) ⬝ᵥ
        (((2 : ℂ)⁻¹ • ∑ σ : Fin 2, ∑ τ : Fin 2, ∑ μ : Fin M, ∑ ν : Fin M,
          (thc.zeta μ ν : ℂ) •
            (orbitalNumberOp N (thc.chi μ) σ * orbitalNumberOp N (thc.chi ν) τ)) *ᵥ detVec b) =
        ((2⁻¹ * ∑ σ : Fin 2, ∑ τ : Fin 2, ∑ μ : Fin M, ∑ ν : Fin M,
          thc.zeta μ ν *
            (occDot b σ (thc.chi μ) (thc.chi μ) * occDot b τ (thc.chi ν) (thc.chi ν) +
              if σ = τ then occDot b σ (thc.chi μ) (thc.chi ν) *
                virtDot b σ (thc.chi μ) (thc.chi ν) else 0) : ℝ) : ℂ) := by
    rw [smul_mulVec, dotProduct_smul]
    simp only [sum_mulVec, dotProduct_sum, smul_mulVec, dotProduct_smul, smul_eq_mul]
    simp_rw [dotProduct_orbitalNumberOp_mul_detVec]
    push_cast; rfl
  rw [h2, ← Complex.ofReal_add, Complex.ofReal_re]

end QC14.E8
