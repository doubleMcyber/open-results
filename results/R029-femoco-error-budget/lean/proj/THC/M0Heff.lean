/-
Copyright 2026 QC14 contributors. Licensed under the Apache License, Version 2.0.
-/
module

public import THC.Rounding
public import THC.PauliRows

/-!
# The effective Hamiltonian of the M = 0 block encoding

The SELECT table has one row per `Row N`: the `4N²` signed Pauli rows of `PauliRows` and an
identity filler. With PREPARE probabilities `p_j = k_j / D` (exact, `Rounding`) and `α = R`,
`α ∑_j p_j SEL_j = Heff - c` where `Heff = tr h + ∑_r coef (hRnd h) r P_r` is the one-body
Hamiltonian of the rounded symmetric matrix `hRnd h` shifted by a multiple of the identity. So
`Heff` conserves the electron number, and `‖Heff - oneBodyHamiltonian h‖ ≤ 4N²R/D`.
-/

@[expose] public section

namespace QC14
open QuantumComputation QuantumComputation.Specs Finset Matrix
open scoped Matrix

/-- Sign `+1` for `x ≥ 0`, `-1` otherwise. -/
noncomputable def sgn (x : ℝ) : ℝ := if 0 ≤ x then 1 else -1

/-- The rounded one-body matrix realized by the circuit. -/
noncomputable def hRnd {N : ℕ} (D R : ℕ) (h : Matrix (Fin N) (Fin N) ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  fun p q ↦ sgn (h p q) * (4 * R * wt D R (h p q) / D)

theorem hRnd_symm {N : ℕ} (D R : ℕ) {h : Matrix (Fin N) (Fin N) ℝ} (hs : h.IsSymm) :
    (hRnd D R h).IsSymm := by
  unfold Matrix.IsSymm
  ext p q
  simp only [Matrix.transpose_apply, hRnd]
  rw [hs.apply p q]

/-- The SELECT table entry of a row (`true` is the sign `-1`). -/
noncomputable def rowTerm {N : ℕ} (h : Matrix (Fin N) (Fin N) ℝ) :
    Row N → Bool × (Fin (2 * N) → SelectPauli.Pauli)
  | none => (false, fun _ ↦ .I)
  | some (σ, p, q, x) =>
    (if p = q then decide (0 ≤ h p p) else decide (h p q < 0), pRow N (σ, p, q, x))

/-- The SELECT table on `L = 4N² + 1` rows. -/
noncomputable def tblM0 {N : ℕ} (h : Matrix (Fin N) (Fin N) ℝ) :
    SelectPauliTable (4 * N ^ 2 + 1) (2 * N) :=
  fun j ↦ rowTerm h ((rowEquiv N).symm j)

/-- The effective Hamiltonian. -/
noncomputable def heffM0 {N : ℕ} (D R : ℕ) (h : Matrix (Fin N) (Fin N) ℝ) :
    Operator (2 ^ (2 * N)) :=
  ((h.trace : ℝ) : ℂ) • (1 : Operator (2 ^ (2 * N))) +
    ∑ r : RowIdx N, ((coef (hRnd D R h) r : ℝ) : ℂ) • (selectPauliString (pRow N r)).1

/-- The offset `c = tr h - R k_filler / D`. -/
noncomputable def offM0 {N : ℕ} (D R : ℕ) (h : Matrix (Fin N) (Fin N) ℝ) : ℝ :=
  h.trace - R * (rowWt D R h none : ℝ) / D

theorem heff_eq_oneBody {N : ℕ} (D R : ℕ) {h : Matrix (Fin N) (Fin N) ℝ} (hs : h.IsSymm) :
    heffM0 D R h = oneBodyHamiltonian (hRnd D R h) +
      (((h.trace - (hRnd D R h).trace : ℝ)) : ℂ) • (1 : Operator (2 ^ (2 * N))) := by
  rw [oneBody_eq_rows _ (hRnd_symm D R hs)]
  unfold heffM0
  push_cast
  module

theorem heff_comm_sector {N : ℕ} (D R : ℕ) {h : Matrix (Fin N) (Fin N) ℝ} (hs : h.IsSymm)
    (η : ℕ) :
    heffM0 D R h * electronSectorProjector (2 * N) η =
      electronSectorProjector (2 * N) η * heffM0 D R h := by
  rw [heff_eq_oneBody D R hs, add_mul, mul_add, oneBody_comm_sector]
  simp only [Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one]

open scoped Matrix.Norms.L2Operator in
theorem abs_sgn_err {D R : ℕ} (hD : 0 < D) (hR : 0 < R) (x : ℝ) :
    |sgn x * (4 * R * wt D R x / D) / 4 - x / 4| ≤ (R : ℝ) / D := by
  have h := wt_err D R hD hR x
  unfold sgn
  split_ifs with hx
  · have e : 1 * (4 * R * (wt D R x : ℝ) / D) / 4 - x / 4 = R * wt D R x / D - |x| / 4 := by
      rw [abs_of_nonneg hx]; ring
    rw [e]; exact h
  · have e : -1 * (4 * R * (wt D R x : ℝ) / D) / 4 - x / 4 =
        -(R * wt D R x / D - |x| / 4) := by
      rw [abs_of_neg (not_le.mp hx)]; ring
    rw [e, abs_neg]; exact h

open scoped Matrix.Norms.L2Operator in
theorem heff_close {N : ℕ} {D R : ℕ} (hD : 0 < D) (hR : 0 < R)
    {h : Matrix (Fin N) (Fin N) ℝ} (hs : h.IsSymm) :
    ‖heffM0 D R h - oneBodyHamiltonian h‖ ≤ 4 * N ^ 2 * ((R : ℝ) / D) := by
  have hrow : ∀ r : RowIdx N, |coef (hRnd D R h) r - coef h r| ≤ (R : ℝ) / D := by
    rintro ⟨σ, p, q, x⟩
    have key := abs_sgn_err hD hR (h p q)
    by_cases hpq : p = q
    · subst hpq
      have e : coef (hRnd D R h) (σ, p, p, x) - coef h (σ, p, p, x) =
          -(sgn (h p p) * (4 * R * wt D R (h p p) / D) / 4 - h p p / 4) := by
        simp only [coef, hRnd, eq_self_iff_true, if_true]; ring
      rw [e, abs_neg]; exact key
    · have e : coef (hRnd D R h) (σ, p, q, x) - coef h (σ, p, q, x) =
          sgn (h p q) * (4 * R * wt D R (h p q) / D) / 4 - h p q / 4 := by
        simp only [coef, hRnd, if_neg hpq]
      rw [e]; exact key
  have hdiff : heffM0 D R h - oneBodyHamiltonian h =
      ∑ r : RowIdx N, (((coef (hRnd D R h) r - coef h r : ℝ)) : ℂ) •
        (selectPauliString (pRow N r)).1 := by
    rw [oneBody_eq_rows h hs]
    unfold heffM0
    simp only [Complex.ofReal_sub, sub_smul, Finset.sum_sub_distrib]
    abel
  rw [hdiff]
  refine (norm_rows_le (fun r ↦ coef (hRnd D R h) r - coef h r)).trans ?_
  calc ∑ r : RowIdx N, |coef (hRnd D R h) r - coef h r| ≤ ∑ _r : RowIdx N, (R : ℝ) / D :=
        Finset.sum_le_sum fun r _ ↦ hrow r
    _ = 4 * N ^ 2 * ((R : ℝ) / D) := by
        have hc : Fintype.card (RowIdx N) = 4 * N ^ 2 := by
          simp only [RowIdx, Fintype.card_prod, Fintype.card_fin]; ring
        rw [Finset.sum_const, Finset.card_univ, hc, nsmul_eq_mul]
        push_cast; ring

/-- The block of `PREP† · SELECT · PREP` on the zero ancilla state, as a matrix identity. -/
theorem block_sum {N b : ℕ} (hLb : 4 * N ^ 2 + 1 ≤ 2 ^ b) {h : Matrix (Fin N) (Fin N) ℝ}
    {lam : ℝ} (hb : ∀ p q, |h p q| ≤ lam) {D : ℕ} (hD : 0 < D) (p : Fin (2 ^ b) → ℝ)
    (hp0 : ∀ j : Fin (2 ^ b), 4 * N ^ 2 + 1 ≤ j.val → p j = 0)
    (hp : ∀ (j : Fin (2 ^ b)) (hj : j.val < 4 * N ^ 2 + 1),
      p j = (finWt D (capR N lam) h ⟨j.val, hj⟩ : ℝ) / D) :
    ∑ j : Fin (2 ^ b), ((p j : ℝ) : ℂ) • (selectPauliBlock b (2 * N) (4 * N ^ 2 + 1) (tblM0 h) j).1 =
      ((capR N lam : ℝ) : ℂ)⁻¹ •
        (heffM0 D (capR N lam) h - ((offM0 D (capR N lam) h : ℝ) : ℂ) • 1) := by
  set R := capR N lam with hRdef
  have hRpos : (0 : ℝ) < R := by
    have : 1 ≤ R := by simp [hRdef, capR]
    exact_mod_cast this
  have hRne : (R : ℝ) ≠ 0 := hRpos.ne'
  have hRc : ((R : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hRne
  have hDne : (D : ℝ) ≠ 0 := by exact_mod_cast hD.ne'
  have hsign : ∀ s : Bool, (selectPauliSign (2 * N) s).1 = if s then (-1 : Operator (2 ^ (2 * N))) else 1 := by
    intro s; cases s <;> simp [selectPauliSign]
  have hone : (selectPauliString (fun _ : Fin (2 * N) ↦ SelectPauli.Pauli.I)).1 = 1 := by
    have : selectPauliString (fun _ : Fin (2 * N) ↦ SelectPauli.Pauli.I) = 1 := by
      unfold selectPauliString
      have : ∀ q : Fin (2 * N), (QRegister.singleton q).embedUnitary
          (SelectPauli.Pauli.I).unitary = 1 := fun q ↦ QRegister.embedUnitary_one _
      simp [this]
    rw [this]; rfl
  -- reindex the left sum over `Fin (2^b)` to `Fin L`
  set F : Fin (2 ^ b) → Operator (2 ^ (2 * N)) := fun j ↦
    ((p j : ℝ) : ℂ) • (selectPauliBlock b (2 * N) (4 * N ^ 2 + 1) (tblM0 h) j).1 with hF
  have hsplit : ∑ j : Fin (2 ^ b), F j = ∑ i : Fin (4 * N ^ 2 + 1), F (Fin.castLE hLb i) := by
    rw [← Finset.sum_image (f := F) (s := Finset.univ) (g := Fin.castLE hLb)
      (fun a _ c _ hac ↦ Fin.castLE_injective _ hac)]
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro j _ hj
    have hge : 4 * N ^ 2 + 1 ≤ j.val := by
      by_contra hlt
      exact hj (Finset.mem_image.2 ⟨⟨j.val, by omega⟩, Finset.mem_univ _, by ext; simp⟩)
    simp [hF, hp0 j hge]
  have hterm : ∀ i : Fin (4 * N ^ 2 + 1), F (Fin.castLE hLb i) =
      (((rowWt D R h ((rowEquiv N).symm i) : ℝ) / D : ℝ) : ℂ) •
        (selectPauliTerm (rowTerm h ((rowEquiv N).symm i))).1 := by
    intro i
    have hj : (Fin.castLE hLb i).val < 4 * N ^ 2 + 1 := i.2
    simp only [hF, selectPauliBlock, dif_pos hj]
    have hi : (⟨(Fin.castLE hLb i).val, hj⟩ : Fin (4 * N ^ 2 + 1)) = i := Fin.ext rfl
    rw [hp _ hj, hi]
    rfl
  rw [hsplit, Finset.sum_congr rfl fun i _ ↦ hterm i,
    ← Equiv.sum_comp (rowEquiv N) (fun i ↦ _), Fintype.sum_option]
  simp only [Equiv.symm_apply_apply]
  have hDc : (D : ℂ) ≠ 0 := by exact_mod_cast hDne
  have hRc' : (R : ℂ) ≠ 0 := by exact_mod_cast hRne
  have hnone : (selectPauliTerm (rowTerm h none)).1 = 1 := by
    show (selectPauliSign (2 * N) false * selectPauliString (fun _ : Fin (2 * N) ↦ SelectPauli.Pauli.I)).1 = 1
    rw [Submonoid.coe_mul, hsign, hone]
    simp
  have hsome : ∀ (σ : Fin 2) (p q : Fin N) (x : Fin 2),
      (((rowWt D R h (some (σ, p, q, x)) : ℝ) / D : ℝ) : ℂ) •
          (selectPauliTerm (rowTerm h (some (σ, p, q, x)))).1 =
        ((R : ℂ)⁻¹ * ((coef (hRnd D R h) (σ, p, q, x) : ℝ) : ℂ)) •
          (selectPauliString (pRow N (σ, p, q, x))).1 := by
    intro σ p q x
    have hsd : (selectPauliTerm (rowTerm h (some (σ, p, q, x)))).1 =
        (if (if p = q then decide (0 ≤ h p p) else decide (h p q < 0)) = true then
          (-1 : Operator (2 ^ (2 * N))) else 1) * (selectPauliString (pRow N (σ, p, q, x))).1 := by
      show (selectPauliSign (2 * N) _ * selectPauliString _).1 = _
      rw [Submonoid.coe_mul, hsign]
      rfl
    rw [hsd]
    show (((wt D R (h p q) : ℝ) / D : ℝ) : ℂ) • _ = _
    by_cases hpq : p = q
    · subst hpq
      by_cases h0 : 0 ≤ h p p
      · have hs : (if (if p = p then decide (0 ≤ h p p) else decide (h p p < 0)) = true then
            (-1 : Operator (2 ^ (2 * N))) else 1) = -1 := by simp [h0]
        have e : coef (hRnd D R h) (σ, p, p, x) = -(4 * R * wt D R (h p p) / D) / 4 := by
          simp [coef, hRnd, sgn, h0]
        rw [hs, e, neg_one_mul, smul_neg, ← neg_smul]
        congr 1
        push_cast
        field_simp
      · have hs : (if (if p = p then decide (0 ≤ h p p) else decide (h p p < 0)) = true then
            (-1 : Operator (2 ^ (2 * N))) else 1) = 1 := by simp [h0]
        have e : coef (hRnd D R h) (σ, p, p, x) = (4 * R * wt D R (h p p) / D) / 4 := by
          simp [coef, hRnd, sgn, h0]
        rw [hs, e, one_mul]
        congr 1
        push_cast
        field_simp
    · by_cases h0 : h p q < 0
      · have hs : (if (if p = q then decide (0 ≤ h p p) else decide (h p q < 0)) = true then
            (-1 : Operator (2 ^ (2 * N))) else 1) = -1 := by simp [hpq, h0]
        have e : coef (hRnd D R h) (σ, p, q, x) = -(4 * R * wt D R (h p q) / D) / 4 := by
          simp [coef, hRnd, sgn, h0, hpq, not_le.mpr h0]
        rw [hs, e, neg_one_mul, smul_neg, ← neg_smul]
        congr 1
        push_cast
        field_simp
      · have hs : (if (if p = q then decide (0 ≤ h p p) else decide (h p q < 0)) = true then
            (-1 : Operator (2 ^ (2 * N))) else 1) = 1 := by simp [hpq, h0]
        have e : coef (hRnd D R h) (σ, p, q, x) = (4 * R * wt D R (h p q) / D) / 4 := by
          simp [coef, hRnd, sgn, h0, hpq, not_lt.mp h0]
        rw [hs, e, one_mul]
        congr 1
        push_cast
        field_simp
  have hrhs : ((R : ℝ) : ℂ)⁻¹ • (heffM0 D R h - ((offM0 D R h : ℝ) : ℂ) • 1) =
      (((rowWt D R h none : ℝ) / D : ℝ) : ℂ) • (1 : Operator (2 ^ (2 * N))) +
        ∑ r : RowIdx N, ((R : ℂ)⁻¹ * ((coef (hRnd D R h) r : ℝ) : ℂ)) •
          (selectPauliString (pRow N r)).1 := by
    have e1 : ((R : ℝ) : ℂ)⁻¹ • ∑ r : RowIdx N, ((coef (hRnd D R h) r : ℝ) : ℂ) •
        (selectPauliString (pRow N r)).1 =
        ∑ r : RowIdx N, ((R : ℂ)⁻¹ * ((coef (hRnd D R h) r : ℝ) : ℂ)) •
          (selectPauliString (pRow N r)).1 := by
      rw [Finset.smul_sum]
      simp only [smul_smul, Complex.ofReal_natCast]
    unfold heffM0 offM0
    rw [smul_sub, smul_add, e1]
    simp only [smul_smul]
    push_cast
    match_scalars <;> first | done | (field_simp; try ring)
  rw [hnone, hrhs]
  congr 1
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  obtain ⟨σ, p, q, x⟩ := r
  exact hsome σ p q x

end QC14
