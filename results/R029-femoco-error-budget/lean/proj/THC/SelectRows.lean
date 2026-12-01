/-
Copyright 2026 QC14 contributors. Licensed under the Apache License, Version 2.0.
-/
module

public import THC.RowProgram

/-!
# SELECT over the `2N` orbital-reflection rows (QC14 milestone B, B4)

SELECT runs the B3 row programs for `r = 0, …, 2N-1` in sequence (row `r = 2ℓ + σ` uses the
angles `k ℓ`, spin `σ` and sign bit `s ℓ`). Each row is `ctrlOp r V_r = 1 + P_r (sys V_r - 1)`;
the index projectors are orthogonal and commute with every system operator, so the product is
`1 + Σ_r P_r (sys V_r - 1) = Σ_j P_j sys(W_j)` with `W_j = V_j` for `j < 2N` and `W_j = 1` for the
other index values (the identity filler and the unused padding).
-/

@[expose] public section

namespace QC14.SelectRows

open QuantumComputation QuantumComputation.Specs Matrix Finset
open QuantumComputation.Specs.ArcsinImpl
open Operator QProg Function
open QC14.Catalytic QC14.GivensPlane QC14.GivensCascade QC14.SpinBlock QC14.RowProgram
open QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution.GivensOps
open QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution.OrbitalBridge
  (orbitalReflection)
open scoped Matrix

variable {n : ℕ}

/-! ## Index projectors -/

theorem idxProj_mul_self (N bI r : ℕ) (hr : r < 2 ^ bI) :
    idxProj N bI r hr * idxProj N bI r hr = idxProj N bI r hr := by
  unfold idxProj
  exact QRegister.basisOutcomeProjector_mul_self _ _

theorem idxProj_mul_of_ne (N bI r r' : ℕ) (hr : r < 2 ^ bI) (hr' : r' < 2 ^ bI) (hne : r ≠ r') :
    idxProj N bI r hr * idxProj N bI r' hr' = 0 := by
  have hne' : (⟨r, hr⟩ : Fin (2 ^ bI)) ≠ ⟨r', hr'⟩ := fun h ↦ hne (congrArg Fin.val h)
  unfold idxProj QRegister.basisOutcomeProjector
  rw [← QRegister.embedMatrix_mul, compProj_mul_of_ne hne', QRegister.embedMatrix_zero]

theorem sum_idxProj (N bI : ℕ) : ∑ j : Fin (2 ^ bI), idxProj N bI j.val j.2 = 1 := by
  have h : ∑ j : Fin (2 ^ bI), compProj (⟨j.val, j.2⟩ : Fin (2 ^ bI)) = 1 := compProj_sum
  have h2 := QRegister.embedMatrix_sum (idxReg N bI) Finset.univ
    (fun j : Fin (2 ^ bI) ↦ compProj (⟨j.val, j.2⟩ : Fin (2 ^ bI)))
  rw [h, QRegister.embedMatrix_one] at h2
  exact h2.symm

theorem idxProj_comm_sys (N bI r : ℕ) (hr : r < 2 ^ bI) (A : Operator (2 ^ (2 * N))) :
    idxProj N bI r hr * (sysReg N bI).embedMatrix A =
      (sysReg N bI).embedMatrix A * idxProj N bI r hr := by
  have hSI : (sysReg N bI).DisjointWires (idxReg N bI) :=
    QRegister.block_disjoint_of_le 0 (2 * N) (2 * N) bI (by omega) le_rfl (by omega)
  unfold idxProj QRegister.basisOutcomeProjector
  exact (QRegister.embedMatrix_comm_of_disjoint _ _ hSI _ _).symm

private theorem idxProj_conjTranspose (N bI r : ℕ) (hr : r < 2 ^ bI) :
    (idxProj N bI r hr)ᴴ = idxProj N bI r hr :=
  QRegister.basisOutcomeProjector_conjTranspose _ _

private theorem idxProj_comm_X (N bI r : ℕ) (hr : r < 2 ^ bI) (A : Operator (2 ^ (2 * N))) :
    idxProj N bI r hr * ((sysReg N bI).embedMatrix A - 1) =
      ((sysReg N bI).embedMatrix A - 1) * idxProj N bI r hr := by
  rw [Matrix.mul_sub, Matrix.sub_mul, idxProj_comm_sys, Matrix.mul_one, Matrix.one_mul]

private theorem sum_mul_sum' {M : Type*} [NonUnitalNonAssocSemiring M] {ι : Type*} [Fintype ι]
    (T : ι → M) : (∑ j, T j) * (∑ j, T j) = ∑ i, ∑ j, T i * T j := by
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [Finset.mul_sum]

private theorem T_mul (N bI : ℕ) (i j : Fin (2 ^ bI)) (A B : Operator (2 ^ (2 * N))) :
    idxProj N bI i.val i.2 * (sysReg N bI).embedMatrix A *
        (idxProj N bI j.val j.2 * (sysReg N bI).embedMatrix B) =
      (idxProj N bI i.val i.2 * idxProj N bI j.val j.2) * (sysReg N bI).embedMatrix (A * B) := by
  rw [QRegister.embedMatrix_mul]
  calc _ = idxProj N bI i.val i.2 * ((sysReg N bI).embedMatrix A * idxProj N bI j.val j.2) *
          (sysReg N bI).embedMatrix B := by simp only [Matrix.mul_assoc]
    _ = idxProj N bI i.val i.2 * (idxProj N bI j.val j.2 * (sysReg N bI).embedMatrix A) *
          (sysReg N bI).embedMatrix B := by rw [← idxProj_comm_sys N bI j.val j.2 A]
    _ = _ := by simp only [Matrix.mul_assoc]

/-! ## The orbital reflection is Hermitian and squares to one -/

private theorem s_neg_one_pow (e : ℕ) : ((-1 : ℂ) ^ e) * (-1 : ℂ) ^ e = 1 := by
  rw [← mul_pow]; norm_num

private theorem s_sign_mul_self (N : ℕ) (σ : Fin 2) :
    diagonal (parityFixSign N σ) * diagonal (parityFixSign N σ) = 1 := by
  rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext i
  exact s_neg_one_pow _

private theorem s_sign_conjTranspose (N : ℕ) (σ : Fin 2) :
    (diagonal (parityFixSign N σ))ᴴ = diagonal (parityFixSign N σ) := by
  rw [Matrix.diagonal_conjTranspose]
  congr 1
  funext i
  simp [parityFixSign, star_pow]

private theorem herm_sq_embed {k m : ℕ} (r : QRegister k m)
    (Z : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℂ) (hh : Zᴴ = Z) (hs : Z * Z = 1) :
    (r.embedMatrix Z)ᴴ = r.embedMatrix Z ∧ r.embedMatrix Z * r.embedMatrix Z = 1 := by
  refine ⟨?_, ?_⟩
  · rw [← QRegister.embedMatrix_conjTranspose, hh]
  · rw [← QRegister.embedMatrix_mul, hs, QRegister.embedMatrix_one]

private theorem zq_h : (Qubit.Z.1 : Matrix (Fin (2 ^ 1)) (Fin (2 ^ 1)) ℂ)ᴴ = Qubit.Z.1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Qubit.Z]

private theorem zq_s : (Qubit.Z.1 : Matrix (Fin (2 ^ 1)) (Fin (2 ^ 1)) ℂ) * Qubit.Z.1 = 1 := by
  first
    | exact congrArg Subtype.val Qubit.Z_sq
    | (ext i j
       fin_cases i <;> fin_cases j <;> simp [Qubit.Z, Matrix.mul_apply, Fin.sum_univ_two])

private theorem embZ (N : ℕ) (w : Wire N) :
    ((QRegister.singleton w).embedMatrix Qubit.Z.1)ᴴ = (QRegister.singleton w).embedMatrix Qubit.Z.1 ∧
      (QRegister.singleton w).embedMatrix Qubit.Z.1 * (QRegister.singleton w).embedMatrix Qubit.Z.1 = 1 :=
  herm_sq_embed _ _ zq_h zq_s

private theorem refl_abstract {d : Type*} [Fintype d] [DecidableEq d] (D A B C : Matrix d d ℂ)
    (hDD : D * D = 1) (hDh : Dᴴ = D) (hBB : B * B = 1) (hBh : Bᴴ = B)
    (hA : Aᴴ = C) (hCA : C * A = 1) (hAC : A * C = 1) :
    (D * A * B * (C * D))ᴴ = D * A * B * (C * D) ∧
      (D * A * B * (C * D)) * (D * A * B * (C * D)) = 1 := by
  have hC : Cᴴ = A := by rw [← hA, Matrix.conjTranspose_conjTranspose]
  constructor
  · simp only [Matrix.conjTranspose_mul, hDh, hBh, hA, hC]
    simp only [Matrix.mul_assoc]
  · calc D * A * B * (C * D) * (D * A * B * (C * D))
        = D * A * B * (C * (D * D) * A) * B * (C * D) := by simp only [Matrix.mul_assoc]
      _ = D * A * B * (C * A) * B * (C * D) := by rw [hDD, Matrix.mul_one]
      _ = D * A * (B * B) * (C * D) := by
          rw [hCA]; simp only [Matrix.mul_one, Matrix.mul_assoc]
      _ = D * (A * C) * D := by
          rw [hBB]; simp only [Matrix.mul_one, Matrix.mul_assoc]
      _ = 1 := by rw [hAC, Matrix.mul_one, hDD]

private theorem refl_core {N : ℕ} (σ : Fin 2) (U Zm : Operator (2 ^ N))
    (R : Operator (2 ^ (2 * N))) (hUU : U * Uᴴ = 1) (hUU' : Uᴴ * U = 1) (hZh : Zmᴴ = Zm)
    (hZZ : Zm * Zm = 1)
    (hR : R = diagonal (parityFixSign N σ) * (spinReg N σ).embedMatrix (Uᴴ * Zm * U) *
      diagonal (parityFixSign N σ)) :
    Rᴴ = R ∧ R * R = 1 := by
  have hA : ((spinReg N σ).embedMatrix Uᴴ)ᴴ = (spinReg N σ).embedMatrix U := by
    rw [← QRegister.embedMatrix_conjTranspose, Matrix.conjTranspose_conjTranspose]
  have hCA : (spinReg N σ).embedMatrix U * (spinReg N σ).embedMatrix Uᴴ = 1 := by
    rw [← QRegister.embedMatrix_mul, hUU, QRegister.embedMatrix_one]
  have hAC : (spinReg N σ).embedMatrix Uᴴ * (spinReg N σ).embedMatrix U = 1 := by
    rw [← QRegister.embedMatrix_mul, hUU', QRegister.embedMatrix_one]
  obtain ⟨hBh, hBB⟩ := herm_sq_embed (spinReg N σ) Zm hZh hZZ
  have hR' : R = diagonal (parityFixSign N σ) * (spinReg N σ).embedMatrix Uᴴ *
      (spinReg N σ).embedMatrix Zm *
      ((spinReg N σ).embedMatrix U * diagonal (parityFixSign N σ)) := by
    rw [hR, QRegister.embedMatrix_mul, QRegister.embedMatrix_mul]
    simp only [Matrix.mul_assoc]
  rw [hR']
  exact refl_abstract _ _ _ _ (s_sign_mul_self N σ) (s_sign_conjTranspose N σ) hBB hBh hA hCA hAC

private theorem orbR_herm_sq (N : ℕ) [NeZero N] (beth : ℕ) (k : Fin N → ℤ) (σ : Fin 2) :
    (orbitalReflection N (givensLeaf beth k) σ)ᴴ = orbitalReflection N (givensLeaf beth k) σ ∧
      orbitalReflection N (givensLeaf beth k) σ * orbitalReflection N (givensLeaf beth k) σ = 1 := by
  have hz := givensCascadeUnitary_conj_pauliZ0 N beth k
  simp only at hz
  have hUU : (givensCascadeUnitary N beth k).1 * (givensCascadeUnitary N beth k).1ᴴ = 1 := by
    rw [← Matrix.star_eq_conjTranspose]
    exact (givensCascadeUnitary N beth k).2.2
  have hUU' : (givensCascadeUnitary N beth k).1ᴴ * (givensCascadeUnitary N beth k).1 = 1 := by
    rw [← Matrix.star_eq_conjTranspose]
    exact (givensCascadeUnitary N beth k).2.1
  have hR := orbitalReflection_eq_parityFix N (givensLeaf beth k) σ
  rw [← hz] at hR
  exact refl_core σ _ _ _ hUU hUU' (embZ N _).1 (embZ N _).2 hR

/-! ## Rows and the SELECT operator -/

/-- Row `r = 2ℓ + σ`: `(-1)^{s ℓ} R_{k ℓ, σ}`. -/
noncomputable def rowV {N : ℕ} (beth : ℕ) (k : Fin N → Fin N → ℤ) (s : Fin N → Bool)
    (r : Fin (2 * N)) : Operator (2 ^ (2 * N)) :=
  (if s ⟨r.val / 2, by omega⟩ then (-1 : ℂ) else 1) •
    orbitalReflection N (givensLeaf beth (k ⟨r.val / 2, by omega⟩)) ⟨r.val % 2, by omega⟩

private theorem sum_fin_extend {M : Type*} [AddCommMonoid M] {a b : ℕ} (h : a ≤ b)
    (f : Fin a → M) (g : Fin b → M) (hg : ∀ j : Fin b, a ≤ j.val → g j = 0)
    (hfg : ∀ i : Fin a, f i = g (Fin.castLE h i)) : ∑ i, f i = ∑ j, g j := by
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (Fin.castLE h)))
    (fun j _ hj ↦ hg j (by
      by_contra hlt
      exact hj (Finset.mem_image.mpr ⟨⟨j.val, by omega⟩, Finset.mem_univ _,
        Fin.ext (by first | rfl | simp)⟩))),
    Finset.sum_image (fun x _ y _ hxy ↦ Fin.castLE_injective h hxy)]
  exact Finset.sum_congr rfl fun i _ ↦ hfg i

/-- The block operator for index value `j`: `rowV j` for `j < 2N`, else the identity. -/
noncomputable def selW {N : ℕ} (beth bI : ℕ) (k : Fin N → Fin N → ℤ) (s : Fin N → Bool)
    (j : Fin (2 ^ bI)) : Operator (2 ^ (2 * N)) :=
  if h : j.val < 2 * N then rowV beth k s ⟨j.val, h⟩ else 1

private theorem rowV_herm_sq {N : ℕ} [NeZero N] (beth : ℕ) (k : Fin N → Fin N → ℤ)
    (s : Fin N → Bool) (r : Fin (2 * N)) :
    (rowV beth k s r)ᴴ = rowV beth k s r ∧ rowV beth k s r * rowV beth k s r = 1 := by
  obtain ⟨h1, h2⟩ := orbR_herm_sq N beth (k ⟨r.val / 2, by omega⟩) ⟨r.val % 2, by omega⟩
  unfold rowV
  constructor
  · split_ifs <;> simp [Matrix.conjTranspose_smul, h1]
  · split_ifs <;> simp [Matrix.smul_mul, Matrix.mul_smul, smul_smul, h2]

theorem selW_conjTranspose {N : ℕ} (beth bI : ℕ) (k : Fin N → Fin N → ℤ) (s : Fin N → Bool)
    (j : Fin (2 ^ bI)) : (selW beth bI k s j)ᴴ = selW beth bI k s j := by
  unfold selW
  by_cases h : j.val < 2 * N
  · haveI : NeZero N := ⟨by omega⟩
    rw [dif_pos h]
    exact (rowV_herm_sq beth k s _).1
  · rw [dif_neg h]
    exact Matrix.conjTranspose_one

theorem selW_mul_self {N : ℕ} (beth bI : ℕ) (k : Fin N → Fin N → ℤ) (s : Fin N → Bool)
    (j : Fin (2 ^ bI)) : selW beth bI k s j * selW beth bI k s j = 1 := by
  unfold selW
  by_cases h : j.val < 2 * N
  · haveI : NeZero N := ⟨by omega⟩
    rw [dif_pos h]
    exact (rowV_herm_sq beth k s _).2
  · rw [dif_neg h]
    exact Matrix.one_mul _

/-- `1 + Σ_{r < m} P_r (sys V_r - 1)`. -/
noncomputable def selectPrefixOp (N bI beth : ℕ) (k : Fin N → Fin N → ℤ) (s : Fin N → Bool)
    (h2N : 2 * N ≤ 2 ^ bI) (m : ℕ) : Operator (2 ^ (2 * N + bI)) :=
  1 + ∑ r ∈ univ.filter (fun r : Fin (2 * N) ↦ r.val < m),
    idxProj N bI r.val (by omega) * ((sysReg N bI).embedMatrix (rowV beth k s r) - 1)

/-- The SELECT operator `1 + Σ_r P_r (sys V_r - 1)`. -/
noncomputable def selectOp (N bI beth : ℕ) (k : Fin N → Fin N → ℤ) (s : Fin N → Bool)
    (h2N : 2 * N ≤ 2 ^ bI) : Operator (2 ^ (2 * N + bI)) :=
  selectPrefixOp N bI beth k s h2N (2 * N)

theorem selectOp_eq_sum (N bI beth : ℕ) (k : Fin N → Fin N → ℤ) (s : Fin N → Bool)
    (h2N : 2 * N ≤ 2 ^ bI) :
    selectOp N bI beth k s h2N =
      ∑ j : Fin (2 ^ bI), idxProj N bI j.val j.2 * (sysReg N bI).embedMatrix (selW beth bI k s j) := by
  have hsum : ∑ j : Fin (2 ^ bI),
        idxProj N bI j.val j.2 * (sysReg N bI).embedMatrix (selW beth bI k s j) =
      1 + ∑ j : Fin (2 ^ bI),
        idxProj N bI j.val j.2 * ((sysReg N bI).embedMatrix (selW beth bI k s j) - 1) := by
    calc _ = ∑ j : Fin (2 ^ bI), (idxProj N bI j.val j.2 +
            idxProj N bI j.val j.2 * ((sysReg N bI).embedMatrix (selW beth bI k s j) - 1)) :=
          Finset.sum_congr rfl fun j _ ↦ by rw [Matrix.mul_sub, Matrix.mul_one]; abel
      _ = (∑ j : Fin (2 ^ bI), idxProj N bI j.val j.2) + ∑ j : Fin (2 ^ bI),
            idxProj N bI j.val j.2 * ((sysReg N bI).embedMatrix (selW beth bI k s j) - 1) :=
          Finset.sum_add_distrib
      _ = _ := by rw [sum_idxProj]
  rw [hsum]
  have hfilt : (univ.filter (fun r : Fin (2 * N) ↦ r.val < 2 * N)) = univ :=
    Finset.filter_true_of_mem fun r _ ↦ r.2
  unfold selectOp selectPrefixOp
  rw [hfilt]
  congr 1
  refine sum_fin_extend h2N _ _ ?_ ?_
  · intro j hj
    show idxProj N bI j.val j.2 * ((sysReg N bI).embedMatrix (selW beth bI k s j) - 1) = 0
    have hn : ¬ j.val < 2 * N := by omega
    have h1 : selW beth bI k s j = 1 := dif_neg hn
    rw [h1, QRegister.embedMatrix_one, sub_self, Matrix.mul_zero]
  · intro i
    have hlt : (Fin.castLE h2N i).val < 2 * N := i.2
    have e : selW beth bI k s (Fin.castLE h2N i) = rowV beth k s i := by
      first | exact dif_pos hlt | (unfold selW; simp [hlt])
    exact congrArg (fun X ↦ idxProj N bI i.val (by omega) * ((sysReg N bI).embedMatrix X - 1))
      e.symm

theorem selectOp_mem (N bI beth : ℕ) (k : Fin N → Fin N → ℤ) (s : Fin N → Bool)
    (h2N : 2 * N ≤ 2 ^ bI) :
    selectOp N bI beth k s h2N ∈ Matrix.unitaryGroup (Fin (2 ^ (2 * N + bI))) ℂ := by
  rw [selectOp_eq_sum, Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
  have hh : (∑ j : Fin (2 ^ bI),
        idxProj N bI j.val j.2 * (sysReg N bI).embedMatrix (selW beth bI k s j))ᴴ =
      ∑ j : Fin (2 ^ bI),
        idxProj N bI j.val j.2 * (sysReg N bI).embedMatrix (selW beth bI k s j) := by
    rw [Matrix.conjTranspose_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Matrix.conjTranspose_mul, ← QRegister.embedMatrix_conjTranspose, selW_conjTranspose,
      idxProj_conjTranspose]
    exact (idxProj_comm_sys N bI j.val j.2 _).symm
  have hdiag : ∀ i : Fin (2 ^ bI), ∑ j : Fin (2 ^ bI),
      (idxProj N bI i.val i.2 * (sysReg N bI).embedMatrix (selW beth bI k s i)) *
        (idxProj N bI j.val j.2 * (sysReg N bI).embedMatrix (selW beth bI k s j)) =
      idxProj N bI i.val i.2 := by
    intro i
    rw [Finset.sum_eq_single i]
    · rw [T_mul, idxProj_mul_self, selW_mul_self, QRegister.embedMatrix_one, Matrix.mul_one]
    · intro j _ hj
      rw [T_mul, idxProj_mul_of_ne N bI i.val j.val i.2 j.2 (fun h ↦ hj (Fin.ext h.symm)),
        Matrix.zero_mul]
    · intro h
      exact absurd (Finset.mem_univ i) h
  rw [hh]
  exact (sum_mul_sum' _).trans ((Finset.sum_congr rfl fun i _ ↦ hdiag i).trans (sum_idxProj N bI))

private theorem prod_zero {M : Type*} [Ring M] (Pm Pr Xm Xr : M) (hc : Pr * Xm = Xm * Pr)
    (h0 : Pm * Pr = 0) : Pm * Xm * (Pr * Xr) = 0 := by
  calc Pm * Xm * (Pr * Xr) = Pm * (Xm * Pr) * Xr := by simp only [mul_assoc]
    _ = Pm * (Pr * Xm) * Xr := by rw [hc]
    _ = (Pm * Pr) * Xm * Xr := by simp only [mul_assoc]
    _ = 0 := by rw [h0]; simp

private theorem one_add_mul {M : Type*} [Ring M] (A B : M) (h : A * B = 0) :
    (1 + A) * (1 + B) = 1 + (A + B) := by
  calc (1 + A) * (1 + B) = 1 + A + B + A * B := by
        first | noncomm_ring | (simp only [add_mul, mul_add, one_mul, mul_one]; abel)
    _ = 1 + (A + B) := by rw [h]; abel

/-- One more row: `ctrlOp m V_m * prefix(m) = prefix(m+1)`. -/
theorem ctrlOp_mul_selectPrefixOp (N bI beth : ℕ) (k : Fin N → Fin N → ℤ) (s : Fin N → Bool)
    (h2N : 2 * N ≤ 2 ^ bI) (m : ℕ) (hm : m < 2 * N) :
    ctrlOp N bI m (by omega) (rowV beth k s ⟨m, hm⟩) * selectPrefixOp N bI beth k s h2N m =
      selectPrefixOp N bI beth k s h2N (m + 1) := by
  have hF : (univ.filter (fun r : Fin (2 * N) ↦ r.val < m + 1)) =
      insert (⟨m, hm⟩ : Fin (2 * N)) (univ.filter (fun r : Fin (2 * N) ↦ r.val < m)) := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff,
      Fin.val_mk]
    omega
  have hnot : (⟨m, hm⟩ : Fin (2 * N)) ∉ (univ.filter (fun r : Fin (2 * N) ↦ r.val < m)) := by
    simp
  have hAB : (idxProj N bI m (by omega) * ((sysReg N bI).embedMatrix (rowV beth k s ⟨m, hm⟩) - 1)) *
      ∑ r ∈ univ.filter (fun r : Fin (2 * N) ↦ r.val < m),
        idxProj N bI r.val (by omega) * ((sysReg N bI).embedMatrix (rowV beth k s r) - 1) = 0 := by
    rw [Finset.mul_sum]
    apply Finset.sum_eq_zero
    intro r hr
    have hrm : r.val ≠ m := by
      have := (Finset.mem_filter.mp hr).2
      omega
    exact prod_zero _ _ _ _ (idxProj_comm_X N bI r.val (by omega) _)
      (idxProj_mul_of_ne N bI m r.val (by omega) (by omega) (Ne.symm hrm))
  unfold selectPrefixOp ctrlOp
  rw [hF, Finset.sum_insert hnot]
  exact one_add_mul _ _ hAB

/-! ## The SELECT program -/

/-- Rows `0, …, m-1` in sequence. -/
noncomputable def selectPrefix {Var : Type} (v : Var) (beth : ℕ) {N bI : ℕ}
    (k : Fin N → Fin N → ℤ) (s : Fin N → Bool) (rTI : QRegister (2 * N + bI) n)
    (rA : QRegister (bI + 1) n) (rK : QRegister (2 * beth) n) (rCat : QRegister beth n)
    (hTA : ∀ i j, rTI i ≠ rA j) (hcT : rCat.DisjointWires rTI) :
    (m : ℕ) → m ≤ 2 * N → DynamicCircuit Var n
  | 0, _ => .circuit .identity
  | m + 1, h =>
      haveI : NeZero N := ⟨by omega⟩
      .seq (selectPrefix v beth k s rTI rA rK rCat hTA hcT m (by omega))
        (rowProgram v beth (k ⟨m / 2, by omega⟩) ⟨m % 2, by omega⟩ m (s ⟨m / 2, by omega⟩)
          rTI rA rK rCat hTA hcT)

/-- SELECT: all `2N` rows. -/
noncomputable def selectProgram {Var : Type} (v : Var) (beth : ℕ) {N bI : ℕ}
    (k : Fin N → Fin N → ℤ) (s : Fin N → Bool) (rTI : QRegister (2 * N + bI) n)
    (rA : QRegister (bI + 1) n) (rK : QRegister (2 * beth) n) (rCat : QRegister beth n)
    (hTA : ∀ i j, rTI i ≠ rA j) (hcT : rCat.DisjointWires rTI) : DynamicCircuit Var n :=
  selectPrefix v beth k s rTI rA rK rCat hTA hcT (2 * N) le_rfl

private theorem selectPrefix_succ {Var : Type} (v : Var) (beth : ℕ) {N bI : ℕ} [NeZero N]
    (k : Fin N → Fin N → ℤ) (s : Fin N → Bool) (rTI : QRegister (2 * N + bI) n)
    (rA : QRegister (bI + 1) n) (rK : QRegister (2 * beth) n) (rCat : QRegister beth n)
    (hTA : ∀ i j, rTI i ≠ rA j) (hcT : rCat.DisjointWires rTI) (m : ℕ) (h : m + 1 ≤ 2 * N) :
    selectPrefix v beth k s rTI rA rK rCat hTA hcT (m + 1) h =
      .seq (selectPrefix v beth k s rTI rA rK rCat hTA hcT m (by omega))
        (rowProgram v beth (k ⟨m / 2, by omega⟩) ⟨m % 2, by omega⟩ m (s ⟨m / 2, by omega⟩)
          rTI rA rK rCat hTA hcT) := by
  first | rfl | simp [selectPrefix]

theorem selectPrefix_catKet {Var : Type} [DecidableEq Var] [NeZero (2 ^ n)] (v : Var)
    (beth : ℕ) {N bI : ℕ} (k : Fin N → Fin N → ℤ) (s : Fin N → Bool)
    (h2N : 2 * N ≤ 2 ^ bI) (rTI : QRegister (2 * N + bI) n) (rA : QRegister (bI + 1) n)
    (rK : QRegister (2 * beth) n) (rCat : QRegister beth n) (hTA : ∀ i j, rTI i ≠ rA j)
    (hcT : rCat.DisjointWires rTI) (hAK : rA.DisjointWires rK)
    (hsc : (rA.concat rK hAK).DisjointWires rCat)
    (hdisj : rTI.DisjointWires ((rA.concat rK hAK).concat rCat hsc)) (m : ℕ) (hm : m ≤ 2 * N) :
    ∃ U : Unitary (2 ^ (2 * N + bI)),
      U.1 = selectPrefixOp N bI beth k s h2N m ∧
      CatKet rTI (rA.concat rK hAK) rCat hsc
        (selectPrefix v beth k s rTI rA rK rCat hTA hcT m hm).compile U := by
  induction m with
  | zero =>
      have h := CatKet.circuit (Var := Var) rTI (rA.concat rK hAK) rCat hsc
        (Circuit.identity : Circuit (2 * N + bI))
      refine ⟨Circuit.eval Circuit.identity, ?_, ?_⟩
      · first | simp [selectPrefixOp] | (unfold selectPrefixOp; simp)
      · have e : selectPrefix v beth k s rTI rA rK rCat hTA hcT 0 hm =
            .circuit Circuit.identity := rfl
        rw [e]
        simp only [DynamicCircuit.compile_circuit]
        exact h
  | succ m ih =>
      haveI : NeZero N := ⟨by omega⟩
      obtain ⟨Up, hUp, hcp⟩ := ih (by omega)
      obtain ⟨Ur, hUr, hcr⟩ := row_catKet v beth (k ⟨m / 2, by omega⟩) ⟨m % 2, by omega⟩ m
        (by omega) (s ⟨m / 2, by omega⟩) rTI rA rK rCat hTA hcT hAK hsc hdisj
      refine ⟨Ur * Up, ?_, ?_⟩
      · have e : (Ur * Up).1 = Ur.1 * Up.1 := rfl
        rw [e, hUr, hUp]
        exact ctrlOp_mul_selectPrefixOp N bI beth k s h2N m (by omega)
      · rw [selectPrefix_succ v beth k s rTI rA rK rCat hTA hcT m hm]
        simp only [DynamicCircuit.compile_seq]
        exact CatKet.seq hdisj hcp hcr

theorem select_catKet {Var : Type} [DecidableEq Var] [NeZero (2 ^ n)] (v : Var)
    (beth : ℕ) {N bI : ℕ} (k : Fin N → Fin N → ℤ) (s : Fin N → Bool)
    (h2N : 2 * N ≤ 2 ^ bI) (rTI : QRegister (2 * N + bI) n) (rA : QRegister (bI + 1) n)
    (rK : QRegister (2 * beth) n) (rCat : QRegister beth n) (hTA : ∀ i j, rTI i ≠ rA j)
    (hcT : rCat.DisjointWires rTI) (hAK : rA.DisjointWires rK)
    (hsc : (rA.concat rK hAK).DisjointWires rCat)
    (hdisj : rTI.DisjointWires ((rA.concat rK hAK).concat rCat hsc)) :
    ∃ U : Unitary (2 ^ (2 * N + bI)),
      U.1 = selectOp N bI beth k s h2N ∧
      CatKet rTI (rA.concat rK hAK) rCat hsc
        (selectProgram v beth k s rTI rA rK rCat hTA hcT).compile U :=
  selectPrefix_catKet v beth k s h2N rTI rA rK rCat hTA hcT hAK hsc hdisj (2 * N) le_rfl

private theorem selectPrefix_count {Var : Type} (v : Var) (beth : ℕ) {N bI : ℕ}
    (k : Fin N → Fin N → ℤ) (s : Fin N → Bool) (rTI : QRegister (2 * N + bI) n)
    (rA : QRegister (bI + 1) n) (rK : QRegister (2 * beth) n) (rCat : QRegister beth n)
    (hTA : ∀ i j, rTI i ≠ rA j) (hcT : rCat.DisjointWires rTI) (m : ℕ) (hm : m ≤ 2 * N) :
    (selectPrefix v beth k s rTI rA rK rCat hTA hcT m hm).count PrimitiveGate.TOFF = 0 ∧
      (selectPrefix v beth k s rTI rA rK rCat hTA hcT m hm).count PrimitiveGate.T ≤
        m * (16 * (N - 1) * (beth - 1) + 8 * bI) := by
  induction m with
  | zero =>
      have e : selectPrefix v beth k s rTI rA rK rCat hTA hcT 0 hm =
          .circuit Circuit.identity := rfl
      rw [e]
      exact ⟨by simp [DynamicCircuit.count, Circuit.count_identity],
        by simp [DynamicCircuit.count, Circuit.count_identity]⟩
  | succ m ih =>
      haveI : NeZero N := ⟨by omega⟩
      obtain ⟨h1, h2⟩ := ih (by omega)
      obtain ⟨r1, r2⟩ := row_count v beth (k ⟨m / 2, by omega⟩) ⟨m % 2, by omega⟩ m
        (s ⟨m / 2, by omega⟩) rTI rA rK rCat hTA hcT
      rw [selectPrefix_succ v beth k s rTI rA rK rCat hTA hcT m hm]
      simp only [DynamicCircuit.count]
      refine ⟨by omega, ?_⟩
      calc _ ≤ m * (16 * (N - 1) * (beth - 1) + 8 * bI) +
            (16 * (N - 1) * (beth - 1) + 8 * bI) := Nat.add_le_add h2 r2
        _ = (m + 1) * (16 * (N - 1) * (beth - 1) + 8 * bI) := by ring

theorem select_count {Var : Type} (v : Var) (beth : ℕ) {N bI : ℕ}
    (k : Fin N → Fin N → ℤ) (s : Fin N → Bool) (rTI : QRegister (2 * N + bI) n)
    (rA : QRegister (bI + 1) n) (rK : QRegister (2 * beth) n) (rCat : QRegister beth n)
    (hTA : ∀ i j, rTI i ≠ rA j) (hcT : rCat.DisjointWires rTI) :
    (selectProgram v beth k s rTI rA rK rCat hTA hcT).count PrimitiveGate.TOFF = 0 ∧
      (selectProgram v beth k s rTI rA rK rCat hTA hcT).count PrimitiveGate.T ≤
        2 * N * (16 * (N - 1) * (beth - 1) + 8 * bI) :=
  selectPrefix_count v beth k s rTI rA rK rCat hTA hcT (2 * N) le_rfl

end QC14.SelectRows
