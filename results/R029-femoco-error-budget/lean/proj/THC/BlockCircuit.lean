/-
Copyright 2026 QC14 contributors. Licensed under the Apache License, Version 2.0.
-/
module

public import QuantumSolutions.BlockEncoding.PreparePauliLCU

/-!
# Block circuit `PREPARE; SELECT; PREPARE†`

Layout on `N + (b + g)` data wires: system (`N`) first, then index (`b`), then garbage (`g`);
`b + g + 1` clean scratch wires. The circuit realizes `U = A† S A` exactly on clean scratch,
where `A` is the PREPARE baseline's unitary for the fibre function `F` on the index and
garbage wires, and `S` is the SELECT baseline's unitary on system and index wires. `U` is
Hermitian, and its top-left block is `∑ⱼ pⱼ · selⱼ` with `pⱼ = |F⁻¹(j)| / 2^g` exactly.

Both stages are the baselines' own circuits (`PrepareImpl.hPre`, `mkWires … .full`, as in
`PrepareImpl.count_prog`), and their exact ket actions (`PrepareImpl.sel_clean`,
`SelectPauliImpl.hkey_main`) give the `CE` statement, avoiding the global-phase freedom of
`RealizesCleanSubroutine`. Same construction as QC5's QubitizedWalk solution without the final
reflection.
-/

@[expose] public section

namespace QC14
open QuantumComputation QuantumComputation.Specs Matrix Operator Circuit Finset
open PrepareImpl SelectPauliImpl SelectPauliSteps

/-- Index and garbage wires inside the data register. -/
abbrev blkA (N b g : ℕ) : QRegister (b + g) (N + (b + g)) := QRegister.block N (b + g) le_rfl
/-- System and index wires inside the data register. -/
abbrev blkS (N b g : ℕ) : QRegister (N + b) (N + (b + g)) := QRegister.block 0 (N + b) (by omega)
/-- System wires inside the data register. -/
abbrev blkSys (N b g : ℕ) : QRegister N (N + (b + g)) := QRegister.block 0 N (by omega)

/-- The PREPARE baseline's unitary for the fibre function `F`. -/
noncomputable def prepU (b g : ℕ) (F : Fin (2 ^ g) → Fin (2 ^ b)) : Unitary (2 ^ (b + g)) :=
  selectPauliUnitary g b (2 ^ g) (tblOf b g F) * (hPre b g g le_rfl).eval

/-- `U = A† S A`. -/
noncomputable def blockU (N b g : ℕ) (F : Fin (2 ^ g) → Fin (2 ^ b)) {L : ℕ}
    (tbl : SelectPauliTable L N) : Unitary (2 ^ (N + (b + g))) :=
  star ((blkA N b g).embedUnitary (prepU b g F)) *
    (blkS N b g).embedUnitary (selectPauliUnitary b N (2 ^ b) (tblExt b N L tbl)) *
    (blkA N b g).embedUnitary (prepU b g F)


/-! ### Self-adjointness helpers -/

theorem embedUnitary_star' {k m : ℕ} (r : QRegister k m) (U : Unitary (2 ^ k)) :
    r.embedUnitary (star U) = star (r.embedUnitary U) := by
  apply Subtype.ext
  rw [QRegister.embedUnitary_val, Unitary.coe_star, Unitary.coe_star, QRegister.embedUnitary_val,
    Matrix.star_eq_conjTranspose, Matrix.star_eq_conjTranspose, QRegister.embedMatrix_conjTranspose]

theorem star_pauli (p : SelectPauli.Pauli) : star p.unitary = p.unitary := by
  apply Subtype.ext
  rw [Unitary.coe_star, Matrix.star_eq_conjTranspose]
  cases p
  · simp [SelectPauli.Pauli.unitary]
  all_goals
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [SelectPauli.Pauli.unitary, Qubit.X, Qubit.Y, Qubit.Z, Matrix.conjTranspose_apply]

theorem list_prod_selfAdjoint {M : Type*} [Monoid M] [StarMul M] :
    ∀ (l : List M), l.Pairwise Commute → (∀ x ∈ l, IsSelfAdjoint x) → IsSelfAdjoint l.prod
  | [], _, _ => by simp
  | a :: l, hp, hs => by
    rw [List.prod_cons]
    have hl := list_prod_selfAdjoint l (List.pairwise_cons.1 hp).2
      (fun x hx ↦ hs x (List.mem_cons_of_mem _ hx))
    have ha := hs a (by simp)
    have hc : Commute a l.prod :=
      Commute.list_prod_right l a (fun x hx ↦ (List.pairwise_cons.1 hp).1 x hx)
    exact (IsSelfAdjoint.commute_iff ha hl).1 hc

theorem star_selectPauliString {N : ℕ} (row : Fin N → SelectPauli.Pauli) :
    star (selectPauliString row) = selectPauliString row := by
  unfold selectPauliString
  refine (list_prod_selfAdjoint _ ?_ ?_).star_eq
  · rw [List.pairwise_ofFn]
    intro i j hij
    refine Subtype.ext ?_
    exact QRegister.embedMatrix_comm_of_disjoint _ _
      (QRegister.singleton_disjoint (ne_of_lt hij)) _ _
  · intro x hx
    obtain ⟨q, hq⟩ := List.mem_ofFn.1 hx
    subst hq
    show star _ = _
    rw [← embedUnitary_star', star_pauli]

theorem star_selectPauliSign (N : ℕ) (s : Bool) : star (selectPauliSign N s) = selectPauliSign N s := by
  cases s
  · simp [selectPauliSign]
  · apply Subtype.ext
    simp [selectPauliSign, Unitary.coe_star]

theorem selectPauliSign_commute (N : ℕ) (s : Bool) (X : Unitary (2 ^ N)) :
    Commute (selectPauliSign N s) X := by
  cases s
  · simp [selectPauliSign]
  · refine Subtype.ext ?_
    show (selectPauliSign N true).1 * X.1 = X.1 * (selectPauliSign N true).1
    simp [selectPauliSign]

theorem star_selectPauliTerm {N : ℕ} (t : Bool × (Fin N → SelectPauli.Pauli)) :
    star (selectPauliTerm t) = selectPauliTerm t := by
  rw [selectPauliTerm, star_mul, star_selectPauliString, star_selectPauliSign]
  exact (selectPauliSign_commute N t.1 _).eq.symm

theorem star_selectPauliBlock (b N L : ℕ) (tbl : SelectPauliTable L N) (j : Fin (2 ^ b)) :
    star (selectPauliBlock b N L tbl j) = selectPauliBlock b N L tbl j := by
  unfold selectPauliBlock
  split_ifs
  · exact star_selectPauliTerm _
  · exact star_one _

theorem star_selectPauliUnitary (b N L : ℕ) (tbl : SelectPauliTable L N) :
    star (selectPauliUnitary b N L tbl) = selectPauliUnitary b N L tbl := by
  apply Subtype.ext
  rw [Unitary.coe_star, Matrix.star_eq_conjTranspose]
  unfold selectPauliUnitary selectPauliBlockDiagonal
  simp only
  rw [Matrix.conjTranspose_submatrix, blockDiagonal_conjTranspose]
  congr 2
  funext k
  have := congrArg Subtype.val (star_selectPauliBlock b N L tbl k)
  rwa [Unitary.coe_star, Matrix.star_eq_conjTranspose] at this

/-! ### Clean-subspace helpers -/

theorem localIdx_eq_zero_iff {k m : ℕ} (r : QRegister k m) (β : BitAssignment m) :
    localIdx r β = 0 ↔ ∀ i, β (r i) = 0 := by
  constructor
  · intro h i
    exact SelectPauliBridge.bits_zero_of_localIdx_eq_zero r β h i
  · intro h
    have h' : (fun i ↦ β (r i)) = basisBits k 0 := by
      rw [basisBits_zero]; funext i; exact h i
    show (basisBits k).symm (fun i ↦ β (r i)) = 0
    rw [h']
    exact (basisBits k).symm_apply_apply 0

theorem localIdx_slice_zero {k m : ℕ} (r : QRegister k m) (a w : ℕ) (h : a + w ≤ k)
    (β : BitAssignment m) (h0 : localIdx r β = 0) : localIdx (r.slice a w h) β = 0 := by
  rw [localIdx_eq_zero_iff] at h0 ⊢
  intro i
  exact h0 _

theorem clean_ext {m k : ℕ} (rAnc : QRegister k m) (X Y : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ)
    (h : ∀ β, localIdx rAnc β = 0 → X.mulVec (ket β) = Y.mulVec (ket β)) :
    X * rAnc.basisOutcomeProjector 0 = Y * rAnc.basisOutcomeProjector 0 := by
  apply matrix_ext_ket
  intro β
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, basisOutcomeProjector_mulVec_ket]
  by_cases h0 : localIdx rAnc β = 0
  · rw [if_pos h0]; exact h β h0
  · rw [if_neg h0, Matrix.mulVec_zero, Matrix.mulVec_zero]

theorem chain_clean {M : Type*} [Semigroup M] {Q C₁ C₂ E₁ E₂ : M}
    (h₁ : C₁ * Q = E₁ * Q) (h₂ : C₂ * Q = E₂ * Q) (hc : E₁ * Q = Q * E₁) :
    C₂ * C₁ * Q = E₂ * E₁ * Q := by
  calc C₂ * C₁ * Q = C₂ * (C₁ * Q) := mul_assoc _ _ _
    _ = C₂ * (Q * E₁) := by rw [h₁, hc]
    _ = (C₂ * Q) * E₁ := (mul_assoc _ _ _).symm
    _ = E₂ * (Q * E₁) := by rw [h₂, mul_assoc]
    _ = E₂ * (E₁ * Q) := by rw [hc]
    _ = E₂ * E₁ * Q := (mul_assoc _ _ _).symm

theorem inv_clean {M : Type*} [Monoid M] {Q C Ci A u : M}
    (h : C * Q = A * Q) (hu : Q * u = u * Q) (hAu : A * u = 1) (hC : Ci * C = 1) :
    Ci * Q = u * Q := by
  have h1 : C * (u * Q) = Q := by
    calc C * (u * Q) = C * (Q * u) := by rw [hu]
      _ = (C * Q) * u := (mul_assoc _ _ _).symm
      _ = A * (Q * u) := by rw [h, mul_assoc]
      _ = A * (u * Q) := by rw [hu]
      _ = (A * u) * Q := (mul_assoc _ _ _).symm
      _ = Q := by rw [hAu, one_mul]
  calc Ci * Q = Ci * (C * (u * Q)) := by rw [h1]
    _ = (Ci * C) * (u * Q) := (mul_assoc _ _ _).symm
    _ = u * Q := by rw [hC, one_mul]

/-- Exact index probabilities of the prepared state. -/
theorem prepU_prob (b g : ℕ) (F : Fin (2 ^ g) → Fin (2 ^ b)) (j : Fin (2 ^ b)) :
    prepareIndexProb b g (fun y ↦ (prepU b g F).1 y 0) j =
      ((univ.filter fun σ ↦ F σ = j).card : ℝ) / 2 ^ g := by
  have h0 : ket (0 : BitAssignment (b + g)) = basisState (0 : Fin (2 ^ (b + g))) := by
    simp only [ket]
    congr 1
    exact (basisBits (b + g)).symm_apply_eq.2 (basisBits_zero _).symm
  have hfs := final_state b g F
  rw [h0, Matrix.mulVec_mulVec] at hfs
  have hfun : (fun y ↦ (prepU b g F).1 y 0) = ((Real.sqrt (1 / 2) : ℂ) ^ g) •
      ∑ σ : Fin (2 ^ g), basisState (selectPauliDataEquiv g b (σ, F σ)) := by
    rw [← hfs]
    funext y
    exact (mulVec_basisState _ _ _).symm
  rw [hfun]
  exact prob_formula b g F j

/-- `U` is Hermitian (every SELECT row is a signed Pauli string). -/
theorem blockU_herm (N b g : ℕ) (F : Fin (2 ^ g) → Fin (2 ^ b)) {L : ℕ}
    (tbl : SelectPauliTable L N) :
    (blockU N b g F tbl).1ᴴ = (blockU N b g F tbl).1 := by
  have hS : star ((blkS N b g).embedUnitary
      (selectPauliUnitary b N (2 ^ b) (tblExt b N L tbl))) =
      (blkS N b g).embedUnitary (selectPauliUnitary b N (2 ^ b) (tblExt b N L tbl)) := by
    rw [← embedUnitary_star', star_selectPauliUnitary]
  have h : star (blockU N b g F tbl) = blockU N b g F tbl := by
    unfold blockU
    rw [star_mul, star_mul, star_star, hS]
    exact (mul_assoc _ _ _).symm
  have := congrArg Subtype.val h
  rwa [Unitary.coe_star, Matrix.star_eq_conjTranspose] at this

/-! ### Top-left block helpers -/

theorem localIdx_congr {k m : ℕ} (r s : QRegister k m) (h : ∀ i, r i = s i)
    (β : BitAssignment m) : localIdx r β = localIdx s β := by
  show (basisBits k).symm (fun i ↦ β (r i)) = (basisBits k).symm (fun i ↦ β (s i))
  simp only [h]

theorem selectPauliTerm_I (N : ℕ) :
    selectPauliTerm (N := N) (false, fun _ ↦ SelectPauli.Pauli.I) = 1 := by
  unfold selectPauliTerm selectPauliString
  simp [selectPauliSign, SelectPauli.Pauli.unitary]

theorem selectPauliBlock_ext (b N L : ℕ) (tbl : SelectPauliTable L N) (j : Fin (2 ^ b)) :
    selectPauliBlock b N (2 ^ b) (tblExt b N L tbl) j = selectPauliBlock b N L tbl j := by
  unfold selectPauliBlock
  by_cases h : j.val < L
  · rw [dif_pos j.2, dif_pos h]; simp [tblExt, h]
  · rw [dif_pos j.2, dif_neg h]; simp only [tblExt, dif_neg h]; exact selectPauliTerm_I N

theorem sel_decomp (N b g : ℕ) (tblE : SelectPauliTable (2 ^ b) N) :
    (blkS N b g).embedMatrix (selectPauliUnitary b N (2 ^ b) tblE).1 =
      ∑ j : Fin (2 ^ b), ((blkS N b g).slice N b (by omega)).basisOutcomeProjector j *
        (blkSys N b g).embedMatrix (selectPauliBlock b N (2 ^ b) tblE j).1 := by
  apply matrix_ext_ket
  intro β
  set ri := (blkS N b g).slice N b (by omega) with hri
  set j₀ : Fin (2 ^ b) := localIdx ri β with hj₀
  set x₀ : Fin (2 ^ N) := localIdx (blkSys N b g) β with hx₀
  have hx₀' : localIdx ((blkS N b g).slice 0 N (by omega)) β = x₀ :=
    localIdx_congr _ _ (fun i ↦ Fin.ext (by simp [QRegister.slice_apply])) β
  have hidx : localIdx (blkS N b g) β = selectPauliDataEquiv b N (j₀, x₀) := by
    apply Fin.ext
    rw [localIdx_val_split (blkS N b g) N b rfl β, selectPauliDataEquiv_val, hx₀']
  have hbj : ∀ i : Fin b, β (ri i) = basisBits b j₀ i := fun i ↦ by
    have h1 : (basisBits b).symm (fun i ↦ β (ri i)) = j₀ := rfl
    exact congrFun ((basisBits b).symm_apply_eq.1 h1) i
  have hdis : (blkSys N b g).DisjointWires ri := by
    rw [QRegister.disjoint_iff]
    intro i j hij
    have := congrArg Fin.val hij
    simp [hri] at this
    omega
  have hnot : ∀ i, ri i ∉ Set.range (blkSys N b g).wires :=
    fun i ⟨i', h⟩ ↦ hdis.ne i' i h
  have hloc : ∀ γ, localIdx ri (writeReg β (blkSys N b g) γ) = j₀ := fun γ ↦ by
    show (basisBits b).symm (fun i ↦ writeReg β (blkSys N b g) γ (ri i)) = _
    have : (fun i ↦ writeReg β (blkSys N b g) γ (ri i)) = fun i ↦ β (ri i) :=
      funext fun i ↦ writeReg_apply_of_not_mem _ _ _ _ (hnot i)
    rw [this]
  have hK : ∀ y : Fin (2 ^ N), writeReg β (blkS N b g)
      (basisBits (N + b) (selectPauliDataEquiv b N (j₀, y))) =
      writeReg β (blkSys N b g) (basisBits N y) := fun y ↦ by
    funext w
    by_cases hw : w ∈ Set.range (blkS N b g).wires
    · obtain ⟨i, rfl⟩ := hw
      have hi' : (blkS N b g).wires i = (blkS N b g) i := rfl
      rw [hi', writeReg_apply_reg, basisBits_dataEquiv]
      by_cases hi : i.val < N
      · rw [dif_pos hi]
        have hs : (blkS N b g) i = (blkSys N b g) ⟨i.val, hi⟩ := Fin.ext (by simp)
        rw [hs, writeReg_apply_reg]
      · rw [dif_neg hi]
        have hs : (blkS N b g) i = ri ⟨i.val - N, by omega⟩ :=
          Fin.ext (by simp [hri, QRegister.slice_apply]; omega)
        rw [hs, writeReg_apply_of_not_mem _ _ _ _ (hnot _), hbj]
    · rw [writeReg_apply_of_not_mem _ _ _ _ hw, writeReg_apply_of_not_mem]
      rintro ⟨i, hi⟩
      exact hw ⟨⟨i.val, by omega⟩, by rw [← hi]; exact Fin.ext (by simp)⟩
  have hblk : selectPauliBlock b N (2 ^ b) tblE j₀ = selectPauliTerm (tblE ⟨j₀.val, j₀.2⟩) :=
    dif_pos j₀.2
  have hent : ∀ (j' : Fin (2 ^ b)) (y : Fin (2 ^ N)),
      (selectPauliUnitary b N (2 ^ b) tblE).1 (selectPauliDataEquiv b N (j', y))
        (selectPauliDataEquiv b N (j₀, x₀)) =
      if j' = j₀ then (selectPauliBlock b N (2 ^ b) tblE j₀).1 y x₀ else 0 := by
    intro j' y
    rw [← mulVec_basisState (selectPauliUnitary b N (2 ^ b) tblE).1
      (selectPauliDataEquiv b N (j₀, x₀)) (selectPauliDataEquiv b N (j', y)),
      selectPauliUnitary_mulVec_basisState b N (2 ^ b) tblE j₀ j₀.2 x₀, hblk]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, basisState_apply,
      Equiv.apply_eq_iff_eq, Prod.mk.injEq]
    by_cases hj : j' = j₀
    · subst hj; simp
    · simp [hj]
  have hS : ((blkS N b g).embedMatrix (selectPauliUnitary b N (2 ^ b) tblE).1).mulVec (ket β) =
      ∑ y : Fin (2 ^ N), (selectPauliBlock b N (2 ^ b) tblE j₀).1 y x₀ •
        ket (writeReg β (blkSys N b g) (basisBits N y)) := by
    rw [embedMatrix_mulVec_ket, hidx, ← (selectPauliDataEquiv b N).sum_comp,
      Fintype.sum_prod_type]
    simp only [hent, ite_smul, zero_smul]
    rw [Finset.sum_eq_single j₀ (fun j' _ hj' ↦ by simp [hj']) (by simp)]
    simp only [if_true]
    exact Finset.sum_congr rfl fun y _ ↦ by rw [hK y]
  have hT : ∀ j' : Fin (2 ^ b),
      ((blkSys N b g).embedMatrix (selectPauliBlock b N (2 ^ b) tblE j').1).mulVec (ket β) =
      ∑ y, (selectPauliBlock b N (2 ^ b) tblE j').1 y x₀ •
        ket (writeReg β (blkSys N b g) (basisBits N y)) :=
    fun j' ↦ embedMatrix_mulVec_ket _ _ _
  rw [hS, Matrix.sum_mulVec]
  simp only [← Matrix.mulVec_mulVec, hT, Matrix.mulVec_sum, Matrix.mulVec_smul,
    basisOutcomeProjector_mulVec_ket, hloc]
  rw [Finset.sum_eq_single j₀ (fun j' _ hj' ↦ by simp [Ne.symm hj']) (by simp)]
  simp

theorem idx_diag (N b g : ℕ) (j : Fin (2 ^ b)) :
    ((blkS N b g).slice N b (by omega)).basisOutcomeProjector j =
      (blkA N b g).embedMatrix (Matrix.diagonal fun y : Fin (2 ^ (b + g)) ↦
        if y.val % 2 ^ b = j.val then (1 : ℂ) else 0) := by
  rw [QRegister.basisOutcomeProjector_eq_diagonal, QRegister.embedMatrix_diagonal]
  congr 1
  funext glob
  obtain ⟨β, rfl⟩ := (basisBits (N + (b + g))).symm.surjective glob
  have hext : ∀ {k : ℕ} (r : QRegister k (N + (b + g))),
      r.extractIndex ((basisBits (N + (b + g))).symm β) = localIdx r β := fun r ↦ by
    simp [QRegister.extractIndex]
  have h1 : localIdx ((blkS N b g).slice N b (by omega)) β =
      localIdx ((blkA N b g).slice 0 b (by omega)) β :=
    localIdx_congr _ _ (fun i ↦ Fin.ext (by simp)) β
  have h2 := localIdx_val_split (blkA N b g) b g rfl β
  have h3 : ((localIdx (blkA N b g) β : Fin _) : ℕ) % 2 ^ b =
      (localIdx ((blkA N b g).slice 0 b (by omega)) β : ℕ) := by
    rw [h2, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (localIdx _ β).2]
  simp only [hext, h1, h3, Fin.ext_iff]

theorem prep_prob_block (b g : ℕ) (F : Fin (2 ^ g) → Fin (2 ^ b)) (j : Fin (2 ^ b)) :
    compProj (0 : Fin (2 ^ (b + g))) * (prepU b g F).1ᴴ *
        Matrix.diagonal (fun y : Fin (2 ^ (b + g)) ↦
          if y.val % 2 ^ b = j.val then (1 : ℂ) else 0) * (prepU b g F).1 * compProj 0 =
      ((prepareIndexProb b g (fun y ↦ (prepU b g F).1 y 0) j : ℝ) : ℂ) • compProj 0 := by
  set u := (prepU b g F).1 with hu
  set D : Matrix (Fin (2 ^ (b + g))) (Fin (2 ^ (b + g))) ℂ := Matrix.diagonal (fun y : Fin (2 ^ (b + g)) ↦
          if y.val % 2 ^ b = j.val then (1 : ℂ) else 0) with hD
  have hmod : ∀ (j' : Fin (2 ^ b)) (x : Fin (2 ^ g)),
      ((prepareDataEquiv b g (j', x)).val % 2 ^ b = j.val) ↔ j' = j := by
    intro j' x
    rw [prepareDataEquiv_val, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt j'.2, Fin.ext_iff]
  have hX : (uᴴ * (D * u)) 0 0 =
      ((prepareIndexProb b g (fun y ↦ u y 0) j : ℝ) : ℂ) := by
    rw [Matrix.mul_apply]
    simp only [hD, Matrix.diagonal_mul, Matrix.conjTranspose_apply]
    unfold prepareIndexProb
    push_cast
    rw [← (prepareDataEquiv b g).sum_comp, Fintype.sum_prod_type]
    simp only [hmod]
    rw [Finset.sum_eq_single j (fun j' _ hj' ↦ by simp [hj']) (by simp)]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp [Complex.conj_mul']
  have e : compProj (0 : Fin (2 ^ (b + g))) * uᴴ * D * u * compProj 0 =
      compProj 0 * (uᴴ * (D * u)) * compProj 0 := by simp only [Matrix.mul_assoc]
  rw [e]
  unfold compProj
  rw [Matrix.single_mul_mul_single, hX, Matrix.smul_single]
  simp

/-- Top-left block of `U`. -/
theorem blockU_block (N b g : ℕ) (F : Fin (2 ^ g) → Fin (2 ^ b)) {L : ℕ}
    (tbl : SelectPauliTable L N) (hLb : L ≤ 2 ^ b) :
    (blkA N b g).basisOutcomeProjector 0 * (blockU N b g F tbl).1 *
        (blkA N b g).basisOutcomeProjector 0 =
      (blkA N b g).basisOutcomeProjector 0 *
        (blkSys N b g).embedMatrix (∑ j : Fin (2 ^ b),
          ((prepareIndexProb b g (fun y ↦ (prepU b g F).1 y 0) j : ℝ) : ℂ) •
            (selectPauliBlock b N L tbl j).1) *
        (blkA N b g).basisOutcomeProjector 0 := by
  set P := (blkA N b g).basisOutcomeProjector 0 with hP
  set A := (blkA N b g).embedMatrix (prepU b g F).1 with hA
  set T : Fin (2 ^ b) → Matrix (Fin (2 ^ (N + (b + g)))) (Fin (2 ^ (N + (b + g)))) ℂ :=
    fun j ↦ (blkSys N b g).embedMatrix (selectPauliBlock b N (2 ^ b) (tblExt b N L tbl) j).1
    with hT
  set D : Fin (2 ^ b) → Matrix (Fin (2 ^ (N + (b + g)))) (Fin (2 ^ (N + (b + g)))) ℂ :=
    fun j ↦ (blkA N b g).embedMatrix (Matrix.diagonal fun y : Fin (2 ^ (b + g)) ↦
      if y.val % 2 ^ b = j.val then (1 : ℂ) else 0) with hD
  set p : Fin (2 ^ b) → ℂ :=
    fun j ↦ ((prepareIndexProb b g (fun y ↦ (prepU b g F).1 y 0) j : ℝ) : ℂ) with hp
  have hdSA : (blkSys N b g).DisjointWires (blkA N b g) := by
    rw [QRegister.disjoint_iff]
    intro i j h
    have := congrArg Fin.val h
    simp at this
    omega
  have hTA : ∀ j, T j * A = A * T j := fun j ↦
    QRegister.embedMatrix_comm_of_disjoint _ _ hdSA _ _
  have hTP : ∀ j, T j * P = P * T j := fun j ↦
    QRegister.embedMatrix_comm_of_disjoint _ _ hdSA _ _
  have hPP : P * P = P := QRegister.basisOutcomeProjector_mul_self _ 0
  have hUv : (blockU N b g F tbl).1 = Aᴴ * (∑ j, D j * T j) * A := by
    have hsel := sel_decomp N b g (tblExt b N L tbl)
    simp only [idx_diag] at hsel
    unfold blockU
    show (star ((blkA N b g).embedUnitary (prepU b g F))).1 *
      ((blkS N b g).embedUnitary (selectPauliUnitary b N (2 ^ b) (tblExt b N L tbl))).1 *
      ((blkA N b g).embedUnitary (prepU b g F)).1 = _
    rw [Unitary.coe_star, Matrix.star_eq_conjTranspose, QRegister.embedUnitary_val,
      QRegister.embedUnitary_val (blkS N b g), hsel]
  have hcore : ∀ j, P * Aᴴ * D j * A * P = p j • P := by
    intro j
    calc P * Aᴴ * D j * A * P
        = (blkA N b g).embedMatrix (compProj (0 : Fin (2 ^ (b + g))) * (prepU b g F).1ᴴ *
          Matrix.diagonal (fun y : Fin (2 ^ (b + g)) ↦
            if y.val % 2 ^ b = j.val then (1 : ℂ) else 0) * (prepU b g F).1 * compProj 0) := by
          simp only [QRegister.embedMatrix_mul, QRegister.embedMatrix_conjTranspose]; rfl
      _ = p j • P := by rw [prep_prob_block, QRegister.embedMatrix_smul]; rfl
  have key : ∀ j, P * (Aᴴ * (D j * T j) * A) * P = p j • (P * T j) := by
    intro j
    calc P * (Aᴴ * (D j * T j) * A) * P
        = P * Aᴴ * D j * (T j * A) * P := by simp only [Matrix.mul_assoc]
      _ = P * Aᴴ * D j * (A * T j) * P := by rw [hTA j]
      _ = (P * Aᴴ * D j * A) * (T j * P) := by simp only [Matrix.mul_assoc]
      _ = (P * Aᴴ * D j * A) * (P * T j) := by rw [hTP j]
      _ = (P * Aᴴ * D j * A * P) * T j := by simp only [Matrix.mul_assoc]
      _ = p j • (P * T j) := by rw [hcore j, Matrix.smul_mul]
  have hsum_eq : (∑ j : Fin (2 ^ b), ((prepareIndexProb b g (fun y ↦ (prepU b g F).1 y 0) j : ℝ) : ℂ) •
      (selectPauliBlock b N L tbl j).1) =
      ∑ j : Fin (2 ^ b), p j • (selectPauliBlock b N (2 ^ b) (tblExt b N L tbl) j).1 :=
    Finset.sum_congr rfl fun j _ ↦ by rw [selectPauliBlock_ext]
  have hrhs : P * (blkSys N b g).embedMatrix (∑ j : Fin (2 ^ b),
      p j • (selectPauliBlock b N (2 ^ b) (tblExt b N L tbl) j).1) * P =
      ∑ j, p j • (P * T j) := by
    simp only [QRegister.embedMatrix_sum, QRegister.embedMatrix_smul, Finset.mul_sum,
      Finset.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    show p j • (P * T j * P) = p j • (P * T j)
    rw [Matrix.mul_assoc, hTP j, ← Matrix.mul_assoc, hPP]
  rw [hsum_eq, hrhs, hUv]
  simp only [Finset.mul_sum, Finset.sum_mul, key]

variable {n : ℕ}

/-- PREPARE stage on the index and garbage wires. -/
def prepC {N b g : ℕ} (F : Fin (2 ^ g) → Fin (2 ^ b)) (rData : QRegister (N + (b + g)) n)
    (rAnc : QRegister (b + g + 1) n) (hd : ∀ i j, rData i ≠ rAnc j) : Circuit n :=
  Circuit.seq ((hPre b g g le_rfl).onRegister (rData.slice N (b + g) le_rfl))
    ((mkWires (b := g) (N := b) (rData.slice N (b + g) le_rfl)
      (rAnc.slice 0 (g + 1) (by omega)) (fun i j ↦ hd _ _)).full (tblOf b g F))

/-- SELECT stage on the system and index wires. -/
def selC {N b g L : ℕ} (tbl : SelectPauliTable L N) (rData : QRegister (N + (b + g)) n)
    (rAnc : QRegister (b + g + 1) n) (hd : ∀ i j, rData i ≠ rAnc j) : Circuit n :=
  (mkWires (b := b) (N := N) (rData.slice 0 (N + b) (by omega))
    (rAnc.slice 0 (b + 1) (by omega)) (fun i j ↦ hd _ _)).full tbl

/-- `PREPARE; SELECT; PREPARE†`. -/
def blockC {N b g L : ℕ} (F : Fin (2 ^ g) → Fin (2 ^ b)) (tbl : SelectPauliTable L N)
    (rData : QRegister (N + (b + g)) n) (rAnc : QRegister (b + g + 1) n)
    (hd : ∀ i j, rData i ≠ rAnc j) : Circuit n :=
  Circuit.seq (prepC F rData rAnc hd)
    (Circuit.seq (selC tbl rData rAnc hd) (prepC F rData rAnc hd).inverse)

/-- Exact action on clean scratch. -/
theorem blockC_CE {N b g L : ℕ} (hLb : L ≤ 2 ^ b) (F : Fin (2 ^ g) → Fin (2 ^ b))
    (tbl : SelectPauliTable L N) (rData : QRegister (N + (b + g)) n)
    (rAnc : QRegister (b + g + 1) n) (hd : ∀ i j, rData i ≠ rAnc j) :
    (blockC F tbl rData rAnc hd).eval.1 * rAnc.basisOutcomeProjector 0 =
      (rData.embedUnitary (blockU N b g F tbl)).1 * rAnc.basisOutcomeProjector 0 := by
  have hdD : rData.DisjointWires rAnc := QRegister.disjoint_iff.2 hd
  set Q := rAnc.basisOutcomeProjector 0 with hQ
  set A' : Unitary (2 ^ n) := rData.embedUnitary ((blkA N b g).embedUnitary (prepU b g F)) with hA'
  set S' : Unitary (2 ^ n) := rData.embedUnitary ((blkS N b g).embedUnitary
    (selectPauliUnitary b N (2 ^ b) (tblExt b N L tbl))) with hS'
  have hCQ : (prepC F rData rAnc hd).eval.1 * Q = A'.1 * Q := by
    apply clean_ext
    intro β h0
    have h0' := localIdx_slice_zero rAnc 0 (g + 1) (by omega) β h0
    have hdP : (rData.slice N (b + g) le_rfl).DisjointWires (rAnc.slice 0 (g + 1) (by omega)) :=
      QRegister.disjoint_iff.2 (fun i j ↦ hd _ _)
    have hE : A' = (rData.slice N (b + g) le_rfl).embedUnitary
          (selectPauliUnitary g b (2 ^ g) (tblOf b g F)) *
        (rData.slice N (b + g) le_rfl).embedUnitary (hPre b g g le_rfl).eval := by
      rw [hA', ← QRegister.embedUnitary_compose, prepU, QRegister.embedUnitary_mul]
    rw [hE]
    unfold prepC
    rw [Circuit.eval_seq, Circuit.eval_onRegister, mulVec_mul_unitary, mulVec_mul_unitary]
    exact clean_key b g (tblOf b g F) (rData.slice N (b + g) le_rfl)
      (rAnc.slice 0 (g + 1) (by omega)) hdP _ β h0'
  have hSQ : (selC tbl rData rAnc hd).eval.1 * Q = S'.1 * Q := by
    apply clean_ext
    intro β h0
    have h0' := localIdx_slice_zero rAnc 0 (b + 1) (by omega) β h0
    have hdS : (rData.slice 0 (N + b) (by omega)).DisjointWires (rAnc.slice 0 (b + 1) (by omega)) :=
      QRegister.disjoint_iff.2 (fun i j ↦ hd _ _)
    have hE : S' = (rData.slice 0 (N + b) (by omega)).embedUnitary
        (selectPauliUnitary b N (2 ^ b) (tblExt b N L tbl)) := by
      rw [hS', ← QRegister.embedUnitary_compose]
    rw [hE]
    exact hkey_main hLb tbl (rData.slice 0 (N + b) (by omega)) (rAnc.slice 0 (b + 1) (by omega))
      hdS β h0'
  have hcA : A'.1 * Q = Q * A'.1 := (CleanSubroutineBridge.embed_comm_proj rData rAnc hdD _).symm
  have hcS : S'.1 * Q = Q * S'.1 := (CleanSubroutineBridge.embed_comm_proj rData rAnc hdD _).symm
  have hcAi : (star A').1 * Q = Q * (star A').1 := by
    rw [hA', ← embedUnitary_star']
    exact (CleanSubroutineBridge.embed_comm_proj rData rAnc hdD _).symm
  have hCi : (prepC F rData rAnc hd).inverse.eval.1 * (prepC F rData rAnc hd).eval.1 = 1 := by
    rw [Circuit.eval_inverse]
    exact congrArg Subtype.val (inv_mul_cancel (prepC F rData rAnc hd).eval)
  have hAu : A'.1 * (star A').1 = 1 := by
    have : A' * star A' = 1 := by rw [Unitary.star_eq_inv, mul_inv_cancel A']
    exact congrArg Subtype.val this
  have hInv : (prepC F rData rAnc hd).inverse.eval.1 * Q = (star A').1 * Q :=
    inv_clean hCQ hcAi.symm hAu hCi
  have hc2 : S'.1 * A'.1 * Q = Q * (S'.1 * A'.1) := by
    calc S'.1 * A'.1 * Q = S'.1 * (A'.1 * Q) := mul_assoc _ _ _
      _ = S'.1 * (Q * A'.1) := by rw [hcA]
      _ = (S'.1 * Q) * A'.1 := (mul_assoc _ _ _).symm
      _ = (Q * S'.1) * A'.1 := by rw [hcS]
      _ = Q * (S'.1 * A'.1) := mul_assoc _ _ _
  have step1 := chain_clean hCQ hSQ hcA
  have step2 := chain_clean step1 hInv hc2
  have key : (prepC F rData rAnc hd).inverse.eval.1 * (selC tbl rData rAnc hd).eval.1 *
      (prepC F rData rAnc hd).eval.1 * Q = (star A').1 * S'.1 * A'.1 * Q := by
    simpa only [mul_assoc] using step2
  have hEU : rData.embedUnitary (blockU N b g F tbl) = star A' * S' * A' := by
    unfold blockU
    rw [QRegister.embedUnitary_mul, QRegister.embedUnitary_mul, embedUnitary_star']
  rw [hEU]
  unfold blockC
  rw [Circuit.eval_seq, Circuit.eval_seq]
  exact key

/-- Gate counts: two PREPAREs and one SELECT. -/
theorem blockC_count {N b g L : ℕ} (F : Fin (2 ^ g) → Fin (2 ^ b))
    (tbl : SelectPauliTable L N) (rData : QRegister (N + (b + g)) n)
    (rAnc : QRegister (b + g + 1) n) (hd : ∀ i j, rData i ≠ rAnc j) :
    (blockC F tbl rData rAnc hd).count PrimitiveGate.TOFF = 0 ∧
      (blockC F tbl rData rAnc hd).count PrimitiveGate.T ≤ 2 * (8 * g * 2 ^ g) + 8 * b * L := by
  have hp : (prepC F rData rAnc hd).count PrimitiveGate.TOFF = 0 ∧
      (prepC F rData rAnc hd).count PrimitiveGate.T ≤ 8 * g * 2 ^ g :=
    count_prog b g (tblOf b g F) (rData.slice N (b + g) le_rfl)
      (rAnc.slice 0 (g + 1) (by omega)) (fun i j ↦ hd _ _)
  have hs : (selC tbl rData rAnc hd).count PrimitiveGate.T ≤ 8 * b * L ∧
      (selC tbl rData rAnc hd).count PrimitiveGate.TOFF = 0 :=
    Wires.count_full _ tbl
  have hiT : ∀ c : Circuit n, c.inverse.count PrimitiveGate.T = c.count PrimitiveGate.T :=
    fun c ↦ Circuit.count_inverse_of_ne _ (by simp) (by simp) c
  have hiO : ∀ c : Circuit n, c.inverse.count PrimitiveGate.TOFF = c.count PrimitiveGate.TOFF :=
    fun c ↦ Circuit.count_inverse_of_ne _ (by simp) (by simp) c
  simp only [blockC, Circuit.count_seq, hiT, hiO]
  omega

end QC14
