/-
Copyright 2026 QC14 contributors. Licensed under the Apache License, Version 2.0.
-/
module

public import QuantumSolutions.BlockEncoding.PreparePauliLCU
public import QuantumComputationSpecs.Primitives.THCFactorization

/-!
# Rounded weights for the M = 0 THC block encoding

Integer PREPARE weights that sum to `2^(b+μ)` are prepared exactly by QC5's lookup PREPARE
(`PrepareImpl.pickF`, `PrepareImpl.fibre_card`). The THC one-body entries are bounded by `lamMax`
(`IsRounded`), and the rounded weights `⌊D |h_pq| / (4R)⌋` fit in `D = 2^(b+μ)` slots with a
nonnegative identity filler and per-row error at most `R / D`.
-/

@[expose] public section

namespace QC14
open QuantumComputation QuantumComputation.Specs Finset

/-! ## Exact preparation of integer weights -/

/-- Integer weights as a `PrepareWeights` table. -/
def natW {L : ℕ} (k : Fin L → ℕ) : PrepareWeights L := fun i ↦ (k i : ℚ)

theorem prepareLambda_natW {b L μ : ℕ} (k : Fin L → ℕ) (hk : ∑ j, k j = 2 ^ (b + μ)) :
    prepareLambda (natW k) = 2 ^ (b + μ) := by
  have h : prepareLambda (natW k) = ((∑ j, k j : ℕ) : ℚ) := by
    unfold prepareLambda natW
    rw [Nat.cast_sum]
  rw [h, hk, Nat.cast_pow, Nat.cast_ofNat]

theorem thr_natW {b L μ : ℕ} (k : Fin L → ℕ) (hk : ∑ j, k j = 2 ^ (b + μ)) (j : ℕ) :
    PrepareImpl.thr b L μ (natW k) j =
      ∑ i ∈ univ.filter (fun i : Fin L ↦ i.val < j), k i := by
  unfold PrepareImpl.thr PrepareImpl.cumW
  rw [prepareLambda_natW (b := b) (μ := μ) k hk]
  have h : (∑ i ∈ univ.filter (fun i : Fin L ↦ i.val < j), natW k i) =
      ((∑ i ∈ univ.filter (fun i : Fin L ↦ i.val < j), k i : ℕ) : ℚ) := by
    rw [Nat.cast_sum]; rfl
  have hne : (2 : ℚ) ^ (b + μ) ≠ 0 := by positivity
  rw [h, mul_div_cancel_left₀ _ hne]
  exact Nat.floor_natCast _

theorem fibre_card_natW {b L μ : ℕ} (hLb : L ≤ 2 ^ b) (k : Fin L → ℕ)
    (hk : ∑ j, k j = 2 ^ (b + μ)) (j : Fin (2 ^ b)) (hj : j.val < L) :
    (univ.filter (fun σ : Fin (2 ^ (b + μ)) ↦ PrepareImpl.pickF b L μ (natW k) σ = j)).card =
      k ⟨j.val, hj⟩ := by
  have hpos : 0 < prepareLambda (natW k) := by
    rw [prepareLambda_natW (b := b) (μ := μ) k hk]; positivity
  have hw : ∀ i, 0 ≤ natW k i := fun i ↦ by simp [natW]
  rw [PrepareImpl.fibre_card (w := natW k) (b := b) (μ := μ) hLb hw hpos j hj,
    thr_natW k hk, thr_natW k hk]
  have hins : univ.filter (fun i : Fin L ↦ i.val < j.val + 1) =
      insert ⟨j.val, hj⟩ (univ.filter (fun i : Fin L ↦ i.val < j.val)) := by
    ext i
    simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]
    omega
  rw [hins, Finset.sum_insert (by simp)]
  omega

theorem fibre_card_natW_ge {b L μ : ℕ} (hLb : L ≤ 2 ^ b) (k : Fin L → ℕ)
    (hk : ∑ j, k j = 2 ^ (b + μ)) (j : Fin (2 ^ b)) (hj : L ≤ j.val) :
    (univ.filter (fun σ : Fin (2 ^ (b + μ)) ↦ PrepareImpl.pickF b L μ (natW k) σ = j)).card =
      0 := by
  have hpos : 0 < prepareLambda (natW k) := by
    rw [prepareLambda_natW (b := b) (μ := μ) k hk]; positivity
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro σ _ h
  have := PrepareImpl.pickF_lt (w := natW k) (b := b) (μ := μ) hLb hpos σ
  rw [h] at this
  omega

/-! ## Bounds from `IsRounded` at M = 0 -/

theorem abs_givensLeaf_le_one {N : ℕ} (b : ℕ) (k : Fin N → ℤ) (p : Fin N) :
    |givensLeaf b k p| ≤ 1 := by
  unfold givensLeaf
  dsimp only
  rw [abs_mul]
  refine (mul_le_mul ?_ ?_ (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
  · rw [Finset.abs_prod]
    exact Finset.prod_le_one₀ (fun _ _ ↦ abs_nonneg _) (fun _ _ ↦ Real.abs_sin_le_one _)
  · split_ifs
    · simp
    · exact Real.abs_cos_le_one _

theorem abs_h1eMod_le {N : ℕ} (thc : THCFactorization N 0) {aleph beth : ℕ} {lam : ℝ}
    (hround : thc.IsRounded aleph beth lam) (p q : Fin N) : |thc.h1eMod p q| ≤ lam := by
  obtain ⟨-, t, k, h⟩ := hround
  try dsimp only at h
  obtain ⟨hT, hlam, -⟩ := h
  have hS : ∀ p q, thcShiftedOneBody thc p q = thc.h1eMod p q := by
    intro p q
    simp [thcShiftedOneBody]
  have e := (hS p q).symm.trans (congrFun (congrFun hT p) q)
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul] at e
  have hz : ∑ μ : Fin 0, ∑ ν : Fin 0, |thc.zeta μ ν| = 0 := by simp
  have hs : ∑ ℓ, |t ℓ| ≤ lam := by
    rw [hz] at hlam
    linarith
  rw [e]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans ?_ hs)
  refine Finset.sum_le_sum fun ℓ _ ↦ ?_
  rw [abs_mul, abs_mul]
  have ha := abs_givensLeaf_le_one beth (k ℓ) p
  have hb := abs_givensLeaf_le_one beth (k ℓ) q
  have hab : |givensLeaf beth (k ℓ) p| * |givensLeaf beth (k ℓ) q| ≤ 1 := by
    nlinarith [abs_nonneg (givensLeaf beth (k ℓ) p), abs_nonneg (givensLeaf beth (k ℓ) q)]
  calc |t ℓ| * (|givensLeaf beth (k ℓ) p| * |givensLeaf beth (k ℓ) q|) ≤ |t ℓ| * 1 :=
        mul_le_mul_of_nonneg_left hab (abs_nonneg _)
    _ = |t ℓ| := mul_one _

/-! ## Sizes -/

/-- Subnormalization `R = 1 + N² ⌈lamMax⌉₊`, strictly above `∑_{p,q} |h_pq|`. -/
noncomputable def capR (N : ℕ) (lamMax : ℝ) : ℕ := 1 + N ^ 2 * ⌈lamMax⌉₊

/-- Index width: `2^b ≥ 4N² + 1` rows. -/
def bOf (N : ℕ) : ℕ := Nat.clog 2 (4 * N ^ 2 + 1)

/-- Extra precision: `2^μ ≥ 4N²R/ε`. -/
noncomputable def muOf (N : ℕ) (lamMax ε : ℝ) : ℕ :=
  Nat.clog 2 ⌈(4 * N ^ 2 * capR N lamMax : ℝ) / ε⌉₊

theorem rows_le_pow (N : ℕ) : 4 * N ^ 2 + 1 ≤ 2 ^ bOf N :=
  Nat.le_pow_clog (by norm_num) _

theorem muOf_spec (N : ℕ) (lamMax : ℝ) {ε : ℝ} (hε : 0 < ε) :
    (4 * N ^ 2 * capR N lamMax : ℝ) ≤ ε * 2 ^ muOf N lamMax ε := by
  unfold muOf
  set X : ℝ := 4 * N ^ 2 * capR N lamMax with hX
  have h1 : X / ε ≤ ⌈X / ε⌉₊ := Nat.le_ceil _
  have h2 : ⌈X / ε⌉₊ ≤ 2 ^ Nat.clog 2 ⌈X / ε⌉₊ := Nat.le_pow_clog (by norm_num) _
  have h3 : (⌈X / ε⌉₊ : ℝ) ≤ 2 ^ Nat.clog 2 ⌈X / ε⌉₊ := by exact_mod_cast h2
  have h4 := h1.trans h3
  rw [div_le_iff₀ hε] at h4
  linarith

/-! ## Rounded weights -/

/-- Rounded weight of a coefficient of magnitude `|x| / 4`, on `D` slots with norm `R`. -/
noncomputable def wt (D R : ℕ) (x : ℝ) : ℕ := ⌊(D : ℝ) * |x| / (4 * R)⌋₊

theorem wt_err (D R : ℕ) (hD : 0 < D) (hR : 0 < R) (x : ℝ) :
    |(R : ℝ) * wt D R x / D - |x| / 4| ≤ R / D := by
  unfold wt
  have hDr : (0 : ℝ) < D := by exact_mod_cast hD
  have hRr : (0 : ℝ) < R := by exact_mod_cast hR
  have hD0 : (D : ℝ) ≠ 0 := hDr.ne'
  have hR0 : (R : ℝ) ≠ 0 := hRr.ne'
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = (D : ℝ) * |x| / (4 * R) := ⟨_, rfl⟩
  rw [← ha]
  have ha0 : 0 ≤ a := by rw [ha]; positivity
  have h1 := Nat.floor_le ha0
  have h2 := Nat.lt_floor_add_one a
  have key : |x| / 4 = R * a / D := by
    rw [ha]
    field_simp
  have hk : 0 < (R : ℝ) / D := by positivity
  have e : (R : ℝ) * (⌊a⌋₊ : ℝ) / D - R * a / D = (R / D) * ((⌊a⌋₊ : ℝ) - a) := by ring
  rw [key, e, abs_le]
  constructor
  · have : (R : ℝ) / D * (-1) ≤ R / D * ((⌊a⌋₊ : ℝ) - a) :=
      mul_le_mul_of_nonneg_left (by linarith) hk.le
    linarith
  · have : (R : ℝ) / D * ((⌊a⌋₊ : ℝ) - a) ≤ R / D * 0 :=
      mul_le_mul_of_nonneg_left (by linarith) hk.le
    linarith

theorem sum_wt_le {N : ℕ} (h : Matrix (Fin N) (Fin N) ℝ) {lam : ℝ}
    (hb : ∀ p q, |h p q| ≤ lam) (D : ℕ) :
    4 * ∑ p, ∑ q, wt D (capR N lam) (h p q) ≤ D := by
  have hR : ((capR N lam : ℕ) : ℝ) = 1 + (N : ℝ) ^ 2 * (⌈lam⌉₊ : ℝ) := by simp [capR]
  have hRpos : (0 : ℝ) < capR N lam := by rw [hR]; positivity
  have hR0 : (capR N lam : ℝ) ≠ 0 := hRpos.ne'
  have hle : (N : ℝ) ^ 2 * (⌈lam⌉₊ : ℝ) ≤ capR N lam := by rw [hR]; linarith
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = (D : ℝ) * ⌈lam⌉₊ / (4 * capR N lam) := ⟨_, rfl⟩
  have hwt : ∀ p q, (wt D (capR N lam) (h p q) : ℝ) ≤ B := by
    intro p q
    unfold wt
    refine (Nat.floor_le (by positivity)).trans ?_
    rw [hB]
    gcongr
    exact (hb p q).trans (Nat.le_ceil lam)
  have h1 : ∑ p, ∑ q, (wt D (capR N lam) (h p q) : ℝ) ≤ (N : ℝ) * ((N : ℝ) * B) := by
    calc ∑ p, ∑ q, (wt D (capR N lam) (h p q) : ℝ) ≤ ∑ _p : Fin N, ∑ _q : Fin N, B :=
          Finset.sum_le_sum fun p _ ↦ Finset.sum_le_sum fun q _ ↦ hwt p q
      _ = (N : ℝ) * ((N : ℝ) * B) := by
          simp
  have e : 4 * ((N : ℝ) * ((N : ℝ) * B)) = D * ((N : ℝ) ^ 2 * (⌈lam⌉₊ : ℝ)) / capR N lam := by
    rw [hB]
    field_simp
  have hfin : 4 * ((N : ℝ) * ((N : ℝ) * B)) ≤ D := by
    rw [e, div_le_iff₀ hRpos]
    exact mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg _)
  have hS : (4 * ∑ p, ∑ q, wt D (capR N lam) (h p q) : ℝ) ≤ D := by
    push_cast
    linarith
  exact_mod_cast hS

/-- Rows: `some (σ, p, q, x)` for the Pauli rows, `none` for the identity filler. -/
abbrev Row (N : ℕ) : Type := Option (Fin 2 × Fin N × Fin N × Fin 2)

theorem card_row (N : ℕ) : Fintype.card (Row N) = 4 * N ^ 2 + 1 := by
  simp only [Row, Fintype.card_option, Fintype.card_prod, Fintype.card_fin]
  ring

/-- Row weights: Pauli rows get `wt`, the filler gets the rest of the `D` slots. -/
noncomputable def rowWt {N : ℕ} (D R : ℕ) (h : Matrix (Fin N) (Fin N) ℝ) : Row N → ℕ
  | some (_, p, q, _) => wt D R (h p q)
  | none => D - 4 * ∑ p, ∑ q, wt D R (h p q)

theorem sum_rowWt {N : ℕ} (h : Matrix (Fin N) (Fin N) ℝ) {lam : ℝ}
    (hb : ∀ p q, |h p q| ≤ lam) (D : ℕ) :
    ∑ r, rowWt D (capR N lam) h r = D := by
  have hn : rowWt D (capR N lam) h none = D - 4 * ∑ p, ∑ q, wt D (capR N lam) (h p q) := rfl
  have h4 : ∑ i : Fin 2 × Fin N × Fin N × Fin 2, rowWt D (capR N lam) h (some i) =
      4 * ∑ p, ∑ q, wt D (capR N lam) (h p q) := by
    have : ∀ i : Fin 2 × Fin N × Fin N × Fin 2, rowWt D (capR N lam) h (some i) =
        wt D (capR N lam) (h i.2.1 i.2.2.1) := by
      rintro ⟨a, p, q, x⟩
      rfl
    rw [Finset.sum_congr rfl fun i _ ↦ this i]
    simp only [Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, ← Finset.mul_sum]
    ring
  rw [Fintype.sum_option, hn, h4]
  exact Nat.sub_add_cancel (sum_wt_le h hb D)

/-- Row numbering. -/
noncomputable def rowEquiv (N : ℕ) : Row N ≃ Fin (4 * N ^ 2 + 1) :=
  Fintype.equivFinOfCardEq (card_row N)

/-- Weights on `Fin L`, `L = 4N² + 1`. -/
noncomputable def finWt {N : ℕ} (D R : ℕ) (h : Matrix (Fin N) (Fin N) ℝ) :
    Fin (4 * N ^ 2 + 1) → ℕ :=
  fun j ↦ rowWt D R h ((rowEquiv N).symm j)

theorem sum_finWt {N : ℕ} (h : Matrix (Fin N) (Fin N) ℝ) {lam : ℝ}
    (hb : ∀ p q, |h p q| ≤ lam) (D : ℕ) :
    ∑ j, finWt D (capR N lam) h j = D :=
  (Equiv.sum_comp (rowEquiv N).symm (rowWt D (capR N lam) h)).trans (sum_rowWt h hb D)

/-- Total rounding error over the `4N²` Pauli rows is at most `ε`. -/
theorem total_err_le (N : ℕ) (lamMax : ℝ) {ε : ℝ} (hε : 0 < ε) (b : ℕ) :
    (4 * N ^ 2 : ℝ) * (capR N lamMax / 2 ^ (b + muOf N lamMax ε)) ≤ ε := by
  have hspec := muOf_spec N lamMax hε
  have hP : (2 : ℝ) ^ (muOf N lamMax ε) ≤ 2 ^ (b + muOf N lamMax ε) := by
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hPpos : (0 : ℝ) < 2 ^ (b + muOf N lamMax ε) := by positivity
  rw [← mul_div_assoc, div_le_iff₀ hPpos]
  calc (4 * N ^ 2 : ℝ) * capR N lamMax ≤ ε * 2 ^ muOf N lamMax ε := hspec
    _ ≤ ε * 2 ^ (b + muOf N lamMax ε) := mul_le_mul_of_nonneg_left hP hε.le

end QC14
