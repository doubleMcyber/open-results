/-
Copyright 2026 QC14 contributors. Licensed under the Apache License, Version 2.0.
-/
module

public import THC.SelectL
public import THC.TwoBodyAlgebra
public import THC.WeightsM0

/-!
# Exact integer pair weights for the general-M THC block encoding (QC14 milestone C, C3)

`IsRounded` gives the two-body leaves `χ^μ = givensLeaf beth (k2 μ)`, a rank decomposition
`thcShiftedOneBody = Σ_ℓ t_ℓ u_ℓ u_ℓᵀ` with `u_ℓ = givensLeaf beth (k ℓ)`, and integers with
`|t_ℓ| = j1_ℓ q`, `|ζ_{μν}| = j2_{μν} q` (`μ < ν`), `|ζ_{μμ}| = 2 j2_{μμ} q`, where
`q = lamRep / (d 2^aleph)`, `d = N + M(M+1)/2`. With C2 (`thcHamiltonian_rows`) the Hamiltonian is
`c·1 - Σ_{ℓσ} (t_ℓ/2) R_{ℓσ} + Σ_{a<b} (ζ_{ab}/8)(R_a R_b + R_b R_a)`.

SELECT rows (C1, `selWL` with `L = N + M` leaves `kAll = Fin.append k k2` and no sign bits):
row `2ℓ + σ` is the one-body reflection, row `2(N + μ) + σ` the two-body one, row
`I = 2(N + M)` and every row above it the identity. The PREPARE index is a triple `(A, B, z)`
of two rows and a sign bit, stored little-endian as `A ++ B ++ z` (`encC`, the library's
`localIdx` order: wire `i` has weight `2^i`). Integer weights on triples with `A ≤ B`:
- one-body `(2ℓ + σ, I)`: `2 j1_ℓ` at `z = decide (0 ≤ t_ℓ)`;
- two-body `A = 2(N+μ)+σ < B = 2(N+ν)+τ`: `j2_{μν}` if `μ < ν`, `2 j2_{μμ}` if `μ = ν`, at
  `z = decide (ζ_{μν} < 0)`;
- filler `(I, I, false)`: `2^g` minus the rest.
Each triple's operator is `(-1)^z (V_A V_B + V_B V_A)/2`. The weighted sum is
`α⁻¹ (thcHamiltonian - c' 1)` exactly with `α = (q/4) 2^g`.
-/

@[expose] public section

namespace QC14.WeightsC

open QuantumComputation QuantumComputation.Specs Finset Matrix
open QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution.OrbitalBridge
  (orbitalReflection)
open QC14.SelectL QC14.TwoBodyAlgebra
open scoped Matrix

/-! ## Extraction from `IsRounded` -/

/-- `d = N + M(M+1)/2`, as in `IsRounded`. -/
def dC (N M : ℕ) : ℕ := N + M * (M + 1) / 2

/-- The rounding data: one-body coefficients and angles, two-body angles, integer weights. -/
structure CData (N M : ℕ) where
  t : Fin N → ℝ
  k : Fin N → Fin N → ℤ
  k2 : Fin M → Fin N → ℤ
  j1 : Fin N → ℕ
  j2 : Fin M → Fin M → ℕ

/-- `lamRep = Σ |t| + (1/2) Σ |ζ|`. -/
noncomputable def lamRepC {N M : ℕ} (thc : THCFactorization N M) (t : Fin N → ℝ) : ℝ :=
  ∑ ℓ, |t ℓ| + 2⁻¹ * ∑ μ, ∑ ν, |thc.zeta μ ν|

/-- The rounding unit `q = lamRep / (d 2^aleph)`. -/
noncomputable def qC {N M : ℕ} (thc : THCFactorization N M) (t : Fin N → ℝ) (aleph : ℕ) : ℝ :=
  lamRepC thc t / ((dC N M : ℝ) * 2 ^ aleph)

/-- What `IsRounded` says, with the integer weights chosen (zero when `lamRep = 0`). -/
def CFacts {N M : ℕ} (thc : THCFactorization N M) (aleph beth : ℕ) (lam : ℝ) (D : CData N M) :
    Prop :=
  (∀ μ, thc.chi μ = givensLeaf beth (D.k2 μ)) ∧
  thcShiftedOneBody thc =
    ∑ ℓ, D.t ℓ • vecMulVec (givensLeaf beth (D.k ℓ)) (givensLeaf beth (D.k ℓ)) ∧
  lamRepC thc D.t ≤ lam ∧
  (∀ ℓ, |D.t ℓ| = D.j1 ℓ * qC thc D.t aleph) ∧
  (∀ μ ν, μ < ν → |thc.zeta μ ν| = D.j2 μ ν * qC thc D.t aleph) ∧
  (∀ μ, |thc.zeta μ μ| = 2 * D.j2 μ μ * qC thc D.t aleph) ∧
  (lamRepC thc D.t = 0 → (∀ ℓ, D.j1 ℓ = 0) ∧ ∀ μ ν, D.j2 μ ν = 0)

theorem exists_cFacts {N M : ℕ} (thc : THCFactorization N M) {aleph beth : ℕ} {lam : ℝ}
    (hround : thc.IsRounded aleph beth lam) : ∃ D, CFacts thc aleph beth lam D := by
  obtain ⟨h0, t, k, h⟩ := hround
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  choose k2 hk2 using h0
  have hS' : lamRepC thc t = ∑ ℓ, |t ℓ| + 2⁻¹ * ∑ μ, ∑ ν, |thc.zeta μ ν| := rfl
  by_cases hS : lamRepC thc t = 0
  · have hs1 : 0 ≤ ∑ ℓ, |t ℓ| := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
    have hs2 : 0 ≤ ∑ μ, ∑ ν, |thc.zeta μ ν| :=
      Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => abs_nonneg _))
    have ht0 : ∀ ℓ, |t ℓ| = 0 := fun ℓ =>
      (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => abs_nonneg (t i))).1 (by linarith) ℓ
        (Finset.mem_univ _)
    have hz0 : ∀ μ ν, |thc.zeta μ ν| = 0 := by
      intro μ ν
      have h1' : ∑ μ, ∑ ν, |thc.zeta μ ν| = 0 := by linarith
      have := (Finset.sum_eq_zero_iff_of_nonneg
        (fun i _ => Finset.sum_nonneg (fun j _ => abs_nonneg (thc.zeta i j)))).1 h1' μ
        (Finset.mem_univ _)
      exact (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => abs_nonneg (thc.zeta μ j))).1 this ν
        (Finset.mem_univ _)
    refine ⟨⟨t, k, k2, fun _ => 0, fun _ _ => 0⟩, hk2, h1, h2, ?_, ?_, ?_, fun _ => ⟨fun _ => rfl,
      fun _ _ => rfl⟩⟩
    · intro ℓ; simp [ht0]
    · intro μ ν _; simp [hz0]
    · intro μ; simp [hz0]
  · choose j1 hj1 using h3
    choose j2' hj2' using h4
    choose jd hjd using h5
    refine ⟨⟨t, k, k2, j1, fun μ ν => if h : μ < ν then j2' μ ν h else if μ = ν then jd μ else 0⟩,
      hk2, h1, h2, fun ℓ => hj1 ℓ, ?_, ?_, fun h => absurd h hS⟩
    · intro μ ν hμν
      show |thc.zeta μ ν| = ((if h : μ < ν then j2' μ ν h else if μ = ν then jd μ else 0 : ℕ) : ℝ)
        * qC thc t aleph
      rw [dif_pos hμν]
      exact hj2' μ ν hμν
    · intro μ
      show |thc.zeta μ μ| = 2 * ((if h : μ < μ then j2' μ μ h else if μ = μ then jd μ else 0 : ℕ) : ℝ)
        * qC thc t aleph
      rw [dif_neg (lt_irrefl μ), if_pos rfl]
      exact hjd μ

open scoped Classical in
/-- The rounding data chosen from `IsRounded` (all zero when it fails). -/
noncomputable def cData {N M : ℕ} (thc : THCFactorization N M) (aleph beth : ℕ) (lam : ℝ) :
    CData N M :=
  if h : ∃ D, CFacts thc aleph beth lam D then h.choose else ⟨0, 0, 0, 0, 0⟩

theorem cData_facts {N M : ℕ} (thc : THCFactorization N M) {aleph beth : ℕ} {lam : ℝ}
    (hround : thc.IsRounded aleph beth lam) :
    CFacts thc aleph beth lam (cData thc aleph beth lam) := by
  unfold cData
  rw [dif_pos (exists_cFacts thc hround)]
  exact (exists_cFacts thc hround).choose_spec

/-! ## Sizes and the index encoding -/

/-- Width of one row register: `2(N + M) + 1` rows. -/
def bIC (N M : ℕ) : ℕ := Nat.clog 2 (2 * (N + M) + 1)

/-- Width of the PREPARE index `A ++ B ++ z`. -/
def idxC (N M : ℕ) : ℕ := 2 * bIC N M + 1

/-- Garbage width: the weights sum to `2^gC`, and `gC ≥ idxC + 1` (PREPARE runs phase one's
`pickF` over the index `A ++ B ++ z ++ o`, `idxC + 1` bits, with `o = 0` on every row). -/
def gC (N M aleph : ℕ) : ℕ := max (idxC N M + 1) (Nat.clog 2 (4 * dC N M * 2 ^ aleph))

/-- Extra PREPARE bits, so that `(idxC + 1) + muC = gC`. -/
def muC (N M aleph : ℕ) : ℕ := gC N M aleph - (idxC N M + 1)

/-- The identity row `I = 2(N + M)`. -/
abbrev rowI (N M : ℕ) : ℕ := 2 * (N + M)

theorem rows_le_bIC (N M : ℕ) : 2 * (N + M) + 1 ≤ 2 ^ bIC N M := by
  unfold bIC
  exact Nat.le_pow_clog (by norm_num) _

theorem idxC_add_muC (N M aleph : ℕ) : idxC N M + 1 + muC N M aleph = gC N M aleph := by
  have : idxC N M + 1 ≤ gC N M aleph := le_max_left _ _
  unfold muC
  omega

theorem four_d_le_pow_gC (N M aleph : ℕ) : 4 * dC N M * 2 ^ aleph ≤ 2 ^ gC N M aleph := by
  have h1 : 4 * dC N M * 2 ^ aleph ≤ 2 ^ Nat.clog 2 (4 * dC N M * 2 ^ aleph) :=
    Nat.le_pow_clog (by norm_num) _
  exact h1.trans (Nat.pow_le_pow_right (by norm_num) (le_max_right _ _))

/-- Row `A` of an index value (low `bIC` bits). -/
def idxA {N M : ℕ} (x : Fin (2 ^ idxC N M)) : Fin (2 ^ bIC N M) :=
  ⟨x.val % 2 ^ bIC N M, Nat.mod_lt _ (Nat.two_pow_pos _)⟩

/-- Row `B` of an index value (middle `bIC` bits). -/
def idxB {N M : ℕ} (x : Fin (2 ^ idxC N M)) : Fin (2 ^ bIC N M) :=
  ⟨x.val / 2 ^ bIC N M % 2 ^ bIC N M, Nat.mod_lt _ (Nat.two_pow_pos _)⟩

/-- Sign bit of an index value (top bit). -/
def idxZ {N M : ℕ} (x : Fin (2 ^ idxC N M)) : Bool :=
  decide (2 ^ (2 * bIC N M) ≤ x.val)

/-- Little-endian encoding `A ++ B ++ z`. -/
def encC {N M : ℕ} (A B : Fin (2 ^ bIC N M)) (z : Bool) : Fin (2 ^ idxC N M) :=
  ⟨A.val + 2 ^ bIC N M * B.val + 2 ^ (2 * bIC N M) * (if z then 1 else 0), by
    have hA := A.2
    have hB := B.2
    have h1 : A.val + 2 ^ bIC N M * B.val < 2 ^ (2 * bIC N M) := by
      have : A.val + 2 ^ bIC N M * B.val < 2 ^ bIC N M * (B.val + 1) := by
        rw [Nat.mul_succ]; omega
      calc A.val + 2 ^ bIC N M * B.val < 2 ^ bIC N M * (B.val + 1) := this
        _ ≤ 2 ^ bIC N M * 2 ^ bIC N M := Nat.mul_le_mul_left _ hB
        _ = 2 ^ (2 * bIC N M) := by rw [← pow_add]; ring_nf
    have h2 : 2 ^ idxC N M = 2 ^ (2 * bIC N M) + 2 ^ (2 * bIC N M) := by
      unfold idxC; rw [pow_succ]; ring
    rw [h2]
    split_ifs <;> omega⟩

private theorem pow_two_mul_bIC (N M : ℕ) :
    2 ^ (2 * bIC N M) = 2 ^ bIC N M * 2 ^ bIC N M := by
  rw [two_mul, pow_add]

private theorem encC_val_false {N M : ℕ} (A B : Fin (2 ^ bIC N M)) :
    (encC A B false).val = A.val + 2 ^ bIC N M * B.val := by
  show A.val + 2 ^ bIC N M * B.val + 2 ^ (2 * bIC N M) * (if false = true then 1 else 0) = _
  simp

private theorem encC_val_true {N M : ℕ} (A B : Fin (2 ^ bIC N M)) :
    (encC A B true).val = A.val + 2 ^ bIC N M * B.val + 2 ^ (2 * bIC N M) := by
  show A.val + 2 ^ bIC N M * B.val + 2 ^ (2 * bIC N M) * (if true = true then 1 else 0) = _
  simp

private theorem low_lt {N M : ℕ} (A B : Fin (2 ^ bIC N M)) :
    A.val + 2 ^ bIC N M * B.val < 2 ^ (2 * bIC N M) := by
  have hA := A.2
  have hB := B.2
  rw [pow_two_mul_bIC]
  calc A.val + 2 ^ bIC N M * B.val < 2 ^ bIC N M * (B.val + 1) := by rw [Nat.mul_succ]; omega
    _ ≤ 2 ^ bIC N M * 2 ^ bIC N M := Nat.mul_le_mul_left _ hB

private theorem div_decomp (X P : ℕ) (hP : 0 < P) (hX : X < 2 * (P * P)) :
    X = X % P + P * (X / P % P) + P * P * (if P * P ≤ X then 1 else 0) := by
  have e1 := Nat.mod_add_div X P
  have e2 := Nat.mod_add_div (X / P) P
  have hq : X / P / P < 2 := by
    rw [Nat.div_lt_iff_lt_mul hP, Nat.div_lt_iff_lt_mul hP]; nlinarith
  have hq2 : (1 ≤ X / P / P) ↔ P * P ≤ X := by
    rw [Nat.le_div_iff_mul_le hP, Nat.le_div_iff_mul_le hP]
    constructor <;> intro h <;> nlinarith
  rw [← e2] at e1
  split_ifs with h
  · have h3 : X / P / P = 1 := Nat.le_antisymm (Nat.lt_succ_iff.mp hq) (hq2.2 h)
    rw [h3] at e1
    nlinarith
  · have h3 : X / P / P = 0 := Nat.lt_one_iff.mp (not_le.mp (mt hq2.1 h))
    rw [h3] at e1
    nlinarith

theorem idxA_encC {N M : ℕ} (A B : Fin (2 ^ bIC N M)) (z : Bool) : idxA (encC A B z) = A := by
  apply Fin.ext
  have hv : (encC A B z).val = A.val + 2 ^ bIC N M * (B.val + 2 ^ bIC N M * (if z then 1 else 0)) := by
    show A.val + 2 ^ bIC N M * B.val + 2 ^ (2 * bIC N M) * (if z then 1 else 0) = _
    rw [pow_two_mul_bIC]; ring
  show (encC A B z).val % 2 ^ bIC N M = A.val
  rw [hv, Nat.add_mul_mod_self_left]
  exact Nat.mod_eq_of_lt A.2

theorem idxB_encC {N M : ℕ} (A B : Fin (2 ^ bIC N M)) (z : Bool) : idxB (encC A B z) = B := by
  apply Fin.ext
  have hv : (encC A B z).val = A.val + 2 ^ bIC N M * (B.val + 2 ^ bIC N M * (if z then 1 else 0)) := by
    show A.val + 2 ^ bIC N M * B.val + 2 ^ (2 * bIC N M) * (if z then 1 else 0) = _
    rw [pow_two_mul_bIC]; ring
  show (encC A B z).val / 2 ^ bIC N M % 2 ^ bIC N M = B.val
  rw [hv, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt A.2, zero_add,
    Nat.add_mul_mod_self_left]
  exact Nat.mod_eq_of_lt B.2

theorem idxZ_encC {N M : ℕ} (A B : Fin (2 ^ bIC N M)) (z : Bool) : idxZ (encC A B z) = z := by
  have h := low_lt A B
  unfold idxZ
  cases z
  · rw [encC_val_false]
    exact decide_eq_false (by omega)
  · rw [encC_val_true]
    exact decide_eq_true (by omega)

theorem encC_idx {N M : ℕ} (x : Fin (2 ^ idxC N M)) : encC (idxA x) (idxB x) (idxZ x) = x := by
  apply Fin.ext
  have hx := x.2
  have h2 : 2 ^ idxC N M = 2 * (2 ^ bIC N M * 2 ^ bIC N M) := by
    unfold idxC; rw [pow_succ, pow_two_mul_bIC]; ring
  have key := div_decomp x.val (2 ^ bIC N M) (Nat.two_pow_pos _) (by rw [← h2]; exact hx)
  show x.val % 2 ^ bIC N M + 2 ^ bIC N M * (x.val / 2 ^ bIC N M % 2 ^ bIC N M) +
    2 ^ (2 * bIC N M) * (if idxZ x then 1 else 0) = x.val
  have hz : (if idxZ x then 1 else 0) = (if 2 ^ bIC N M * 2 ^ bIC N M ≤ x.val then 1 else 0) := by
    unfold idxZ; rw [pow_two_mul_bIC]; simp
  rw [hz, pow_two_mul_bIC]
  exact key.symm

/-- Sums over index values are sums over triples. -/
theorem sum_idx_eq {N M : ℕ} {V : Type*} [AddCommMonoid V] (f : Fin (2 ^ idxC N M) → V) :
    ∑ x, f x = ∑ A : Fin (2 ^ bIC N M), ∑ B : Fin (2 ^ bIC N M), ∑ z : Bool, f (encC A B z) := by
  let e : (Fin (2 ^ bIC N M) × Fin (2 ^ bIC N M) × Bool) ≃ Fin (2 ^ idxC N M) :=
    { toFun := fun p => encC p.1 p.2.1 p.2.2
      invFun := fun x => (idxA x, idxB x, idxZ x)
      left_inv := fun ⟨A, B, z⟩ => by simp [idxA_encC, idxB_encC, idxZ_encC]
      right_inv := fun x => encC_idx x }
  refine (Equiv.sum_comp e f).symm.trans ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun A _ => ?_)
  rw [Fintype.sum_prod_type]
  all_goals rfl

/-! ## Weights -/

/-- Sum of the non-filler weights: `4 Σ j1 + 4 Σ_{μ<ν} j2 + 2 Σ_μ j2_{μμ}`. -/
def coreSum {N M : ℕ} (D : CData N M) : ℕ :=
  4 * ∑ ℓ, D.j1 ℓ + 4 * ∑ μ, ∑ ν, (if μ < ν then D.j2 μ ν else 0) + 2 * ∑ μ, D.j2 μ μ

/-- The filler weight `2^g - coreSum`. -/
def fillC {N M : ℕ} (D : CData N M) (aleph : ℕ) : ℕ := 2 ^ gC N M aleph - coreSum D

/-- Weight of the triple `(A, B, z)` (rows as naturals). -/
noncomputable def pairW {N M : ℕ} (thc : THCFactorization N M) (D : CData N M) (aleph : ℕ)
    (A B : ℕ) (z : Bool) : ℕ :=
  if hA : A < 2 * N then
    (if B = rowI N M ∧ z = decide (0 ≤ D.t ⟨A / 2, by omega⟩) then
      2 * D.j1 ⟨A / 2, by omega⟩ else 0)
  else if hAB : A < B ∧ B < 2 * (N + M) then
    (if z = decide (thc.zeta ⟨A / 2 - N, by omega⟩ ⟨B / 2 - N, by omega⟩ < 0) then
      (if A / 2 < B / 2 then D.j2 ⟨A / 2 - N, by omega⟩ ⟨B / 2 - N, by omega⟩
        else 2 * D.j2 ⟨A / 2 - N, by omega⟩ ⟨A / 2 - N, by omega⟩)
      else 0)
  else if A = rowI N M ∧ B = rowI N M ∧ z = false then fillC D aleph else 0

/-- Weight of an index value. -/
noncomputable def flatW {N M : ℕ} (thc : THCFactorization N M) (D : CData N M) (aleph : ℕ)
    (x : Fin (2 ^ idxC N M)) : ℕ :=
  pairW thc D aleph (idxA x).val (idxB x).val (idxZ x)

theorem lamRepC_nonneg {N M : ℕ} (thc : THCFactorization N M) (t : Fin N → ℝ) :
    0 ≤ lamRepC thc t := by
  unfold lamRepC
  have h1 : 0 ≤ ∑ ℓ, |t ℓ| := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  have h2 : 0 ≤ ∑ μ, ∑ ν, |thc.zeta μ ν| :=
    Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => abs_nonneg _))
  have := mul_nonneg (by norm_num : (0 : ℝ) ≤ 2⁻¹) h2
  linarith

theorem dC_pos_of_lamRepC_pos {N M : ℕ} (thc : THCFactorization N M) (t : Fin N → ℝ)
    (h : 0 < lamRepC thc t) : 0 < dC N M := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · rcases Nat.eq_zero_or_pos M with rfl | hM
    · simp [lamRepC] at h
    · unfold dC
      have h2 : 2 ≤ M * (M + 1) := by nlinarith
      have := Nat.div_pos h2 (by norm_num : 0 < 2)
      omega
  · unfold dC; omega

private theorem sum_sym_split {M : ℕ} (g : Fin M → Fin M → ℝ) (hsym : ∀ a b, g a b = g b a) :
    ∑ μ, ∑ ν, g μ ν = 2 * ∑ μ, ∑ ν, (if μ < ν then g μ ν else 0) + ∑ μ, g μ μ := by
  have h1 : ∀ μ ν, g μ ν = (if μ < ν then g μ ν else 0) + (if ν < μ then g μ ν else 0) +
      (if μ = ν then g μ ν else 0) := by
    intro μ ν
    rcases lt_trichotomy μ ν with h | h | h
    · simp [h, h.ne, not_lt.2 h.le]
    · subst h; simp
    · simp [h, h.ne', not_lt.2 h.le]
  have h2 : ∑ μ, ∑ ν, (if ν < μ then g μ ν else 0) = ∑ μ, ∑ ν, (if μ < ν then g μ ν else 0) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
    rw [hsym b a]
  calc ∑ μ, ∑ ν, g μ ν
      = ∑ μ, ∑ ν, ((if μ < ν then g μ ν else 0) + (if ν < μ then g μ ν else 0) +
          (if μ = ν then g μ ν else 0)) :=
        Finset.sum_congr rfl (fun μ _ => Finset.sum_congr rfl (fun ν _ => h1 μ ν))
    _ = _ := by
        simp only [Finset.sum_add_distrib, h2, Finset.sum_ite_eq, Finset.mem_univ, if_true]
        ring

theorem sum_j_eq_dC {N M : ℕ} {thc : THCFactorization N M} {aleph beth : ℕ} {lam : ℝ}
    {D : CData N M} (hD : CFacts thc aleph beth lam D) (hpos : 0 < lamRepC thc D.t) :
    ∑ ℓ, D.j1 ℓ + ∑ μ, ∑ ν, (if μ < ν then D.j2 μ ν else 0) + ∑ μ, D.j2 μ μ =
      dC N M * 2 ^ aleph := by
  obtain ⟨-, -, -, ht, hz1, hz2, -⟩ := hD
  have hd : (0 : ℝ) < dC N M := by exact_mod_cast dC_pos_of_lamRepC_pos thc D.t hpos
  have hdr : (0 : ℝ) < (dC N M : ℝ) * 2 ^ aleph := by positivity
  have hq : 0 < qC thc D.t aleph := div_pos hpos hdr
  have hq' : qC thc D.t aleph * ((dC N M : ℝ) * 2 ^ aleph) = lamRepC thc D.t := by
    unfold qC; field_simp
  have hsym : ∀ μ ν, |thc.zeta μ ν| = |thc.zeta ν μ| := fun μ ν => by
    rw [thc.zeta_symm.apply μ ν]
  have hlam : lamRepC thc D.t = ∑ ℓ, |D.t ℓ| + 2⁻¹ * ∑ μ, ∑ ν, |thc.zeta μ ν| := rfl
  have hS1 : ∑ ℓ, |D.t ℓ| = (∑ ℓ, (D.j1 ℓ : ℝ)) * qC thc D.t aleph := by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl (fun ℓ _ => ht ℓ)
  have hS2 : ∑ μ, ∑ ν, (if μ < ν then |thc.zeta μ ν| else 0) =
      (∑ μ, ∑ ν, if μ < ν then (D.j2 μ ν : ℝ) else 0) * qC thc D.t aleph := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl (fun μ _ => ?_)
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl (fun ν _ => ?_)
    split_ifs with h
    · exact hz1 μ ν h
    · simp
  have hS3 : ∑ μ, |thc.zeta μ μ| = 2 * (∑ μ, (D.j2 μ μ : ℝ)) * qC thc D.t aleph := by
    rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl (fun μ _ => hz2 μ)
  have hsplit : ∑ μ, ∑ ν, |thc.zeta μ ν| =
      2 * ∑ μ, ∑ ν, (if μ < ν then |thc.zeta μ ν| else 0) + ∑ μ, |thc.zeta μ μ| :=
    sum_sym_split (fun μ ν => |thc.zeta μ ν|) hsym
  have hmain : lamRepC thc D.t =
      ((∑ ℓ, (D.j1 ℓ : ℝ)) + (∑ μ, ∑ ν, if μ < ν then (D.j2 μ ν : ℝ) else 0) +
        ∑ μ, (D.j2 μ μ : ℝ)) * qC thc D.t aleph := by
    rw [hlam, hsplit, hS1, hS2, hS3]; ring
  have key : ((∑ ℓ, (D.j1 ℓ : ℝ)) + (∑ μ, ∑ ν, if μ < ν then (D.j2 μ ν : ℝ) else 0) +
        ∑ μ, (D.j2 μ μ : ℝ)) = (dC N M : ℝ) * 2 ^ aleph := by
    refine mul_right_cancel₀ hq.ne' ?_
    calc _ = lamRepC thc D.t := hmain.symm
      _ = qC thc D.t aleph * ((dC N M : ℝ) * 2 ^ aleph) := hq'.symm
      _ = _ := mul_comm _ _
  have h6 : ((∑ ℓ, D.j1 ℓ + ∑ μ, ∑ ν, (if μ < ν then D.j2 μ ν else 0) + ∑ μ, D.j2 μ μ : ℕ) : ℝ) =
      ((dC N M * 2 ^ aleph : ℕ) : ℝ) := by
    push_cast
    exact key
  exact_mod_cast h6

theorem coreSum_le {N M : ℕ} {thc : THCFactorization N M} {aleph beth : ℕ} {lam : ℝ}
    {D : CData N M} (hD : CFacts thc aleph beth lam D) :
    coreSum D ≤ 4 * dC N M * 2 ^ aleph := by
  by_cases hpos : 0 < lamRepC thc D.t
  · have h := sum_j_eq_dC hD hpos
    have e : 4 * dC N M * 2 ^ aleph = 4 * (dC N M * 2 ^ aleph) := by ring
    rw [e, ← h]
    unfold coreSum
    omega
  · have h0 : lamRepC thc D.t = 0 := le_antisymm (not_lt.mp hpos) (lamRepC_nonneg _ _)
    obtain ⟨hj1, hj2⟩ := hD.2.2.2.2.2.2 h0
    have : coreSum D = 0 := by simp [coreSum, hj1, hj2]
    omega

/-- Weight of the two-body row pair `a < b`: `j2_{μν}` for `μ < ν`, `2 j2_{μμ}` for `μ = ν`
(`μ = a / 2`, `ν = b / 2`). -/
def twoWt {N M : ℕ} (D : CData N M) (a b : Fin (2 * M)) : ℕ :=
  if a.val / 2 < b.val / 2 then D.j2 ⟨a.val / 2, by omega⟩ ⟨b.val / 2, by omega⟩
    else 2 * D.j2 ⟨a.val / 2, by omega⟩ ⟨a.val / 2, by omega⟩

/-- Sign bit of the two-body row pair `(a, b)`. -/
noncomputable def twoZ {N M : ℕ} (thc : THCFactorization N M) (a b : Fin (2 * M)) : Bool :=
  decide (thc.zeta ⟨a.val / 2, by omega⟩ ⟨b.val / 2, by omega⟩ < 0)

/-! ### Decomposition of the triple sum by rows -/

section Decomp

variable {N M : ℕ}

private theorem rowI_eq : rowI N M = 2 * (N + M) := rfl

private theorem pairW_one' (thc : THCFactorization N M) (D : CData N M) (aleph : ℕ) {A : ℕ}
    (hA : A < 2 * N) (ℓ : Fin N) (hl : A / 2 = ℓ.val) (B : ℕ) (z : Bool) :
    pairW thc D aleph A B z =
      if B = rowI N M ∧ z = decide (0 ≤ D.t ℓ) then 2 * D.j1 ℓ else 0 := by
  unfold pairW
  rw [dif_pos hA]
  have e : (⟨A / 2, by omega⟩ : Fin N) = ℓ := Fin.ext hl
  rw [e]

private theorem pairW_two' (thc : THCFactorization N M) (D : CData N M) (aleph : ℕ) (a b : ℕ)
    (hab : a < b) (hb : b < 2 * M) (z : Bool) :
    pairW thc D aleph (2 * N + a) (2 * N + b) z =
      if z = decide (thc.zeta ⟨a / 2, by omega⟩ ⟨b / 2, by omega⟩ < 0) then
        (if a / 2 < b / 2 then D.j2 ⟨a / 2, by omega⟩ ⟨b / 2, by omega⟩
          else 2 * D.j2 ⟨a / 2, by omega⟩ ⟨a / 2, by omega⟩) else 0 := by
  unfold pairW
  rw [dif_neg (by omega), dif_pos ⟨by omega, by omega⟩]
  have e1 : (⟨(2 * N + a) / 2 - N, by omega⟩ : Fin M) = ⟨a / 2, by omega⟩ :=
    Fin.ext (by show (2 * N + a) / 2 - N = a / 2; omega)
  have e2 : (⟨(2 * N + b) / 2 - N, by omega⟩ : Fin M) = ⟨b / 2, by omega⟩ :=
    Fin.ext (by show (2 * N + b) / 2 - N = b / 2; omega)
  rw [e1, e2]
  by_cases h3 : a / 2 < b / 2
  · rw [if_pos h3, if_pos (by omega : (2 * N + a) / 2 < (2 * N + b) / 2)]
  · rw [if_neg h3, if_neg (by omega : ¬ ((2 * N + a) / 2 < (2 * N + b) / 2))]

private theorem pairW_off (thc : THCFactorization N M) (D : CData N M) (aleph : ℕ) {A B : ℕ}
    (hA1 : 2 * N ≤ A) (hA2 : A < 2 * (N + M)) (hB : ¬ (A < B ∧ B < 2 * (N + M))) (z : Bool) :
    pairW thc D aleph A B z = 0 := by
  unfold pairW
  rw [dif_neg (by omega), dif_neg hB, if_neg]
  intro h
  have := rowI_eq (N := N) (M := M)
  omega

private theorem pairW_gt (thc : THCFactorization N M) (D : CData N M) (aleph : ℕ) {A : ℕ}
    (hA : rowI N M < A) (B : ℕ) (z : Bool) : pairW thc D aleph A B z = 0 := by
  have := rowI_eq (N := N) (M := M)
  unfold pairW
  rw [dif_neg (by omega), dif_neg (by omega), if_neg]
  intro h
  omega

private theorem pairW_fill (thc : THCFactorization N M) (D : CData N M) (aleph : ℕ) {A : ℕ}
    (hA : A = rowI N M) (B : ℕ) (z : Bool) :
    pairW thc D aleph A B z = if B = rowI N M ∧ z = false then fillC D aleph else 0 := by
  have := rowI_eq (N := N) (M := M)
  unfold pairW
  rw [dif_neg (by omega), dif_neg (by omega)]
  subst hA
  simp

private theorem sum_bool_ite {V : Type*} [AddCommMonoid V] (c : Bool) (w : ℕ) (g : Bool → V) :
    ∑ z : Bool, (if z = c then w else 0) • g z = w • g c := by
  cases c <;> simp [Fintype.sum_bool]

private theorem sum_bool_ite2 {V : Type*} [AddCommMonoid V] (p : Prop) [Decidable p] (c : Bool)
    (w : ℕ) (g : Bool → V) :
    ∑ z : Bool, (if p ∧ z = c then w else 0) • g z = if p then w • g c else 0 := by
  by_cases hp : p
  · simp only [hp, true_and, ite_true]
    exact sum_bool_ite c w g
  · simp [hp]

/-- The weight-times-`G` sum over one first row. -/
private noncomputable def rowTot {V : Type*} [AddCommMonoid V] (thc : THCFactorization N M)
    (D : CData N M) (aleph : ℕ) (G : ℕ → ℕ → Bool → V) (A : ℕ) : V :=
  ∑ B ∈ Finset.range (2 ^ bIC N M), ∑ z : Bool, pairW thc D aleph A B z • G A B z

private theorem rowTot_gt {V : Type*} [AddCommMonoid V] (thc : THCFactorization N M)
    (D : CData N M) (aleph : ℕ) (G : ℕ → ℕ → Bool → V) {A : ℕ} (hA : rowI N M < A) :
    rowTot thc D aleph G A = 0 := by
  unfold rowTot
  exact Finset.sum_eq_zero (fun B _ => Finset.sum_eq_zero (fun z _ => by
    rw [pairW_gt thc D aleph hA, zero_smul]))

private theorem rowTot_one {V : Type*} [AddCommMonoid V] (thc : THCFactorization N M)
    (D : CData N M) (aleph : ℕ) (G : ℕ → ℕ → Bool → V) {A : ℕ} (hA : A < 2 * N) (ℓ : Fin N)
    (hl : A / 2 = ℓ.val) :
    rowTot thc D aleph G A = (2 * D.j1 ℓ) • G A (rowI N M) (decide (0 ≤ D.t ℓ)) := by
  have hI : rowI N M < 2 ^ bIC N M := by have := rows_le_bIC N M; rw [rowI_eq]; omega
  unfold rowTot
  have hz : ∀ B, ∑ z : Bool, pairW thc D aleph A B z • G A B z =
      if B = rowI N M then (2 * D.j1 ℓ) • G A B (decide (0 ≤ D.t ℓ)) else 0 := by
    intro B
    simp only [pairW_one' thc D aleph hA ℓ hl]
    exact sum_bool_ite2 (B = rowI N M) _ _ (fun z => G A B z)
  rw [Finset.sum_congr rfl (fun B _ => hz B), Finset.sum_ite_eq', if_pos (Finset.mem_range.2 hI)]

private theorem rowTot_fill {V : Type*} [AddCommMonoid V] (thc : THCFactorization N M)
    (D : CData N M) (aleph : ℕ) (G : ℕ → ℕ → Bool → V) {A : ℕ} (hA : A = rowI N M) :
    rowTot thc D aleph G A = fillC D aleph • G A (rowI N M) false := by
  have hI : rowI N M < 2 ^ bIC N M := by have := rows_le_bIC N M; rw [rowI_eq]; omega
  unfold rowTot
  have hz : ∀ B, ∑ z : Bool, pairW thc D aleph A B z • G A B z =
      if B = rowI N M then fillC D aleph • G A B false else 0 := by
    intro B
    simp only [pairW_fill thc D aleph hA]
    exact sum_bool_ite2 (B = rowI N M) _ _ (fun z => G A B z)
  rw [Finset.sum_congr rfl (fun B _ => hz B), Finset.sum_ite_eq', if_pos (Finset.mem_range.2 hI)]

private theorem rowTot_two {V : Type*} [AddCommMonoid V] (thc : THCFactorization N M)
    (D : CData N M) (aleph : ℕ) (G : ℕ → ℕ → Bool → V) (a : Fin (2 * M)) :
    rowTot thc D aleph G (2 * N + a.val) =
      ∑ b : Fin (2 * M), if a.val < b.val then
        twoWt D a b • G (2 * N + a.val) (2 * N + b.val) (twoZ thc a b) else 0 := by
  have ha := a.isLt
  have hP : 2 * N + 2 * M ≤ 2 ^ bIC N M := by have := rows_le_bIC N M; omega
  let f : ℕ → V := fun B => ∑ z : Bool,
    pairW thc D aleph (2 * N + a.val) B z • G (2 * N + a.val) B z
  have hf0 : ∀ B, (¬ (2 * N + a.val < B ∧ B < 2 * (N + M))) → f B = 0 := by
    intro B hB
    exact Finset.sum_eq_zero (fun z _ => by
      rw [pairW_off thc D aleph (by omega) (by omega) hB, zero_smul])
  have s1 : ∑ B ∈ Finset.range (2 ^ bIC N M), f B = ∑ B ∈ Finset.range (2 * N + 2 * M), f B :=
    (Finset.sum_subset (Finset.range_subset_range.2 hP) (fun B _ hB => hf0 B (by
      simp only [Finset.mem_range] at hB; omega))).symm
  have s2 : ∑ B ∈ Finset.range (2 * N + 2 * M), f B = ∑ b ∈ Finset.range (2 * M), f (2 * N + b) := by
    rw [Finset.sum_range_add, Finset.sum_eq_zero (fun B hB => hf0 B (by
      simp only [Finset.mem_range] at hB; omega)), zero_add]
  have s3 : ∑ b ∈ Finset.range (2 * M), f (2 * N + b) = ∑ b : Fin (2 * M), f (2 * N + b.val) :=
    Finset.sum_range (fun b => f (2 * N + b))
  show ∑ B ∈ Finset.range (2 ^ bIC N M), f B = _
  rw [s1, s2, s3]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  have hb := b.isLt
  by_cases hab : a.val < b.val
  · rw [if_pos hab]
    show ∑ z : Bool, pairW thc D aleph (2 * N + a.val) (2 * N + b.val) z •
      G (2 * N + a.val) (2 * N + b.val) z = _
    simp only [pairW_two' thc D aleph a.val b.val hab hb]
    exact sum_bool_ite _ _ (fun z => G (2 * N + a.val) (2 * N + b.val) z)
  · rw [if_neg hab]
    exact hf0 _ (by omega)

/-- The weighted triple sum splits into the one-body, two-body and filler families. -/
theorem pairW_sum_decomp {V : Type*} [AddCommMonoid V] (thc : THCFactorization N M)
    (D : CData N M) (aleph : ℕ) (G : ℕ → ℕ → Bool → V) :
    ∑ A : Fin (2 ^ bIC N M), ∑ B : Fin (2 ^ bIC N M), ∑ z : Bool,
        pairW thc D aleph A.val B.val z • G A.val B.val z =
      (∑ ℓ : Fin N, ((2 * D.j1 ℓ) • G (2 * ℓ.val) (rowI N M) (decide (0 ≤ D.t ℓ)) +
        (2 * D.j1 ℓ) • G (2 * ℓ.val + 1) (rowI N M) (decide (0 ≤ D.t ℓ)))) +
      (∑ a : Fin (2 * M), ∑ b : Fin (2 * M), if a.val < b.val then
        twoWt D a b • G (2 * N + a.val) (2 * N + b.val) (twoZ thc a b) else 0) +
      fillC D aleph • G (rowI N M) (rowI N M) false := by
  have hI : rowI N M < 2 ^ bIC N M := by have := rows_le_bIC N M; rw [rowI_eq]; omega
  have step1 : (∑ A : Fin (2 ^ bIC N M), ∑ B : Fin (2 ^ bIC N M), ∑ z : Bool,
      pairW thc D aleph A.val B.val z • G A.val B.val z) =
      ∑ A ∈ Finset.range (2 ^ bIC N M), rowTot thc D aleph G A := by
    rw [Finset.sum_range]
    exact Finset.sum_congr rfl (fun A _ =>
      (Finset.sum_range (fun B => ∑ z : Bool, pairW thc D aleph A.val B z • G A.val B z)).symm)
  have step2 : ∑ A ∈ Finset.range (2 ^ bIC N M), rowTot thc D aleph G A =
      ∑ A ∈ Finset.range (rowI N M + 1), rowTot thc D aleph G A := by
    symm
    apply Finset.sum_subset (Finset.range_subset_range.2 (by omega))
    intro A _ hA
    simp only [Finset.mem_range, not_lt] at hA
    exact rowTot_gt thc D aleph G (by omega)
  have e : rowI N M + 1 = 2 * N + (2 * M + 1) := by rw [rowI_eq]; ring
  rw [step1, step2, e, Finset.sum_range_add, Finset.sum_range_succ]
  have h1 : ∑ A ∈ Finset.range (2 * N), rowTot thc D aleph G A =
      ∑ ℓ : Fin N, ((2 * D.j1 ℓ) • G (2 * ℓ.val) (rowI N M) (decide (0 ≤ D.t ℓ)) +
        (2 * D.j1 ℓ) • G (2 * ℓ.val + 1) (rowI N M) (decide (0 ≤ D.t ℓ))) := by
    rw [Finset.sum_range, QC14.WeightsM0.sum_fin_two_mul]
    refine Finset.sum_congr rfl (fun ℓ _ => ?_)
    have hl := ℓ.isLt
    have e1 := rowTot_one thc D aleph G (A := 2 * ℓ.val) (by omega) ℓ (by omega)
    have e2 := rowTot_one thc D aleph G (A := 2 * ℓ.val + 1) (by omega) ℓ (by omega)
    exact congrArg₂ (· + ·) e1 e2
  have h2 : ∑ x ∈ Finset.range (2 * M), rowTot thc D aleph G (2 * N + x) =
      ∑ a : Fin (2 * M), ∑ b : Fin (2 * M), if a.val < b.val then
        twoWt D a b • G (2 * N + a.val) (2 * N + b.val) (twoZ thc a b) else 0 := by
    rw [Finset.sum_range]
    exact Finset.sum_congr rfl (fun a _ => rowTot_two thc D aleph G a)
  have h3 : rowTot thc D aleph G (2 * N + 2 * M) = fillC D aleph • G (rowI N M) (rowI N M) false := by
    have hA : 2 * N + 2 * M = rowI N M := by rw [rowI_eq]; ring
    rw [rowTot_fill thc D aleph G hA, hA]
  rw [h1, h2, h3, add_assoc]

end Decomp

/-! ### Counting the two-body weights -/

/-- Generic `2 × 2` regrouping of a double sum over `Fin (2 * M)`. -/
theorem sum_sum_fin_two_mul {V : Type*} [AddCommMonoid V] (M : ℕ) (Φ : Fin (2 * M) → Fin (2 * M) → V) :
    ∑ a, ∑ b, Φ a b = ∑ μ : Fin M, ∑ ν : Fin M,
      (Φ ⟨2 * μ.val, by omega⟩ ⟨2 * ν.val, by omega⟩ +
        Φ ⟨2 * μ.val, by omega⟩ ⟨2 * ν.val + 1, by omega⟩ +
        Φ ⟨2 * μ.val + 1, by omega⟩ ⟨2 * ν.val, by omega⟩ +
        Φ ⟨2 * μ.val + 1, by omega⟩ ⟨2 * ν.val + 1, by omega⟩) := by
  rw [QC14.WeightsM0.sum_fin_two_mul]
  refine Finset.sum_congr rfl (fun μ _ => ?_)
  rw [QC14.WeightsM0.sum_fin_two_mul, QC14.WeightsM0.sum_fin_two_mul, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun ν _ => by abel)

private theorem twoWt_eval {N M : ℕ} (D : CData N M) (a b : Fin (2 * M)) (μ ν : Fin M)
    (ha : a.val / 2 = μ.val) (hb : b.val / 2 = ν.val) :
    twoWt D a b = if μ < ν then D.j2 μ ν else 2 * D.j2 μ μ := by
  unfold twoWt
  have e1 : (⟨a.val / 2, by omega⟩ : Fin M) = μ := Fin.ext ha
  have e2 : (⟨b.val / 2, by omega⟩ : Fin M) = ν := Fin.ext hb
  rw [e1, e2]
  by_cases h : μ < ν
  · rw [if_pos (by have : μ.val < ν.val := h; omega), if_pos h]
  · rw [if_neg (by have : ¬ μ.val < ν.val := h; omega), if_neg h]

/-- `twoWt` on the pair of rows `(a, b)` when `a < b`, else `0`. -/
private def phiW {N M : ℕ} (D : CData N M) (a b : Fin (2 * M)) : ℕ :=
  if a.val < b.val then twoWt D a b else 0

private theorem phiW_eval {N M : ℕ} (D : CData N M) (a b : Fin (2 * M)) (μ ν : Fin M)
    (ha : a.val / 2 = μ.val) (hb : b.val / 2 = ν.val) :
    phiW D a b = if μ < ν then D.j2 μ ν else if μ = ν ∧ a.val < b.val then 2 * D.j2 μ μ else 0 := by
  unfold phiW
  rw [twoWt_eval D a b μ ν ha hb]
  by_cases h1 : μ < ν
  · have : a.val < b.val := by have : μ.val < ν.val := h1; omega
    rw [if_pos this, if_pos h1, if_pos h1]
  · by_cases h2 : a.val < b.val
    · have hμν : μ = ν := Fin.ext (by have : ¬ μ.val < ν.val := h1; omega)
      subst hμν
      rw [if_pos h2, if_neg h1, if_neg h1, if_pos ⟨rfl, h2⟩]
    · rw [if_neg h2, if_neg h1, if_neg (fun h => h2 h.2)]

private theorem quad_eval {N M : ℕ} (D : CData N M) (μ ν : Fin M) :
    phiW D ⟨2 * μ.val, by omega⟩ ⟨2 * ν.val, by omega⟩ +
      phiW D ⟨2 * μ.val, by omega⟩ ⟨2 * ν.val + 1, by omega⟩ +
      phiW D ⟨2 * μ.val + 1, by omega⟩ ⟨2 * ν.val, by omega⟩ +
      phiW D ⟨2 * μ.val + 1, by omega⟩ ⟨2 * ν.val + 1, by omega⟩ =
    4 * (if μ < ν then D.j2 μ ν else 0) + (if μ = ν then 2 * D.j2 μ μ else 0) := by
  have p00 := phiW_eval D ⟨2 * μ.val, by omega⟩ ⟨2 * ν.val, by omega⟩ μ ν
    (by show 2 * μ.val / 2 = μ.val; omega) (by show 2 * ν.val / 2 = ν.val; omega)
  have p01 := phiW_eval D ⟨2 * μ.val, by omega⟩ ⟨2 * ν.val + 1, by omega⟩ μ ν
    (by show 2 * μ.val / 2 = μ.val; omega) (by show (2 * ν.val + 1) / 2 = ν.val; omega)
  have p10 := phiW_eval D ⟨2 * μ.val + 1, by omega⟩ ⟨2 * ν.val, by omega⟩ μ ν
    (by show (2 * μ.val + 1) / 2 = μ.val; omega) (by show 2 * ν.val / 2 = ν.val; omega)
  have p11 := phiW_eval D ⟨2 * μ.val + 1, by omega⟩ ⟨2 * ν.val + 1, by omega⟩ μ ν
    (by show (2 * μ.val + 1) / 2 = μ.val; omega) (by show (2 * ν.val + 1) / 2 = ν.val; omega)
  rw [p00, p01, p10, p11]
  by_cases h1 : μ < ν
  · have hne : μ ≠ ν := ne_of_lt h1
    simp [h1, hne]
    omega
  · by_cases h2 : μ = ν
    · subst h2
      simp
    · simp [h1, h2]

private theorem two_sum_eval {N M : ℕ} (D : CData N M) :
    ∑ a : Fin (2 * M), ∑ b : Fin (2 * M), phiW D a b =
      4 * ∑ μ, ∑ ν, (if μ < ν then D.j2 μ ν else 0) + 2 * ∑ μ, D.j2 μ μ := by
  rw [sum_sum_fin_two_mul]
  simp only [quad_eval, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq,
    Finset.mem_univ, if_true]

theorem sum_flatW {N M : ℕ} {thc : THCFactorization N M} {aleph beth : ℕ} {lam : ℝ}
    {D : CData N M} (hD : CFacts thc aleph beth lam D) :
    ∑ x, flatW thc D aleph x = 2 ^ gC N M aleph := by
  have h := pairW_sum_decomp thc D aleph (fun _ _ _ => (1 : ℕ))
  simp only [smul_eq_mul, mul_one] at h
  have e : ∀ (A B : Fin (2 ^ bIC N M)) (z : Bool),
      flatW thc D aleph (encC A B z) = pairW thc D aleph A.val B.val z := by
    intro A B z
    unfold flatW
    rw [idxA_encC, idxB_encC, idxZ_encC]
  rw [sum_idx_eq]
  simp only [e]
  rw [h]
  have htwo := two_sum_eval D
  simp only [phiW] at htwo
  have hone : ∑ ℓ : Fin N, (2 * D.j1 ℓ + 2 * D.j1 ℓ) = 4 * ∑ ℓ, D.j1 ℓ := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun ℓ _ => by ring)
  rw [hone, htwo]
  have hc : coreSum D ≤ 2 ^ gC N M aleph := (coreSum_le hD).trans (four_d_le_pow_gC N M aleph)
  unfold fillC
  unfold coreSum at hc ⊢
  omega

/-! ## Normalization and offset -/

/-- Block-encoding normalization `α = (q/4) 2^g` (or `1` when `lamRep = 0`). -/
noncomputable def alphaC {N M : ℕ} (thc : THCFactorization N M) (D : CData N M) (aleph : ℕ) :
    ℝ :=
  if 0 < lamRepC thc D.t then qC thc D.t aleph / 4 * 2 ^ gC N M aleph else 1

/-- Identity offset `Σ t - (1/2) Σ ζ + (1/4) Σ_μ ζ_{μμ} - (q/4) fill` (or `-1`). -/
noncomputable def offsetC {N M : ℕ} (thc : THCFactorization N M) (D : CData N M) (aleph : ℕ) :
    ℝ :=
  if 0 < lamRepC thc D.t then
    (∑ ℓ, D.t ℓ - 2⁻¹ * ∑ μ, ∑ ν, thc.zeta μ ν + 4⁻¹ * ∑ μ, thc.zeta μ μ) -
      (fillC D aleph : ℝ) * qC thc D.t aleph / 4
  else -1

theorem alphaC_pos {N M : ℕ} (thc : THCFactorization N M) (D : CData N M) (aleph : ℕ) :
    0 < alphaC thc D aleph := by
  unfold alphaC
  split_ifs with h
  · have hd : (0 : ℝ) < dC N M := by exact_mod_cast dC_pos_of_lamRepC_pos thc D.t h
    have hq : 0 < qC thc D.t aleph := div_pos h (by positivity)
    exact mul_pos (div_pos hq (by norm_num)) (by positivity)
  · exact one_pos

/-- `α ≤ max 1 (κ lam)` with the data-independent `κ = 2^g / (4 d 2^aleph)` (`κ ≤ 2` once
`2^(idxC + 1) ≤ 8 d 2^aleph`). -/
theorem alphaC_le {N M : ℕ} {thc : THCFactorization N M} {aleph beth : ℕ} {lam : ℝ}
    {D : CData N M} (hD : CFacts thc aleph beth lam D) :
    alphaC thc D aleph ≤
      max 1 ((2 : ℝ) ^ gC N M aleph / (4 * (dC N M : ℝ) * 2 ^ aleph) * lam) := by
  have hS_le : lamRepC thc D.t ≤ lam := hD.2.2.1
  unfold alphaC
  split_ifs with h
  · have hd : (0 : ℝ) < dC N M := by exact_mod_cast dC_pos_of_lamRepC_pos thc D.t h
    have hκ : 0 ≤ (2 : ℝ) ^ gC N M aleph / (4 * (dC N M : ℝ) * 2 ^ aleph) := by positivity
    calc qC thc D.t aleph / 4 * 2 ^ gC N M aleph
        = (2 : ℝ) ^ gC N M aleph / (4 * (dC N M : ℝ) * 2 ^ aleph) * lamRepC thc D.t := by
          unfold qC; field_simp
      _ ≤ (2 : ℝ) ^ gC N M aleph / (4 * (dC N M : ℝ) * 2 ^ aleph) * lam :=
          mul_le_mul_of_nonneg_left hS_le hκ
      _ ≤ _ := le_max_right _ _
  · exact le_max_left _ _

/-! ## Operators -/

/-- All `L = N + M` leaf angles: one-body then two-body. -/
def kAll {N M : ℕ} (D : CData N M) : Fin (N + M) → Fin N → ℤ := Fin.append D.k D.k2

/-- Row operator `V_A` (C1's `selWL`, no sign bits). -/
noncomputable def VC {N M : ℕ} (D : CData N M) (beth : ℕ) (A : Fin (2 ^ bIC N M)) :
    Operator (2 ^ (2 * N)) :=
  selWL beth (bIC N M) (kAll D) (fun _ ↦ false) A

/-- Operator of an index value: `(-1)^z (V_A V_B + V_B V_A) / 2`. -/
noncomputable def pairOpC {N M : ℕ} (D : CData N M) (beth : ℕ) (x : Fin (2 ^ idxC N M)) :
    Operator (2 ^ (2 * N)) :=
  ((if idxZ x then (-1 : ℂ) else 1) * 2⁻¹) •
    (VC D beth (idxA x) * VC D beth (idxB x) + VC D beth (idxB x) * VC D beth (idxA x))

theorem VC_conjTranspose {N M : ℕ} [NeZero N] (D : CData N M) (beth : ℕ)
    (A : Fin (2 ^ bIC N M)) : (VC D beth A)ᴴ = VC D beth A := by
  unfold VC
  exact selWL_conjTranspose _ _ _ _ _

theorem VC_mul_self {N M : ℕ} [NeZero N] (D : CData N M) (beth : ℕ) (A : Fin (2 ^ bIC N M)) :
    VC D beth A * VC D beth A = 1 := by
  unfold VC
  exact selWL_mul_self _ _ _ _ _

private theorem selWL_row {N M : ℕ} (D : CData N M) (beth : ℕ) (r : ℕ) (hr : r < 2 * (N + M))
    (hr' : r < 2 ^ bIC N M) (i : Fin (N + M)) (σ : Fin 2) (hi : r / 2 = i.val)
    (hs : r % 2 = σ.val) :
    selWL beth (bIC N M) (kAll D) (fun _ ↦ false) ⟨r, hr'⟩ =
      orbitalReflection N (givensLeaf beth (kAll D i)) σ := by
  unfold selWL
  rw [dif_pos hr]
  unfold rowVL
  have key : ∀ (i' : Fin (N + M)) (σ' : Fin 2), i' = i → σ' = σ →
      (if (false : Bool) then (-1 : ℂ) else 1) •
        orbitalReflection N (givensLeaf beth (kAll D i')) σ' =
      orbitalReflection N (givensLeaf beth (kAll D i)) σ := by
    rintro _ _ rfl rfl
    simp
  exact key _ _ (Fin.ext hi) (Fin.ext hs)

/-- One-body row `2ℓ + σ` is the reflection of leaf `u_ℓ`. -/
theorem VC_one {N M : ℕ} (D : CData N M) (beth : ℕ) (ℓ : Fin N) (σ : Fin 2) :
    VC D beth ⟨2 * ℓ.val + σ.val, by have := rows_le_bIC N M; omega⟩ =
      orbitalReflection N (givensLeaf beth (D.k ℓ)) σ := by
  have hl := ℓ.isLt
  have hσ := σ.isLt
  have h := selWL_row D beth (2 * ℓ.val + σ.val) (by omega) (by have := rows_le_bIC N M; omega)
    (Fin.castAdd M ℓ) σ (by show (2 * ℓ.val + σ.val) / 2 = ℓ.val; omega) (by omega)
  have e : kAll D (Fin.castAdd M ℓ) = D.k ℓ := Fin.append_left D.k D.k2 ℓ
  unfold VC
  rw [h, e]

/-- Two-body row `2(N + μ) + σ` is C2's `twoRow` (given the leaf facts). -/
theorem VC_two {N M : ℕ} {thc : THCFactorization N M} {beth : ℕ} {D : CData N M}
    (hk2 : ∀ μ, thc.chi μ = givensLeaf beth (D.k2 μ)) (a : Fin (2 * M)) :
    VC D beth ⟨2 * N + a.val, by have := rows_le_bIC N M; omega⟩ = twoRow thc a := by
  have ha := a.isLt
  have h := selWL_row D beth (2 * N + a.val) (by omega) (by have := rows_le_bIC N M; omega)
    (Fin.natAdd N ⟨a.val / 2, by omega⟩) ⟨a.val % 2, by omega⟩
    (by show (2 * N + a.val) / 2 = N + a.val / 2; omega)
    (by show (2 * N + a.val) % 2 = a.val % 2; omega)
  have e : kAll D (Fin.natAdd N ⟨a.val / 2, by omega⟩) = D.k2 ⟨a.val / 2, by omega⟩ :=
    Fin.append_right D.k D.k2 _
  unfold VC
  rw [h, e]
  unfold twoRow
  rw [hk2]

/-- Rows from `I = 2(N + M)` on are the identity. -/
theorem VC_ge {N M : ℕ} (D : CData N M) (beth : ℕ) (A : Fin (2 ^ bIC N M))
    (hA : rowI N M ≤ A.val) : VC D beth A = 1 := by
  have hA' : 2 * (N + M) ≤ A.val := hA
  unfold VC selWL
  rw [dif_neg (by omega)]

/-! ## Assembly helpers -/

/-- `VC` indexed by a natural number (identity outside the table). -/
private noncomputable def VCn {N M : ℕ} (D : CData N M) (beth n : ℕ) : Operator (2 ^ (2 * N)) :=
  if h : n < 2 ^ bIC N M then VC D beth ⟨n, h⟩ else 1

private theorem VCn_fin {N M : ℕ} (D : CData N M) (beth : ℕ) (A : Fin (2 ^ bIC N M)) :
    VCn D beth A.val = VC D beth A := by
  unfold VCn; rw [dif_pos A.2]

private theorem VCn_ge {N M : ℕ} [NeZero N] (D : CData N M) (beth n : ℕ) (h : rowI N M ≤ n) :
    VCn D beth n = 1 := by
  unfold VCn
  split_ifs with h'
  · exact VC_ge D beth ⟨n, h'⟩ h
  · rfl

private theorem VCn_one {N M : ℕ} (D : CData N M) (beth : ℕ) (ℓ : Fin N) (σ : Fin 2) :
    VCn D beth (2 * ℓ.val + σ.val) = orbitalReflection N (givensLeaf beth (D.k ℓ)) σ := by
  have := rows_le_bIC N M
  have := ℓ.isLt
  have := σ.isLt
  unfold VCn
  rw [dif_pos (by omega)]
  exact VC_one D beth ℓ σ

private theorem VCn_two {N M : ℕ} {thc : THCFactorization N M} {beth : ℕ} {D : CData N M}
    (hk2 : ∀ μ, thc.chi μ = givensLeaf beth (D.k2 μ)) (a : Fin (2 * M)) :
    VCn D beth (2 * N + a.val) = twoRow thc a := by
  have := rows_le_bIC N M
  have := a.isLt
  unfold VCn
  rw [dif_pos (by omega)]
  exact VC_two hk2 a

private def sgnR (z : Bool) : ℝ := if z then -1 else 1

/-- Pair operator of the triple `(A, B, z)` with the `2^-g` factor and `1/2` included. -/
private noncomputable def GC {N M : ℕ} (D : CData N M) (beth g : ℕ) (A B : ℕ) (z : Bool) :
    Operator (2 ^ (2 * N)) :=
  ((((2 : ℝ) ^ g)⁻¹ * sgnR z / 2 : ℝ) : ℂ) • (VCn D beth A * VCn D beth B + VCn D beth B * VCn D beth A)

private theorem lhs_eq {N M : ℕ} [NeZero N] (thc : THCFactorization N M) (D : CData N M)
    (aleph beth : ℕ) :
    ∑ x, (((flatW thc D aleph x : ℝ) / 2 ^ gC N M aleph : ℝ) : ℂ) • pairOpC D beth x =
      ∑ A : Fin (2 ^ bIC N M), ∑ B : Fin (2 ^ bIC N M), ∑ z : Bool,
        pairW thc D aleph A.val B.val z • GC D beth (gC N M aleph) A.val B.val z := by
  rw [sum_idx_eq]
  refine Finset.sum_congr rfl (fun A _ => Finset.sum_congr rfl (fun B _ =>
    Finset.sum_congr rfl (fun z _ => ?_)))
  have e : flatW thc D aleph (encC A B z) = pairW thc D aleph A.val B.val z := by
    unfold flatW; rw [idxA_encC, idxB_encC, idxZ_encC]
  rw [e]
  unfold pairOpC GC
  rw [idxA_encC, idxB_encC, idxZ_encC, VCn_fin, VCn_fin, ← Nat.cast_smul_eq_nsmul ℂ]
  simp only [smul_smul]
  congr 1
  cases z <;> simp [sgnR] <;> ring

private theorem GC_one {N M : ℕ} [NeZero N] (D : CData N M) (beth g : ℕ) (ℓ : Fin N) (σ : Fin 2)
    (z : Bool) :
    GC D beth g (2 * ℓ.val + σ.val) (rowI N M) z =
      ((((2 : ℝ) ^ g)⁻¹ * sgnR z : ℝ) : ℂ) • orbitalReflection N (givensLeaf beth (D.k ℓ)) σ := by
  unfold GC
  rw [VCn_one, VCn_ge D beth _ le_rfl]
  simp only [mul_one, one_mul]
  rw [← two_smul ℂ, smul_smul]
  congr 1
  push_cast
  ring

private theorem GC_one0 {N M : ℕ} [NeZero N] (D : CData N M) (beth g : ℕ) (ℓ : Fin N) (z : Bool) :
    GC D beth g (2 * ℓ.val) (rowI N M) z =
      ((((2 : ℝ) ^ g)⁻¹ * sgnR z : ℝ) : ℂ) • orbitalReflection N (givensLeaf beth (D.k ℓ)) 0 :=
  GC_one D beth g ℓ 0 z

private theorem GC_one1 {N M : ℕ} [NeZero N] (D : CData N M) (beth g : ℕ) (ℓ : Fin N) (z : Bool) :
    GC D beth g (2 * ℓ.val + 1) (rowI N M) z =
      ((((2 : ℝ) ^ g)⁻¹ * sgnR z : ℝ) : ℂ) • orbitalReflection N (givensLeaf beth (D.k ℓ)) 1 :=
  GC_one D beth g ℓ 1 z

private theorem GC_two {N M : ℕ} {thc : THCFactorization N M} {beth : ℕ} {D : CData N M}
    (hk2 : ∀ μ, thc.chi μ = givensLeaf beth (D.k2 μ)) (g : ℕ) (a b : Fin (2 * M)) (z : Bool) :
    GC D beth g (2 * N + a.val) (2 * N + b.val) z =
      ((((2 : ℝ) ^ g)⁻¹ * sgnR z / 2 : ℝ) : ℂ) •
        (twoRow thc a * twoRow thc b + twoRow thc b * twoRow thc a) := by
  unfold GC
  rw [VCn_two hk2, VCn_two hk2]

private theorem GC_fill {N M : ℕ} [NeZero N] (D : CData N M) (beth g : ℕ) :
    GC D beth g (rowI N M) (rowI N M) false =
      ((((2 : ℝ) ^ g)⁻¹ : ℝ) : ℂ) • (1 : Operator (2 ^ (2 * N))) := by
  unfold GC
  rw [VCn_ge D beth _ le_rfl]
  simp only [mul_one]
  rw [← two_smul ℂ, smul_smul]
  congr 1
  simp only [sgnR]
  push_cast
  ring

private theorem twoWt_zero {N M : ℕ} {D : CData N M} (e2 : ∀ μ ν, D.j2 μ ν = 0) (a b : Fin (2 * M)) :
    twoWt D a b = 0 := by
  unfold twoWt
  split_ifs <;> simp [e2]

private theorem sc1 {q G j t : ℝ} (hq : 0 < q) (hG : 0 < G) (h : |t| = j * q) :
    (2 * j) * (G⁻¹ * sgnR (decide (0 ≤ t))) = -((q / 4 * G)⁻¹ * (t / 2)) := by
  have hq' := hq.ne'
  have hG' := hG.ne'
  by_cases ht : 0 ≤ t
  · rw [show sgnR (decide (0 ≤ t)) = -1 by simp [sgnR, ht]]
    have ht' : t = j * q := by rw [abs_of_nonneg ht] at h; exact h
    subst ht'
    field_simp
    ring
  · rw [show sgnR (decide (0 ≤ t)) = 1 by simp [sgnR, ht]]
    have ht' : t = -(j * q) := by rw [abs_of_neg (not_le.1 ht)] at h; linarith
    subst ht'
    field_simp
    ring

private theorem sc2 {q G w ζ : ℝ} (hq : 0 < q) (hG : 0 < G) (h : |ζ| = w * q) :
    w * (G⁻¹ * sgnR (decide (ζ < 0)) / 2) = (q / 4 * G)⁻¹ * (ζ / 8) := by
  have hq' := hq.ne'
  have hG' := hG.ne'
  by_cases ht : ζ < 0
  · rw [show sgnR (decide (ζ < 0)) = -1 by simp [sgnR, ht]]
    have ht' : ζ = -(w * q) := by rw [abs_of_neg ht] at h; linarith
    subst ht'
    field_simp
    ring
  · rw [show sgnR (decide (ζ < 0)) = 1 by simp [sgnR, ht]]
    have ht' : ζ = w * q := by rw [abs_of_nonneg (not_lt.1 ht)] at h; exact h
    subst ht'
    field_simp
    ring

private theorem sc3 {q G f : ℝ} (hq : 0 < q) (hG : 0 < G) :
    f * G⁻¹ = (q / 4 * G)⁻¹ * (f * q / 4) := by
  have hq' := hq.ne'
  have hG' := hG.ne'
  field_simp

private theorem twoWt_abs {N M : ℕ} {thc : THCFactorization N M} {aleph : ℕ} {D : CData N M}
    (h5 : ∀ μ ν, μ < ν → |thc.zeta μ ν| = D.j2 μ ν * qC thc D.t aleph)
    (h6 : ∀ μ, |thc.zeta μ μ| = 2 * D.j2 μ μ * qC thc D.t aleph)
    (a b : Fin (2 * M)) (hab : a.val < b.val) :
    |zeta2 thc a b| = (twoWt D a b : ℝ) * qC thc D.t aleph := by
  have ha := a.isLt
  have hb := b.isLt
  unfold twoWt zeta2
  split_ifs with h
  · exact h5 _ _ h
  · have hμ : (⟨b.val / 2, by omega⟩ : Fin M) = ⟨a.val / 2, by omega⟩ := Fin.ext (by simp; omega)
    rw [hμ, h6]
    push_cast
    ring

/-! ## The exact LCU -/

/-- The weighted pair sum is `α⁻¹ (thcHamiltonian - c' 1)`. -/
theorem blockSumC_eq {N M : ℕ} [NeZero N] {thc : THCFactorization N M} {aleph beth : ℕ}
    {lam : ℝ} {D : CData N M} (hD : CFacts thc aleph beth lam D) :
    ∑ x, (((flatW thc D aleph x : ℝ) / 2 ^ gC N M aleph : ℝ) : ℂ) • pairOpC D beth x =
      ((alphaC thc D aleph)⁻¹ : ℂ) •
        (thcHamiltonian thc - (offsetC thc D aleph : ℂ) • 1) := by
  obtain ⟨hk2, hT, hS, h4, h5, h6, h7⟩ := hD
  have hsq : ∀ a, twoRow thc a * twoRow thc a = 1 := by
    intro a
    have := VC_mul_self D beth ⟨2 * N + a.val, by
      have := rows_le_bIC N M; have := a.isLt; omega⟩
    rwa [VC_two hk2 a] at this
  rw [lhs_eq, pairW_sum_decomp thc D aleph (GC D beth (gC N M aleph)),
    thcHamiltonian_rows thc D.t (fun ℓ => givensLeaf beth (D.k ℓ)) hT hsq]
  beta_reduce
  by_cases hpos : 0 < lamRepC thc D.t
  · have hd : (0 : ℝ) < dC N M := by exact_mod_cast dC_pos_of_lamRepC_pos thc D.t hpos
    have hq : 0 < qC thc D.t aleph := div_pos hpos (by positivity)
    have hG : (0 : ℝ) < 2 ^ gC N M aleph := by positivity
    have hα : alphaC thc D aleph = qC thc D.t aleph / 4 * 2 ^ gC N M aleph := by
      unfold alphaC; rw [if_pos hpos]
    have hoff : offsetC thc D aleph =
        (∑ ℓ, D.t ℓ - 2⁻¹ * ∑ μ, ∑ ν, thc.zeta μ ν + 4⁻¹ * ∑ μ, thc.zeta μ μ) -
          (fillC D aleph : ℝ) * qC thc D.t aleph / 4 := by
      unfold offsetC; rw [if_pos hpos]
    rw [hα, hoff]
    have h1 : (∑ ℓ : Fin N, ((2 * D.j1 ℓ) • GC D beth (gC N M aleph) (2 * ℓ.val) (rowI N M)
          (decide (0 ≤ D.t ℓ)) +
        (2 * D.j1 ℓ) • GC D beth (gC N M aleph) (2 * ℓ.val + 1) (rowI N M)
          (decide (0 ≤ D.t ℓ)))) =
        ((qC thc D.t aleph / 4 * 2 ^ gC N M aleph : ℝ) : ℂ)⁻¹ •
          -(∑ ℓ, ∑ σ : Fin 2, ((D.t ℓ / 2 : ℝ) : ℂ) •
            orbitalReflection N (givensLeaf beth (D.k ℓ)) σ) := by
      rw [smul_neg, Finset.smul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl (fun ℓ _ => ?_)
      have hs : ((2 * D.j1 ℓ : ℕ) : ℂ) * ((((2 : ℝ) ^ gC N M aleph)⁻¹ *
          sgnR (decide (0 ≤ D.t ℓ)) : ℝ) : ℂ) =
          -(((qC thc D.t aleph / 4 * 2 ^ gC N M aleph : ℝ) : ℂ)⁻¹ * ((D.t ℓ / 2 : ℝ) : ℂ)) := by
        have := sc1 hq hG (h4 ℓ)
        exact_mod_cast this
      rw [Finset.smul_sum, Fin.sum_univ_two, GC_one0, GC_one1,
        ← Nat.cast_smul_eq_nsmul ℂ, ← Nat.cast_smul_eq_nsmul ℂ]
      simp only [smul_smul]
      rw [hs]
      module
    have h2 : (∑ a : Fin (2 * M), ∑ b : Fin (2 * M), if a.val < b.val then
          twoWt D a b • GC D beth (gC N M aleph) (2 * N + a.val) (2 * N + b.val) (twoZ thc a b)
          else 0) =
        ((qC thc D.t aleph / 4 * 2 ^ gC N M aleph : ℝ) : ℂ)⁻¹ •
          ∑ a : Fin (2 * M), ∑ b : Fin (2 * M), if a < b then
            ((zeta2 thc a b / 8 : ℝ) : ℂ) •
              (twoRow thc a * twoRow thc b + twoRow thc b * twoRow thc a) else 0 := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl (fun b _ => ?_)
      by_cases hab : a < b
      · have hab' : a.val < b.val := hab
        rw [if_pos hab', if_pos hab, GC_two hk2, ← Nat.cast_smul_eq_nsmul ℂ]
        simp only [smul_smul]
        congr 1
        have e : twoZ thc a b = decide (zeta2 thc a b < 0) := rfl
        rw [e]
        have := sc2 hq hG (twoWt_abs h5 h6 a b hab')
        exact_mod_cast this
      · rw [if_neg (show ¬ a.val < b.val from hab), if_neg hab, smul_zero]
    have h3 : fillC D aleph • GC D beth (gC N M aleph) (rowI N M) (rowI N M) false =
        ((qC thc D.t aleph / 4 * 2 ^ gC N M aleph : ℝ) : ℂ)⁻¹ •
          ((((∑ ℓ, D.t ℓ - 2⁻¹ * ∑ μ, ∑ ν, thc.zeta μ ν + 4⁻¹ * ∑ μ, thc.zeta μ μ : ℝ)) : ℂ) •
            (1 : Operator (2 ^ (2 * N))) -
          ((((∑ ℓ, D.t ℓ - 2⁻¹ * ∑ μ, ∑ ν, thc.zeta μ ν + 4⁻¹ * ∑ μ, thc.zeta μ μ) -
            (fillC D aleph : ℝ) * qC thc D.t aleph / 4 : ℝ)) : ℂ) • (1 : Operator (2 ^ (2 * N)))) := by
      rw [← sub_smul, ← Complex.ofReal_sub, sub_sub_cancel, GC_fill,
        ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, smul_smul]
      congr 1
      have := sc3 (f := (fillC D aleph : ℝ)) hq hG
      exact_mod_cast this
    rw [h1, h2, h3]
    module
  · have hS0 : lamRepC thc D.t = 0 := le_antisymm (not_lt.1 hpos) (lamRepC_nonneg thc D.t)
    obtain ⟨e1, e2⟩ := h7 hS0
    have hα : alphaC thc D aleph = 1 := by unfold alphaC; rw [if_neg hpos]
    have hoff : offsetC thc D aleph = -1 := by unfold offsetC; rw [if_neg hpos]
    have hs1 : 0 ≤ ∑ ℓ, |D.t ℓ| := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
    have hs2 : 0 ≤ ∑ μ, ∑ ν, |thc.zeta μ ν| :=
      Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => abs_nonneg _))
    have hS' : lamRepC thc D.t = ∑ ℓ, |D.t ℓ| + 2⁻¹ * ∑ μ, ∑ ν, |thc.zeta μ ν| := rfl
    have ht0 : ∀ ℓ, D.t ℓ = 0 := fun ℓ =>
      abs_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg (fun i _ => abs_nonneg (D.t i))).1
        (by linarith) ℓ (Finset.mem_univ _))
    have hz0 : ∀ μ ν, thc.zeta μ ν = 0 := by
      intro μ ν
      have hsum : ∑ μ', ∑ ν', |thc.zeta μ' ν'| = 0 := by linarith
      have hrow : ∑ ν', |thc.zeta μ ν'| = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => Finset.sum_nonneg
          (fun j _ => abs_nonneg (thc.zeta i j)))).1 hsum μ (Finset.mem_univ _)
      exact abs_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg
        (fun j _ => abs_nonneg (thc.zeta μ j))).1 hrow ν (Finset.mem_univ _))
    have hfill : fillC D aleph = 2 ^ gC N M aleph := by
      unfold fillC coreSum; simp [e1, e2]
    rw [hα, hoff]
    have hL1 : (∑ ℓ : Fin N, ((2 * D.j1 ℓ) • GC D beth (gC N M aleph) (2 * ℓ.val) (rowI N M)
          (decide (0 ≤ D.t ℓ)) +
        (2 * D.j1 ℓ) • GC D beth (gC N M aleph) (2 * ℓ.val + 1) (rowI N M)
          (decide (0 ≤ D.t ℓ)))) = 0 :=
      Finset.sum_eq_zero (fun ℓ _ => by simp [e1])
    have hL2 : (∑ a : Fin (2 * M), ∑ b : Fin (2 * M), if a.val < b.val then
          twoWt D a b • GC D beth (gC N M aleph) (2 * N + a.val) (2 * N + b.val) (twoZ thc a b)
          else 0) = 0 :=
      Finset.sum_eq_zero (fun a _ => Finset.sum_eq_zero (fun b _ => by simp [twoWt_zero e2]))
    rw [hL1, hL2, hfill, GC_fill, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
    simp [ht0, hz0, zeta2]

end QC14.WeightsC
