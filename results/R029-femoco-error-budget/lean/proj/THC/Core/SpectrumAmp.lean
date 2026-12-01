/-
Copyright 2026 QC14 contributors. Licensed under the Apache License, Version 2.0.
-/
module

public import THC.Core.Walk
public import THC.Core.Energy

/-!
# P6 step 3: the spectrum-amplified walk decoder, its resolution and the call count

FROZEN STATEMENTS (lead, 2026-11-26, notes/SPEC_10X.md amendment of 2026-11-26). Workers fill the proofs only.

Spectrum amplification (Low, King et al., arXiv:2502.15882): with `H - L = A†A` on the sector, a Hermitian
operator `B` whose eigenvalues `b` satisfy `b² = E - L` is block-encoded with normalization `α`, `α² = 2Λ`. Two walk
steps `W²` then have eigenphases `φ = ± arccos((E - L)/Λ - 1)`, so the decoder is `E = L + Λ (1 + cos φ)`. Near
`E - L = g` the slope is `λ_eff = sqrt(g (2Λ - g))`, and the baseline charges `S = ⌈π λ_eff / (2 σ)⌉` calls
(`saCalls`). Below:

* `sa_walk_sq_eigen`: the `W²` eigenphase relation, from `QC14.CoreWalk.walk_eigen`.
* `sa_energy_error`: a phase estimate within `π / (2 S)` decodes to an energy within `σ + Λ σ² / (2 λ_eff²)`;
  the second term is the curvature of `cos` (about 7e-8 Ha at both FeMoco pins) and is charged to budget item (c).
  The bound holds for any eigenvalue with `0 < E - L ≤ g ≤ Λ`, so `g` may be an upper estimate of the slack.
* `sa_energy_budget`: with the implemented Hamiltonian agreeing with a Hermitian `Htrue` to `εK` on the electron
  sector, the decoded energy is within `σ + Λ σ² / (2 λ_eff²) + εK` of a sector eigenvalue of `Htrue`.
* Numeric instances at the deposit's `Λ`, `g` (Hartree): the formula reproduces the baseline call counts at
  `σ = 1 mHa` (68,572 and 33,564), and at `σ = 1.2 mHa` gives 57,143 and 27,970 calls; with Fu and Shang's per-call
  Toffoli counts (13,129 and 9,143, computed, not proved here) the totals are 750,230,447 and 255,729,710, below
  B = 900,281,788 and 285,663,420.

NOT in this file (listed as ASSUMED or computed in the claim): the SOS dilation giving `B` from `H - L = A†A`, the
per-call Toffoli counts, the CCSD(T) measurement of the factorization error (the baseline's proxy, not a bound),
and the success probability or RMS error of a particular phase-estimation circuit (`σ` here is a worst-case
resolution given a phase estimate within `π / (2 S)`, as in `QC14.CoreEnergy.qpe_energy_error`).
-/

@[expose] public section

namespace QC14.CoreSA

open QuantumComputation QuantumComputation.Specs Matrix Operator
open QC14.CoreWalk QC14.CoreEnergy
open scoped Matrix Real

variable {k m : ℕ}

/-- `λ_eff = sqrt(g (2Λ - g))`, the slope of `L + Λ (1 + cos φ)` at `E - L = g`. -/
noncomputable def lamEff (Λ g : ℝ) : ℝ := Real.sqrt (g * (2 * Λ - g))

/-- Spectrum-amplified call count `⌈π λ_eff / (2 σ)⌉`. -/
noncomputable def saCalls (Λ g σ : ℝ) : ℕ := qpeWalkSteps (lamEff Λ g) σ

section SaTrig

open Real

/-! Helpers: the frozen imports do not reach `Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds` or
`Mathlib.Analysis.Real.Pi.Bounds`, so the needed bounds are rebuilt here from `Real.sin_bound`, following the
Mathlib proofs (same witnesses for `π` as `Real.pi_gt_d6` and `Real.pi_lt_d6`). -/

/-- `sin x < x` and `x - x³/4 < sin x` on `(0, 1]`, from `Real.sin_bound`. -/
theorem sa_sin_bounds {x : ℝ} (h0 : 0 < x) (h1 : x ≤ 1) :
    sin x < x ∧ x - x ^ 3 / 4 < sin x := by
  have hb := Real.sin_bound (x := x) (by rw [abs_of_pos h0]; exact h1)
  rw [abs_of_pos h0] at hb
  have hb' := abs_le.mp hb
  have h3 : 0 < x ^ 3 := by positivity
  have h2 : x ^ 2 ≤ 1 := by nlinarith
  have h5 : x ^ 5 ≤ x ^ 3 := by nlinarith [mul_le_mul_of_nonneg_left h2 h3.le]
  constructor <;> linarith [hb'.1, hb'.2]

theorem sa_abs_sin_le (x : ℝ) : |sin x| ≤ |x| := by
  have key : ∀ y : ℝ, 0 ≤ y → |sin y| ≤ y := by
    intro y hy
    rcases le_or_gt y 1 with h1 | h1
    · rcases hy.eq_or_lt with h | hy'
      · rw [← h, sin_zero, abs_zero]
      · rw [abs_of_nonneg (sin_nonneg_of_nonneg_of_le_pi hy (by linarith [two_le_pi]))]
        exact (sa_sin_bounds hy' h1).1.le
    · exact (abs_sin_le_one y).trans h1.le
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx]; exact key x hx
  · have := key (-x) (by linarith)
    rwa [sin_neg, abs_neg, ← abs_of_nonpos hx] at this

theorem sa_one_sub_cos_le (x : ℝ) : 1 - cos x ≤ x ^ 2 / 2 := by
  have hc := cos_two_mul (x / 2)
  rw [show 2 * (x / 2) = x by ring] at hc
  have hp := sin_sq_add_cos_sq (x / 2)
  have hs : sin (x / 2) ^ 2 ≤ (x / 2) ^ 2 := sq_le_sq.mpr (sa_abs_sin_le _)
  nlinarith

theorem sa_four_le_two_pow (n : ℕ) : (4 : ℝ) ≤ 2 ^ (n + 2) := by
  have := one_le_pow₀ (n := n) (show (1 : ℝ) ≤ 2 by norm_num)
  rw [pow_add]; nlinarith

theorem sa_pi_gt_sqrtTwoAddSeries (n : ℕ) : 2 ^ (n + 1) * √(2 - sqrtTwoAddSeries 0 n) < π := by
  have hx0 : 0 < π / 2 ^ (n + 2) := by positivity
  have hx1 : π / 2 ^ (n + 2) ≤ 1 :=
    (div_le_one (by positivity)).mpr (pi_le_four.trans (sa_four_le_two_pow n))
  have : √(2 - sqrtTwoAddSeries 0 n) / 2 * 2 ^ (n + 2) < π := by
    rw [← lt_div_iff₀ (by positivity), ← sin_pi_over_two_pow_succ]
    exact (sa_sin_bounds hx0 hx1).1
  refine lt_of_le_of_lt (le_of_eq ?_) this
  rw [pow_succ' _ (n + 1), ← mul_assoc, div_mul_cancel₀, mul_comm]; simp

theorem sa_pi_lt_sqrtTwoAddSeries (n : ℕ) :
    π < 2 ^ (n + 1) * √(2 - sqrtTwoAddSeries 0 n) + 1 / 4 ^ n := by
  have hx0 : 0 < π / 2 ^ (n + 2) := by positivity
  have hx1 : π / 2 ^ (n + 2) ≤ 1 :=
    (div_le_one (by positivity)).mpr (pi_le_four.trans (sa_four_le_two_pow n))
  have : π < (√(2 - sqrtTwoAddSeries 0 n) / 2 + 1 / (2 ^ n) ^ 3 / 4) * (2 : ℝ) ^ (n + 2) := by
    rw [← div_lt_iff₀ (by simp), ← sin_pi_over_two_pow_succ, ← sub_lt_iff_lt_add']
    calc
      π / 2 ^ (n + 2) - sin (π / 2 ^ (n + 2)) < (π / 2 ^ (n + 2)) ^ 3 / 4 := by
        linarith [(sa_sin_bounds hx0 hx1).2]
      _ ≤ (4 / 2 ^ (n + 2)) ^ 3 / 4 := by gcongr; exact pi_le_four
      _ = 1 / (2 ^ n) ^ 3 / 4 := by simp [add_comm n, pow_add, div_mul_eq_div_div]; norm_num
  refine lt_of_lt_of_le this (le_of_eq ?_); rw [add_mul]; congr 1
  · ring
  simp only [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, div_div, ← pow_add]
  rw [one_div, one_div, inv_mul_eq_iff_eq_mul₀, eq_comm, mul_inv_eq_iff_eq_mul₀, ← pow_add]
  · rw [add_assoc, Nat.mul_succ, add_comm, add_comm n, add_assoc, mul_comm n]
  all_goals norm_num

theorem sa_pi_lower_bound_start (n : ℕ) {a}
    (h : sqrtTwoAddSeries ((0 : ℕ) / (1 : ℕ)) n ≤ (2 : ℝ) - (a / (2 : ℝ) ^ (n + 1)) ^ 2) :
    a < π := by
  refine lt_of_le_of_lt ?_ (sa_pi_gt_sqrtTwoAddSeries n); rw [mul_comm]
  refine (div_le_iff₀ (pow_pos (by simp) _)).mp (le_sqrt_of_sq_le ?_)
  rwa [le_sub_comm, show (0 : ℝ) = (0 : ℕ) / (1 : ℕ) by rw [Nat.cast_zero, zero_div]]

theorem sa_sqrtTwoAddSeries_step_up (c d : ℕ) {a b n : ℕ} {z : ℝ}
    (hz : sqrtTwoAddSeries (c / d) n ≤ z)
    (hb : 0 < b) (hd : 0 < d) (h : (2 * b + a) * d ^ 2 ≤ c ^ 2 * b) :
    sqrtTwoAddSeries (a / b) (n + 1) ≤ z := by
  refine le_trans ?_ hz; rw [sqrtTwoAddSeries_succ]; apply sqrtTwoAddSeries_monotone_left
  have hb' : 0 < (b : ℝ) := Nat.cast_pos.2 hb
  have hd' : 0 < (d : ℝ) := Nat.cast_pos.2 hd
  rw [sqrt_le_left (div_nonneg c.cast_nonneg d.cast_nonneg), div_pow,
    add_div_eq_mul_add_div _ _ (ne_of_gt hb'), div_le_div_iff₀ hb' (pow_pos hd' _)]
  exact mod_cast h

theorem sa_pi_upper_bound_start (n : ℕ) {a}
    (h : (2 : ℝ) - ((a - 1 / (4 : ℝ) ^ n) / (2 : ℝ) ^ (n + 1)) ^ 2 ≤
        sqrtTwoAddSeries ((0 : ℕ) / (1 : ℕ)) n)
    (h₂ : (1 : ℝ) / (4 : ℝ) ^ n ≤ a) : π < a := by
  refine lt_of_lt_of_le (sa_pi_lt_sqrtTwoAddSeries n) ?_
  rw [← le_sub_iff_add_le, ← le_div_iff₀', sqrt_le_left, sub_le_comm]
  · rwa [Nat.cast_zero, zero_div] at h
  · exact div_nonneg (sub_nonneg.2 h₂) (pow_nonneg (le_of_lt zero_lt_two) _)
  · exact pow_pos zero_lt_two _

theorem sa_sqrtTwoAddSeries_step_down (a b : ℕ) {c d n : ℕ} {z : ℝ}
    (hz : z ≤ sqrtTwoAddSeries (a / b) n) (hb : 0 < b) (hd : 0 < d)
    (h : a ^ 2 * d ≤ (2 * d + c) * b ^ 2) : z ≤ sqrtTwoAddSeries (c / d) (n + 1) := by
  apply le_trans hz; rw [sqrtTwoAddSeries_succ]; apply sqrtTwoAddSeries_monotone_left
  apply le_sqrt_of_sq_le
  have hb' : 0 < (b : ℝ) := Nat.cast_pos.2 hb
  have hd' : 0 < (d : ℝ) := Nat.cast_pos.2 hd
  rw [div_pow, add_div_eq_mul_add_div _ _ (ne_of_gt hd'), div_le_div_iff₀ (pow_pos hb' _) hd']
  exact mod_cast h

theorem sa_pi_gt_d6 : 3.141592 < π := by
  apply sa_pi_lower_bound_start 10
  apply sa_sqrtTwoAddSeries_step_up 11482 8119
  apply sa_sqrtTwoAddSeries_step_up 7792 4217
  apply sa_sqrtTwoAddSeries_step_up 54055 27557
  apply sa_sqrtTwoAddSeries_step_up 128757 64690
  apply sa_sqrtTwoAddSeries_step_up 279437 139887
  apply sa_sqrtTwoAddSeries_step_up 690406 345307
  apply sa_sqrtTwoAddSeries_step_up 2217683 1108925
  apply sa_sqrtTwoAddSeries_step_up 3399722 1699893
  apply sa_sqrtTwoAddSeries_step_up 6587039 3293535
  apply sa_sqrtTwoAddSeries_step_up 40797266 20398657
  simp [sqrtTwoAddSeries]
  all_goals norm_num1

theorem sa_pi_lt_d6 : π < 3.141593 := by
  apply sa_pi_upper_bound_start 11
  apply sa_sqrtTwoAddSeries_step_down 35839 25342
  apply sa_sqrtTwoAddSeries_step_down 49143 26596
  apply sa_sqrtTwoAddSeries_step_down 145729 74292
  apply sa_sqrtTwoAddSeries_step_down 294095 147759
  apply sa_sqrtTwoAddSeries_step_down 113599 56868
  apply sa_sqrtTwoAddSeries_step_down 1563371 781921
  apply sa_sqrtTwoAddSeries_step_down 2031769 1015961
  apply sa_sqrtTwoAddSeries_step_down 8339941 4170049
  apply sa_sqrtTwoAddSeries_step_down 5949582 2974805
  apply sa_sqrtTwoAddSeries_step_down 7649485 3824747
  apply sa_sqrtTwoAddSeries_step_down 23798415 11899211
  simp [sqrtTwoAddSeries]
  all_goals norm_num1

end SaTrig

/-- Doubling an eigenphase `t ∈ [0, π]`: `exp(2 i t) = exp(i s arccos(cos 2t))` for some `s = ±1`. -/
theorem sa_double_phase (t c : ℝ) (ht0 : 0 ≤ t) (htπ : t ≤ π) (hc : Real.cos (2 * t) = c) :
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
      Complex.exp (((s * Real.arccos c : ℝ) : ℂ) * Complex.I) =
        Complex.exp (((2 * t : ℝ) : ℂ) * Complex.I) := by
  by_cases h : 2 * t ≤ π
  · refine ⟨1, Or.inl rfl, ?_⟩
    rw [← hc, Real.arccos_cos (by linarith) h, one_mul]
  · refine ⟨-1, Or.inr rfl, ?_⟩
    rw [← hc, ← Real.cos_two_pi_sub, Real.arccos_cos (by linarith) (by linarith)]
    have : (((-1 * (2 * π - 2 * t) : ℝ) : ℂ) * Complex.I) =
        ((2 * t : ℝ) : ℂ) * Complex.I - 2 * (π : ℂ) * Complex.I := by
      push_cast; ring
    rw [this, Complex.exp_sub, Complex.exp_two_pi_mul_I, div_one]

/-- Call-count evaluation from rational brackets `lo < λ_eff < hi` and the 6-digit bounds on `π`. -/
theorem sa_calls_eq {Λ g σ lo hi : ℝ} (n : ℕ) (hn : n ≠ 0) (hσ : 0 < σ) (hlo : 0 ≤ lo)
    (hhi : 0 < hi) (hlo2 : lo ^ 2 < g * (2 * Λ - g)) (hhi2 : g * (2 * Λ - g) < hi ^ 2)
    (h1 : ((n - 1 : ℕ) : ℝ) < 3.141592 * lo / (2 * σ)) (h2 : 3.141593 * hi / (2 * σ) ≤ n) :
    saCalls Λ g σ = n := by
  have hl1 : lo < lamEff Λ g := (Real.lt_sqrt hlo).mpr hlo2
  have hl2 : lamEff Λ g < hi := (Real.sqrt_lt' hhi).mpr hhi2
  have hl0 : 0 ≤ lamEff Λ g := Real.sqrt_nonneg _
  have h2σ : 0 < 2 * σ := by positivity
  unfold saCalls qpeWalkSteps
  rw [Nat.ceil_eq_iff hn]
  constructor
  · refine h1.trans_le ?_
    rw [div_le_div_iff_of_pos_right h2σ]
    exact mul_le_mul sa_pi_gt_d6.le hl1.le hlo Real.pi_pos.le
  · refine le_trans ?_ h2
    rw [div_le_div_iff_of_pos_right h2σ]
    exact mul_le_mul sa_pi_lt_d6.le hl2.le hl0 (by norm_num)

/-- `W²` eigenphases: an eigenvector of `B` with eigenvalue `b`, `b² = E - L`, `α² = 2Λ`, gives a nonzero
`v` with `W² v = exp(i s arccos((E - L)/Λ - 1)) v` for some `s = ±1`. -/
theorem sa_walk_sq_eigen {α Λ L E b : ℝ} {B : Operator (2 ^ k)} {U : Unitary (2 ^ (k + m))}
    (hU : IsQubitizedBlockEncodingUnitary α B U) (x : Fin (2 ^ (k + m)) → ℂ)
    (hPx : walkAuxZeroProjector k m *ᵥ x = x) (hBx : sysEmbed k m B *ᵥ x = (b : ℂ) • x)
    (hx : x ≠ 0) (hlt : |b / α| < 1) (hΛ : 0 < Λ) (hα2 : α ^ 2 = 2 * Λ) (hb2 : b ^ 2 = E - L) :
    ∃ (v : Fin (2 ^ (k + m)) → ℂ) (s : ℝ), (s = 1 ∨ s = -1) ∧ v ≠ 0 ∧
      ((walkOperator U).1 * (walkOperator U).1) *ᵥ v =
        Complex.exp (((s * Real.arccos ((E - L) / Λ - 1) : ℝ) : ℂ) * Complex.I) • v := by
  have hα : α ≠ 0 := by
    rintro rfl
    norm_num at hα2
    linarith
  have hb1 := abs_le.mp hlt.le
  have hcos : Real.cos (2 * Real.arccos (b / α)) = (E - L) / Λ - 1 := by
    rw [Real.cos_two_mul, Real.cos_arccos hb1.1 hb1.2, div_pow, hb2, hα2]
    field_simp
  have hW := walk_eigen hU x b hPx hBx hlt.le 1 (Or.inl rfl)
  have hv := walkEigvec_ne_zero hU x b hPx hBx hx hlt 1 (Or.inl rfl)
  obtain ⟨s, hs, hexp⟩ := sa_double_phase _ _ (Real.arccos_nonneg _) (Real.arccos_le_pi _) hcos
  refine ⟨_, s, hs, hv, ?_⟩
  rw [← Matrix.mulVec_mulVec, hW, Matrix.mulVec_smul, hW, smul_smul, hexp, ← Complex.exp_add]
  congr 2
  push_cast
  ring

/-- Decoder resolution: a phase estimate within `π / (2 S)`, `S = saCalls Λ g σ`, of an eigenphase
`± arccos((E - L)/Λ - 1)` with `0 < E - L ≤ g ≤ Λ` decodes to `L + Λ (1 + cos φest)` within
`σ + Λ σ² / (2 λ_eff²)` of `E`. -/
theorem sa_energy_error {Λ g σ L E φest s : ℝ} (hσ : 0 < σ) (hEL : 0 < E - L) (hg : E - L ≤ g)
    (hgΛ : g ≤ Λ) (hs : s = 1 ∨ s = -1)
    (h : |φest - s * Real.arccos ((E - L) / Λ - 1)| ≤ π / (2 * (saCalls Λ g σ : ℝ))) :
    |(L + Λ * (1 + Real.cos φest)) - E| ≤ σ + Λ * σ ^ 2 / (2 * lamEff Λ g ^ 2) := by
  have hΛ : 0 < Λ := by linarith
  have hq0 : 0 ≤ (E - L) / Λ := div_nonneg hEL.le hΛ.le
  have hq1 : (E - L) / Λ ≤ 1 := (div_le_one hΛ).mpr (by linarith)
  obtain ⟨a, ha⟩ : ∃ a, a = s * Real.arccos ((E - L) / Λ - 1) := ⟨_, rfl⟩
  rw [← ha] at h
  have hcos : Real.cos a = (E - L) / Λ - 1 := by
    rw [ha]
    rcases hs with rfl | rfl <;>
      simpa only [one_mul, neg_one_mul, Real.cos_neg] using
        Real.cos_arccos (by linarith : (-1 : ℝ) ≤ (E - L) / Λ - 1) (by linarith)
  have hcosE : Λ * Real.cos a = E - L - Λ := by
    rw [hcos, mul_sub, mul_div_cancel₀ _ hΛ.ne', mul_one]
  have hlam : 0 < lamEff Λ g := Real.sqrt_pos.mpr (by nlinarith)
  have hsinb : |Λ * Real.sin a| ≤ lamEff Λ g := by
    apply Real.abs_le_sqrt
    have : (Λ * Real.sin a) ^ 2 = Λ ^ 2 - (Λ * Real.cos a) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sin_sq]; ring
    rw [this, hcosE]
    nlinarith [mul_nonneg (sub_nonneg.mpr hg) (show 0 ≤ 2 * Λ - g - (E - L) by linarith)]
  have hS : π * lamEff Λ g / (2 * σ) ≤ (saCalls Λ g σ : ℝ) := by
    unfold saCalls qpeWalkSteps; exact Nat.le_ceil _
  have hSpos : 0 < (saCalls Λ g σ : ℝ) := lt_of_lt_of_le (by positivity) hS
  have hδ : |φest - a| ≤ σ / lamEff Λ g := by
    refine h.trans ?_
    rw [div_le_div_iff₀ (by positivity) hlam]
    have := (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * σ)).mp hS
    nlinarith
  have hcd : Real.cos φest =
      Real.cos a * Real.cos (φest - a) - Real.sin a * Real.sin (φest - a) := by
    rw [← Real.cos_add]; congr 1; ring
  have hexpand : L + Λ * (1 + Real.cos φest) - E =
      Λ * Real.cos a * (Real.cos (φest - a) - 1) - Λ * Real.sin a * Real.sin (φest - a) := by
    rw [hcd]; linear_combination hcosE
  rw [hexpand]
  obtain ⟨δ, hδdef⟩ : ∃ δ, δ = φest - a := ⟨_, rfl⟩
  rw [← hδdef] at hδ ⊢
  have hc1 : |Real.cos δ - 1| ≤ δ ^ 2 / 2 :=
    abs_le.mpr ⟨by linarith [sa_one_sub_cos_le δ],
      by nlinarith [Real.cos_le_one δ, sq_nonneg δ]⟩
  have t1 : |Λ * Real.cos a * (Real.cos δ - 1)| ≤ Λ * (δ ^ 2 / 2) := by
    rw [abs_mul, abs_mul, abs_of_pos hΛ]
    calc Λ * |Real.cos a| * |Real.cos δ - 1| ≤ Λ * 1 * (δ ^ 2 / 2) := by
          gcongr
          exact Real.abs_cos_le_one a
      _ = Λ * (δ ^ 2 / 2) := by ring
  have t2 : |Λ * Real.sin a * Real.sin δ| ≤ lamEff Λ g * |δ| := by
    rw [abs_mul]
    exact mul_le_mul hsinb (sa_abs_sin_le _) (abs_nonneg _) hlam.le
  have hδ2 : δ ^ 2 ≤ (σ / lamEff Λ g) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hδ 2
  calc |Λ * Real.cos a * (Real.cos δ - 1) - Λ * Real.sin a * Real.sin δ|
      ≤ |Λ * Real.cos a * (Real.cos δ - 1)| + |Λ * Real.sin a * Real.sin δ| := abs_sub _ _
    _ ≤ Λ * (δ ^ 2 / 2) + lamEff Λ g * |δ| := add_le_add t1 t2
    _ ≤ Λ * ((σ / lamEff Λ g) ^ 2 / 2) + lamEff Λ g * (σ / lamEff Λ g) := by gcongr
    _ = σ + Λ * σ ^ 2 / (2 * lamEff Λ g ^ 2) := by field_simp; ring

/-- Budget composition: for a sector eigenvector of the implemented Hamiltonian `K` with eigenvalue `E`, and a
Hermitian `Htrue` agreeing with `K` to `εK` on the `η`-electron sector, the decoded energy is within
`σ + Λ σ² / (2 λ_eff²) + εK` of a sector eigenvalue of `Htrue`. -/
theorem sa_energy_budget {N η : ℕ} {K Htrue : Operator (2 ^ (2 * N))} {εK Λ g σ L E φest s : ℝ}
    (hH : Htrue.IsHermitian) (hAgree : AgreesOnElectronSector N η Htrue K εK)
    {ψ : Fin (2 ^ (2 * N)) → ℂ} (hψ : ψ ≠ 0)
    (hPψ : electronSectorProjector (2 * N) η *ᵥ ψ = ψ) (hKψ : K *ᵥ ψ = (E : ℂ) • ψ)
    (hσ : 0 < σ) (hEL : 0 < E - L) (hg : E - L ≤ g) (hgΛ : g ≤ Λ) (hs : s = 1 ∨ s = -1)
    (h : |φest - s * Real.arccos ((E - L) / Λ - 1)| ≤ π / (2 * (saCalls Λ g σ : ℝ))) :
    ∃ (φ : Fin (2 ^ (2 * N)) → ℂ) (E' : ℝ), φ ≠ 0 ∧
      electronSectorProjector (2 * N) η *ᵥ φ = φ ∧ Htrue *ᵥ φ = (E' : ℂ) • φ ∧
      |(L + Λ * (1 + Real.cos φest)) - E'| ≤ σ + Λ * σ ^ 2 / (2 * lamEff Λ g ^ 2) + εK := by
  obtain ⟨φ, E', hφ, hPφ, hHφ, hEE'⟩ := sector_eigen_perturb hH hAgree hψ hPψ hKψ
  refine ⟨φ, E', hφ, hPφ, hHφ, ?_⟩
  exact (abs_sub_le _ E _).trans (add_le_add (sa_energy_error hσ hEL hg hgΛ hs h) hEE')

/-! Numeric instances. `Λ` and `g` are the deposit's values (Zenodo 17066718, final_rbc_systems.csv columns
"Spectral norm above zero" and "Adjusted SOS Gap"), in Hartree; `σ` in Hartree. -/

/-- Li et al. space (113e, 76o): the formula reproduces the baseline's 68,572 calls at `σ = 1 mHa`. -/
theorem li_calls_baseline : saCalls 179.72964 5.382034968 0.001 = 68572 := by
  exact sa_calls_eq (lo := 43.65382) (hi := 43.65383) 68572 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Reiher et al. space (54e, 54o): the formula reproduces the baseline's 33,564 calls at `σ = 1 mHa`. -/
theorem reiher_calls_baseline : saCalls 58.344006 4.05352563 0.001 = 33564 := by
  exact sa_calls_eq (lo := 21.36742) (hi := 21.36743) 33564 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Li: 57,143 calls at `σ = 1.2 mHa`; with 13,129 Toffolis per call, 750,230,447 < 900,281,788. -/
theorem li_calls_below : saCalls 179.72964 5.382034968 0.0012 = 57143 ∧
    saCalls 179.72964 5.382034968 0.0012 * 13129 = 750230447 ∧ 750230447 < 900281788 := by
  have h : saCalls 179.72964 5.382034968 0.0012 = 57143 :=
    sa_calls_eq (lo := 43.65382) (hi := 43.65383) 57143 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨h, by rw [h], by norm_num⟩

/-- Reiher: 27,970 calls at `σ = 1.2 mHa`; with 9,143 Toffolis per call, 255,729,710 < 285,663,420. -/
theorem reiher_calls_below : saCalls 58.344006 4.05352563 0.0012 = 27970 ∧
    saCalls 58.344006 4.05352563 0.0012 * 9143 = 255729710 ∧ 255729710 < 285663420 := by
  have h : saCalls 58.344006 4.05352563 0.0012 = 27970 :=
    sa_calls_eq (lo := 21.36742) (hi := 21.36743) 27970 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨h, by rw [h], by norm_num⟩

/-- The curvature term at `σ = 1.2 mHa` is below `1e-7` Ha (1e-4 mHa) at both pins, and `g ≤ Λ` holds. -/
theorem second_order_small :
    (5.382034968 : ℝ) ≤ 179.72964 ∧ (4.05352563 : ℝ) ≤ 58.344006 ∧
    (179.72964 : ℝ) * 0.0012 ^ 2 / (2 * lamEff 179.72964 5.382034968 ^ 2) < 1e-7 ∧
    (58.344006 : ℝ) * 0.0012 ^ 2 / (2 * lamEff 58.344006 4.05352563 ^ 2) < 1e-7 := by
  refine ⟨by norm_num, by norm_num, ?_, ?_⟩ <;>
    rw [lamEff, Real.sq_sqrt (by norm_num)] <;> norm_num

end QC14.CoreSA
