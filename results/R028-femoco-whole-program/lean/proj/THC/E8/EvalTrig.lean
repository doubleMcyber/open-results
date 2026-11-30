/-
Copyright 2026 doubleMcyber. Licensed under the Apache License, Version 2.0.
-/
module

public import THC.E8.EvalTrigTab
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# E8 Eval, trig enclosures (QC14 P8)

`trigK k : SN × SN` returns fixed-point values (scale `eS = 2^60`) of `cos (π k / 8192)` and
`sin (π k / 8192)` for every `k : ℕ`, the angle `2 * (2π k / 2^15)` inside `givensLeaf 15`.
Soundness (`trigK_sound`): both values are within `2` units of `2^60 ·` the true value.

Method: the octant table `octTree` (entries `m ≤ 2048`, angle `π m / 8192 ∈ [0, π/4]`) is checked
once by the kernel against alternating Taylor brackets at the rational point `m · piQ67 / 2^80`
(exact integer arithmetic, 10 and 11 terms); the generic bracket lemmas come from
`Real.hasSum_cos`, `Real.hasSum_sin` and `Antitone.alternating_series_le_tendsto`.
Full-circle values use `k mod 16384`, a quadrant rotation and the octant reflection
`cos (π/2 - t) = sin t`.
-/

@[expose] public section

namespace QC14.E8Eval

open Real Finset Filter Topology

/-! ## Table lookup -/

/-- Lookup in a complete binary tree whose left half holds `h` leaves. -/
noncomputable def OT.get (t : OT) : ℕ → ℕ → ℕ × ℕ :=
  OT.rec (motive := fun _ ↦ ℕ → ℕ → ℕ × ℕ) (fun c s _ _ ↦ (c, s))
    (fun _ _ gl gr h m ↦ cond (Nat.blt m h) (gl (h / 2) m) (gr (h / 2) (m - h))) t

/-- Octant table entry `m` (magnitudes of cos and sin of `π m / 8192`, scale `2^60`). -/
noncomputable def octGet (m : ℕ) : ℕ × ℕ := octTree.get 2048 m

/-! ## Exact Taylor brackets in integers -/

/-- Denominator of the rational evaluation point, `2^80`. -/
def tB : ℕ := 1208925819614629174706176

lemma tB_eq : tB = 2 ^ 80 := by norm_num [tB]

/-- Common denominator `tB^21 · 21!`. -/
def tD : ℕ := tB ^ 21 * Nat.factorial 21

/-- Scaled Taylor term: `tTerm A e / tD = (A / tB)^e / e!` for `e ≤ 21`. -/
def tTerm (A e : ℕ) : ℕ := A ^ e * tB ^ (21 - e) * (Nat.factorial 21 / Nat.factorial e)

/-- Sum of the even-index (positive) scaled terms `i < n` of exponent `2i + s`. -/
def tSumE (A s : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => tSumE A s n + cond (n % 2 == 0) (tTerm A (2 * n + s)) 0

/-- Sum of the odd-index (negative) scaled terms `i < n` of exponent `2i + s`. -/
def tSumO (A s : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => tSumO A s n + cond (n % 2 == 1) (tTerm A (2 * n + s)) 0

/-- `2^60 · T_n(A / tB) ≥ v - 1`. -/
def chkLo (A s v n : ℕ) : Bool := Nat.ble (v * tD + eS * tSumO A s n) (eS * tSumE A s n + tD)

/-- `2^60 · T_n(A / tB) ≤ v + 1`. -/
def chkHi (A s v n : ℕ) : Bool := Nat.ble (eS * tSumE A s n) ((v + 1) * tD + eS * tSumO A s n)

/-- Kernel check of table entry `m`. -/
noncomputable def chkEntry (m : ℕ) : Bool :=
  Nat.ble (octGet m).1 eS && Nat.ble (octGet m).2 eS &&
  Nat.ble (m * piQ67) tB && chkLo (m * piQ67) 0 (octGet m).1 10 &&
    chkHi (m * piQ67) 0 (octGet m).1 11 && chkLo (m * piQ67) 1 (octGet m).2 10 &&
    chkHi (m * piQ67) 1 (octGet m).2 11

/-- Check `f lo, f (lo+1), …, f (lo+n-1)`. -/
def allFrom (f : ℕ → Bool) (lo : ℕ) : ℕ → Bool
  | 0 => true
  | n + 1 => f lo && strictNat (lo + 1) (fun l ↦ allFrom f l n)

lemma allFrom_spec (f : ℕ → Bool) (n : ℕ) : ∀ lo, allFrom f lo n = true →
    ∀ m, lo ≤ m → m < lo + n → f m = true := by
  induction n with
  | zero => intro lo _ m h1 h2; omega
  | succ n ih =>
    intro lo h m h1 h2
    simp only [allFrom, strictNat_eq, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le h1 with e | e
    · subst e; exact h.1
    · exact ih (lo + 1) h.2 m (by omega) (by omega)

/-! ## Kernel checks of the table (chunks of 256 entries) -/

set_option maxHeartbeats 1000000 in
theorem octChk0 : allFrom chkEntry 0 256 = true := by decide +kernel

set_option maxHeartbeats 1000000 in
theorem octChk1 : allFrom chkEntry 256 256 = true := by decide +kernel

set_option maxHeartbeats 1000000 in
theorem octChk2 : allFrom chkEntry 512 256 = true := by decide +kernel

set_option maxHeartbeats 1000000 in
theorem octChk3 : allFrom chkEntry 768 256 = true := by decide +kernel

set_option maxHeartbeats 1000000 in
theorem octChk4 : allFrom chkEntry 1024 256 = true := by decide +kernel

set_option maxHeartbeats 1000000 in
theorem octChk5 : allFrom chkEntry 1280 256 = true := by decide +kernel

set_option maxHeartbeats 1000000 in
theorem octChk6 : allFrom chkEntry 1536 256 = true := by decide +kernel

set_option maxHeartbeats 1000000 in
theorem octChk7 : allFrom chkEntry 1792 256 = true := by decide +kernel

set_option maxHeartbeats 1000000 in
theorem octChk8 : allFrom chkEntry 2048 1 = true := by decide +kernel

/-- Every table entry `m ≤ 2048` passes the kernel check. -/
theorem octAll (m : ℕ) (hm : m ≤ 2048) : chkEntry m = true := by
  by_cases h0 : m < 256
  · exact allFrom_spec _ _ _ octChk0 m (by omega) (by omega)
  by_cases h1 : m < 512
  · exact allFrom_spec _ _ _ octChk1 m (by omega) (by omega)
  by_cases h2 : m < 768
  · exact allFrom_spec _ _ _ octChk2 m (by omega) (by omega)
  by_cases h3 : m < 1024
  · exact allFrom_spec _ _ _ octChk3 m (by omega) (by omega)
  by_cases h4 : m < 1280
  · exact allFrom_spec _ _ _ octChk4 m (by omega) (by omega)
  by_cases h5 : m < 1536
  · exact allFrom_spec _ _ _ octChk5 m (by omega) (by omega)
  by_cases h6 : m < 1792
  · exact allFrom_spec _ _ _ octChk6 m (by omega) (by omega)
  by_cases h7 : m < 2048
  · exact allFrom_spec _ _ _ octChk7 m (by omega) (by omega)
  by_cases h8 : m < 2049
  · exact allFrom_spec _ _ _ octChk8 m (by omega) (by omega)
  omega

/-! ## Real-valued soundness -/

lemma tD_posR : (0 : ℝ) < (tD : ℝ) := by
  have : 0 < tD := Nat.mul_pos (pow_pos (by norm_num [tB]) _) (Nat.factorial_pos _)
  exact_mod_cast this

lemma tTerm_real (A e : ℕ) (he : e ≤ 21) :
    (tTerm A e : ℝ) = (tD : ℝ) * (((A : ℝ) / tB) ^ e / (Nat.factorial e : ℝ)) := by
  have hdvd := Nat.factorial_dvd_factorial he
  have hne : (Nat.factorial e : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos e).ne'
  have hB : (tB : ℝ) ≠ 0 := by norm_num [tB]
  simp only [tTerm, tD, Nat.cast_mul, Nat.cast_pow, Nat.cast_div hdvd hne]
  have hpow : (tB : ℝ) ^ 21 = (tB : ℝ) ^ (21 - e) * (tB : ℝ) ^ e := by
    rw [← pow_add]; congr 1; omega
  rw [hpow, div_pow]
  field_simp

lemma tSum_real (A s : ℕ) (hs : s ≤ 1) : ∀ n ≤ 11,
    (tSumE A s n : ℝ) - tSumO A s n =
      tD * ∑ i ∈ range n, (-1) ^ i * (((A : ℝ) / tB) ^ (2 * i + s) / (Nat.factorial (2 * i + s))) := by
  intro n
  induction n with
  | zero => intro _; simp [tSumE, tSumO]
  | succ n ih =>
    intro hn
    rw [sum_range_succ, mul_add, ← ih (by omega)]
    simp only [tSumE, tSumO]
    have ht := tTerm_real A (2 * n + s) (by omega)
    rcases Nat.mod_two_eq_zero_or_one n with h | h
    · have hev : Even n := Nat.even_iff.mpr h
      have hc1 : cond (n % 2 == 0) (tTerm A (2 * n + s)) 0 = tTerm A (2 * n + s) := by simp [h]
      have hc2 : cond (n % 2 == 1) (tTerm A (2 * n + s)) 0 = 0 := by simp [h]
      simp only [hc1, hc2, add_zero, Nat.cast_add, ht, hev.neg_one_pow, one_mul]
      ring
    · have hod : Odd n := Nat.odd_iff.mpr h
      have hc1 : cond (n % 2 == 0) (tTerm A (2 * n + s)) 0 = 0 := by simp [h]
      have hc2 : cond (n % 2 == 1) (tTerm A (2 * n + s)) 0 = tTerm A (2 * n + s) := by simp [h]
      simp only [hc1, hc2, add_zero, Nat.cast_add, ht, hod.neg_one_pow, neg_one_mul]
      ring

lemma anti_f (y : ℝ) (h0 : 0 ≤ y) (h1 : y ≤ 1) (s : ℕ) :
    Antitone (fun i : ℕ ↦ y ^ (2 * i + s) / (Nat.factorial (2 * i + s) : ℝ)) := by
  refine antitone_nat_of_succ_le fun i ↦ ?_
  have hp : y ^ (2 * (i + 1) + s) ≤ y ^ (2 * i + s) := pow_le_pow_of_le_one h0 h1 (by omega)
  have hf : (Nat.factorial (2 * i + s) : ℝ) ≤ Nat.factorial (2 * (i + 1) + s) := by
    exact_mod_cast Nat.factorial_le (by omega)
  have hpos : (0 : ℝ) < Nat.factorial (2 * i + s) := by exact_mod_cast Nat.factorial_pos _
  exact div_le_div₀ (by positivity) hp hpos hf

lemma cos_brackets (y : ℝ) (h0 : 0 ≤ y) (h1 : y ≤ 1) (k : ℕ) :
    ∑ i ∈ range (2 * k), (-1) ^ i * (y ^ (2 * i + 0) / (Nat.factorial (2 * i + 0) : ℝ)) ≤ cos y ∧
    cos y ≤ ∑ i ∈ range (2 * k + 1), (-1) ^ i * (y ^ (2 * i + 0) / (Nat.factorial (2 * i + 0) : ℝ)) := by
  have hl : Tendsto (fun n ↦ ∑ i ∈ range n,
      (-1) ^ i * (y ^ (2 * i + 0) / (Nat.factorial (2 * i + 0) : ℝ))) atTop (𝓝 (cos y)) := by
    simpa [mul_div_assoc] using (Real.hasSum_cos y).tendsto_sum_nat
  exact ⟨(anti_f y h0 h1 0).alternating_series_le_tendsto hl k,
    (anti_f y h0 h1 0).tendsto_le_alternating_series hl k⟩

lemma sin_brackets (y : ℝ) (h0 : 0 ≤ y) (h1 : y ≤ 1) (k : ℕ) :
    ∑ i ∈ range (2 * k), (-1) ^ i * (y ^ (2 * i + 1) / (Nat.factorial (2 * i + 1) : ℝ)) ≤ sin y ∧
    sin y ≤ ∑ i ∈ range (2 * k + 1), (-1) ^ i * (y ^ (2 * i + 1) / (Nat.factorial (2 * i + 1) : ℝ)) := by
  have hl : Tendsto (fun n ↦ ∑ i ∈ range n,
      (-1) ^ i * (y ^ (2 * i + 1) / (Nat.factorial (2 * i + 1) : ℝ))) atTop (𝓝 (sin y)) := by
    simpa [mul_div_assoc] using (Real.hasSum_sin y).tendsto_sum_nat
  exact ⟨(anti_f y h0 h1 1).alternating_series_le_tendsto hl k,
    (anti_f y h0 h1 1).tendsto_le_alternating_series hl k⟩

/-- From the two integer checks and the Taylor brackets: `|2^60 L - v| ≤ 1`. -/
lemma entry_gen (A v s : ℕ) (hs : s ≤ 1) (L : ℝ)
    (b1 : ∑ i ∈ range 10, (-1) ^ i * (((A : ℝ) / tB) ^ (2 * i + s) /
      (Nat.factorial (2 * i + s) : ℝ)) ≤ L)
    (b2 : L ≤ ∑ i ∈ range 11, (-1) ^ i * (((A : ℝ) / tB) ^ (2 * i + s) /
      (Nat.factorial (2 * i + s) : ℝ)))
    (hlo : chkLo A s v 10 = true) (hhi : chkHi A s v 11 = true) :
    |(eS : ℝ) * L - v| ≤ 1 := by
  have hD := tD_posR
  have hS := eS_posR
  have e10 := tSum_real A s hs 10 (by norm_num)
  have e11 := tSum_real A s hs 11 (by norm_num)
  set T10 := ∑ i ∈ range 10, (-1) ^ i * (((A : ℝ) / tB) ^ (2 * i + s) /
      (Nat.factorial (2 * i + s) : ℝ))
  set T11 := ∑ i ∈ range 11, (-1) ^ i * (((A : ℝ) / tB) ^ (2 * i + s) /
      (Nat.factorial (2 * i + s) : ℝ))
  have l1 : (v : ℝ) * tD + eS * tSumO A s 10 ≤ eS * tSumE A s 10 + tD := by
    exact_mod_cast Nat.le_of_ble_eq_true hlo
  have l2 : (eS : ℝ) * tSumE A s 11 ≤ (v + 1) * tD + eS * tSumO A s 11 := by
    exact_mod_cast Nat.le_of_ble_eq_true hhi
  have k1 : ((v : ℝ) - 1) * tD ≤ (eS * L) * tD := by
    have h3 : (eS : ℝ) * tSumE A s 10 - eS * tSumO A s 10 = tD * (eS * T10) := by
      rw [← mul_sub, e10]; ring
    have h4 : (tD : ℝ) * (eS * T10) ≤ tD * (eS * L) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left b1 hS.le) hD.le
    nlinarith
  have k2 : (eS * L) * tD ≤ ((v : ℝ) + 1) * tD := by
    have h3 : (eS : ℝ) * tSumE A s 11 - eS * tSumO A s 11 = tD * (eS * T11) := by
      rw [← mul_sub, e11]; ring
    have h4 : (tD : ℝ) * (eS * L) ≤ tD * (eS * T11) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left b2 hS.le) hD.le
    nlinarith
  have k1' := le_of_mul_le_mul_right k1 hD
  have k2' := le_of_mul_le_mul_right k2 hD
  rw [abs_le]; constructor <;> linarith

lemma pi_close : |π - (piQ67 : ℝ) / 2 ^ 67| ≤ 1 / 2 ^ 66 := by
  have h1 := Real.pi_gt_d20
  have h2 := Real.pi_lt_d20
  rw [abs_le]; constructor <;> norm_num [piQ67] at * <;> linarith

lemma octEntry_mag (m : ℕ) (h : chkEntry m = true) : (octGet m).1 ≤ eS ∧ (octGet m).2 ≤ eS := by
  simp only [chkEntry, Bool.and_eq_true] at h
  exact ⟨Nat.le_of_ble_eq_true h.1.1.1.1.1.1, Nat.le_of_ble_eq_true h.1.1.1.1.1.2⟩

/-- Soundness of one checked table entry. -/
lemma octEntry_sound (m : ℕ) (hm : m ≤ 2048) (h : chkEntry m = true) :
    |(eS : ℝ) * cos (π * m / 8192) - (octGet m).1| ≤ 2 ∧
    |(eS : ℝ) * sin (π * m / 8192) - (octGet m).2| ≤ 2 := by
  simp only [chkEntry, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨_, _⟩, hA⟩, h1⟩, h2⟩, h3⟩, h4⟩ := h
  have hA' : m * piQ67 ≤ tB := Nat.le_of_ble_eq_true hA
  set y : ℝ := ((m * piQ67 : ℕ) : ℝ) / tB with hy
  have hBpos : (0 : ℝ) < tB := by norm_num [tB]
  have y0 : 0 ≤ y := by positivity
  have y1 : y ≤ 1 := by
    rw [hy, div_le_one hBpos]; exact_mod_cast hA'
  have hc := cos_brackets y y0 y1 5
  have hs := sin_brackets y y0 y1 5
  simp only [Nat.reduceMul, Nat.reduceAdd] at hc hs
  have ec := entry_gen (m * piQ67) (octGet m).1 0 (by norm_num) (cos y) hc.1 hc.2 h1 h2
  have es := entry_gen (m * piQ67) (octGet m).2 1 (by norm_num) (sin y) hs.1 hs.2 h3 h4
  -- distance between the true angle and the rational point
  have hxy : |π * m / 8192 - y| ≤ 1 / 2 ^ 68 := by
    have e : π * m / 8192 - y = ((m : ℝ) / 8192) * (π - (piQ67 : ℝ) / 2 ^ 67) := by
      rw [hy, tB_eq]; push_cast; ring
    rw [e, abs_mul]
    have hm' : |(m : ℝ) / 8192| ≤ 1 / 4 := by
      rw [abs_of_nonneg (by positivity)]
      have : (m : ℝ) ≤ 2048 := by exact_mod_cast hm
      linarith
    calc |(m : ℝ) / 8192| * |π - (piQ67 : ℝ) / 2 ^ 67| ≤ (1 / 4) * (1 / 2 ^ 66) :=
          mul_le_mul hm' pi_close (abs_nonneg _) (by norm_num)
      _ = 1 / 2 ^ 68 := by norm_num
  have hS : (eS : ℝ) = 2 ^ 60 := by rw [eS_eq]; push_cast; ring
  have small : (eS : ℝ) * (1 / 2 ^ 68) ≤ 1 := by rw [hS]; norm_num
  have dc : |(eS : ℝ) * cos (π * m / 8192) - eS * cos y| ≤ 1 := by
    rw [← mul_sub, abs_mul, abs_of_pos eS_posR]
    exact le_trans (mul_le_mul_of_nonneg_left ((abs_cos_sub_cos_le _ _).trans hxy) eS_posR.le) small
  have ds : |(eS : ℝ) * sin (π * m / 8192) - eS * sin y| ≤ 1 := by
    rw [← mul_sub, abs_mul, abs_of_pos eS_posR]
    exact le_trans (mul_le_mul_of_nonneg_left ((abs_sin_sub_sin_le _ _).trans hxy) eS_posR.le) small
  constructor
  · calc _ ≤ |(eS : ℝ) * cos (π * m / 8192) - eS * cos y| + |(eS : ℝ) * cos y - (octGet m).1| :=
          abs_sub_le _ _ _
      _ ≤ 2 := by linarith
  · calc _ ≤ |(eS : ℝ) * sin (π * m / 8192) - eS * sin y| + |(eS : ℝ) * sin y - (octGet m).2| :=
          abs_sub_le _ _ _
      _ ≤ 2 := by linarith

/-! ## Full circle -/

/-- Octant reflection: magnitudes of cos and sin of `π j / 8192` for `j < 4096`. -/
noncomputable def phase (j : ℕ) : ℕ × ℕ :=
  cond (Nat.ble j 2048) (octGet j) ((octGet (4096 - j)).2, (octGet (4096 - j)).1)

/-- Quadrant rotation by `q · π/2` of nonnegative values `(c, s)`. -/
def quadRot (q c s : ℕ) : SN × SN :=
  cond (q == 0) (⟨false, c⟩, ⟨false, s⟩)
    (cond (q == 1) (⟨true, s⟩, ⟨false, c⟩)
      (cond (q == 2) (⟨true, c⟩, ⟨true, s⟩) (⟨false, s⟩, ⟨true, c⟩)))

/-- Fixed-point `(cos (π k / 8192), sin (π k / 8192))` at scale `eS = 2^60`. -/
noncomputable def trigK (k : ℕ) : SN × SN :=
  quadRot (k % 16384 / 4096) (phase (k % 4096)).1 (phase (k % 4096)).2

lemma phase_mag (j : ℕ) (hj : j < 4096) : (phase j).1 ≤ eS ∧ (phase j).2 ≤ eS := by
  unfold phase
  by_cases h : j ≤ 2048
  · rw [Nat.ble_eq_true_of_le h, cond_true]; exact octEntry_mag j (octAll j h)
  · have hb : Nat.ble j 2048 = false := by
      rw [Bool.eq_false_iff]; intro h'; exact h (Nat.le_of_ble_eq_true h')
    rw [hb, cond_false]
    have := octEntry_mag (4096 - j) (octAll _ (by omega))
    exact ⟨this.2, this.1⟩

lemma phase_sound (j : ℕ) (hj : j < 4096) :
    |(eS : ℝ) * cos (π * j / 8192) - (phase j).1| ≤ 2 ∧
    |(eS : ℝ) * sin (π * j / 8192) - (phase j).2| ≤ 2 := by
  unfold phase
  by_cases h : j ≤ 2048
  · rw [Nat.ble_eq_true_of_le h, cond_true]; exact octEntry_sound j h (octAll j h)
  · have hb : Nat.ble j 2048 = false := by
      rw [Bool.eq_false_iff]; intro h'; exact h (Nat.le_of_ble_eq_true h')
    have hm : 4096 - j ≤ 2048 := by omega
    have e : π * j / 8192 = π / 2 - π * ((4096 - j : ℕ) : ℝ) / 8192 := by
      rw [Nat.cast_sub hj.le]; push_cast; ring
    rw [hb, cond_false, e, cos_pi_div_two_sub, sin_pi_div_two_sub]
    obtain ⟨h1, h2⟩ := octEntry_sound _ hm (octAll _ hm)
    exact ⟨h2, h1⟩

lemma trigK_mag (k : ℕ) : (trigK k).1.mag ≤ eS ∧ (trigK k).2.mag ≤ eS := by
  have hp := phase_mag (k % 4096) (Nat.mod_lt _ (by norm_num))
  unfold trigK quadRot
  have hq : k % 16384 / 4096 = 0 ∨ k % 16384 / 4096 = 1 ∨ k % 16384 / 4096 = 2 ∨
      k % 16384 / 4096 = 3 := by omega
  rcases hq with h | h | h | h <;> simp [h, hp.1, hp.2]

/-- Soundness of the full-circle trig values: within `2` units of `2^60 cos`, `2^60 sin`. -/
theorem trigK_sound (k : ℕ) :
    |(eS : ℝ) * cos (π * k / 8192) - ((trigK k).1.z : ℝ)| ≤ 2 ∧
    |(eS : ℝ) * sin (π * k / 8192) - ((trigK k).2.z : ℝ)| ≤ 2 := by
  set j := k % 4096 with hj
  set q := k % 16384 / 4096 with hq
  have hjlt : j < 4096 := Nat.mod_lt _ (by norm_num)
  obtain ⟨hc, hs⟩ := phase_sound j hjlt
  set c := (phase j).1
  set s := (phase j).2
  have hk : (k : ℝ) = (k / 16384 : ℕ) * 16384 + q * 4096 + j := by
    have : k = (k / 16384) * 16384 + q * 4096 + j := by omega
    exact_mod_cast this
  have hx : π * k / 8192 = π * j / 8192 + q * (π / 2) + (k / 16384 : ℕ) * (2 * π) := by
    rw [hk]; ring
  have hcos : cos (π * k / 8192) = cos (π * j / 8192 + q * (π / 2)) := by
    rw [hx, cos_add_nat_mul_two_pi]
  have hsin : sin (π * k / 8192) = sin (π * j / 8192 + q * (π / 2)) := by
    rw [hx, sin_add_nat_mul_two_pi]
  have htk : trigK k = quadRot q c s := rfl
  rw [hcos, hsin, htk]
  have h4 : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 := by omega
  rcases h4 with h | h | h | h
  · rw [h]; simp only [quadRot, cond_true, Nat.cast_zero, zero_mul, add_zero, SN.z_mk,
      Bool.false_eq_true, ↓reduceIte, Int.cast_natCast, beq_self_eq_true]
    exact ⟨hc, hs⟩
  · rw [h]
    have e1 : cos (π * j / 8192 + ((1 : ℕ) : ℝ) * (π / 2)) = -sin (π * j / 8192) := by
      simp [cos_add_pi_div_two]
    have e2 : sin (π * j / 8192 + ((1 : ℕ) : ℝ) * (π / 2)) = cos (π * j / 8192) := by
      simp [sin_add_pi_div_two]
    rw [e1, e2]
    simp only [quadRot, SN.z_mk]
    simp
    constructor
    · have h' := abs_le.mp hs; rw [abs_le]; constructor <;> linarith [h'.1, h'.2]
    · exact hc
  · rw [h]
    have e1 : cos (π * j / 8192 + ((2 : ℕ) : ℝ) * (π / 2)) = -cos (π * j / 8192) := by
      rw [show π * j / 8192 + ((2 : ℕ) : ℝ) * (π / 2) = π * j / 8192 + π by push_cast; ring,
        cos_add_pi]
    have e2 : sin (π * j / 8192 + ((2 : ℕ) : ℝ) * (π / 2)) = -sin (π * j / 8192) := by
      rw [show π * j / 8192 + ((2 : ℕ) : ℝ) * (π / 2) = π * j / 8192 + π by push_cast; ring,
        sin_add_pi]
    rw [e1, e2]
    simp only [quadRot, SN.z_mk]
    simp
    constructor
    · have h' := abs_le.mp hc; rw [abs_le]; constructor <;> linarith [h'.1, h'.2]
    · have h' := abs_le.mp hs; rw [abs_le]; constructor <;> linarith [h'.1, h'.2]
  · rw [h]
    have e0 : π * j / 8192 + ((3 : ℕ) : ℝ) * (π / 2) = (π * j / 8192 + π) + π / 2 := by
      push_cast; ring
    have e1 : cos (π * j / 8192 + ((3 : ℕ) : ℝ) * (π / 2)) = sin (π * j / 8192) := by
      rw [e0, cos_add_pi_div_two, sin_add_pi, neg_neg]
    have e2 : sin (π * j / 8192 + ((3 : ℕ) : ℝ) * (π / 2)) = -cos (π * j / 8192) := by
      rw [e0, sin_add_pi_div_two, cos_add_pi]
    rw [e1, e2]
    simp only [quadRot, SN.z_mk]
    simp
    constructor
    · exact hs
    · have h' := abs_le.mp hc; rw [abs_le]; constructor <;> linarith [h'.1, h'.2]

/-- The angle inside `givensLeaf 15`. -/
lemma leafAngle_eq (k : ℕ) : 2 * (2 * π * ((k : ℤ) : ℝ) / 2 ^ 15) = π * k / 8192 := by
  push_cast; ring

end QC14.E8Eval
