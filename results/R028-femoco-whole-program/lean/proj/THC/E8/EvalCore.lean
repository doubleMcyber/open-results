/-
Copyright 2026 doubleMcyber. Licensed under the Apache License, Version 2.0.
Parts adapted from DeepMind lean-discoveries a88de8f (Apache 2.0), as marked on each definition.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
public import Mathlib.Analysis.SpecificLimits.Normed

/-!
# E8 Eval, core: kernel-friendly fixed-point numbers (QC14 P8)

Signed fixed-point numbers in sign-magnitude form `SN` (a `Bool` sign and a `ℕ` magnitude) at scale
`eS = 2^60`, continuation binders that force arguments to literals (so that `decide +kernel` does not
duplicate unevaluated terms), and the elementary exactness/rounding lemmas in `ℤ` and `ℝ`.
-/

@[expose] public section

namespace QC14.E8Eval

/-- Fixed-point scale `2^60`. -/
def eS : ℕ := 1152921504606846976

lemma eS_eq : eS = 2 ^ 60 := by norm_num [eS]

lemma eS_pos : 0 < eS := by norm_num [eS]

lemma eS_posR : (0 : ℝ) < (eS : ℝ) := by exact_mod_cast eS_pos

/-- Strict natural-number continuation binder (forces `n` to a literal before continuing).
Adapted from DeepMind lean-discoveries a88de8f, TightGapDeep63Base.lean lines 1475 to 1478 (Apache 2.0). -/
def strictNat {α : Sort*} (n : ℕ) (k : ℕ → α) : α :=
  Nat.casesOn n (k 0) (fun m ↦ k (Nat.add m 1))

lemma strictNat_eq {α : Sort*} (n : ℕ) (k : ℕ → α) : strictNat n k = k n := by
  cases n <;> rfl

/-- Strict Boolean continuation binder. -/
def strictBool {α : Sort*} (b : Bool) (k : Bool → α) : α :=
  Bool.casesOn b (k false) (k true)

lemma strictBool_eq {α : Sort*} (b : Bool) (k : Bool → α) : strictBool b k = k b := by
  cases b <;> rfl

/-- Signed fixed-point number in sign-magnitude form: value `(-1)^neg · mag`. -/
structure SN where
  neg : Bool
  mag : ℕ

/-- Integer value of an `SN`. -/
def SN.z (x : SN) : ℤ := if x.neg then -(x.mag : ℤ) else (x.mag : ℤ)

/-- Zero. -/
def SN.zero : SN := ⟨false, 0⟩

@[simp] lemma SN.z_mk (b : Bool) (m : ℕ) : (SN.mk b m).z = if b then -(m : ℤ) else (m : ℤ) := rfl

@[simp] lemma SN.z_zero : SN.zero.z = 0 := rfl

lemma SN.abs_z (x : SN) : |x.z| = (x.mag : ℤ) := by
  unfold SN.z; split_ifs <;> simp

lemma SN.abs_zR (x : SN) : |(x.z : ℝ)| = (x.mag : ℝ) := by
  rw [← Int.cast_abs, SN.abs_z]; simp

/-- Signed value from a pair of `ℕ` accumulators `pos - neg`, normalized to sign-magnitude. -/
def snOfPN (p q : ℕ) : SN := if Nat.ble q p then ⟨false, p - q⟩ else ⟨true, q - p⟩

lemma snOfPN_z (p q : ℕ) : (snOfPN p q).z = (p : ℤ) - q := by
  unfold snOfPN
  split_ifs with h
  · have := Nat.le_of_ble_eq_true h; simp [Nat.cast_sub this]
  · have : ¬ q ≤ p := fun h' ↦ h (Nat.ble_eq_true_of_le h')
    simp [Nat.cast_sub (by omega : p ≤ q)]

/-- Truncated division of a signed pair `p - q` by `d`: sign of `p - q`, magnitude `|p - q| / d`. -/
def snDivPN (p q d : ℕ) : SN :=
  if Nat.ble q p then ⟨false, (p - q) / d⟩ else ⟨true, (q - p) / d⟩

/-- Exact real meaning of truncation: the result differs from `(p - q) / d` by less than one unit. -/
lemma snDivPN_err (p q d : ℕ) (hd : 0 < d) :
    |((snDivPN p q d).z : ℝ) * d - ((p : ℝ) - q)| ≤ d := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  unfold snDivPN
  split_ifs with h
  · have hle := Nat.le_of_ble_eq_true h
    simp only [SN.z_mk, Bool.false_eq_true, ↓reduceIte, Int.cast_natCast]
    have h1 := Nat.div_mul_le_self (p - q) d
    have h2 := Nat.lt_div_mul_add (a := p - q) hd
    have e : ((p : ℝ) - q) = ((p - q : ℕ) : ℝ) := by rw [Nat.cast_sub hle]
    rw [e, abs_le]
    constructor
    · have : (((p - q : ℕ) : ℝ)) < (((p - q) / d : ℕ) : ℝ) * d + d := by exact_mod_cast h2
      linarith
    · have : ((((p - q) / d : ℕ) : ℝ)) * d ≤ ((p - q : ℕ) : ℝ) := by exact_mod_cast h1
      linarith
  · have hle : p ≤ q := by
      have : ¬ q ≤ p := fun h' ↦ h (Nat.ble_eq_true_of_le h')
      omega
    simp only [SN.z_mk, ↓reduceIte, Int.cast_neg, Int.cast_natCast]
    have h1 := Nat.div_mul_le_self (q - p) d
    have h2 := Nat.lt_div_mul_add (a := q - p) hd
    have e : ((p : ℝ) - q) = -((q - p : ℕ) : ℝ) := by rw [Nat.cast_sub hle]; ring
    rw [e, abs_le]
    constructor
    · have : ((((q - p) / d : ℕ) : ℝ)) * d ≤ ((q - p : ℕ) : ℝ) := by exact_mod_cast h1
      linarith
    · have : (((q - p : ℕ) : ℝ)) < (((q - p) / d : ℕ) : ℝ) * d + d := by exact_mod_cast h2
      linarith

/-- Magnitude bound of a truncated division. -/
lemma snDivPN_mag_le (p q d : ℕ) : (snDivPN p q d).mag ≤ max p q / d := by
  unfold snDivPN
  split_ifs
  · exact Nat.div_le_div_right (by omega)
  · exact Nat.div_le_div_right (by omega)

/-- Product of two signed numbers truncated by `d`: `x * y / d`. Kernel form: one multiplication. -/
def snMulDiv (x y : SN) (d : ℕ) : SN :=
  ⟨Bool.xor x.neg y.neg, x.mag * y.mag / d⟩

lemma SN.zR (x : SN) : (x.z : ℝ) = (if x.neg then -1 else 1) * (x.mag : ℝ) := by
  unfold SN.z; split_ifs <;> simp

/-- Truncated natural division differs from exact division by less than the divisor. -/
lemma nat_div_err (m d : ℕ) (hd : 0 < d) : |((m / d : ℕ) : ℝ) * d - m| ≤ d := by
  have h1 : (((m / d : ℕ) : ℝ)) * d ≤ m := by exact_mod_cast Nat.div_mul_le_self m d
  have h2 : (m : ℝ) < ((m / d : ℕ) : ℝ) * d + d := by exact_mod_cast Nat.lt_div_mul_add (a := m) hd
  rw [abs_le]; constructor <;> linarith

lemma snMulDiv_err (x y : SN) (d : ℕ) (hd : 0 < d) :
    |((snMulDiv x y d).z : ℝ) * d - (x.z : ℝ) * y.z| ≤ d := by
  have hs : ∀ b : Bool, |(if b then (-1 : ℝ) else 1)| = 1 := by intro b; cases b <;> simp
  have e1 : ((snMulDiv x y d).z : ℝ) =
      (if Bool.xor x.neg y.neg then -1 else 1) * ((x.mag * y.mag / d : ℕ) : ℝ) := by
    rw [SN.zR]; rfl
  have e2 : (x.z : ℝ) * y.z =
      (if Bool.xor x.neg y.neg then -1 else 1) * ((x.mag * y.mag : ℕ) : ℝ) := by
    rw [SN.zR, SN.zR]; cases x.neg <;> cases y.neg <;> simp
  rw [e1, e2, mul_assoc, ← mul_sub, abs_mul, hs, one_mul]
  exact nat_div_err _ _ hd

lemma snMulDiv_mag_le (x y : SN) (d : ℕ) : (snMulDiv x y d).mag = x.mag * y.mag / d := rfl

end QC14.E8Eval
