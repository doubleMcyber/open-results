/-
Copyright 2026 doubleMcyber. Licensed under the Apache License, Version 2.0.
-/
module

public import THC.E8.EvalCore

/-!
# E8 Eval, ball arithmetic (QC14 P8)

A ball `Bl` is a fixed-point midpoint `m : SN` (scale `eS = 2^60`) and a radius `r : ℕ`;
`Bl.mem x B` means `|eS · x - m| ≤ r`. Operations: exact add, negation, doubling, natural constants,
rational constants (`ratBl`, radius 1), list sums (`sumBl`) and the uniform-radius dot product
`dotV xs ys ra rb` (one multiplication per term; radius `(ra·Σ|ys| + rb·Σ|xs| + n·ra·rb)/eS + 2`).
All recursions are structural and accumulate in `ℕ` through `strictNat`.
-/

@[expose] public section

namespace QC14.E8Eval

open Finset

/-- Fixed-point ball. -/
structure Bl where
  m : SN
  r : ℕ

/-- Zero ball. -/
def Bl.zero : Bl := ⟨SN.zero, 0⟩

/-- `x` lies in the ball `B` (at scale `eS`). -/
def Bl.mem (x : ℝ) (B : Bl) : Prop := |(eS : ℝ) * x - B.m.z| ≤ B.r

/-! ## Forcing (continuation binders that evaluate a value to a literal once) -/

/-- Force an `SN`. -/
def forceSN {β : Sort*} (x : SN) (k : SN → β) : β :=
  strictBool x.neg fun b ↦ strictNat x.mag fun m ↦ k ⟨b, m⟩

lemma forceSN_eq {β : Sort*} (x : SN) (k : SN → β) : forceSN x k = k x := by
  cases x; simp only [forceSN, strictBool_eq, strictNat_eq]

/-- Force a ball. -/
def forceBl {β : Sort*} (x : Bl) (k : Bl → β) : β :=
  forceSN x.m fun m ↦ strictNat x.r fun r ↦ k ⟨m, r⟩

lemma forceBl_eq {β : Sort*} (x : Bl) (k : Bl → β) : forceBl x k = k x := by
  cases x; simp only [forceBl, forceSN_eq, strictNat_eq]

/-- Force every element of a list with `fe`. -/
def forceL {α : Type} {β : Sort*} (fe : α → (α → β) → β) : List α → (List α → β) → β
  | [], k => k []
  | x :: xs, k => fe x fun x' ↦ forceL fe xs fun xs' ↦ k (x' :: xs')

lemma forceL_eq {α : Type} {β : Sort*} (fe : α → (α → β) → β) (h : ∀ x k, fe x k = k x) :
    ∀ (xs : List α) (k : List α → β), forceL fe xs k = k xs := by
  intro xs
  induction xs with
  | nil => intro k; rfl
  | cons x xs ih => intro k; simp only [forceL, h, ih]

/-- Continuation map: `fk x c = c (f x)` with `f x` forced. -/
def mapK {α γ : Type} {β : Sort*} (fk : α → (γ → β) → β) : List α → (List γ → β) → β
  | [], k => k []
  | x :: xs, k => fk x fun y ↦ mapK fk xs fun ys ↦ k (y :: ys)

lemma mapK_eq {α γ : Type} {β : Sort*} (fk : α → (γ → β) → β) (f : α → γ)
    (h : ∀ x k, fk x k = k (f x)) : ∀ (xs : List α) (k : List γ → β), mapK fk xs k = k (xs.map f) := by
  intro xs
  induction xs with
  | nil => intro k; rfl
  | cons x xs ih => intro k; simp only [mapK, h, ih, List.map_cons]

/-- Positive part of an `SN`. -/
def SN.pos (x : SN) : ℕ := cond x.neg 0 x.mag

/-- Negative part of an `SN`. -/
def SN.ngv (x : SN) : ℕ := cond x.neg x.mag 0

lemma SN.zR_pn (x : SN) : (x.z : ℝ) = (x.pos : ℝ) - x.ngv := by
  cases x with | mk b m => cases b <;> simp [SN.pos, SN.ngv, SN.z]

lemma SN.mag_pn (x : SN) : x.mag = x.pos + x.ngv := by
  cases x with | mk b m => cases b <;> simp [SN.pos, SN.ngv]

/-- Negation. -/
def SN.flip (x : SN) : SN := ⟨!x.neg, x.mag⟩

lemma SN.zR_flip (x : SN) : (x.flip.z : ℝ) = -(x.z : ℝ) := by
  cases x with | mk b m => cases b <;> simp [SN.flip, SN.z]

lemma snOfPN_zR (p q : ℕ) : ((snOfPN p q).z : ℝ) = (p : ℝ) - q := by
  rw [show ((snOfPN p q).z : ℝ) = (((snOfPN p q).z : ℤ) : ℝ) from rfl, snOfPN_z]; push_cast; ring

/-- Sum of two balls (plain form). -/
def Bl.addS (A B : Bl) : Bl := ⟨snOfPN (A.m.pos + B.m.pos) (A.m.ngv + B.m.ngv), A.r + B.r⟩

/-- Sum of two balls (arguments forced). -/
def Bl.add (A B : Bl) : Bl := forceBl A fun A ↦ forceBl B fun B ↦ A.addS B

lemma Bl.add_eq (A B : Bl) : A.add B = A.addS B := by simp only [Bl.add, forceBl_eq]

lemma Bl.mem_add {x y : ℝ} {A B : Bl} (hx : Bl.mem x A) (hy : Bl.mem y B) :
    Bl.mem (x + y) (A.add B) := by
  rw [Bl.add_eq]
  unfold Bl.mem Bl.addS at *
  rw [snOfPN_zR]
  have ha := SN.zR_pn A.m
  have hb := SN.zR_pn B.m
  push_cast
  calc |(eS : ℝ) * (x + y) - ((A.m.pos : ℝ) + B.m.pos - (A.m.ngv + B.m.ngv))|
      = |((eS : ℝ) * x - A.m.z) + ((eS : ℝ) * y - B.m.z)| := by rw [ha, hb]; ring_nf
    _ ≤ |(eS : ℝ) * x - A.m.z| + |(eS : ℝ) * y - B.m.z| := abs_add_le _ _
    _ ≤ A.r + B.r := add_le_add hx hy

/-- Negated ball (argument forced). -/
def Bl.flip (A : Bl) : Bl := forceBl A fun A ↦ ⟨A.m.flip, A.r⟩

lemma Bl.mem_flip {x : ℝ} {A : Bl} (hx : Bl.mem x A) : Bl.mem (-x) A.flip := by
  simp only [Bl.flip, forceBl_eq]
  unfold Bl.mem at *
  dsimp only
  rw [SN.zR_flip, show (eS : ℝ) * -x - -(A.m.z : ℝ) = -((eS : ℝ) * x - A.m.z) by ring, abs_neg]
  exact hx

/-- Doubled ball (argument forced). -/
def Bl.dbl (A : Bl) : Bl := forceBl A fun A ↦ ⟨⟨A.m.neg, 2 * A.m.mag⟩, 2 * A.r⟩

lemma Bl.mem_dbl {x : ℝ} {A : Bl} (hx : Bl.mem x A) : Bl.mem (2 * x) A.dbl := by
  simp only [Bl.dbl, forceBl_eq]
  unfold Bl.mem at *
  dsimp only
  have e : ((SN.mk A.m.neg (2 * A.m.mag)).z : ℝ) = 2 * (A.m.z : ℝ) := by
    rw [SN.zR, SN.zR]; push_cast; ring
  rw [e, show (eS : ℝ) * (2 * x) - 2 * (A.m.z : ℝ) = 2 * ((eS : ℝ) * x - A.m.z) by ring, abs_mul,
    abs_two]
  push_cast
  linarith

/-- Exact ball of a natural constant. -/
def Bl.ofNat (c : ℕ) : Bl := ⟨⟨false, c * eS⟩, 0⟩

lemma Bl.mem_ofNat (c : ℕ) : Bl.mem (c : ℝ) (Bl.ofNat c) := by
  unfold Bl.mem Bl.ofNat
  simp [mul_comm]

/-- Ball of a rational constant (radius 1). -/
def ratBl (q : ℚ) : Bl := ⟨snDivPN (q.num.toNat * eS) ((-q.num).toNat * eS) q.den, 1⟩

lemma ratBl_mem (q : ℚ) : Bl.mem (q : ℝ) (ratBl q) := by
  unfold Bl.mem ratBl
  have hd : 0 < q.den := q.den_pos
  have hdR : (0 : ℝ) < q.den := by exact_mod_cast hd
  have h := snDivPN_err (q.num.toNat * eS) ((-q.num).toNat * eS) q.den hd
  have hn : ((q.num.toNat * eS : ℕ) : ℝ) - (((-q.num).toNat * eS : ℕ) : ℝ) = (q.num : ℝ) * eS := by
    push_cast
    have : ((q.num.toNat : ℤ) : ℝ) - (((-q.num).toNat : ℤ) : ℝ) = (q.num : ℝ) := by
      rw [← Int.cast_sub]; congr 1; first | exact Int.toNat_sub_toNat_neg _ | omega
    simp only [Int.cast_natCast] at this
    rw [← sub_mul, this]
  rw [hn] at h
  set Z : ℝ := ((snDivPN (q.num.toNat * eS) ((-q.num).toNat * eS) q.den).z : ℝ)
  have hq : (q : ℝ) = q.num / q.den := by exact_mod_cast (Rat.num_div_den q).symm
  have hd0 : (q.den : ℝ) ≠ 0 := hdR.ne'
  have key : |((eS : ℝ) * q - Z) * q.den| ≤ q.den := by
    rw [hq, show ((eS : ℝ) * (q.num / q.den) - Z) * q.den = -(Z * q.den - q.num * eS) by
      rw [sub_mul, mul_assoc, div_mul_cancel₀ _ hd0]; ring, abs_neg]
    exact h
  rw [abs_mul, abs_of_pos hdR] at key
  have k2 : |(eS : ℝ) * q - Z| * q.den ≤ 1 * q.den := by linarith
  rw [Nat.cast_one]
  exact le_of_mul_le_mul_right k2 hdR

/-! ## Scaled-error lemma -/

/-- If `|eS² E - D| ≤ T` and `Z` is a truncation of `D / eS`, then `|eS E - Z| ≤ T / eS + 2`. -/
lemma ball_of_scaled (E : ℝ) (D : ℝ) (T : ℕ) (Z : ℝ) (hED : |(eS : ℝ) * eS * E - D| ≤ T)
    (hZ : |Z * eS - D| ≤ eS) : |(eS : ℝ) * E - Z| ≤ ((T / eS + 2 : ℕ) : ℝ) := by
  have hS := eS_posR
  have h1 : |(eS : ℝ) * ((eS : ℝ) * E - Z)| ≤ T + eS := by
    calc |(eS : ℝ) * ((eS : ℝ) * E - Z)| = |((eS : ℝ) * eS * E - D) - (Z * eS - D)| := by
          congr 1; ring
      _ ≤ |(eS : ℝ) * eS * E - D| + |Z * eS - D| := abs_sub _ _
      _ ≤ T + eS := add_le_add hED hZ
  rw [abs_mul, abs_of_pos hS] at h1
  have h2 : (T : ℝ) < ((T / eS : ℕ) : ℝ) * eS + eS := by
    exact_mod_cast Nat.lt_div_mul_add (a := T) eS_pos
  have h3 : |(eS : ℝ) * E - Z| * eS < (((T / eS : ℕ) : ℝ) + 2) * eS := by nlinarith
  have h4 := lt_of_mul_lt_mul_right h3 hS.le
  push_cast
  linarith

/-! ## Sums -/

lemma list_range_sum {M : Type*} [AddCommMonoid M] (f : ℕ → M) (n : ℕ) :
    ((List.range n).map f).sum = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, sum_range_succ]; simp

/-- Accumulating sum of balls: positive part, negative part, radius. -/
def sumGo : List Bl → ℕ → ℕ → ℕ → (ℕ → ℕ → ℕ → Bl) → Bl
  | [], P, Q, R, k => k P Q R
  | b :: bs, P, Q, R, k => forceBl b fun b ↦
    strictNat (P + b.m.pos) fun P' ↦ strictNat (Q + b.m.ngv) fun Q' ↦ strictNat (R + b.r) fun R' ↦
      sumGo bs P' Q' R' k

/-- Sum of a list of balls. -/
def sumBl (bs : List Bl) : Bl := sumGo bs 0 0 0 fun P Q R ↦ ⟨snOfPN P Q, R⟩

lemma sumGo_eq (bs : List Bl) : ∀ (P Q R : ℕ) (k : ℕ → ℕ → ℕ → Bl), sumGo bs P Q R k =
    k (P + (bs.map fun b ↦ b.m.pos).sum) (Q + (bs.map fun b ↦ b.m.ngv).sum)
      (R + (bs.map fun b ↦ b.r).sum) := by
  induction bs with
  | nil => intro P Q R k; simp [sumGo]
  | cons b bs ih =>
    intro P Q R k
    simp only [sumGo, forceBl_eq, strictNat_eq, ih, List.map_cons, List.sum_cons, Nat.add_assoc]

lemma sumBl_mem (n : ℕ) (x : ℕ → ℝ) (F : ℕ → Bl) (h : ∀ i < n, Bl.mem (x i) (F i)) :
    Bl.mem (∑ i ∈ range n, x i) (sumBl ((List.range n).map F)) := by
  unfold sumBl
  rw [sumGo_eq]
  simp only [List.map_map, zero_add, list_range_sum, Function.comp_def]
  unfold Bl.mem
  dsimp only
  rw [snOfPN_zR]
  push_cast
  have e : (∑ i ∈ range n, (((F i).m.pos : ℕ) : ℝ)) - ∑ i ∈ range n, (((F i).m.ngv : ℕ) : ℝ) =
      ∑ i ∈ range n, ((F i).m.z : ℝ) := by
    rw [← sum_sub_distrib]; exact sum_congr rfl fun i _ ↦ (SN.zR_pn _).symm
  rw [e, mul_sum, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi ↦ h i (mem_range.mp hi))

/-! ## Dot products with uniform radii -/

/-- Accumulating dot product: positive and negative product sums, `Σ|x|`, `Σ|y|`. -/
def dotGo : List SN → List SN → ℕ → ℕ → ℕ → ℕ → (ℕ → ℕ → ℕ → ℕ → Bl) → Bl
  | x :: xs, y :: ys, P, Q, la, lb, k =>
    strictNat (x.mag * y.mag) fun t ↦ strictNat (la + x.mag) fun la' ↦ strictNat (lb + y.mag) fun lb' ↦
      cond (Bool.xor x.neg y.neg)
        (strictNat (Q + t) fun Q' ↦ dotGo xs ys P Q' la' lb' k)
        (strictNat (P + t) fun P' ↦ dotGo xs ys P' Q la' lb' k)
  | _, _, P, Q, la, lb, k => k P Q la lb

/-- Ball of `Σ_i x_i y_i` from midpoint lists with uniform radii `ra`, `rb`. -/
def dotV (xs ys : List SN) (ra rb : ℕ) : Bl :=
  dotGo xs ys 0 0 0 0 fun P Q la lb ↦
    ⟨snDivPN P Q eS, (ra * lb + rb * la + xs.length * ra * rb) / eS + 2⟩

lemma dotGo_eq (xs : List SN) : ∀ (ys : List SN), xs.length = ys.length →
    ∃ A B C D : ℕ, (A : ℝ) - B = ∑ i ∈ range xs.length, ((xs.getD i SN.zero).z : ℝ) *
        ((ys.getD i SN.zero).z : ℝ) ∧
      C = ∑ i ∈ range xs.length, (xs.getD i SN.zero).mag ∧
      D = ∑ i ∈ range xs.length, (ys.getD i SN.zero).mag ∧
      ∀ (P Q la lb : ℕ) (k : ℕ → ℕ → ℕ → ℕ → Bl),
        dotGo xs ys P Q la lb k = k (P + A) (Q + B) (la + C) (lb + D) := by
  induction xs with
  | nil =>
    intro ys hl
    refine ⟨0, 0, 0, 0, by simp, by simp, by simp, fun P Q la lb k ↦ ?_⟩
    cases ys <;> simp [dotGo]
  | cons x xs ih =>
    intro ys hl
    rcases ys with _ | ⟨y, ys⟩
    · simp at hl
    · simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
      obtain ⟨A, B, C, D, hAB, hC, hD, hk⟩ := ih ys hl
      have hz : ((x.z : ℝ) * (y.z : ℝ)) = (cond (Bool.xor x.neg y.neg) 0 (x.mag * y.mag) : ℕ) -
          (cond (Bool.xor x.neg y.neg) (x.mag * y.mag) 0 : ℕ) := by
        rw [SN.zR, SN.zR]; cases x.neg <;> cases y.neg <;> simp
      refine ⟨cond (Bool.xor x.neg y.neg) 0 (x.mag * y.mag) + A,
        cond (Bool.xor x.neg y.neg) (x.mag * y.mag) 0 + B, x.mag + C, y.mag + D, ?_, ?_, ?_, ?_⟩
      · simp only [List.length_cons, sum_range_succ', List.getD_cons_succ, List.getD_cons_zero]
        push_cast
        rw [← hAB, hz]; ring
      · simp only [List.length_cons, sum_range_succ', List.getD_cons_succ, List.getD_cons_zero, hC]
        ring
      · simp only [List.length_cons, sum_range_succ', List.getD_cons_succ, List.getD_cons_zero, hD]
        ring
      · intro P Q la lb k
        simp only [dotGo, strictNat_eq]
        cases h : Bool.xor x.neg y.neg <;> simp only [Bool.cond_true, Bool.cond_false, hk] <;>
          congr 1 <;> ring

lemma dotV_mem (n : ℕ) (xs ys : List SN) (ra rb : ℕ) (x y : ℕ → ℝ)
    (hxl : xs.length = n) (hyl : ys.length = n)
    (hx : ∀ i < n, |(eS : ℝ) * x i - (xs.getD i SN.zero).z| ≤ ra)
    (hy : ∀ i < n, |(eS : ℝ) * y i - (ys.getD i SN.zero).z| ≤ rb) :
    Bl.mem (∑ i ∈ range n, x i * y i) (dotV xs ys ra rb) := by
  obtain ⟨A, B, C, D, hAB, hC, hD, hk⟩ := dotGo_eq xs ys (by rw [hxl, hyl])
  unfold dotV
  rw [hk]
  simp only [zero_add]
  unfold Bl.mem
  dsimp only
  rw [hxl] at hAB hC hD ⊢
  apply ball_of_scaled _ ((A : ℝ) - B)
  · -- main estimate
    rw [hAB, mul_sum, ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have key : ∀ i ∈ range n, |(eS : ℝ) * eS * (x i * y i) - ((xs.getD i SN.zero).z : ℝ) *
        ((ys.getD i SN.zero).z : ℝ)| ≤
        ra * (ys.getD i SN.zero).mag + rb * (xs.getD i SN.zero).mag + ra * rb := by
      intro i hi
      have hi' := mem_range.mp hi
      set X : ℝ := ((xs.getD i SN.zero).z : ℝ)
      set Y : ℝ := ((ys.getD i SN.zero).z : ℝ)
      have hX := hx i hi'
      have hY := hy i hi'
      have hXa : |X| = (xs.getD i SN.zero).mag := SN.abs_zR _
      have hYa : |Y| = (ys.getD i SN.zero).mag := SN.abs_zR _
      have hsy : |(eS : ℝ) * y i| ≤ (ys.getD i SN.zero).mag + rb := by
        calc |(eS : ℝ) * y i| = |((eS : ℝ) * y i - Y) + Y| := by ring_nf
          _ ≤ |(eS : ℝ) * y i - Y| + |Y| := abs_add_le _ _
          _ ≤ rb + (ys.getD i SN.zero).mag := by rw [hYa]; linarith
          _ = _ := by ring
      calc |(eS : ℝ) * eS * (x i * y i) - X * Y|
          = |((eS : ℝ) * x i - X) * ((eS : ℝ) * y i) + X * ((eS : ℝ) * y i - Y)| := by ring_nf
        _ ≤ |((eS : ℝ) * x i - X) * ((eS : ℝ) * y i)| + |X * ((eS : ℝ) * y i - Y)| :=
          abs_add_le _ _
        _ = |(eS : ℝ) * x i - X| * |(eS : ℝ) * y i| + |X| * |(eS : ℝ) * y i - Y| := by
          rw [abs_mul ((eS : ℝ) * x i - X), abs_mul X]
        _ ≤ ra * ((ys.getD i SN.zero).mag + rb) + (xs.getD i SN.zero).mag * rb := by
          rw [hXa]
          exact add_le_add (mul_le_mul hX hsy (abs_nonneg _) (Nat.cast_nonneg _))
            (mul_le_mul_of_nonneg_left hY (Nat.cast_nonneg _))
        _ = _ := by ring
    refine (sum_le_sum key).trans (le_of_eq ?_)
    rw [hC, hD]
    push_cast
    rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, sum_const, card_range]
    simp only [nsmul_eq_mul]
    ring
  · exact snDivPN_err A B eS eS_pos

/-- Product of two balls (a one-term dot product, arguments forced). -/
def Bl.mul (A B : Bl) : Bl := forceBl A fun A ↦ forceBl B fun B ↦ dotV [A.m] [B.m] A.r B.r

lemma Bl.mem_mul {x y : ℝ} {A B : Bl} (hx : Bl.mem x A) (hy : Bl.mem y B) :
    Bl.mem (x * y) (A.mul B) := by
  have := dotV_mem 1 [A.m] [B.m] A.r B.r (fun _ ↦ x) (fun _ ↦ y) rfl rfl
    (fun i hi ↦ by rw [show i = 0 by omega]; exact hx)
    (fun i hi ↦ by rw [show i = 0 by omega]; exact hy)
  simpa [Bl.mul, forceBl_eq] using this

end QC14.E8Eval
