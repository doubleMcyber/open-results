/-
Copyright 2026 doubleMcyber. Licensed under the Apache License, Version 2.0.
-/
module

public import THC.E8.EvalCore
public import THC.E8Generic

/-!
# E8 Eval, rotation columns (QC14 P8)

Fixed-point (scale `eS = 2^60`, sign-magnitude `SN`) evaluation of the columns `V` of
`pyGivensProd N gs`, stored row-major: row `p` lists the entries `(p, V[a])`.
`pyGivensProd N (g :: gs) = pyGivens g * pyGivensProd N gs`, so the rows start as the
basis columns `V` and the rotations are applied from the last one to the first.
Each rotation `(i, j, t)`, `t = a / b` (`a = t.num`, `b = t.den`) uses the exact integer form
`C = b² - a²`, `S' = 2ab`, `D = a² + b²`: `row_i ← (C row_i - S' row_j) / D`,
`row_j ← (S' row_i + C row_j) / D`, one truncation per entry.

FROZEN STATEMENT (2026-11-27): `colsEval_sound`.
-/

@[expose] public section

namespace QC14.E8Eval

open QC14.E8Generic

/-! ## Kernel building blocks (continuation forms with spec equations) -/

/-- Sign of an integer (`true` for negative). -/
def intNeg : ℤ → Bool
  | .ofNat _ => false
  | .negSucc _ => true

/-- Truncated `(σ₁ m₁ x + σ₂ m₂ y) / D` with signs `σ = (-1)^s`, as a signed pair division. -/
def lin2 (s1 : Bool) (m1 : ℕ) (s2 : Bool) (m2 D : ℕ) (x y : SN) : SN :=
  snDivPN ((bif Bool.xor s1 x.neg then 0 else m1 * x.mag) +
      (bif Bool.xor s2 y.neg then 0 else m2 * y.mag))
    ((bif Bool.xor s1 x.neg then m1 * x.mag else 0) +
      (bif Bool.xor s2 y.neg then m2 * y.mag else 0)) D

/-- Continuation form of `snDivPN` (forces the magnitude). -/
def snDivPNK {α : Sort*} (P Q D : ℕ) (k : SN → α) : α :=
  bif Nat.ble Q P then strictNat ((P - Q) / D) (fun m ↦ k ⟨false, m⟩)
  else strictNat ((Q - P) / D) (fun m ↦ k ⟨true, m⟩)

lemma snDivPNK_eq {α : Sort*} (P Q D : ℕ) (k : SN → α) : snDivPNK P Q D k = k (snDivPN P Q D) := by
  unfold snDivPNK snDivPN
  cases Nat.ble Q P <;> simp [strictNat_eq]

/-- Continuation form of `lin2` (every intermediate forced). -/
def lin2K {α : Sort*} (s1 : Bool) (m1 : ℕ) (s2 : Bool) (m2 D : ℕ) (x y : SN) (k : SN → α) : α :=
  strictNat (m1 * x.mag) fun a1 ↦ strictNat (m2 * y.mag) fun a2 ↦
  strictBool (Bool.xor s1 x.neg) fun n1 ↦ strictBool (Bool.xor s2 y.neg) fun n2 ↦
  strictNat ((bif n1 then 0 else a1) + (bif n2 then 0 else a2)) fun P ↦
  strictNat ((bif n1 then a1 else 0) + (bif n2 then a2 else 0)) fun Q ↦
  snDivPNK P Q D k

lemma lin2K_eq {α : Sort*} (s1 : Bool) (m1 : ℕ) (s2 : Bool) (m2 D : ℕ) (x y : SN) (k : SN → α) :
    lin2K s1 m1 s2 m2 D x y k = k (lin2 s1 m1 s2 m2 D x y) := by
  simp only [lin2K, lin2, strictNat_eq, strictBool_eq, snDivPNK_eq]

/-- Strict list destructor with a default head. -/
def unconsK {β : Type} {α : Sort*} (d : β) (xs : List β) (k : β → List β → α) : α :=
  match xs with
  | [] => k d []
  | x :: xs' => k x xs'

lemma unconsK_eq {β : Type} {α : Sort*} (d : β) (xs : List β) (k : β → List β → α) :
    unconsK d xs k = k (xs.headD d) xs.tail := by
  cases xs <;> rfl

/-- Entrywise combination of the first `n` entries of two rows (missing entries read as zero). -/
def zipN (f : SN → SN → SN) : ℕ → List SN → List SN → List SN
  | 0, _, _ => []
  | n + 1, xs, ys => f (xs.headD SN.zero) (ys.headD SN.zero) :: zipN f n xs.tail ys.tail

lemma zipN_getD (f : SN → SN → SN) :
    ∀ (n : ℕ) (xs ys : List SN) (a : ℕ), (zipN f n xs ys).getD a SN.zero =
      if a < n then f (xs.getD a SN.zero) (ys.getD a SN.zero) else SN.zero := by
  intro n
  induction n with
  | zero => intro xs ys a; simp [zipN]
  | succ n ih =>
    intro xs ys a
    cases a with
    | zero => cases xs <;> cases ys <;> simp [zipN]
    | succ a =>
      rw [zipN, List.getD_cons_succ, ih]
      cases xs <;> cases ys <;> simp

/-- Rotation of two rows: `(C x - S' y) / D` and `(S' x + C y) / D` entrywise, in one pass. -/
def rot2K {α : Sort*} (cN : Bool) (cM : ℕ) (sN : Bool) (sM D : ℕ) :
    ℕ → List SN → List SN → (List SN → List SN → α) → α
  | 0, _, _, k => k [] []
  | n + 1, xs, ys, k =>
    unconsK SN.zero xs fun x xs' ↦ unconsK SN.zero ys fun y ys' ↦
    lin2K cN cM (!sN) sM D x y fun u ↦ lin2K sN sM cN cM D x y fun v ↦
    rot2K cN cM sN sM D n xs' ys' fun us vs ↦ k (u :: us) (v :: vs)

lemma rot2K_eq {α : Sort*} (cN : Bool) (cM : ℕ) (sN : Bool) (sM D : ℕ) :
    ∀ (n : ℕ) (xs ys : List SN) (k : List SN → List SN → α),
      rot2K cN cM sN sM D n xs ys k =
        k (zipN (lin2 cN cM (!sN) sM D) n xs ys) (zipN (lin2 sN sM cN cM D) n xs ys) := by
  intro n
  induction n with
  | zero => intro xs ys k; rfl
  | succ n ih =>
    intro xs ys k
    simp only [rot2K, unconsK_eq, lin2K_eq, ih, zipN]

/-- Row list with rows `i` and `j` replaced (fuel `n`, current index `p`). -/
def setRows (i j : ℕ) (ri rj : List SN) : ℕ → ℕ → List (List SN) → List (List SN)
  | 0, _, _ => []
  | n + 1, p, R =>
    (if p = i then ri else if p = j then rj else R.headD []) :: setRows i j ri rj n (p + 1) R.tail

lemma setRows_getD (i j : ℕ) (ri rj : List SN) :
    ∀ (n p : ℕ) (R : List (List SN)) (m : ℕ), (setRows i j ri rj n p R).getD m [] =
      if m < n then (if p + m = i then ri else if p + m = j then rj else R.getD m []) else [] := by
  intro n
  induction n with
  | zero => intro p R m; simp [setRows]
  | succ n ih =>
    intro p R m
    cases m with
    | zero => cases R <;> simp [setRows]
    | succ m =>
      rw [setRows, List.getD_cons_succ, ih]
      have e : p + 1 + m = p + (m + 1) := by omega
      rw [e]
      cases R <;> simp

/-- Continuation form of `setRows` (branches at control level, so stored rows are values). -/
def setRowsK {α : Sort*} (i j : ℕ) (ri rj : List SN) :
    ℕ → ℕ → List (List SN) → (List (List SN) → α) → α
  | 0, _, _, k => k []
  | n + 1, p, R, k => unconsK [] R fun r R' ↦ strictNat (p + 1) fun p' ↦
    if p = i then setRowsK i j ri rj n p' R' fun T ↦ k (ri :: T)
    else if p = j then setRowsK i j ri rj n p' R' fun T ↦ k (rj :: T)
    else setRowsK i j ri rj n p' R' fun T ↦ k (r :: T)

lemma setRowsK_eq {α : Sort*} (i j : ℕ) (ri rj : List SN) :
    ∀ (n p : ℕ) (R : List (List SN)) (k : List (List SN) → α),
      setRowsK i j ri rj n p R k = k (setRows i j ri rj n p R) := by
  intro n
  induction n with
  | zero => intro p R k; rfl
  | succ n ih =>
    intro p R k
    simp only [setRowsK, setRows, unconsK_eq, strictNat_eq, ih]
    split_ifs <;> rfl

/-- Row `n` of a row list (empty if absent). -/
def rowAt : List (List SN) → ℕ → List SN
  | [], _ => []
  | r :: _, 0 => r
  | _ :: R, n + 1 => rowAt R n

lemma rowAt_eq : ∀ (R : List (List SN)) (n : ℕ), rowAt R n = R.getD n []
  | [], _ => by simp [rowAt]
  | _ :: _, 0 => by simp [rowAt]
  | _ :: R, n + 1 => by simp [rowAt, rowAt_eq R n]

/-- Initial rows: row `p` holds `eS` at the positions `a` with `V[a] = p`. -/
def initRows (N : ℕ) (V : List ℕ) : List (List SN) :=
  (List.range N).map fun p ↦ V.map fun v ↦ if v = p then (⟨false, eS⟩ : SN) else SN.zero

/-- One rotation with integer coefficients (`C = σ_c cM`, `S' = σ_s sM`), rows of length `n`. -/
def rotC (N n : ℕ) (cN : Bool) (cM : ℕ) (sN : Bool) (sM D i j : ℕ) (R : List (List SN)) :
    List (List SN) :=
  setRows i j (zipN (lin2 cN cM (!sN) sM D) n (rowAt R i) (rowAt R j))
    (zipN (lin2 sN sM cN cM D) n (rowAt R i) (rowAt R j)) N 0 R

/-- One rotation `pyGivens N i j t` applied to the rows (spec form). -/
def rotS (N n : ℕ) (g : Fin N × Fin N × ℚ) (R : List (List SN)) : List (List SN) :=
  rotC N n (Nat.blt (g.2.2.den * g.2.2.den) (g.2.2.num.natAbs * g.2.2.num.natAbs))
    ((g.2.2.den * g.2.2.den - g.2.2.num.natAbs * g.2.2.num.natAbs) +
      (g.2.2.num.natAbs * g.2.2.num.natAbs - g.2.2.den * g.2.2.den))
    (intNeg g.2.2.num) (2 * g.2.2.num.natAbs * g.2.2.den)
    (g.2.2.num.natAbs * g.2.2.num.natAbs + g.2.2.den * g.2.2.den) g.1.val g.2.1.val R

/-- Continuation form of `rotS` (coefficients forced once per rotation). -/
def rotK {α : Sort*} (N n : ℕ) (g : Fin N × Fin N × ℚ) (R : List (List SN))
    (k : List (List SN) → α) : α :=
  strictNat g.2.2.num.natAbs fun aN ↦ strictNat g.2.2.den fun b ↦
  strictBool (intNeg g.2.2.num) fun sN ↦
  strictNat (aN * aN) fun a2 ↦ strictNat (b * b) fun b2 ↦
  strictNat ((b2 - a2) + (a2 - b2)) fun cM ↦ strictBool (Nat.blt b2 a2) fun cN ↦
  strictNat (2 * aN * b) fun sM ↦ strictNat (a2 + b2) fun D ↦
  strictNat g.1.val fun i ↦ strictNat g.2.1.val fun j ↦
  rot2K cN cM sN sM D n (rowAt R i) (rowAt R j) fun ri rj ↦ setRowsK i j ri rj N 0 R k

lemma rotK_eq {α : Sort*} (N n : ℕ) (g : Fin N × Fin N × ℚ) (R : List (List SN))
    (k : List (List SN) → α) : rotK N n g R k = k (rotS N n g R) := by
  simp only [rotK, strictNat_eq, strictBool_eq, rot2K_eq, setRowsK_eq]
  rfl

/-- Continuation loop applying the rotations of the list in order. -/
def loopK {α : Sort*} (N n : ℕ) :
    List (Fin N × Fin N × ℚ) → List (List SN) → (List (List SN) → α) → α
  | [], R, k => k R
  | g :: gs, R, k => rotK N n g R fun R' ↦ loopK N n gs R' k

lemma loopK_eq {α : Sort*} (N n : ℕ) :
    ∀ (gs : List (Fin N × Fin N × ℚ)) (R : List (List SN)) (k : List (List SN) → α),
      loopK N n gs R k = k (gs.foldl (fun R g ↦ rotS N n g R) R)
  | [], R, k => rfl
  | g :: gs, R, k => by simp only [loopK, rotK_eq, loopK_eq N n gs, List.foldl_cons]

/-- Spec form of `colsEval`: the rotations applied from the last to the first. -/
def colsEvalS (N : ℕ) (V : List ℕ) (gs : List (Fin N × Fin N × ℚ)) : List (List SN) :=
  gs.foldr (fun g R ↦ rotS N V.length g R) (initRows N V)

/-! ## Soundness -/

lemma rotC_getD (N n : ℕ) (cN : Bool) (cM : ℕ) (sN : Bool) (sM D i j : ℕ) (R : List (List SN))
    (p : ℕ) (hp : p < N) (a : ℕ) (ha : a < n) :
    ((rotC N n cN cM sN sM D i j R).getD p []).getD a SN.zero =
      if p = i then lin2 cN cM (!sN) sM D ((R.getD i []).getD a SN.zero) ((R.getD j []).getD a SN.zero)
      else if p = j then lin2 sN sM cN cM D ((R.getD i []).getD a SN.zero)
        ((R.getD j []).getD a SN.zero)
      else (R.getD p []).getD a SN.zero := by
  rw [rotC, setRows_getD]
  simp only [hp, ↓reduceIte, zero_add]
  split_ifs
  · rw [zipN_getD, rowAt_eq, rowAt_eq]; simp only [ha, ↓reduceIte]
  · rw [zipN_getD, rowAt_eq, rowAt_eq]; simp only [ha, ↓reduceIte]
  · rfl

lemma initRows_getD (N : ℕ) (V : List ℕ) (p : ℕ) (hp : p < N) (a v : ℕ) (hv : V[a]? = some v) :
    ((initRows N V).getD p []).getD a SN.zero = if v = p then (⟨false, eS⟩ : SN) else SN.zero := by
  simp [initRows, List.getD_eq_getElem?_getD, hp, hv]

private lemma sgn_not (b : Bool) : (if (!b) = true then (-1 : ℝ) else 1) = -(if b then (-1 : ℝ) else 1) := by
  cases b <;> simp

lemma lin2_err (s1 : Bool) (m1 : ℕ) (s2 : Bool) (m2 D : ℕ) (x y : SN) (hD : 0 < D) :
    |((lin2 s1 m1 s2 m2 D x y).z : ℝ) * D -
      ((if s1 then (-1 : ℝ) else 1) * m1 * x.z + (if s2 then (-1 : ℝ) else 1) * m2 * y.z)| ≤ D := by
  have h := snDivPN_err ((bif Bool.xor s1 x.neg then 0 else m1 * x.mag) +
      (bif Bool.xor s2 y.neg then 0 else m2 * y.mag))
    ((bif Bool.xor s1 x.neg then m1 * x.mag else 0) +
      (bif Bool.xor s2 y.neg then m2 * y.mag else 0)) D hD
  unfold lin2
  refine le_of_eq_of_le ?_ h
  congr 2
  obtain ⟨xn, xm⟩ := x
  obtain ⟨yn, ym⟩ := y
  cases s1 <;> cases s2 <;> cases xn <;> cases yn <;> simp <;> ring

lemma div_err {z x y α β D : ℝ} (hD : 0 < D) (h : |z * D - (α * D * x + β * D * y)| ≤ D) :
    |z - (α * x + β * y)| ≤ 1 := by
  have e : z * D - (α * D * x + β * D * y) = D * (z - (α * x + β * y)) := by ring
  rw [e, abs_mul, abs_of_pos hD] at h
  nlinarith [abs_nonneg (z - (α * x + β * y))]

/-- Numerator and denominator facts for `t = a / b`. -/
lemma coef_D (t : ℚ) : 0 < t.num.natAbs * t.num.natAbs + t.den * t.den := by
  have := t.den_pos
  positivity

lemma coef_natAbs_sq (t : ℚ) : ((t.num.natAbs * t.num.natAbs : ℕ) : ℚ) = (t.num : ℚ) ^ 2 := by
  push_cast
  rw [Nat.cast_natAbs, Int.cast_abs, ← sq, sq_abs]

lemma coef_t (t : ℚ) : t = (t.num : ℚ) / (t.den : ℚ) := (Rat.num_div_den t).symm

/-- Transfer of a signed coefficient identity from `ℚ` to `ℝ`. -/
lemma sgn_cast (b : Bool) (m : ℕ) (r : ℚ) (d : ℕ)
    (h : (if b then (-1 : ℚ) else 1) * (m : ℚ) = r * d) :
    (if b then (-1 : ℝ) else 1) * (m : ℝ) = (r : ℝ) * d := by
  have := congrArg (Rat.cast : ℚ → ℝ) h
  cases b <;> simpa using this

lemma sgn_sub (x y : ℕ) :
    (if Nat.blt x y then (-1 : ℚ) else 1) * (((x - y) + (y - x) : ℕ) : ℚ) = (x : ℚ) - y := by
  by_cases h : x < y
  · rw [Nat.blt_eq.mpr h, Nat.sub_eq_zero_of_le h.le, zero_add, Nat.cast_sub h.le]
    simp
  · have h' : y ≤ x := by omega
    have hb : Nat.blt x y = false := Bool.eq_false_iff.mpr fun h2 ↦ h (Nat.blt_eq.mp h2)
    rw [hb, Nat.sub_eq_zero_of_le h', add_zero, Nat.cast_sub h']
    simp

lemma coef_ratio (t : ℚ) :
    (1 - t ^ 2) / (1 + t ^ 2) * ((t.num : ℚ) ^ 2 + (t.den : ℚ) * t.den) =
      (t.den : ℚ) * t.den - (t.num : ℚ) ^ 2 := by
  have hB : (0 : ℚ) < t.den := by exact_mod_cast t.den_pos
  have ht := coef_t t
  generalize (t.num : ℚ) = A at ht ⊢
  generalize (t.den : ℚ) = B at ht hB ⊢
  subst ht
  field_simp
  ring

lemma coef_c (t : ℚ) :
    (if Nat.blt (t.den * t.den) (t.num.natAbs * t.num.natAbs) then (-1 : ℝ) else 1) *
      (((t.den * t.den - t.num.natAbs * t.num.natAbs) +
        (t.num.natAbs * t.num.natAbs - t.den * t.den) : ℕ) : ℝ) =
      (((1 - t ^ 2) / (1 + t ^ 2) : ℚ) : ℝ) *
        ((t.num.natAbs * t.num.natAbs + t.den * t.den : ℕ) : ℝ) := by
  apply sgn_cast
  rw [sgn_sub, Nat.cast_add, coef_natAbs_sq, Nat.cast_mul, coef_ratio]

lemma intNeg_mul (a : ℤ) : (if intNeg a then (-1 : ℚ) else 1) * (a.natAbs : ℚ) = a := by
  cases a with
  | ofNat n => simp [intNeg]
  | negSucc n =>
    simp only [intNeg, Int.natAbs_negSucc, Int.cast_negSucc, ↓reduceIte]
    push_cast
    ring

lemma coef_s (t : ℚ) :
    (if intNeg t.num then (-1 : ℝ) else 1) * ((2 * t.num.natAbs * t.den : ℕ) : ℝ) =
      (((2 * t) / (1 + t ^ 2) : ℚ) : ℝ) *
        ((t.num.natAbs * t.num.natAbs + t.den * t.den : ℕ) : ℝ) := by
  have hB : (0 : ℚ) < t.den := by exact_mod_cast t.den_pos
  have hA := coef_natAbs_sq t
  have hI := intNeg_mul t.num
  have key : (if intNeg t.num then (-1 : ℚ) else 1) * ((2 * t.num.natAbs * t.den : ℕ) : ℚ) =
      (2 * t) / (1 + t ^ 2) * ((t.num.natAbs * t.num.natAbs + t.den * t.den : ℕ) : ℚ) := by
    have lhs : (if intNeg t.num then (-1 : ℚ) else 1) * ((2 * t.num.natAbs * t.den : ℕ) : ℚ) =
        2 * (t.num : ℚ) * t.den := by
      rw [← hI]; push_cast; ring
    rw [lhs, Nat.cast_add, hA]
    push_cast
    have ht := coef_t t
    generalize (t.num : ℚ) = A at ht ⊢
    generalize (t.den : ℚ) = B at ht hB ⊢
    subst ht
    field_simp
    ring
  exact sgn_cast _ _ _ _ key

lemma coef_cs (t : ℚ) :
    ((((1 - t ^ 2) / (1 + t ^ 2) : ℚ) : ℝ)) ^ 2 + ((((2 * t) / (1 + t ^ 2) : ℚ) : ℝ)) ^ 2 = 1 := by
  have hd : (1 + t ^ 2 : ℚ) ≠ 0 := by positivity
  have hq : ((1 - t ^ 2) / (1 + t ^ 2)) ^ 2 + ((2 * t) / (1 + t ^ 2)) ^ 2 = (1 : ℚ) := by
    field_simp
    ring
  exact_mod_cast hq

lemma pyGivens_mul_apply {N : ℕ} (i j : Fin N) (hij : i ≠ j) (t : ℚ)
    (P : Matrix (Fin N) (Fin N) ℝ) (p q : Fin N) :
    (pyGivens N i j t * P) p q =
      if p = i then (((1 - t ^ 2) / (1 + t ^ 2) : ℚ) : ℝ) * P i q -
        (((2 * t) / (1 + t ^ 2) : ℚ) : ℝ) * P j q
      else if p = j then (((2 * t) / (1 + t ^ 2) : ℚ) : ℝ) * P i q +
        (((1 - t ^ 2) / (1 + t ^ 2) : ℚ) : ℝ) * P j q
      else P p q := by
  rw [Matrix.mul_apply]
  split_ifs with hpi hpj
  · subst hpi
    rw [Fintype.sum_eq_add p j hij]
    · simp [pyGivens, hij, Ne.symm hij]
      ring
    · rintro r ⟨h1, h2⟩
      simp [pyGivens, h1, h2, Ne.symm h1]
  · subst hpj
    rw [Fintype.sum_eq_add i p (Ne.symm hpi)]
    · simp [pyGivens, hpi, hij]
    · rintro r ⟨h1, h2⟩
      simp [pyGivens, h1, h2, Ne.symm h2, hpi]
  · rw [Fintype.sum_eq_single p]
    · simp [pyGivens, hpi, hpj]
    · intro r hr
      simp [pyGivens, hpi, hpj, Ne.symm hr]

lemma sum_two {N : ℕ} (f g : Fin N → ℝ) (i j : Fin N) (hij : i ≠ j)
    (h : ∀ p, p ≠ i → p ≠ j → g p = f p) :
    ∑ p, g p = ∑ p, f p + (g i - f i) + (g j - f j) := by
  have e : ∀ p, g p = f p + (if p = i then g i - f i else 0) + (if p = j then g j - f j else 0) := by
    intro p
    by_cases hi : p = i
    · subst hi; simp [hij]
    · by_cases hj : p = j
      · subst hj; simp [hi]
      · simp [hi, hj, h p hi hj]
  rw [Finset.sum_congr rfl (fun p _ ↦ e p)]
  simp [Finset.sum_add_distrib]

lemma step_ineq (T ei ej c s di dj k : ℝ) (hk : 0 ≤ k) (hcs : c ^ 2 + s ^ 2 = 1)
    (hT : T ≤ (2 * k) ^ 2) (hij : ei ^ 2 + ej ^ 2 ≤ T) (hdi : |di| ≤ 1) (hdj : |dj| ≤ 1) :
    T + ((c * ei - s * ej + di) ^ 2 - ei ^ 2) + ((s * ei + c * ej + dj) ^ 2 - ej ^ 2) ≤
      (2 * k + 2) ^ 2 := by
  have hu : (c * ei - s * ej) ^ 2 + (s * ei + c * ej) ^ 2 = ei ^ 2 + ej ^ 2 := by
    linear_combination (ei ^ 2 + ej ^ 2) * hcs
  set ui := c * ei - s * ej
  set uj := s * ei + c * ej
  have h1 : ui * di ≤ |ui| := by
    calc ui * di ≤ |ui * di| := le_abs_self _
      _ = |ui| * |di| := abs_mul _ _
      _ ≤ |ui| := mul_le_of_le_one_right (abs_nonneg _) hdi
  have h2 : uj * dj ≤ |uj| := by
    calc uj * dj ≤ |uj * dj| := le_abs_self _
      _ = |uj| * |dj| := abs_mul _ _
      _ ≤ |uj| := mul_le_of_le_one_right (abs_nonneg _) hdj
  have hdi2 : di ^ 2 ≤ 1 := by nlinarith [abs_nonneg di, sq_abs di]
  have hdj2 : dj ^ 2 ≤ 1 := by nlinarith [abs_nonneg dj, sq_abs dj]
  have hX : (|ui| + |uj|) ^ 2 ≤ (4 * k) ^ 2 := by
    nlinarith [sq_abs ui, sq_abs uj, sq_nonneg (|ui| - |uj|)]
  have hX' : |ui| + |uj| ≤ 4 * k := by
    nlinarith [abs_nonneg ui, abs_nonneg uj]
  nlinarith

/-- `ℓ²` invariant of one column: the squared error norm is at most `(2 · #rotations)²`. -/
theorem colsEvalS_l2 {N : ℕ} (V : List ℕ) (a : ℕ) (q : Fin N) (hq : V[a]? = some q.val) :
    ∀ (gs : List (Fin N × Fin N × ℚ)), (∀ g ∈ gs, g.1 ≠ g.2.1) →
      ∑ p : Fin N, ((eS : ℝ) * pyGivensProd N gs p q -
        (((colsEvalS N V gs).getD p.val []).getD a SN.zero).z) ^ 2 ≤ (2 * gs.length) ^ 2 := by
  have ha : a < V.length := (List.getElem?_eq_some_iff.mp hq).1
  intro gs
  induction gs with
  | nil =>
    intro _
    refine le_of_eq ?_
    simp only [List.length_nil, CharP.cast_eq_zero, mul_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow]
    refine Finset.sum_eq_zero fun p _ ↦ ?_
    rw [colsEvalS, List.foldr_nil, initRows_getD N V p.val p.isLt a q.val hq, pyGivensProd]
    by_cases h : p = q
    · subst h; simp
    · have h' : q.val ≠ p.val := fun e ↦ h (Fin.ext e.symm)
      simp [h, h']
  | cons g gs ih =>
    intro hne
    obtain ⟨i, j, t⟩ := g
    have hij : i ≠ j := hne _ List.mem_cons_self
    have hT := ih fun g hg ↦ hne g (List.mem_cons_of_mem _ hg)
    set R := colsEvalS N V gs with hR
    set P := pyGivensProd N gs with hP
    set c : ℝ := (((1 - t ^ 2) / (1 + t ^ 2) : ℚ) : ℝ) with hc
    set s : ℝ := (((2 * t) / (1 + t ^ 2) : ℚ) : ℝ) with hs
    set D := t.num.natAbs * t.num.natAbs + t.den * t.den with hD
    have hD0 : 0 < D := coef_D t
    have hDR : (0 : ℝ) < D := by exact_mod_cast hD0
    let E : Fin N → SN := fun p ↦ (R.getD p.val []).getD a SN.zero
    let e : Fin N → ℝ := fun p ↦ (eS : ℝ) * P p q - (E p).z
    have hnew : ∀ p : Fin N, ((colsEvalS N V ((i, j, t) :: gs)).getD p.val []).getD a SN.zero =
        if p.val = i.val then lin2 (Nat.blt (t.den * t.den) (t.num.natAbs * t.num.natAbs))
            ((t.den * t.den - t.num.natAbs * t.num.natAbs) +
              (t.num.natAbs * t.num.natAbs - t.den * t.den))
            (!intNeg t.num) (2 * t.num.natAbs * t.den) D (E i) (E j)
        else if p.val = j.val then lin2 (intNeg t.num) (2 * t.num.natAbs * t.den)
            (Nat.blt (t.den * t.den) (t.num.natAbs * t.num.natAbs))
            ((t.den * t.den - t.num.natAbs * t.num.natAbs) +
              (t.num.natAbs * t.num.natAbs - t.den * t.den)) D (E i) (E j)
        else E p := by
      intro p
      exact rotC_getD _ _ _ _ _ _ _ _ _ R p.val p.isLt a ha
    have hPn : pyGivensProd N ((i, j, t) :: gs) = pyGivens N i j t * P := rfl
    have hcs := coef_cs t
    have hcc := coef_c t
    have hss := coef_s t
    rw [← hD] at hcc hss
    -- rounding at rows i and j
    have hzi := div_err hDR (x := ((E i).z : ℝ)) (y := ((E j).z : ℝ)) (α := c) (β := -s) (by
      have := lin2_err (Nat.blt (t.den * t.den) (t.num.natAbs * t.num.natAbs))
        ((t.den * t.den - t.num.natAbs * t.num.natAbs) +
          (t.num.natAbs * t.num.natAbs - t.den * t.den))
        (!intNeg t.num) (2 * t.num.natAbs * t.den) D (E i) (E j) hD0
      rw [hcc, sgn_not, neg_mul, hss] at this
      convert this using 3; ring)
    have hzj := div_err hDR (x := ((E i).z : ℝ)) (y := ((E j).z : ℝ)) (α := s) (β := c) (by
      have := lin2_err (intNeg t.num) (2 * t.num.natAbs * t.den)
        (Nat.blt (t.den * t.den) (t.num.natAbs * t.num.natAbs))
        ((t.den * t.den - t.num.natAbs * t.num.natAbs) +
          (t.num.natAbs * t.num.natAbs - t.den * t.den)) D (E i) (E j) hD0
      rw [hcc, hss] at this
      exact this)
    have hiv : i.val ≠ j.val := fun h ↦ hij (Fin.ext h)
    have hsum := sum_two (fun p ↦ e p ^ 2)
      (fun p ↦ ((eS : ℝ) * pyGivensProd N ((i, j, t) :: gs) p q -
        (((colsEvalS N V ((i, j, t) :: gs)).getD p.val []).getD a SN.zero).z) ^ 2) i j hij
      (by
        intro p hpi hpj
        have h1 : p.val ≠ i.val := fun h ↦ hpi (Fin.ext h)
        have h2 : p.val ≠ j.val := fun h ↦ hpj (Fin.ext h)
        simp only [hnew p, h1, h2, ↓reduceIte, hPn, pyGivens_mul_apply i j hij, hpi, hpj, e])
    beta_reduce at hsum
    rw [hsum]
    have hpair : e i ^ 2 + e j ^ 2 ≤ ∑ p, e p ^ 2 :=
      calc e i ^ 2 + e j ^ 2 = ∑ p ∈ {i, j}, e p ^ 2 :=
          (Finset.sum_pair (f := fun p ↦ e p ^ 2) hij).symm
        _ ≤ ∑ p, e p ^ 2 := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun _ _ _ ↦ sq_nonneg _)
    have key := step_ineq (∑ p, e p ^ 2) (e i) (e j) c s
      (c * (E i).z - s * (E j).z - (lin2 (Nat.blt (t.den * t.den) (t.num.natAbs * t.num.natAbs))
            ((t.den * t.den - t.num.natAbs * t.num.natAbs) +
              (t.num.natAbs * t.num.natAbs - t.den * t.den))
            (!intNeg t.num) (2 * t.num.natAbs * t.den) D (E i) (E j)).z)
      (s * (E i).z + c * (E j).z - (lin2 (intNeg t.num) (2 * t.num.natAbs * t.den)
            (Nat.blt (t.den * t.den) (t.num.natAbs * t.num.natAbs))
            ((t.den * t.den - t.num.natAbs * t.num.natAbs) +
              (t.num.natAbs * t.num.natAbs - t.den * t.den)) D (E i) (E j)).z)
      (gs.length : ℝ) (Nat.cast_nonneg _) hcs hT hpair
      (by rw [abs_sub_comm]; convert hzi using 2; ring)
      (by rw [abs_sub_comm]; exact hzj)
    simp only [hnew i, hnew j, ↓reduceIte, Ne.symm hiv, hPn,
      pyGivens_mul_apply i j hij, Ne.symm hij]
    rw [List.length_cons]
    refine le_of_eq_of_le ?_ (key.trans_eq ?_)
    · simp only [e, ← hc, ← hs]
      ring
    · push_cast
      ring


/-- Fixed-point rows of `pyGivensProd N gs` restricted to the columns listed in `V`. -/
def colsEval (N : ℕ) (V : List ℕ) : List (Fin N × Fin N × ℚ) → List (List SN) :=
  fun gs ↦ loopK N V.length gs.reverse (initRows N V) id

/-- `colsEval` (continuation form, kernel) equals the spec form `colsEvalS`. -/
lemma colsEval_eq (N : ℕ) (V : List ℕ) (gs : List (Fin N × Fin N × ℚ)) :
    colsEval N V gs = colsEvalS N V gs := by
  simp only [colsEval, loopK_eq, id, List.foldl_reverse, colsEvalS]

/-- Entrywise error of the fixed-point columns: at most `2` units per rotation. -/
theorem colsEval_sound {N : ℕ} (V : List ℕ) (gs : List (Fin N × Fin N × ℚ))
    (hne : ∀ g ∈ gs, g.1 ≠ g.2.1) (p : Fin N) (a : ℕ) (q : Fin N) (hq : V[a]? = some q.val) :
    |(eS : ℝ) * pyGivensProd N gs p q - (((colsEval N V gs).getD p.val []).getD a SN.zero).z| ≤
      2 * gs.length := by
  rw [colsEval_eq]
  have hl2 := colsEvalS_l2 V a q hq gs hne
  have h1 := le_trans (Finset.single_le_sum (s := Finset.univ)
    (f := fun p : Fin N ↦ ((eS : ℝ) * pyGivensProd N gs p q -
      (((colsEvalS N V gs).getD p.val []).getD a SN.zero).z) ^ 2)
    (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ p)) hl2
  have h2 := sq_le_sq.mp h1
  rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * gs.length)] at h2
  exact h2

end QC14.E8Eval
