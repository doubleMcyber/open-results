/-
Copyright 2026 doubleMcyber. Licensed under the Apache License, Version 2.0.
-/
module

public import THC.E8.EvalTrig
public import QuantumComputationSpecs.Primitives.THCFactorization

/-!
# E8 Eval, leaf enclosure (QC14 P8)

`leafEval ks` is the fixed-point (scale `eS = 2^60`) value of `givensLeaf 15 k` for the angle list
`ks` (`k q = ks[q]`), generic in the length `N`. Prefix products of sines are truncated once per step.
`leafEval_sound`: entry `p` is within `3 (p + 1)` units of `2^60 · givensLeaf 15 k p`.
-/

@[expose] public section

namespace QC14.E8Eval

open Real Finset QuantumComputation.Specs

/-- Continuation form of `trigK k`: forces its four components. -/
noncomputable def trigC {α : Sort*} (k : ℕ) (f : Bool → ℕ → Bool → ℕ → α) : α :=
  strictNat (k % 4096) fun j ↦ strictNat (phase j).1 fun c ↦ strictNat (phase j).2 fun s ↦
    strictNat (k % 16384 / 4096) fun q ↦
      cond (q == 0) (f false c false s) (cond (q == 1) (f true s false c)
        (cond (q == 2) (f true c true s) (f false s true c)))

lemma trigC_eq {α : Sort*} (k : ℕ) (f : Bool → ℕ → Bool → ℕ → α) :
    trigC k f = f (trigK k).1.neg (trigK k).1.mag (trigK k).2.neg (trigK k).2.mag := by
  simp only [trigC, strictNat_eq, trigK, quadRot]
  have hq : k % 16384 / 4096 = 0 ∨ k % 16384 / 4096 = 1 ∨ k % 16384 / 4096 = 2 ∨
      k % 16384 / 4096 = 3 := by omega
  rcases hq with h | h | h | h <;> simp [h]

/-- Fixed-point leaf from the running prefix `(pn, pm)` (sign, magnitude). -/
noncomputable def leafGo (pn : Bool) (pm : ℕ) : List ℕ → List SN
  | [] => []
  | k :: rest =>
    match rest with
    | [] => [⟨pn, pm⟩]
    | _ :: _ => trigC k fun cn cm sn sm ↦
        strictNat (pm * cm / eS) fun e ↦ strictNat (pm * sm / eS) fun pm' ↦
          strictBool (Bool.xor pn sn) fun pn' ↦ ⟨Bool.xor pn cn, e⟩ :: leafGo pn' pm' rest

/-- Fixed-point `givensLeaf 15` for the angle list `ks`. -/
noncomputable def leafEval (ks : List ℕ) : List SN := leafGo false eS ks

lemma leafGo_one (pn : Bool) (pm k : ℕ) : leafGo pn pm [k] = [⟨pn, pm⟩] := by
  simp [leafGo]

lemma leafGo_cons_cons (pn : Bool) (pm k k2 : ℕ) (ks : List ℕ) :
    leafGo pn pm (k :: k2 :: ks) =
      snMulDiv ⟨pn, pm⟩ (trigK k).1 eS ::
        leafGo (Bool.xor pn (trigK k).2.neg) (pm * (trigK k).2.mag / eS) (k2 :: ks) := by
  rw [leafGo]
  simp only [trigC_eq, strictNat_eq, strictBool_eq, snMulDiv]

/-- One truncated multiplication by a trig value adds at most `3` units of error. -/
lemma mul_step (x c : ℝ) (X C : SN) (e : ℝ) (hX : X.mag ≤ eS) (hx : |(eS : ℝ) * x - X.z| ≤ e)
    (hc : |(eS : ℝ) * c - C.z| ≤ 2) (hc1 : |c| ≤ 1) :
    |(eS : ℝ) * (x * c) - (snMulDiv X C eS).z| ≤ e + 3 := by
  have hS := eS_posR
  have h1 := snMulDiv_err X C eS eS_pos
  set Z : ℝ := ((snMulDiv X C eS).z : ℝ)
  have he : 0 ≤ e := le_trans (abs_nonneg _) hx
  have t1 : |c * eS * (eS * x - X.z)| ≤ eS * e := by
    rw [abs_mul, abs_mul, abs_of_pos hS]
    calc |c| * eS * |(eS : ℝ) * x - X.z| ≤ 1 * eS * e :=
          mul_le_mul (mul_le_mul_of_nonneg_right hc1 hS.le) hx (abs_nonneg _) (by positivity)
      _ = eS * e := by ring
  have t2 : |(X.z : ℝ) * (eS * c - C.z)| ≤ eS * 2 := by
    rw [abs_mul, SN.abs_zR]
    exact mul_le_mul (by exact_mod_cast hX) hc (abs_nonneg _) (by positivity)
  have t3 : |(X.z : ℝ) * C.z - Z * eS| ≤ eS := by rw [abs_sub_comm]; exact h1
  have hsum : (eS : ℝ) * ((eS : ℝ) * (x * c) - Z) =
      c * eS * (eS * x - X.z) + (X.z : ℝ) * (eS * c - C.z) + ((X.z : ℝ) * C.z - Z * eS) := by
    ring
  have key : |(eS : ℝ) * ((eS : ℝ) * (x * c) - Z)| ≤ eS * (e + 3) := by
    rw [hsum]
    calc _ ≤ |c * eS * (eS * x - X.z) + (X.z : ℝ) * (eS * c - C.z)| +
          |(X.z : ℝ) * C.z - Z * eS| := abs_add_le _ _
      _ ≤ |c * eS * (eS * x - X.z)| + |(X.z : ℝ) * (eS * c - C.z)| +
          |(X.z : ℝ) * C.z - Z * eS| := by gcongr; exact abs_add_le _ _
      _ ≤ eS * e + eS * 2 + eS := by linarith
      _ = eS * (e + 3) := by ring
  rw [abs_mul, abs_of_pos hS] at key
  exact le_of_mul_le_mul_left key hS

/-- Angle on the `givensLeaf 15` grid. -/
noncomputable def ang (k : ℕ) : ℝ := π * k / 8192

lemma leafGo_sound (ks : List ℕ) : ∀ (pn : Bool) (pm : ℕ) (P e : ℝ), pm ≤ eS → |P| ≤ 1 →
    |(eS : ℝ) * P - (SN.mk pn pm).z| ≤ e → ∀ p : ℕ, p < ks.length →
    |(eS : ℝ) * (P * (∏ q ∈ range p, sin (ang (ks.getD q 0))) *
        (if p + 1 = ks.length then 1 else cos (ang (ks.getD p 0)))) -
      ((leafGo pn pm ks).getD p SN.zero).z| ≤ e + 3 * (p + 1) := by
  induction ks with
  | nil => intro _ _ _ _ _ _ _ p hp; simp at hp
  | cons k rest ih =>
    intro pn pm P e hpm hP hX p hp
    rcases rest with _ | ⟨k2, ks⟩
    · simp only [List.length_cons, List.length_nil] at hp
      have hp0 : p = 0 := by omega
      subst hp0
      rw [leafGo_one]
      simp only [range_zero, prod_empty, mul_one, List.length_cons, List.length_nil,
        zero_add, ↓reduceIte, List.getD_cons_zero]
      have he : 0 ≤ e := le_trans (abs_nonneg _) hX
      linarith
    · rw [leafGo_cons_cons]
      have hT := trigK_sound k
      have hTm := trigK_mag k
      rcases p with _ | p
      · simp only [range_zero, prod_empty, mul_one, List.length_cons, zero_add,
          List.getD_cons_zero]
        have hne : ¬ (1 = ks.length + 1 + 1) := by omega
        rw [if_neg hne]
        have := mul_step P (cos (ang k)) ⟨pn, pm⟩ (trigK k).1 e hpm hX hT.1 (abs_cos_le_one _)
        simpa using this
      · simp only [List.getD_cons_succ]
        have hstep := mul_step P (sin (ang k)) ⟨pn, pm⟩ (trigK k).2 e hpm hX hT.2
          (abs_sin_le_one _)
        have hpm' : pm * (trigK k).2.mag / eS ≤ eS := by
          calc pm * (trigK k).2.mag / eS ≤ eS * eS / eS :=
                Nat.div_le_div_right (Nat.mul_le_mul hpm hTm.2)
            _ = eS := Nat.mul_div_cancel _ eS_pos
        have hP' : |P * sin (ang k)| ≤ 1 := by
          rw [abs_mul]
          calc |P| * |sin (ang k)| ≤ 1 * 1 :=
                mul_le_mul hP (abs_sin_le_one _) (abs_nonneg _) (by norm_num)
            _ = 1 := by ring
        have hlen : p < (k2 :: ks).length := by simp only [List.length_cons] at hp ⊢; omega
        have := ih (Bool.xor pn (trigK k).2.neg) (pm * (trigK k).2.mag / eS) (P * sin (ang k))
          (e + 3) hpm' hP' (by simpa [snMulDiv] using hstep) p hlen
        rw [prod_range_succ']
        simp only [List.getD_cons_succ, List.getD_cons_zero, List.length_cons] at this ⊢
        have hif : (p + 1 + 1 = ks.length + 1 + 1) ↔ (p + 1 = ks.length + 1) := by omega
        simp only [hif]
        calc _ = |(eS : ℝ) * (P * sin (ang k) * (∏ q ∈ range p, sin (ang ((k2 :: ks).getD q 0))) *
              (if p + 1 = ks.length + 1 then 1 else cos (ang ((k2 :: ks).getD p 0)))) -
              ((leafGo (Bool.xor pn (trigK k).2.neg) (pm * (trigK k).2.mag / eS)
                (k2 :: ks)).getD p SN.zero).z| := by
              congr 2; ring
          _ ≤ e + 3 + 3 * (p + 1) := this
          _ = e + 3 * (((p + 1 : ℕ) : ℝ) + 1) := by push_cast; ring

/-- Soundness of the leaf enclosure. -/
theorem leafEval_sound {N : ℕ} (ks : List ℕ) (hlen : ks.length = N) (p : Fin N) :
    |(eS : ℝ) * givensLeaf 15 (fun q : Fin N ↦ ((ks.getD q.val 0 : ℕ) : ℤ)) p -
      ((leafEval ks).getD p.val SN.zero).z| ≤ 3 * (p.val + 1) := by
  have hmap : (Finset.univ.filter (· < p)).map Fin.valEmbedding = Finset.range p.val := by
    rw [Finset.filter_gt_eq_Iio, Fin.map_valEmbedding_Iio, Nat.Iio_eq_range]
  have hprod : ∏ q ∈ Finset.univ.filter (· < p),
      sin (2 * (2 * π * (((ks.getD q.val 0 : ℕ) : ℤ) : ℝ) / 2 ^ 15)) =
      ∏ q ∈ range p.val, sin (ang (ks.getD q 0)) := by
    rw [← hmap, Finset.prod_map]
    refine Finset.prod_congr rfl fun q _ ↦ ?_
    rw [leafAngle_eq]; rfl
  have hcos : cos (2 * (2 * π * (((ks.getD p.val 0 : ℕ) : ℤ) : ℝ) / 2 ^ 15)) =
      cos (ang (ks.getD p.val 0)) := by rw [leafAngle_eq]; rfl
  have hG : givensLeaf 15 (fun q : Fin N ↦ ((ks.getD q.val 0 : ℕ) : ℤ)) p =
      1 * (∏ q ∈ range p.val, sin (ang (ks.getD q 0))) *
        (if p.val + 1 = ks.length then 1 else cos (ang (ks.getD p.val 0))) := by
    simp only [givensLeaf]
    rw [hprod, hcos, hlen, one_mul]
  rw [hG]
  have := leafGo_sound ks false eS 1 0 le_rfl (by norm_num) (by simp) p.val (by omega)
  simpa [leafEval] using this

end QC14.E8Eval
