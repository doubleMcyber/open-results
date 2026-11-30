/-
QC14 route A, unit U5 phase E. Original work for the Li outer PREPARE.
-/
module

public import THC.RouteA.Prep.Route.ESemLMH
public import THC.RouteA.Prep.Route.ESemLMF
public import THC.RouteA.Prep.Route.ESemLP
public import THC.RouteA.Prep.Route.ESemLZ

/-!
# Li outer PREPARE, phase E: the mask leaf `liLeafMaskDyn` and `liLeaf_clean`

The banks `liELHi`, `liELFib`, `liELLo` read the index bits `3..8`, `9..12`, `0..2`. After them
the wires read by the planes and the CZ table (`lmR`) carry exactly one row, one fiber column
and one low leaf (`ESemLMC` per-value checks). The planes then give the Lempel signs plus the
plane terms of `liLeafPhaseOf`, the CZ table gives the row mask entry plus the same Lempel signs,
and the signs cancel.
-/

@[expose] public section

namespace QC14.RouteA.Prep.Route
open QuantumComputationSpecs QuantumComputationSpecs.Algorithms
  QuantumComputationSpecs.Algorithms.P450GroundEnergy
  QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution
open QuantumComputation.Specs QuantumComputation.Specs.P450
open QC14.RouteA.Select QC14.RouteA.Prep
open Operator QProg Matrix Circuit HermitianMat Real
open scoped Matrix BigOperators ComplexOrder MatrixOrder Matrix.Norms.L2Operator Circuit.Notation

local instance (priority := 1000000) instNeZeroTwoPowRouteESemLM (k : ℕ) : NeZero (2 ^ k) :=
  ⟨(Nat.two_pow_pos k).ne'⟩

open Solution.SelectSwapQROM (bitSign diagPhaseUnitary parityPhaseTable)

/-! ## Xor identities -/

theorem xr6 (a b c p q r : ℕ) :
    (a ^^^ (b ^^^ c)) ^^^ (p ^^^ q ^^^ r) = (a ^^^ p) ^^^ ((b ^^^ q) ^^^ (c ^^^ r)) := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_xor]
  generalize a.testBit i = x1
  generalize b.testBit i = x2
  generalize c.testBit i = x3
  generalize p.testBit i = x4
  generalize q.testBit i = x5
  generalize r.testBit i = x6
  revert x1 x2 x3 x4 x5 x6
  decide

theorem xr_pc (x k q : ℕ) : x ^^^ k = (x ^^^ (k ^^^ q)) ^^^ q := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_xor]
  generalize x.testBit i = x1
  generalize k.testBit i = x2
  generalize q.testBit i = x3
  revert x1 x2 x3
  decide

theorem xx_c (k x : ℕ) : k ^^^ (x ^^^ k) = x := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_xor]
  generalize x.testBit i = x1
  generalize k.testBit i = x2
  revert x1 x2
  decide

theorem tb_of_end {N : ℕ → Bool} {x k w : ℕ} (h : ENd N (x ^^^ k)) (hw : N w = true) :
    x.testBit w = k.testBit w := by
  have := h w hw
  rw [Nat.testBit_xor] at this
  revert this
  cases x.testBit w <;> cases k.testBit w <;> simp

theorem toBA_two {n : ℕ} (p q : Wire n) (h : p ≠ q) :
    (toBA (2 ^ p.val ^^^ 2 ^ q.val) : BitAssignment n) = liEOneHot p q := by
  funext w
  rw [toBA_apply, liEOneHot, Nat.testBit_xor, Nat.testBit_two_pow, Nat.testBit_two_pow]
  by_cases h1 : w = p
  · subst h1
    have e : q.val ≠ w.val := fun e ↦ h (Fin.ext e.symm)
    simp [e]
  · have e1 : p.val ≠ w.val := fun e ↦ h1 (Fin.ext e.symm)
    by_cases h2 : w = q
    · subst h2
      simp [e1, h1]
    · have e2 : q.val ≠ w.val := fun e ↦ h2 (Fin.ext e.symm)
      simp [e1, e2, h1, h2]

theorem toBA_three {n : ℕ} (p q r : Wire n) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    (toBA (2 ^ p.val ^^^ 2 ^ q.val ^^^ 2 ^ r.val) : BitAssignment n) = liEThreeHot p q r := by
  funext w
  rw [toBA_apply, liEThreeHot, Nat.testBit_xor, Nat.testBit_xor, Nat.testBit_two_pow,
    Nat.testBit_two_pow, Nat.testBit_two_pow]
  by_cases h1 : w = p
  · subst h1
    have e2 : q.val ≠ w.val := fun e ↦ hpq (Fin.ext e.symm)
    have e3 : r.val ≠ w.val := fun e ↦ hpr (Fin.ext e.symm)
    simp [e2, e3]
  · have e1 : p.val ≠ w.val := fun e ↦ h1 (Fin.ext e.symm)
    by_cases h2 : w = q
    · subst h2
      have e3 : r.val ≠ w.val := fun e ↦ hqr (Fin.ext e.symm)
      simp [e1, e3, h1]
    · have e2 : q.val ≠ w.val := fun e ↦ h2 (Fin.ext e.symm)
      by_cases h3 : w = r
      · subst h3
        simp [e1, e2, h1, h2]
      · have e3 : r.val ≠ w.val := fun e ↦ h3 (Fin.ext e.symm)
        simp [e1, e2, e3, h1, h2, h3]

theorem b2z_fx {α : Type} (l : List α) (g : α → Bool) :
    b2z ((l.map g).foldr xor false) = (l.map fun a ↦ b2z (g a)).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.map_cons, List.foldr_cons, b2z_xor, ih, List.map_cons, List.sum_cons]

theorem z2_cancel (X Y R : ZMod 2) : X + Y + (R + X) = R + Y := by
  rw [show X + Y + (R + X) = R + Y + (X + X) by ring, zmod2_add_self, add_zero]

/-! ## Wire facts -/

theorem lmP_lt {w : ℕ} (h : lmP w = true) : w < 77 := by
  simp only [lmP, Bool.or_eq_true] at h
  rcases h with h | h
  · exact lmRowsL_lt w (by simpa using h)
  · exact lmColsL_lt w (by simpa using h)

theorem lmLow_bd {w : ℕ} (h : lmLow w = true) : 77 ≤ w ∧ w < 85 := by
  simpa [lmLow] using h

theorem lmR_of_P {w : ℕ} (h : lmP w = true) : lmR w = true := by simp [lmR, h]
theorem lmR_of_low {w : ℕ} (h : lmLow w = true) : lmR w = true := by simp [lmR, h]
theorem lmR_86 : lmR 86 = true := by decide

theorem lmR_lt : ∀ w, lmR w = true → w < 109 := by
  intro w hw
  simp only [lmR, Bool.or_eq_true] at hw
  rcases hw with (h | h) | h
  · have := lmP_lt h
    omega
  · have := lmLow_bd h
    omega
  · simp at h
    omega

theorem lmNH_lt : ∀ w, lmNH w = true → w < 109 := by
  intro w hw
  simp [lmNH] at hw
  omega

theorem lmNF_lt : ∀ w, lmNF w = true → w < 109 := by
  intro w hw
  simp [lmNF] at hw
  omega

theorem lmNL_lt : ∀ w, lmNL w = true → w < 109 := by
  intro w hw
  simp [lmNL] at hw
  omega

theorem lmRowsNd : regNd lmR liELRows = true := by decide +kernel
theorem lmColsNd : regNd lmR liELFCols = true := by decide +kernel

theorem lm_hotR (a : Fin 47) (b : Fin 9) (c : Fin 8) :
    liOneHotB liELRows a
      (2 ^ (liELRows a).val ^^^ 2 ^ (liELFCols b).val ^^^ 2 ^ (liELLow c).val) = true := by
  unfold liOneHotB
  rw [List.all_eq_true]
  intro i _
  rw [Nat.testBit_xor, Nat.testBit_xor, Nat.testBit_two_pow, Nat.testBit_two_pow,
    Nat.testBit_two_pow]
  have h2 : (liELFCols b).val ≠ (liELRows i).val := fun e ↦ liEL_ne i b (Fin.ext e.symm)
  have h3 : (liELLow c).val ≠ (liELRows i).val := by
    have := lmP_lt (lmRows_P i)
    have := lmLow_bd (lmLow_low c)
    omega
  by_cases h : i = a
  · subst h
    simp [h2, h3]
  · have h1 : (liELRows a).val ≠ (liELRows i).val :=
      fun e ↦ h (lmRows_inj _ _ (Fin.ext e.symm))
    simp [h, h1, h2, h3]

theorem lm_hotC (a : Fin 47) (b : Fin 9) (c : Fin 8) :
    liOneHotB liELFCols b
      (2 ^ (liELRows a).val ^^^ 2 ^ (liELFCols b).val ^^^ 2 ^ (liELLow c).val) = true := by
  unfold liOneHotB
  rw [List.all_eq_true]
  intro i _
  rw [Nat.testBit_xor, Nat.testBit_xor, Nat.testBit_two_pow, Nat.testBit_two_pow,
    Nat.testBit_two_pow]
  have h1 : (liELRows a).val ≠ (liELFCols i).val := fun e ↦ liEL_ne a i (Fin.ext e)
  have h3 : (liELLow c).val ≠ (liELFCols i).val := by
    have := lmP_lt (lmCols_P i)
    have := lmLow_bd (lmLow_low c)
    omega
  by_cases h : i = b
  · subst h
    simp [h1, h3]
  · have h2 : (liELFCols b).val ≠ (liELFCols i).val :=
      fun e ↦ h (lmCols_inj _ _ (Fin.ext e.symm))
    simp [h, h1, h2, h3]

/-! ## The phase identity on one code -/

/-- CZ table entries of the mask leaf `d`. -/
def lmM (d : LiEMask) (i : Fin 47) (j : Fin 9) : ZMod 2 :=
  b2z ((d.r0.getD i.val 0).testBit j.val) +
    liESignTab liELT liELD liELD_ne liELRows liELFCols (d.planes.map fun p ↦ p.2.1) i j

theorem lm_core (d : LiEMask) (hpl : d.planes.all lmPlOk = true) (x : ℕ) (a : Fin 47) (b : Fin 9)
    (c : Fin 8) (hx : ENd lmR
      (x ^^^ (2 ^ (liELRows a).val ^^^ 2 ^ (liELFCols b).val ^^^ 2 ^ (liELLow c).val))) :
    lpSign liELT liELD liELD_ne d.planes x +
        (∑ i, (toBA x : BitAssignment 109) (liELRows i) *
          ∑ j, lmM d i j * (toBA x : BitAssignment 109) (liELFCols j)) =
      b2z (xor ((d.r0.getD a.val 0).testBit b.val)
        ((d.planes.map fun p ↦ z2b (liEThreeHot (liELRows a) (liELFCols b) (liELLow c) p.1) &&
          liEPlaneVal liELT liELD liELD_ne p.2.1 p.2.2
            (liEThreeHot (liELRows a) (liELFCols b) (liELLow c))).foldr xor false)) := by
  have hAlt := lmP_lt (lmRows_P a)
  have hBlt := lmP_lt (lmCols_P b)
  have hClo := lmLow_bd (lmLow_low c)
  have hAB : liELRows a ≠ liELFCols b := liEL_ne a b
  have hAC : liELRows a ≠ liELLow c := fun e ↦ by
    have := congrArg Fin.val e
    omega
  have hBC : liELFCols b ≠ liELLow c := fun e ↦ by
    have := congrArg Fin.val e
    omega
  have hβ3 := toBA_three (n := 109) _ _ _ hAB hAC hBC
  have hβ2 := toBA_two (n := 109) _ _ hAB
  have hxk : ∀ w, lmR w = true → x.testBit w =
      (2 ^ (liELRows a).val ^^^ 2 ^ (liELFCols b).val ^^^ 2 ^ (liELLow c).val).testBit w :=
    fun w hw ↦ tb_of_end hx hw
  have hx2 : ENd lmP (x ^^^ (2 ^ (liELRows a).val ^^^ 2 ^ (liELFCols b).val)) := by
    intro w hw
    have hwC : w ≠ (liELLow c).val := by
      have := lmP_lt hw
      omega
    rw [xr_pc x _ (2 ^ (liELLow c).val), tb_xor_pow_ne hwC]
    exact hx w (lmR_of_P hw)
  have hplane : ∀ p ∈ d.planes,
      b2z (hGadLempelSign liELT (liEPairs liELT liELD liELD_ne p.2.1) (toBA x)) +
          b2z (lpTerm liELT p.1 (liEPairs liELT liELD liELD_ne p.2.1) p.2.2 x) =
        b2z (hGadLempelSign liELT (liEPairs liELT liELD liELD_ne p.2.1)
            (liEOneHot (liELRows a) (liELFCols b))) +
          b2z (z2b (liEThreeHot (liELRows a) (liELFCols b) (liELLow c) p.1) &&
            liEPlaneVal liELT liELD liELD_ne p.2.1 p.2.2
              (liEThreeHot (liELRows a) (liELFCols b) (liELLow c))) := by
    intro p hp
    have hq := List.all_eq_true.1 hpl p hp
    rw [lmPlOk] at hq
    have hlow : lmLow p.1.val = true := psL (psR hq)
    have hpairs := psL (psR (psR hq))
    have hlemp := psL (psR (psR (psR hq)))
    have haff := psR (psR (psR (psR hq)))
    have hG : hGadLempelSign liELT (liEPairs liELT liELD liELD_ne p.2.1) (toBA x) =
        hGadLempelSign liELT (liEPairs liELT liELD liELD_ne p.2.1)
          (liEOneHot (liELRows a) (liELFCols b)) := by
      have := hGadLempelSign_xe
        (x := 2 ^ (liELRows a).val ^^^ 2 ^ (liELFCols b).val)
        (e := x ^^^ (2 ^ (liELRows a).val ^^^ 2 ^ (liELFCols b).val)) hx2 hlemp
      rw [xx_c, hβ2] at this
      exact this
    have hPB : planeBit liELT (liEPairs liELT liELD liELD_ne p.2.1) x =
        xorPairs (fun u ↦ z2b (liEThreeHot (liELRows a) (liELFCols b) (liELLow c) u.1))
          (liEPairs liELT liELD liELD_ne p.2.1) := by
      have := planeBit_xe
        (x := 2 ^ (liELRows a).val ^^^ 2 ^ (liELFCols b).val ^^^ 2 ^ (liELLow c).val)
        (e := x ^^^ (2 ^ (liELRows a).val ^^^ 2 ^ (liELFCols b).val ^^^ 2 ^ (liELLow c).val))
        hx hpairs
      rw [xx_c] at this
      rw [this, ← planeBit_eq, hβ3]
    have hLin : lpLin liELT p.2.2 x =
        evLin (fun w ↦ z2b (liEThreeHot (liELRows a) (liELFCols b) (liELLow c) w)) p.2.2 := by
      unfold lpLin
      refine evLin_congr p.2.2 (fun w hw ↦ ?_)
      have hP : lmP w.val = true := List.all_eq_true.1 haff w hw
      have hne : w ≠ liELT := fun e ↦ by
        have := lmP_lt hP
        rw [e, lmELT_val] at this
        omega
      rw [← hβ3, z2b_toBA, ← hxk w.val (lmR_of_P hP)]
      simp [hne]
    have hLow : x.testBit p.1.val =
        z2b (liEThreeHot (liELRows a) (liELFCols b) (liELLow c) p.1) := by
      rw [← hβ3, z2b_toBA]
      exact hxk _ (lmR_of_low hlow)
    have hT : lpTerm liELT p.1 (liEPairs liELT liELD liELD_ne p.2.1) p.2.2 x =
        (z2b (liEThreeHot (liELRows a) (liELFCols b) (liELLow c) p.1) &&
          liEPlaneVal liELT liELD liELD_ne p.2.1 p.2.2
            (liEThreeHot (liELRows a) (liELFCols b) (liELLow c))) := by
      simp only [lpTerm, liEPlaneVal]
      rw [hPB, hLin, hLow, Bool.and_comm]
    rw [hG, hT]
  have hRa : liOneHotB liELRows a x = true := by
    have := liOneHotB_xe (r := liELRows)
      (x := 2 ^ (liELRows a).val ^^^ 2 ^ (liELFCols b).val ^^^ 2 ^ (liELLow c).val)
      (e := x ^^^ (2 ^ (liELRows a).val ^^^ 2 ^ (liELFCols b).val ^^^ 2 ^ (liELLow c).val))
      hx lmRowsNd a
    rw [xx_c] at this
    rw [this]
    exact lm_hotR a b c
  have hCb : liOneHotB liELFCols b x = true := by
    have := liOneHotB_xe (r := liELFCols)
      (x := 2 ^ (liELRows a).val ^^^ 2 ^ (liELFCols b).val ^^^ 2 ^ (liELLow c).val)
      (e := x ^^^ (2 ^ (liELRows a).val ^^^ 2 ^ (liELFCols b).val ^^^ 2 ^ (liELLow c).val))
      hx lmColsNd b
    rw [xx_c] at this
    rw [this]
    exact lm_hotC a b c
  have hS : lpSign liELT liELD liELD_ne d.planes x =
      (d.planes.map fun p ↦
        b2z (hGadLempelSign liELT (liEPairs liELT liELD liELD_ne p.2.1)
            (liEOneHot (liELRows a) (liELFCols b))) +
          b2z (z2b (liEThreeHot (liELRows a) (liELFCols b) (liELLow c) p.1) &&
            liEPlaneVal liELT liELD liELD_ne p.2.1 p.2.2
              (liEThreeHot (liELRows a) (liELFCols b) (liELLow c)))).sum := by
    unfold lpSign
    rw [List.map_congr_left hplane]
  rw [hS, czPhase_oneHot liELRows liELFCols (lmM d) x a b hRa hCb, List.sum_map_add]
  simp only [lmM, liESignTab]
  rw [b2z_fx (d.planes.map fun p ↦ p.2.1), List.map_map, b2z_xor, b2z_fx d.planes]
  exact z2_cancel _ _ _

/-! ## Index split -/

/-- Index parts read by the hi and low banks (the fiber part is `lzZF`). -/
def lmZH (y : ℕ) : ℕ := y / 2 ^ 3 % 2 ^ 6 * 2 ^ 3
def lmZL (y : ℕ) : ℕ := y % 2 ^ 3

theorem lm_split {y : ℕ} (hy : y < 2 ^ 13) : lmZH y ^^^ (lzZF y ^^^ lmZL y) = y := by
  apply Nat.eq_of_testBit_eq
  intro i
  unfold lmZH lzZF lmZL
  rw [Nat.testBit_xor, Nat.testBit_xor, Nat.testBit_mul_two_pow, Nat.testBit_mod_two_pow,
    Nat.testBit_div_two_pow, Nat.testBit_mul_two_pow, Nat.testBit_div_two_pow,
    Nat.testBit_mod_two_pow]
  by_cases h4 : i < 3
  · simp [h4, show ¬ (3 ≤ i) by omega, show ¬ (9 ≤ i) by omega]
  · by_cases h9 : i < 9
    · have e : i - 3 + 3 = i := by omega
      simp [h4, h9, show 3 ≤ i by omega, show ¬ (9 ≤ i) by omega, show i - 3 < 6 by omega, e]
    · have e : i - 9 + 9 = i := by omega
      by_cases h13 : i < 13
      · simp [h4, show 3 ≤ i by omega, show 9 ≤ i by omega, show ¬ (i - 3 < 6) by omega, e]
      · simp [h4, show 3 ≤ i by omega, show 9 ≤ i by omega, show ¬ (i - 3 < 6) by omega, e,
          tb13 hy (show 13 ≤ i by omega)]

theorem lmZH_lt (y : ℕ) : y / 2 ^ 3 % 2 ^ 6 < 64 :=
  lt_of_lt_of_eq (Nat.mod_lt _ (by norm_num)) (by norm_num)

theorem lmZL_lt (y : ℕ) : y % 2 ^ 3 < 8 :=
  lt_of_lt_of_eq (Nat.mod_lt _ (by norm_num)) (by norm_num)

theorem lm_eH {y : ℕ} (hy : y < 2 ^ 13) : ENd lmNH (lzZF y ^^^ lmZL y) := by
  intro w hw
  have hw' : (3 ≤ w ∧ w < 9) ∨ 13 ≤ w := by
    simp [lmNH] at hw
    omega
  unfold lzZF lmZL
  rw [Nat.testBit_xor, Nat.testBit_mul_two_pow, Nat.testBit_div_two_pow, Nat.testBit_mod_two_pow]
  rcases hw' with h | h
  · simp [show ¬ (9 ≤ w) by omega, show ¬ (w < 3) by omega]
  · have e : w - 9 + 9 = w := by omega
    simp [show ¬ (w < 3) by omega, e, tb13 hy h]

theorem lm_zLF (y : ℕ) : ENd lmNF (lmZL y) := by
  intro w hw
  have hw' : 9 ≤ w := by
    simp [lmNF] at hw
    omega
  unfold lmZL
  rw [Nat.testBit_mod_two_pow]
  simp [show ¬ (w < 3) by omega]

theorem lmHr_eq (y : ℕ) : lmHr (lmZH y) = ⟨min (y % 512 / 8) 46, by omega⟩ :=
  Fin.ext (by simp only [lmHr, lmZH, Nat.reducePow]; omega)

theorem lmFc_eq (y : ℕ) : lmFc (lzZF y) = liEFib (y / 512 % 16) :=
  congrArg liEFib (by simp only [lzZF, Nat.reducePow]; omega)

theorem lmLr_eq (y : ℕ) : lmLr (lmZL y) = ⟨y % 512 % 8, Nat.mod_lt _ (by decide)⟩ :=
  Fin.ext (by simp only [lmLr, lmZL, Nat.reducePow]; omega)

/-- The code after the three banks. -/
def lmX (y : ℕ) : ℕ := lmCH (lmZH y) ^^^ (lmCF (lzZF y) ^^^ lmCL (lmZL y))

theorem lmX_end {y : ℕ} (hy : y < 2 ^ 13) : ENd lmR (lmX y ^^^
    (2 ^ (liELRows ⟨min (y % 512 / 8) 46, by omega⟩).val ^^^
      2 ^ (liELFCols (liEFib (y / 512 % 16))).val ^^^
      2 ^ (liELLow ⟨y % 512 % 8, Nat.mod_lt _ (by decide)⟩).val)) := by
  have KH := lmH_all _ (lmZH_lt y)
  have KF := lmF_all _ (lzZF_lt hy)
  have KL := lmL_all _ (lmZL_lt y)
  have hH := avoidB_end (psR (psR (psR (psR (psR KH))))) lmR_lt
  have hF := avoidB_end (psR (psR (psR (psR KF)))) lmR_lt
  have hL := avoidB_end (psR (psR (psR KL))) lmR_lt
  rw [show y / 2 ^ 3 % 2 ^ 6 * 2 ^ 3 = lmZH y from rfl, lmHr_eq] at hH
  rw [show y / 2 ^ 9 * 2 ^ 9 = lzZF y from rfl, lmFc_eq] at hF
  rw [show y % 2 ^ 3 = lmZL y from rfl, lmLr_eq] at hL
  unfold lmX
  rw [xr6]
  exact end_xor hH (end_xor hF hL)

theorem lmX_t {y : ℕ} (hy : y < 2 ^ 13) : (lmX y).testBit liELT.val = false := by
  rw [lmELT_val, tb_of_end (lmX_end hy) lmR_86, Nat.testBit_xor, Nat.testBit_xor,
    Nat.testBit_two_pow, Nat.testBit_two_pow, Nat.testBit_two_pow]
  have h1 := lmP_lt (lmRows_P ⟨min (y % 512 / 8) 46, by omega⟩)
  have h2 := lmP_lt (lmCols_P (liEFib (y / 512 % 16)))
  have h3 := lmLow_bd (lmLow_low ⟨y % 8, Nat.mod_lt _ (by decide)⟩)
  simp [show (liELRows ⟨min (y % 512 / 8) 46, by omega⟩).val ≠ 86 by omega,
    show (liELFCols (liEFib (y / 512 % 16))).val ≠ 86 by omega,
    show (liELLow ⟨y % 8, Nat.mod_lt _ (by decide)⟩).val ≠ 86 by omega]

theorem lm_phase (m : Fin (2 ^ 5)) (hm : m ≠ 0) {y : ℕ} (hy : y < 2 ^ 13) :
    lpSign liELT liELD liELD_ne (liLeafMask m).planes (lmX y) +
        (∑ i, (toBA (lmX y) : BitAssignment 109) (liELRows i) *
          ∑ j, lmM (liLeafMask m) i j * (toBA (lmX y) : BitAssignment 109) (liELFCols j)) =
      b2z (parityPhaseTable 5 liTagTable m y) := by
  rw [← liLeafPhase_table m y (lt_of_lt_of_eq hy (by norm_num)), liLeafPhaseVal, if_neg hm]
  exact lm_core (liLeafMask m) (lmMask_all m hm) (lmX y) _ _ _ (lmX_end hy)

/-! ## The block chain -/

section Chain
variable {Var : Type} [Fintype Var] [DecidableEq Var]

theorem liLeafMask_famTR (v : Var) (m : Fin (2 ^ 5)) (hm : m ≠ 0) :
    FamTR v (fun y : Fin (2 ^ 13) ↦ y.val) (fun y ↦ y.val)
      (fun y ↦ b2z (parityPhaseTable 5 liTagTable m y.val)) (liLeafMaskDyn v (liLeafMask m)) := by
  have KH : ∀ y : Fin (2 ^ 13), lmHOk (lmZH y.val) = true := fun y ↦ lmH_all _ (lmZH_lt _)
  have KF : ∀ y : Fin (2 ^ 13), lmFOk (lzZF y.val) = true := fun y ↦ lmF_all _ (lzZF_lt y.isLt)
  have KL : ∀ y : Fin (2 ^ 13), lmLOk (lmZL y.val) = true := fun y ↦ lmL_all _ (lmZL_lt _)
  have eF : ∀ y : Fin (2 ^ 13), ENd lmNF (lmCH (lmZH y.val) ^^^ lmZL y.val) := fun y ↦
    end_xor (avoidB_end (psL (psR (psR (psR (KH y))))) lmNF_lt) (lm_zLF _)
  have eL : ∀ y : Fin (2 ^ 13), ENd lmNL (lmCH (lmZH y.val) ^^^ lmCF (lzZF y.val)) := fun y ↦
    end_xor (avoidB_end (psL (psR (psR (psR (psR (KH y)))))) lmNL_lt)
      (avoidB_end (psL (psR (psR (psR (KF y))))) lmNL_lt)
  have F1 : FamTR v (fun y : Fin (2 ^ 13) ↦ lmZH y.val ^^^ (lzZF y.val ^^^ lmZL y.val))
      (fun y ↦ lmCH (lmZH y.val) ^^^ (lzZF y.val ^^^ lmZL y.val)) (fun _ ↦ 0)
      (liELHiBank v) := by
    rw [liELHiBank, liEBankDyn_eq]
    refine (FamTR.liBankDyn liELHiTop liELHiR0 liELHiR1 _ liELHiFin
      (fun y : Fin (2 ^ 13) ↦ lmZH y.val ^^^ (lzZF y.val ^^^ lmZL y.val)) (fun y ↦ ?_)).congr
      (fun y ↦ ?_) (fun _ ↦ rfl)
    · try dsimp only
      rw [bankOk_xe (lm_eH y.isLt) lmHNd]
      exact psL (KH y)
    · try dsimp only
      exact bankCode_xe (lm_eH y.isLt) lmHNd
  have F2 : FamTR v (fun y : Fin (2 ^ 13) ↦ lmCH (lmZH y.val) ^^^ (lzZF y.val ^^^ lmZL y.val))
      (fun y ↦ lmCH (lmZH y.val) ^^^ (lmCF (lzZF y.val) ^^^ lmZL y.val)) (fun _ ↦ 0)
      (liELFibBank v) := by
    rw [liELFibBank, liEBankDyn_eq]
    refine (FamTR.liBankDyn liELFibTop liELFibR0 liELFibR1 _ liELFibFin
      (fun y : Fin (2 ^ 13) ↦ lmCH (lmZH y.val) ^^^ (lzZF y.val ^^^ lmZL y.val))
      (fun y ↦ ?_)).congr (fun y ↦ ?_) (fun _ ↦ rfl)
    · try dsimp only
      rw [xc1 (lmCH (lmZH y.val)), bankOk_xe (eF y) lmFNd]
      exact psL (KF y)
    · try dsimp only
      rw [xc1 (lmCH (lmZH y.val)), bankCode_xe (eF y) lmFNd]
      exact xc1 _ _ _
  have F3 : FamTR v
      (fun y : Fin (2 ^ 13) ↦ lmCH (lmZH y.val) ^^^ (lmCF (lzZF y.val) ^^^ lmZL y.val))
      (fun y ↦ lmX y.val) (fun _ ↦ 0) (liELLoBank v) := by
    rw [liELLoBank, liEBankDyn_eq]
    refine (FamTR.liBankDyn liELLoTop liELLoR0 liELLoR1 _ liELLoFin
      (fun y : Fin (2 ^ 13) ↦ lmCH (lmZH y.val) ^^^ (lmCF (lzZF y.val) ^^^ lmZL y.val))
      (fun y ↦ ?_)).congr (fun y ↦ ?_) (fun _ ↦ rfl)
    · try dsimp only
      rw [xc2 (lmCH (lmZH y.val)), bankOk_xe (eL y) lmLNd]
      exact psL (KL y)
    · try dsimp only
      rw [xc2 (lmCH (lmZH y.val)), bankCode_xe (eL y) lmLNd]
      exact (xc2 _ _ _).symm
  have FP : FamTR v (fun y : Fin (2 ^ 13) ↦ lmX y.val) (fun y ↦ lmX y.val)
      (fun y ↦ lpSign liELT liELD liELD_ne (liLeafMask m).planes (lmX y.val))
      (liELeafPlanesDyn v liELT liELD liELD_ne (liLeafMask m).planes) :=
    FamTR.liELeafPlanes liELT liELD liELD_ne (liLeafMask m).planes
      (fun p hp ↦ of_decide_eq_true (psL (List.all_eq_true.1 (lmMask_all m hm) p hp)))
      (fun y : Fin (2 ^ 13) ↦ lmX y.val) (fun y ↦ lmX_t y.isLt)
  have FC := FamTR.czTableC (v := v) liELRows liELFCols liEL_ne (lmM (liLeafMask m))
    (fun y : Fin (2 ^ 13) ↦ lmX y.val)
  have F4 : FamTR v (fun y : Fin (2 ^ 13) ↦ lmX y.val)
      (fun y ↦ lmCH (lmZH y.val) ^^^ (lmCF (lzZF y.val) ^^^ lmZL y.val)) (fun _ ↦ 0)
      (liELLoUnbank v) := by
    rw [liELLoUnbank, liEUnbankDyn_eq]
    refine (FamTR.liUnbankDyn liELLoTop liELLoR0 liELLoR1 liELLoUn liELLoFin lmLUnW
      (fun y : Fin (2 ^ 13) ↦ lmX y.val) (fun y ↦ ?_)).congr (fun y ↦ ?_) (fun _ ↦ rfl)
    · try dsimp only
      rw [lmX, xc2 (lmCH (lmZH y.val)), unbankOk_xe (eL y) lmLUnNd]
      exact psL (psR (KL y))
    · try dsimp only
      rw [lmX, xc2 (lmCH (lmZH y.val)), unbankCode_xe (eL y) lmLUnNd,
        beq_iff_eq.1 (psL (psR (psR (KL y))))]
      exact (xc2 _ _ _).symm
  have F5 : FamTR v
      (fun y : Fin (2 ^ 13) ↦ lmCH (lmZH y.val) ^^^ (lmCF (lzZF y.val) ^^^ lmZL y.val))
      (fun y ↦ lmCH (lmZH y.val) ^^^ (lzZF y.val ^^^ lmZL y.val)) (fun _ ↦ 0)
      (liELFibUnbank v) := by
    rw [liELFibUnbank, liEUnbankDyn_eq]
    refine (FamTR.liUnbankDyn liELFibTop liELFibR0 liELFibR1 liELFibUn liELFibFin lmFUnW
      (fun y : Fin (2 ^ 13) ↦ lmCH (lmZH y.val) ^^^ (lmCF (lzZF y.val) ^^^ lmZL y.val))
      (fun y ↦ ?_)).congr (fun y ↦ ?_) (fun _ ↦ rfl)
    · try dsimp only
      rw [xc1 (lmCH (lmZH y.val)), unbankOk_xe (eF y) lmFUnNd]
      exact psL (psR (KF y))
    · try dsimp only
      rw [xc1 (lmCH (lmZH y.val)), unbankCode_xe (eF y) lmFUnNd,
        beq_iff_eq.1 (psL (psR (psR (KF y))))]
      exact xc1 _ _ _
  have F6 : FamTR v (fun y : Fin (2 ^ 13) ↦ lmCH (lmZH y.val) ^^^ (lzZF y.val ^^^ lmZL y.val))
      (fun y ↦ lmZH y.val ^^^ (lzZF y.val ^^^ lmZL y.val)) (fun _ ↦ 0) (liELHiUnbank v) := by
    rw [liELHiUnbank, liEUnbankDyn_eq]
    refine (FamTR.liUnbankDyn liELHiTop liELHiR0 liELHiR1 liELHiUn liELHiFin lmHUnW
      (fun y : Fin (2 ^ 13) ↦ lmCH (lmZH y.val) ^^^ (lzZF y.val ^^^ lmZL y.val))
      (fun y ↦ ?_)).congr (fun y ↦ ?_) (fun _ ↦ rfl)
    · try dsimp only
      rw [unbankOk_xe (lm_eH y.isLt) lmHUnNd]
      exact psL (psR (KH y))
    · try dsimp only
      rw [unbankCode_xe (lm_eH y.isLt) lmHUnNd, beq_iff_eq.1 (psL (psR (psR (KH y))))]
  rw [liLeafMaskDyn]
  refine ((F1.seq (F2.seq (F3.seq (FP.seq (FC.seq (F4.seq (F5.seq F6))))))).congr
    (fun y ↦ ?_) (fun y ↦ ?_)).congr_pre (fun y ↦ ?_)
  · exact lm_split y.isLt
  · simp only [add_zero, zero_add]
    exact lm_phase m hm y.isLt
  · exact lm_split y.isLt

/-- `liLeaf_clean` at a nonzero outcome. -/
theorem liLeafMask_clean (v : Var) (m : Fin (2 ^ 5)) (hm : m ≠ 0) :
    Solution.CleanDyn.CleanRealizes v (QRegister.block 0 13 (by decide) : QRegister 13 109)
      (QRegister.block 13 96 (by decide) : QRegister 96 109)
      (diagPhaseUnitary 13 8192 (parityPhaseTable 5 liTagTable m)) (liPhaseLeaf v m) := by
  rw [liPhaseLeaf, if_neg hm]
  refine cleanRealizes_of_transRealizes _ _ lf_disj ?_
  have hT := (FamWp.ofFamTR (liLeafMask_famTR v m hm)).toTR _
    (leafKet (parityPhaseTable 5 liTagTable m))
  rw [famPred_lf13] at hT
  refine TransRealizes.congr_pred ?_ ?_ hT <;> funext β <;>
    exact Bool.eq_iff_iff.2 (by simp only [decide_eq_true_iff])

/-- Proof of the frozen `liLeaf_clean`. -/
theorem liLeaf_clean_proof (v : Var) (m : Fin (2 ^ 5)) :
    Solution.CleanDyn.CleanRealizes v (QRegister.block 0 13 (by decide) : QRegister 13 109)
      (QRegister.block 13 96 (by decide) : QRegister 96 109)
      (diagPhaseUnitary 13 8192 (parityPhaseTable 5 liTagTable m)) (liPhaseLeaf v m) := by
  by_cases hm : m = 0
  · subst hm
    exact liLeafZero_clean v
  · exact liLeafMask_clean v m hm

end Chain

end QC14.RouteA.Prep.Route
