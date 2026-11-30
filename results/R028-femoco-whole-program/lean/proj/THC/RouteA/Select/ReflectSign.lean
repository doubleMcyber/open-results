/-
QC14 route A, U7 phase F: the high-bit sign correction of the Li signed core.
New statements (not copies of DeepMind declarations).  Generated from `tpl` (not published) by
gen_mods.py; statements checked against `Spec_frozen.lean` by stmt_diff.py.
-/

module

public import THC.RouteA.Select.ReflectLadder

/-!
# `ReflectSign`: the high bit of the last angle word as a `Z₇₄ Z₇₅` conjugation

Adding `8192` to the word of plane `74` adds `π` to its angle, which flips the sign of the leaf
entries `74` and `75`.  The two `h`-controlled `CZ` gates on modes `74` and `75` act on the spin
block as `hz h = Z₇₄ Z₇₅`, and conjugating the number operator by `hz h` flips the same two signs.
-/

@[expose] public section

namespace QC14.RouteA.Select.Reflect
open QuantumComputation.Specs QuantumComputation.Specs.P450
open QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution
open QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution.CircuitModular
open QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution.GivensOps
open QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution.CleanDyn
open QC14.RouteA.Select.CircuitModular
open QC14.RouteA.Select.CompactStepFast176Select
open QC14.RouteA.Select.PhaseB154Pi145Select
open QC14.RouteA.Select.Plane QC14.RouteA.Select.Angle QC14.E8.LiSpec
open Operator QProg Matrix HermitianMat Real
open scoped Matrix ComplexOrder MatrixOrder BigOperators Matrix.Norms.L2Operator Circuit.Notation

open QC14.RouteA.Select.CompactStepFast176Select.UnsignedGivens (affinePlaneEffK extendHot0)

theorem liAngle_add_8192 (q : ℕ) : liAngle (q + 8192 * 1) = liAngle q + π := by
  simp only [liAngle]
  push_cast
  ring

theorem cos_liAngle_high (q : ℕ) (h : Bool) :
    Real.cos (liAngle (q + 8192 * (if h then 1 else 0))) =
      (if h then -1 else 1) * Real.cos (liAngle q) := by
  cases h
  · simp
  · show Real.cos (liAngle (q + 8192 * 1)) = (-1) * Real.cos (liAngle q)
    rw [liAngle_add_8192, Real.cos_add_pi]
    ring

theorem sin_liAngle_high (q : ℕ) (h : Bool) :
    Real.sin (liAngle (q + 8192 * (if h then 1 else 0))) =
      (if h then -1 else 1) * Real.sin (liAngle q) := by
  cases h
  · simp
  · show Real.sin (liAngle (q + 8192 * 1)) = (-1) * Real.sin (liAngle q)
    rw [liAngle_add_8192, Real.sin_add_pi]
    ring

/-- Sign bookkeeping of a Givens leaf whose angle `74` is shifted by `π`. -/
theorem leafProd_shift (A B : Fin 76 → ℝ)
    (hA : ∀ q, A q = B q + if q.val = 74 then π else 0) (p : Fin 76) :
    (∏ q ∈ Finset.univ.filter (· < p), Real.sin (A q)) *
        (if p.val + 1 = 76 then 1 else Real.cos (A p)) =
      (if 74 ≤ p.val then -1 else 1) *
        ((∏ q ∈ Finset.univ.filter (· < p), Real.sin (B q)) *
          (if p.val + 1 = 76 then 1 else Real.cos (B p))) := by
  have hs : ∀ q : Fin 76, Real.sin (A q) =
      (if q = (⟨74, by norm_num⟩ : Fin 76) then -1 else 1) * Real.sin (B q) := by
    intro q
    rw [hA q]
    by_cases hq : q = (⟨74, by norm_num⟩ : Fin 76)
    · subst hq
      simp [Real.sin_add_pi]
    · have hv : q.val ≠ 74 := fun h ↦ hq (Fin.ext h)
      rw [if_neg hv, if_neg hq, add_zero, one_mul]
  have hc : ∀ q : Fin 76, Real.cos (A q) =
      (if q = (⟨74, by norm_num⟩ : Fin 76) then -1 else 1) * Real.cos (B q) := by
    intro q
    rw [hA q]
    by_cases hq : q = (⟨74, by norm_num⟩ : Fin 76)
    · subst hq
      simp [Real.cos_add_pi]
    · have hv : q.val ≠ 74 := fun h ↦ hq (Fin.ext h)
      rw [if_neg hv, if_neg hq, add_zero, one_mul]
  rw [Finset.prod_congr rfl (fun q _ ↦ hs q), Finset.prod_mul_distrib, Finset.prod_ite_eq',
    hc p]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_iff_val_lt_val]
  have hp := p.isLt
  split_ifs <;> (try simp only [Fin.ext_iff, Fin.val_mk] at *) <;> first | omega | ring1

/-- The shifted leaf with the high bit set. -/
theorem liGivensLeaf_shift (k : Fin 75 → ℕ) (p : Fin 76) :
    liGivensLeaf (fun j ↦ k j + 8192 * (if j.val = 74 then 1 else 0)) p =
      (if 74 ≤ p.val then -1 else 1) * liGivensLeaf k p := by
  rw [liGivensLeaf_apply, liGivensLeaf_apply]
  apply leafProd_shift
  intro q
  by_cases hq : q.val < 75
  · simp only [dif_pos hq]
    by_cases h74 : q.val = 74
    · simp only [h74, if_true]
      push_cast
      ring
    · simp only [h74, if_false]
      push_cast
      ring
  · have h74 : q.val ≠ 74 := by omega
    simp only [dif_neg hq, h74, if_false]
    ring

theorem liGivensLeaf_high (k : Fin 75 → ℕ) (h : Bool) (p : Fin 76) :
    liGivensLeaf (fun j ↦ k j + 8192 * (if j.val = 74 then (if h then 1 else 0) else 0)) p =
      (if h = true ∧ 74 ≤ p.val then -1 else 1) * liGivensLeaf k p := by
  cases h
  · simp
  · simpa using liGivensLeaf_shift k p

theorem embedPauliZ_conj_jwAnnihilate (N : ℕ) (p q : Fin N) :
    GivensOps.embedPauliZ N p * jwAnnihilate N q * GivensOps.embedPauliZ N p =
      if q = p then -jwAnnihilate N q else jwAnnihilate N q := by
  have hZ : GivensOps.embedPauliZ N p = jwParity N {p} := (jwParity_singleton N p).symm
  rw [hZ, jwAnnihilate_eq_jwParity_mul_jwLowering]
  have hPZ := jwParity_comm N {p} (Finset.univ.filter (· < q))
  split_ifs with hqp
  · have hL : jwLowering N q * jwParity N {p} = -(jwParity N {p} * jwLowering N q) :=
      jwLowering_anticomm_jwParity_of_mem q {p} (by simp [hqp])
    rw [← mul_assoc (jwParity N {p}), hPZ, mul_assoc, mul_assoc, hL, mul_neg, ← mul_assoc,
      jwParity_mul_self, one_mul, mul_neg]
  · have hL : jwLowering N q * jwParity N {p} = jwParity N {p} * jwLowering N q :=
      jwLowering_comm_jwParity_of_not_mem q {p} (by simp [hqp])
    rw [← mul_assoc (jwParity N {p}), hPZ, mul_assoc, mul_assoc, hL,
      ← mul_assoc (jwParity N {p}) (jwParity N {p}), jwParity_mul_self, one_mul]

noncomputable def hz (h : Bool) : Operator (2 ^ 76) :=
  if h then GivensOps.embedPauliZ 76 74 * GivensOps.embedPauliZ 76 75 else 1

theorem embedPauliZ_eq_jwParity (r : Fin 76) :
    GivensOps.embedPauliZ 76 r = jwParity 76 {r} := (jwParity_singleton 76 r).symm

theorem hz_mul_self (h : Bool) : hz h * hz h = 1 := by
  cases h
  · simp [hz]
  · rw [hz, if_pos rfl, embedPauliZ_eq_jwParity, embedPauliZ_eq_jwParity, mul_assoc,
      ← mul_assoc (jwParity 76 {75}), jwParity_comm 76 {75} {74}, mul_assoc, jwParity_mul_self,
      mul_one, jwParity_mul_self]

theorem hz_conjTranspose (h : Bool) : (hz h)ᴴ = hz h := by
  cases h
  · simp [hz]
  · rw [hz, if_pos rfl, embedPauliZ_eq_jwParity, embedPauliZ_eq_jwParity,
      Matrix.conjTranspose_mul, jwParity_conjTranspose, jwParity_conjTranspose, jwParity_comm]

theorem hz_conj_jwAnnihilate (h : Bool) (p : Fin 76) :
    hz h * jwAnnihilate 76 p * hz h =
      ((if h = true ∧ 74 ≤ p.val then -1 else 1 : ℝ) : ℂ) • jwAnnihilate 76 p := by
  cases h
  · simp [hz]
  · rw [hz, if_pos rfl]
    have hcomm : GivensOps.embedPauliZ 76 74 * GivensOps.embedPauliZ 76 75 =
        GivensOps.embedPauliZ 76 75 * GivensOps.embedPauliZ 76 74 := by
      rw [embedPauliZ_eq_jwParity, embedPauliZ_eq_jwParity, jwParity_comm]
    have hre : GivensOps.embedPauliZ 76 74 * GivensOps.embedPauliZ 76 75 * jwAnnihilate 76 p *
          (GivensOps.embedPauliZ 76 74 * GivensOps.embedPauliZ 76 75) =
        GivensOps.embedPauliZ 76 74 *
            (GivensOps.embedPauliZ 76 75 * jwAnnihilate 76 p * GivensOps.embedPauliZ 76 75) *
          GivensOps.embedPauliZ 76 74 := by
      nth_rw 2 [hcomm]
      simp only [mul_assoc]
    rw [hre, embedPauliZ_conj_jwAnnihilate]
    rcases (show p.val < 74 ∨ p.val = 74 ∨ p.val = 75 by omega) with hp | hp | hp
    · have h5 : p ≠ 75 := fun e ↦ by rw [e] at hp; simp at hp
      have h4 : p ≠ 74 := fun e ↦ by rw [e] at hp; simp at hp
      rw [if_neg h5, embedPauliZ_conj_jwAnnihilate, if_neg h4, if_neg (by omega)]
      simp
    · have h5 : p ≠ 75 := fun e ↦ by rw [e] at hp; simp at hp
      have h4 : p = 74 := Fin.ext (by simpa using hp)
      rw [if_neg h5, embedPauliZ_conj_jwAnnihilate, if_pos h4, if_pos (by simp; omega)]
      simp
    · have h5 : p = 75 := Fin.ext (by simpa using hp)
      have h4 : p ≠ 74 := fun e ↦ by rw [e] at hp; simp at hp
      rw [if_pos h5, mul_neg, neg_mul, embedPauliZ_conj_jwAnnihilate, if_neg h4,
        if_pos (by simp; omega)]
      simp

theorem hz_conj_numberOp (h : Bool) (u : Fin 76 → ℝ) :
    hz h * singleSpinNumberOp u * hz h =
      singleSpinNumberOp (fun p ↦ (if h = true ∧ 74 ≤ p.val then -1 else 1) * u p) := by
  have hB : (∑ p : Fin 76,
        (((if h = true ∧ 74 ≤ p.val then -1 else 1) * u p : ℝ) : ℂ) • jwAnnihilate 76 p) =
      hz h * (∑ p : Fin 76, (u p : ℂ) • jwAnnihilate 76 p) * hz h := by
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [mul_smul_comm, smul_mul_assoc, hz_conj_jwAnnihilate, smul_smul]
    congr 1
    push_cast
    ring
  simp only [singleSpinNumberOp]
  rw [hB, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hz_conjTranspose]
  simp only [mul_assoc]
  rw [← mul_assoc (hz h) (hz h), hz_mul_self, one_mul]

theorem hz_conj_lowLeaf (g : Fin 473) (s : Bool) :
    hz (highMask s g.succ) * singleSpinNumberOp (liGivensLeaf (lowWord g s)) *
        hz (highMask s g.succ) =
      singleSpinNumberOp (liGivensLeaf (selectedAngle g s)) := by
  rw [hz_conj_numberOp]
  have hsel : selectedAngle g s = fun j ↦
      lowWord g s j + 8192 * (if j.val = 74 then (if highMask s g.succ then 1 else 0) else 0) := by
    funext j
    rw [selectedAngle, (selected_correct g s j).1]
  rw [hsel]
  congr 1
  funext p
  exact (liGivensLeaf_high _ _ p).symm

end QC14.RouteA.Select.Reflect

end
