/-
Copyright 2026 doubleMcyber. Licensed under the Apache License, Version 2.0.
-/
module

public import THC.RouteA.Top.Agree.Blocked
public import THC.RouteA.Top.Agree.Outer
public import THC.RouteA.Prep.Inner.UniformDefs

/-!
# Half-step operators against the blocked SOS factors (QC14 route A, unit U8a)

For a physical outer row `x < 361` the inner half-step operator
`∑ m, |prepMid(x)_{m,0}|² B(x, σ_out, b(m), σ_in(m))` is the blocked one-body projector
exactly (`285 ≤ x`) and the blocked fragment LCU up to the inner marginal `L¹` error (`x < 285`).
-/

@[expose] public section

namespace QC14.RouteA.Top.Agree

open QuantumComputationSpecs QuantumComputationSpecs.Algorithms
  QuantumComputationSpecs.Algorithms.P450GroundEnergy
  QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution
open QuantumComputation.Specs QuantumComputation.Specs.P450
open QC14.E8.LiSpec QC14.E8.LiData QC14.RouteA.LiDataArrays
open QC14.RouteA.Select
open Operator Matrix
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator

attribute [local irreducible] leafAngles1 leafAngles2 leafAngles3 oneBodyAngles outerZ outerF innerW
  sOuterMant sOuterExp sInnerMant sInnerExp leafAngleTableArr oneBodyAngleTableArr outerZArr
  outerFArr innerWArr sOuterMantArr sOuterExpArr sInnerMantArr sInnerExpArr
  oneBodyWeightInt fragmentWeightNat innerMantissa lamOuter zTilde fOuter wTilde sInner sOuter
  leafVec oneBodyVec

/-! ## Generic sum manipulations -/

theorem liSum_smul_fiberwise {ι κ M : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    [AddCommMonoid M] [Module ℂ M] (g : ι → κ) (p : ι → ℝ) (G : ι → M) (F : κ → M)
    (hG : ∀ i, G i = F (g i)) :
    ∑ i, (p i : ℂ) • G i =
      ∑ j, ((∑ i ∈ Finset.univ.filter (fun i ↦ g i = j), p i : ℝ) : ℂ) • F j := by
  rw [← Finset.sum_fiberwise Finset.univ g (fun i ↦ (p i : ℂ) • G i)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Complex.ofReal_sum, Finset.sum_smul]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [hG i, (Finset.mem_filter.mp hi).2]

theorem liSum_fin64 {M : Type*} [AddCommMonoid M] (f : Fin (2 ^ 6) → M) :
    ∑ b, f b = ∑ i : Fin 57, f ⟨i.val, by omega⟩ +
      (f ⟨57, by omega⟩ + ∑ i : Fin 6, f ⟨58 + i.val, by omega⟩) := by
  have h : ∑ b, f b = ∑ i : Fin (57 + (1 + 6)), f ⟨i.val, by omega⟩ := rfl
  rw [h, Fin.sum_univ_add, Fin.sum_univ_add, Fin.sum_univ_one]
  have e : ∀ (a b : Fin (2 ^ 6)), a.val = b.val → f a = f b :=
    fun a b hab ↦ congrArg f (Fin.ext hab)
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ ↦ e _ _ ?_)
    (congrArg₂ (· + ·) (e _ _ ?_) (Finset.sum_congr rfl fun i _ ↦ e _ _ ?_))
  all_goals simp only [Fin.val_natAdd, Fin.val_castAdd, Fin.val_zero]
  all_goals omega

theorem liSum_fin64_dite {M : Type*} [AddCommMonoid M] (f : Fin 58 → M) :
    ∑ b : Fin (2 ^ 6), (if h : b.val < 58 then f ⟨b.val, h⟩ else 0) = ∑ b, f b := by
  have h : ∑ b : Fin (2 ^ 6), (if h : b.val < 58 then f ⟨b.val, h⟩ else 0) =
      ∑ i : Fin (58 + 6), (if h : i.val < 58 then f ⟨i.val, h⟩ else 0) := rfl
  rw [h, Fin.sum_univ_add]
  have h1 : ∑ i : Fin 58, (if h : (Fin.castAdd 6 i).val < 58 then f ⟨(Fin.castAdd 6 i).val, h⟩
      else 0) = ∑ i : Fin 58, f i :=
    Finset.sum_congr rfl fun i _ ↦ dif_pos i.isLt
  have h2 : ∑ i : Fin 6, (if h : (Fin.natAdd 58 i).val < 58 then f ⟨(Fin.natAdd 58 i).val, h⟩
      else 0) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ dif_neg (by simp)
  rw [h1, h2, add_zero]

/-! ## Branch formulas -/

theorem liXoEquiv_val_lt285 (x : Fin (2 ^ 9)) (hx : x.val < 285) :
    (liXoEquiv x).val = x.val + 76 := by
  rw [liXoEquiv_val, if_pos hx]

theorem liXoEquiv_val_oneBody (x : Fin (2 ^ 9)) (hx1 : 285 ≤ x.val) (hx2 : x.val < 361) :
    (liXoEquiv x).val = x.val - 285 := by
  rw [liXoEquiv_val, if_neg (by omega), if_pos hx2]

theorem liIsOneBody_frag (x : Fin (2 ^ 9)) (hx : x.val < 285) :
    liIsOneBody (liXoEquiv x) = false := by
  unfold liIsOneBody
  have hv := liXoEquiv_val_lt285 x hx
  exact decide_eq_false (by omega)

theorem liRcBits_frag (x : Fin (2 ^ 9)) (hx : x.val < 285) :
    (liRcBits (liXoEquiv x)).val = x.val := by
  have hv := liXoEquiv_val_lt285 x hx
  show (if (liXoEquiv x).val < 76 then 0 else ((liXoEquiv x).val - 76) % 512) = x.val
  rw [if_neg (by omega), hv]
  omega

theorem liRowIdx_frag_val (x : Fin (2 ^ 9)) (hx : x.val < 285) (b : Fin (2 ^ 6)) :
    (liRowIdx (liXoEquiv x) b).val = 76 + 57 * (x.val / 19) + min b.val 56 := by
  have hv := liXoEquiv_val_lt285 x hx
  have hrc := liRcBits_frag x hx
  unfold liRowIdx
  rw [dif_neg (by omega)]
  show 76 + 57 * (liRDivOfRc (liRcBits (liXoEquiv x))).val + min b.val 56 = _
  rw [liRDivOfRc_eq_div _ (by omega), hrc]

/-- Two-body branch with an enabled reflection (`b < 57`). -/
theorem liBranch_frag_lt (x : Fin (2 ^ 9)) (hx : x.val < 285) (so : Fin 2) (i : Fin 57)
    (si : Fin 2) :
    (liBranchUnitary (liXoEquiv x) so ⟨i.val, by omega⟩ si).1 =
      (if innerMantissa ⟨x.val / 19, by omega⟩ ⟨x.val % 19, by omega⟩ i.castSucc < 0 then
        (1 : ℂ) else -1) •
        blockedOrbitalReflection (leafVec (leafIndex ⟨x.val / 19, by omega⟩ i)) si := by
  have hone := liIsOneBody_frag x hx
  have hrc := liRcBits_frag x hx
  have hen : liEnabled (liXoEquiv x) ⟨i.val, by omega⟩ si = true := by
    unfold liEnabled; rw [hone]
    simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq]
    exact i.isLt
  have hspin : liSpin (liXoEquiv x) so si = si := by
    unfold liSpin; rw [hone]; simp only [Bool.false_eq_true, ↓reduceIte]
  have hrow : liRowVector (liRowIdx (liXoEquiv x) ⟨i.val, by omega⟩) =
      leafVec (leafIndex ⟨x.val / 19, by omega⟩ i) := by
    have hr := liRowIdx_frag_val x hx ⟨i.val, by omega⟩
    unfold liRowVector
    rw [dif_neg (by omega)]
    congr 1
    apply Fin.ext
    show (liRowIdx (liXoEquiv x) ⟨i.val, _⟩).val - 76 = 57 * (x.val / 19) + i.val
    rw [hr]
    have := i.isLt
    show 76 + 57 * (x.val / 19) + min i.val 56 - 76 = 57 * (x.val / 19) + i.val
    omega
  have hneg : liNegPhase (liXoEquiv x) ⟨i.val, by omega⟩ si =
      !(decide (innerMantissa ⟨x.val / 19, by omega⟩ ⟨x.val % 19, by omega⟩ i.castSucc < 0)) := by
    unfold liNegPhase; rw [hone]
    simp only [Bool.false_eq_true, ↓reduceIte]
    unfold liNegInPadded
    rw [dif_pos ⟨by rw [hrc]; exact hx, by show i.val < 58; omega⟩]
    have h57 : decide ((⟨i.val, by omega⟩ : Fin (2 ^ 6)).val < 57) = true :=
      decide_eq_true i.isLt
    rw [h57, Bool.xor_true]
    unfold liNegIn Select.liInnerMantissaFlat
    simp only [hrc]
    rfl
  dsimp only [liBranchUnitary, liBlockedRowReflection]
  rw [hen, hspin, hrow, hneg]
  by_cases hP : innerMantissa ⟨x.val / 19, by omega⟩ ⟨x.val % 19, by omega⟩ i.castSucc < 0 <;>
    simp [hP]

/-- Two-body branch at the scalar column `b = 57`. -/
theorem liBranch_frag_57 (x : Fin (2 ^ 9)) (hx : x.val < 285) (so : Fin 2) (si : Fin 2) :
    (liBranchUnitary (liXoEquiv x) so ⟨57, by omega⟩ si).1 =
      (if innerMantissa ⟨x.val / 19, by omega⟩ ⟨x.val % 19, by omega⟩ 57 < 0 then
        (-1 : ℂ) else 1) • (1 : Operator (2 ^ (2 * 76))) := by
  have hone := liIsOneBody_frag x hx
  have hrc := liRcBits_frag x hx
  have hen : liEnabled (liXoEquiv x) ⟨57, by omega⟩ si = false := by
    unfold liEnabled; rw [hone]
    simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_false_iff_not]
    show ¬ (57 < 57)
    omega
  have hneg : liNegPhase (liXoEquiv x) ⟨57, by omega⟩ si =
      decide (innerMantissa ⟨x.val / 19, by omega⟩ ⟨x.val % 19, by omega⟩ 57 < 0) := by
    unfold liNegPhase; rw [hone]
    simp only [Bool.false_eq_true, ↓reduceIte]
    unfold liNegInPadded
    rw [dif_pos ⟨by rw [hrc]; exact hx, by show 57 < 58; omega⟩]
    have h57 : decide ((⟨57, by omega⟩ : Fin (2 ^ 6)).val < 57) = false :=
      decide_eq_false (by show ¬ (57 < 57); omega)
    rw [h57, Bool.xor_false]
    unfold liNegIn Select.liInnerMantissaFlat
    simp only [hrc]
    rfl
  dsimp only [liBranchUnitary, liBlockedRowReflection]
  rw [hen, hneg]
  by_cases hP : innerMantissa ⟨x.val / 19, by omega⟩ ⟨x.val % 19, by omega⟩ 57 < 0 <;>
    simp [hP]

/-! ## Scalars -/

theorem liScalar_lt (m : ℤ) :
    ((((m.natAbs : ℕ) : ℝ) / 14848 / 2 : ℝ) : ℂ) * (if m < 0 then (1 : ℂ) else -1) =
      -((14848 : ℂ)⁻¹ * ((m : ℂ) / 2)) := by
  by_cases h : m < 0
  · rw [if_pos h]
    have hc : ((m.natAbs : ℕ) : ℤ) = -m := Int.ofNat_natAbs_of_nonpos h.le
    have hc' : ((m.natAbs : ℕ) : ℂ) = -(m : ℂ) := by
      have := congrArg (fun z : ℤ ↦ (z : ℂ)) hc
      simp only [Int.cast_natCast, Int.cast_neg] at this
      exact this
    rw [Complex.ofReal_div, Complex.ofReal_div, Complex.ofReal_natCast, hc']
    push_cast
    ring
  · rw [if_neg h]
    have hc : ((m.natAbs : ℕ) : ℤ) = m := Int.natAbs_of_nonneg (not_lt.mp h)
    have hc' : ((m.natAbs : ℕ) : ℂ) = (m : ℂ) := by
      have := congrArg (fun z : ℤ ↦ (z : ℂ)) hc
      simp only [Int.cast_natCast] at this
      exact this
    rw [Complex.ofReal_div, Complex.ofReal_div, Complex.ofReal_natCast, hc']
    push_cast
    ring

theorem liScalar_57 (m : ℤ) :
    ((((m.natAbs : ℕ) : ℝ) / 14848 / 2 : ℝ) : ℂ) * (if m < 0 then (-1 : ℂ) else 1) +
      ((((m.natAbs : ℕ) : ℝ) / 14848 / 2 : ℝ) : ℂ) * (if m < 0 then (-1 : ℂ) else 1) =
      (14848 : ℂ)⁻¹ * (m : ℂ) := by
  by_cases h : m < 0
  · rw [if_pos h]
    have hc : ((m.natAbs : ℕ) : ℤ) = -m := Int.ofNat_natAbs_of_nonpos h.le
    have hc' : ((m.natAbs : ℕ) : ℂ) = -(m : ℂ) := by
      have := congrArg (fun z : ℤ ↦ (z : ℂ)) hc
      simp only [Int.cast_natCast, Int.cast_neg] at this
      exact this
    rw [Complex.ofReal_div, Complex.ofReal_div, Complex.ofReal_natCast, hc']
    push_cast
    ring
  · rw [if_neg h]
    have hc : ((m.natAbs : ℕ) : ℤ) = m := Int.natAbs_of_nonneg (not_lt.mp h)
    have hc' : ((m.natAbs : ℕ) : ℂ) = (m : ℂ) := by
      have := congrArg (fun z : ℤ ↦ (z : ℂ)) hc
      simp only [Int.cast_natCast] at this
      exact this
    rw [Complex.ofReal_div, Complex.ofReal_div, Complex.ofReal_natCast, hc']
    push_cast
    ring

theorem liInnerMantissaFlat_eq (rc : Fin 285) (b : Fin 58) :
    Prep.Inner.liInnerMantissaFlat rc b =
      innerMantissa ⟨rc.val / 19, by omega⟩ ⟨rc.val % 19, by omega⟩ b := by
  unfold Prep.Inner.liInnerMantissaFlat innerMantissa
  have h : 19 * (rc.val / 19) + rc.val % 19 = rc.val := Nat.div_add_mod rc.val 19
  show _ = fromOffset 14 ((innerWArr.getD (19 * (rc.val / 19) + rc.val % 19) #[]).getD b.val
    (2 ^ 14))
  rw [h]
  rfl

/-! ## Exact inner weights and the fragment identity -/

/-- Exact inner half-weights on the `6`-bit `b` register (`0` on `b ≥ 58`). -/
noncomputable def liQhat (rc : Fin 285) (b : Fin (2 ^ 6)) : ℝ :=
  if h : b.val < 58 then Prep.Inner.liExactInnerProb rc ⟨b.val, h⟩ / 2 else 0

theorem liQhat_lt57 (x : Fin (2 ^ 9)) (hx : x.val < 285) (i : Fin 57) :
    liQhat ⟨x.val, hx⟩ ⟨i.val, by omega⟩ =
      (((innerMantissa ⟨x.val / 19, by omega⟩ ⟨x.val % 19, by omega⟩ i.castSucc).natAbs : ℕ) :
        ℝ) / 14848 / 2 := by
  unfold liQhat
  rw [dif_pos (show i.val < 58 by omega)]
  unfold Prep.Inner.liExactInnerProb
  rw [liInnerMantissaFlat_eq]
  rfl

theorem liQhat_57 (x : Fin (2 ^ 9)) (hx : x.val < 285) :
    liQhat ⟨x.val, hx⟩ ⟨57, by omega⟩ =
      (((innerMantissa ⟨x.val / 19, by omega⟩ ⟨x.val % 19, by omega⟩ 57).natAbs : ℕ) :
        ℝ) / 14848 / 2 := by
  unfold liQhat
  rw [dif_pos (show 57 < 58 by omega)]
  unfold Prep.Inner.liExactInnerProb
  rw [liInnerMantissaFlat_eq]
  rfl

theorem liQhat_ge (rc : Fin 285) (i : Fin 6) :
    liQhat rc ⟨58 + i.val, by omega⟩ = 0 := by
  unfold liQhat
  rw [dif_neg (show ¬ (58 + i.val < 58) by omega)]

theorem liFragLCU_eq_sum (x : Fin (2 ^ 9)) (hx : x.val < 285) (so : Fin 2) :
    liBlockedFragmentLCU ⟨x.val / 19, by omega⟩ ⟨x.val % 19, by omega⟩ =
      ∑ b : Fin (2 ^ 6), ∑ si : Fin 2,
        ((liQhat ⟨x.val, hx⟩ b : ℝ) : ℂ) • (liBranchUnitary (liXoEquiv x) so b si).1 := by
  rw [liSum_fin64]
  simp only [liBranch_frag_lt x hx so, liBranch_frag_57 x hx so, liQhat_lt57 x hx,
    liQhat_57 x hx, liQhat_ge, Complex.ofReal_zero, zero_smul, Finset.sum_const_zero, add_zero,
    smul_smul, Fin.sum_univ_two]
  rw [← add_smul, liScalar_57]
  simp only [liScalar_lt]
  unfold liBlockedFragmentLCU
  rw [smul_sub, sub_eq_add_neg, add_comm, smul_smul, Finset.smul_sum, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Fin.sum_univ_two, smul_add, neg_add, smul_smul, smul_smul, neg_smul, neg_smul]

/-! ## Weights of the inner state -/

/-- Inner spin key, typed `Fin 2`. -/
def liSigKey (m : Fin (2 ^ mMidUB 18)) : Fin 2 := (rSigInLoc 18).extractIndex m

/-- Inner `(b, σ_in)` key, typed `Fin (2 ^ 6) × Fin 2`. -/
def liInKey (m : Fin (2 ^ mMidUB 18)) : Fin (2 ^ 6) × Fin 2 :=
  ((rBLoc 18).extractIndex m, liSigKey m)

theorem liQ_lt58 {pIn : Fin 285 → Fin 58 → ℝ} {prepMid : Fin (2 ^ 9) → Unitary (2 ^ mMidUB 18)}
    (hQ : Prep.Inner.LiInnerQuant pIn prepMid) (x : Fin (2 ^ 9)) (hx : x.val < 285)
    (b : Fin (2 ^ 6)) (hb : b.val < 58) (si : Fin 2) :
    (∑ m ∈ Finset.univ.filter (fun m : Fin (2 ^ mMidUB 18) ↦ liInKey m = (b, si)),
      Complex.normSq ((prepMid x).1 m 0)) = pIn ⟨x.val, hx⟩ ⟨b.val, hb⟩ / 2 := by
  rw [← hQ.2.1 ⟨x.val, hx⟩ ⟨b.val, hb⟩ si]
  refine Finset.sum_congr (Finset.filter_congr fun m _ ↦ ?_) fun m _ ↦ rfl
  show ((rBLoc 18).extractIndex m, liSigKey m) = (b, si) ↔ _
  rw [Prod.mk.injEq]
  exact and_congr_left' Fin.ext_iff

theorem liQ_ge58 {pIn : Fin 285 → Fin 58 → ℝ} {prepMid : Fin (2 ^ 9) → Unitary (2 ^ mMidUB 18)}
    (hQ : Prep.Inner.LiInnerQuant pIn prepMid) (x : Fin (2 ^ 9)) (hx : x.val < 285)
    (b : Fin (2 ^ 6)) (hb : ¬ b.val < 58) (si : Fin 2) :
    (∑ m ∈ Finset.univ.filter (fun m : Fin (2 ^ mMidUB 18) ↦ liInKey m = (b, si)),
      Complex.normSq ((prepMid x).1 m 0)) = 0 := by
  refine Finset.sum_eq_zero fun m hm ↦ ?_
  have hk := (Finset.mem_filter.mp hm).2
  have hbm : (rBLoc 18).extractIndex m = b := congrArg Prod.fst hk
  have h0 : (prepMid x).1 m 0 = 0 :=
    hQ.1 ⟨x.val, hx⟩ m (by rw [hbm]; omega)
  rw [h0, map_zero]

/-- Fragment rows: the inner half-step operator is within the inner `L¹` error of the
blocked fragment LCU. -/
theorem liHalf_frag_norm_le {pIn : Fin 285 → Fin 58 → ℝ}
    {prepMid : Fin (2 ^ 9) → Unitary (2 ^ mMidUB 18)}
    (hQ : Prep.Inner.LiInnerQuant pIn prepMid) (x : Fin (2 ^ 9)) (hx : x.val < 285)
    (so : Fin 2) :
    ‖(∑ m : Fin (2 ^ mMidUB 18), (Complex.normSq ((prepMid x).1 m 0) : ℂ) •
        (liBranchUnitary (liXoEquiv x) so ((rBLoc 18).extractIndex m)
          ((rSigInLoc 18).extractIndex m)).1) -
      liBlockedFragmentLCU ⟨x.val / 19, by omega⟩ ⟨x.val % 19, by omega⟩‖ ≤
      ∑ b : Fin 58, |pIn ⟨x.val, hx⟩ b - Prep.Inner.liExactInnerProb ⟨x.val, hx⟩ b| := by
  have hM := liSum_smul_fiberwise liInKey
    (fun m ↦ Complex.normSq ((prepMid x).1 m 0))
    (fun m ↦ (liBranchUnitary (liXoEquiv x) so ((rBLoc 18).extractIndex m)
      ((rSigInLoc 18).extractIndex m)).1)
    (fun j ↦ (liBranchUnitary (liXoEquiv x) so j.1 j.2).1) (fun _ ↦ rfl)
  rw [Fintype.sum_prod_type] at hM
  rw [hM, liFragLCU_eq_sum x hx so, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  rw [← liSum_fin64_dite]
  refine Finset.sum_le_sum fun b _ ↦ ?_
  rw [← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  by_cases hb : b.val < 58
  · rw [dif_pos hb]
    have hterm : ∀ si : Fin 2,
        ‖((∑ m ∈ Finset.univ.filter (fun m : Fin (2 ^ mMidUB 18) ↦ liInKey m = (b, si)),
              Complex.normSq ((prepMid x).1 m 0) : ℝ) : ℂ) •
            (liBranchUnitary (liXoEquiv x) so b si).1 -
          ((liQhat ⟨x.val, hx⟩ b : ℝ) : ℂ) • (liBranchUnitary (liXoEquiv x) so b si).1‖ ≤
        |pIn ⟨x.val, hx⟩ ⟨b.val, hb⟩ -
          Prep.Inner.liExactInnerProb ⟨x.val, hx⟩ ⟨b.val, hb⟩| / 2 := by
      intro si
      rw [← sub_smul, ← Complex.ofReal_sub, norm_smul, Complex.norm_real, Real.norm_eq_abs,
        liQ_lt58 hQ x hx b hb si]
      unfold liQhat
      rw [dif_pos hb]
      calc |pIn ⟨x.val, hx⟩ ⟨b.val, hb⟩ / 2 -
            Prep.Inner.liExactInnerProb ⟨x.val, hx⟩ ⟨b.val, hb⟩ / 2| *
            ‖(liBranchUnitary (liXoEquiv x) so b si).1‖
          ≤ |pIn ⟨x.val, hx⟩ ⟨b.val, hb⟩ / 2 -
            Prep.Inner.liExactInnerProb ⟨x.val, hx⟩ ⟨b.val, hb⟩ / 2| * 1 :=
            mul_le_mul_of_nonneg_left (liNorm_unitary_le_one _) (abs_nonneg _)
        _ = |pIn ⟨x.val, hx⟩ ⟨b.val, hb⟩ -
            Prep.Inner.liExactInnerProb ⟨x.val, hx⟩ ⟨b.val, hb⟩| / 2 := by
            rw [mul_one, ← sub_div, abs_div, abs_two]
    calc _ ≤ ∑ si : Fin 2, |pIn ⟨x.val, hx⟩ ⟨b.val, hb⟩ -
            Prep.Inner.liExactInnerProb ⟨x.val, hx⟩ ⟨b.val, hb⟩| / 2 :=
          Finset.sum_le_sum fun si _ ↦ hterm si
      _ = _ := by rw [Fin.sum_univ_two]; ring
  · rw [dif_neg hb]
    refine (Finset.sum_eq_zero fun si _ ↦ ?_).le
    rw [liQ_ge58 hQ x hx b hb si]
    unfold liQhat
    rw [dif_neg hb, Complex.ofReal_zero, zero_smul, sub_zero, norm_zero]

/-! ## One-body rows -/

theorem liZTilde_neg_iff (k : Fin 76) : (zTilde k : ℝ) < 0 ↔ oneBodyWeightInt k < 0 := by
  have hl : (0 : ℝ) < (lamOuter : ℝ) := lamOuter_pos
  rw [zTilde_eq_weightInt]
  push_cast
  constructor
  · intro h
    by_contra hw
    have hw' : (0 : ℝ) ≤ (oneBodyWeightInt k : ℝ) := by exact_mod_cast (not_lt.mp hw)
    have : (0 : ℝ) ≤ (oneBodyWeightInt k : ℝ) * (lamOuter : ℝ) / 92416 :=
      div_nonneg (mul_nonneg hw' hl.le) (by norm_num)
    linarith
  · intro hw
    have : (oneBodyWeightInt k : ℝ) < 0 := by exact_mod_cast hw
    exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos this hl) (by norm_num)

theorem liBranch_oneBody (x : Fin (2 ^ 9)) (hx1 : 285 ≤ x.val) (hx2 : x.val < 361) (so : Fin 2)
    (b : Fin (2 ^ 6)) (si : Fin 2) :
    (liBranchUnitary (liXoEquiv x) so b si).1 =
      if si = 1 then
        (if oneBodyWeightInt ⟨x.val - 285, by omega⟩ < 0 then (1 : ℂ) else -1) •
          blockedOrbitalReflection (oneBodyVec ⟨x.val - 285, by omega⟩) so
      else 1 := by
  have hv := liXoEquiv_val_oneBody x hx1 hx2
  have hone : liIsOneBody (liXoEquiv x) = true := by
    unfold liIsOneBody; exact decide_eq_true (by omega)
  have hspin : liSpin (liXoEquiv x) so si = so := by
    unfold liSpin; rw [hone]; simp only [↓reduceIte]
  have hrow : liRowVector (liRowIdx (liXoEquiv x) b) = oneBodyVec ⟨x.val - 285, by omega⟩ := by
    have hidx : (liRowIdx (liXoEquiv x) b).val = (liXoEquiv x).val := by
      unfold liRowIdx
      rw [dif_pos (show (liXoEquiv x).val < 76 by omega)]
    unfold liRowVector
    rw [dif_pos (by rw [hidx]; omega)]
    exact congrArg oneBodyVec (Fin.ext (by rw [hidx, hv]))
  have hneg1 : liNeg1bPadded (liXoEquiv x) =
      decide (oneBodyWeightInt ⟨x.val - 285, by omega⟩ < 0) := by
    unfold liNeg1bPadded
    rw [dif_pos (by omega)]
    unfold liNeg1b
    have hk : (⟨(liXoEquiv x).val, by omega⟩ : Fin 76) = ⟨x.val - 285, by omega⟩ := Fin.ext hv
    rw [hk]
  have hen : liEnabled (liXoEquiv x) b si = decide (si = 1) := by
    unfold liEnabled; rw [hone]; simp only [↓reduceIte]
  have hneg : liNegPhase (liXoEquiv x) b si =
      (decide (si = 1) && !(decide (oneBodyWeightInt ⟨x.val - 285, by omega⟩ < 0))) := by
    unfold liNegPhase; rw [hone, hneg1]; simp only [↓reduceIte]
  dsimp only [liBranchUnitary, liBlockedRowReflection]
  rw [hen, hspin, hrow, hneg]
  fin_cases si
  · simp
  · by_cases hP : oneBodyWeightInt ⟨x.val - 285, by omega⟩ < 0 <;> simp [hP]

/-- One-body rows: the inner half-step operator is the blocked one-body projector. -/
theorem liHalf_oneBody_eq {pIn : Fin 285 → Fin 58 → ℝ}
    {prepMid : Fin (2 ^ 9) → Unitary (2 ^ mMidUB 18)}
    (hQ : Prep.Inner.LiInnerQuant pIn prepMid) (x : Fin (2 ^ 9)) (hx1 : 285 ≤ x.val)
    (hx2 : x.val < 361) (so : Fin 2) :
    (∑ m : Fin (2 ^ mMidUB 18), (Complex.normSq ((prepMid x).1 m 0) : ℂ) •
        (liBranchUnitary (liXoEquiv x) so ((rBLoc 18).extractIndex m)
          ((rSigInLoc 18).extractIndex m)).1) =
      liBlockedOneBodyProjector ⟨x.val - 285, by omega⟩ so := by
  have hF := liSum_smul_fiberwise liSigKey (fun m ↦ Complex.normSq ((prepMid x).1 m 0))
    (fun m ↦ (liBranchUnitary (liXoEquiv x) so ((rBLoc 18).extractIndex m)
      ((rSigInLoc 18).extractIndex m)).1)
    (fun si : Fin 2 ↦ if si = 1 then
        (if oneBodyWeightInt ⟨x.val - 285, by omega⟩ < 0 then (1 : ℂ) else -1) •
          blockedOrbitalReflection (oneBodyVec ⟨x.val - 285, by omega⟩) so
      else 1)
    (fun m ↦ liBranch_oneBody x hx1 hx2 so _ _)
  have hw : ∀ si : Fin 2, (∑ m ∈ Finset.univ.filter (fun m ↦ liSigKey m = si),
      Complex.normSq ((prepMid x).1 m 0)) = 1 / 2 := fun si ↦
    (Finset.sum_congr (Finset.filter_congr fun m _ ↦ Iff.rfl) fun _ _ ↦ rfl).trans (hQ.2.2 x si)
  rw [hF, Fin.sum_univ_two, hw, hw, if_neg (show ¬ ((0 : Fin 2) = 1) by decide),
    if_pos (rfl : (1 : Fin 2) = 1)]
  unfold liBlockedOneBodyProjector oneBodySign
  have hz := liZTilde_neg_iff ⟨x.val - 285, by omega⟩
  by_cases hP : oneBodyWeightInt ⟨x.val - 285, by omega⟩ < 0
  · have hz' : (zTilde ⟨x.val - 285, by omega⟩ : ℝ) < 0 := hz.mpr hP
    simp only [hP, hz', ↓reduceIte]
    push_cast
    module
  · have hz' : ¬ (zTilde ⟨x.val - 285, by omega⟩ : ℝ) < 0 := fun h ↦ hP (hz.mp h)
    simp only [hP, hz', ↓reduceIte]
    push_cast
    module

end QC14.RouteA.Top.Agree
