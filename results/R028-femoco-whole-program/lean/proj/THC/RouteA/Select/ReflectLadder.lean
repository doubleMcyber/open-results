/-
QC14 route A, U7 phase F: the Li orbital reflection ladder.
New statements (not copies of DeepMind declarations); they use the ported plane identities of
`THC.RouteA.Select.ReflectPort`.  Generated from `tpl` (not published) by gen_mods.py; statements
checked against `Spec_frozen.lean` by stmt_diff.py.
-/

module

public import THC.RouteA.Select.ReflectPort
public import THC.RouteA.Select.PlaneCounts
public import THC.RouteA.Select.Angle.RowBridge
public import THC.RouteA.Select.IdealBranch

/-!
# `ReflectLadder`: the 75 forward planes, the middle operation and the 75 backward planes

`posLadder` and `negLadder` are the ideal actions of `planesPosDyn` and `planesNegDyn`.  With
first angles `0` the forward ladder is Engine's `givensCascadeUnitary 76 15`, and
`negLadder * zMid act * posLadder` is `U† Z₀ U = singleSpinReflection (liGivensLeaf k)` on the
active branch and `1` on the inactive branch.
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

/-! ## Definitions -/

/-- Rotation angle of a `14`-bit angle word `k`: `2 π k / 2 ^ 14`. -/
noncomputable def liAngle (k : ℕ) : ℝ := 2 * π * (k : ℝ) / (2 : ℝ) ^ 14

/-- Forward ladder `G 0 * G 1 * ... * G 74` on `76` modes (plane `74` executes first), the ideal
action of `planesPosDyn` for angle arguments `a0`, `a1`. -/
noncomputable def posLadder (a0 a1 : Fin 75 → ℝ) : Unitary (2 ^ 76) :=
  prodFin 75 fun i ↦ (GivensOps.pairAdj 76 i.rev.val (Nat.succ_lt_succ i.rev.isLt)).embedUnitary
    (UnsignedGivens.genGivensPosUnitary (a0 i.rev) (a1 i.rev))

/-- Backward ladder `H 74 * ... * H 1 * H 0` (plane `0` executes first), the ideal action of
`planesNegDyn`. -/
noncomputable def negLadder (a0 a1 : Fin 75 → ℝ) : Unitary (2 ^ 76) :=
  prodFin 75 fun i ↦ (GivensOps.pairAdj 76 i.val (Nat.succ_lt_succ i.isLt)).embedUnitary
    (UnsignedGivens.genGivensNegUnitary (a0 i) (a1 i))

/-- The middle operation on the spin block: `Z_0` on the active branch, `1` on the inactive one. -/
noncomputable def zMid (act : Bool) : Operator (2 ^ 76) :=
  if act then GivensOps.embedPauliZ 76 0 else 1

/-- Angle argument of plane `p` of a `75`-plane chain at control basis state `c`. -/
noncomputable def planeAngle {k_ctrl G' : ℕ} (row : Fin 75 → Fin (G' + 1) → Bool → ℕ)
    (selHot' : QRegister G' k_ctrl) (subIdx : Fin k_ctrl) (qc : ZMod 2) (c : Fin (2 ^ k_ctrl))
    (p : Fin 75) : ℝ :=
  2 * π * (affinePlaneEffK (row p) selHot' subIdx qc c : ℝ) / (2 : ℝ) ^ 14

/-- The Li plane row tables: plane `j` reads the affine low-word row of column `j`. -/
def liPlaneRow (j : Fin 75) (t : Fin 474) (s : Bool) : ℕ := affineRow s j t

/-! ## Products -/

theorem prodFin_succ' {M : Type*} [Monoid M] (k : ℕ) (F : Fin (k + 1) → M) :
    prodFin (k + 1) F = prodFin k (fun i ↦ F i.succ) * F 0 := by
  induction k with
  | zero =>
    show F (Fin.last 0) * 1 = 1 * F 0
    rw [mul_one, one_mul]
    rfl
  | succ k ih =>
    have h1 : prodFin (k + 1 + 1) F =
        F (Fin.last (k + 1)) * prodFin (k + 1) (fun i ↦ F i.castSucc) := rfl
    have h2 : prodFin (k + 1) (fun i : Fin (k + 1) ↦ F i.succ) =
        F (Fin.last k).succ * prodFin k (fun i ↦ F i.castSucc.succ) := rfl
    rw [h1, h2, ih (fun i ↦ F i.castSucc)]
    simp only [Fin.succ_last, Fin.succ_castSucc, Fin.castSucc_zero, mul_assoc]

theorem prodFin_rev_succ {M : Type*} [Monoid M] (E : ℕ → M) (k : ℕ) :
    prodFin (k + 1) (fun i : Fin (k + 1) ↦ E i.rev.val) =
      prodFin k (fun i : Fin k ↦ E i.rev.val) * E k := by
  rw [prodFin_succ']
  congr 1
  · congr 1
    funext i
    congr 1
    rw [Fin.val_rev, Fin.val_rev, Fin.val_succ]
    omega

theorem prodFin_rev_inv {d : ℕ} (k : ℕ) (F : Fin k → Unitary d) :
    (prodFin k fun i ↦ F i.rev)⁻¹ = prodFin k fun i ↦ (F i)⁻¹ := by
  induction k with
  | zero => exact inv_one
  | succ k ih =>
    have h1 : (prodFin (k + 1) fun i ↦ F i.rev) =
        F (Fin.last k).rev * prodFin k (fun i ↦ F (Fin.castSucc i).rev) := rfl
    have h2 : (fun i : Fin k ↦ F (Fin.castSucc i).rev) = fun i ↦ (fun j ↦ F j.succ) i.rev := by
      funext i
      rw [Fin.rev_castSucc]
    rw [h1, _root_.mul_inv_rev, h2, ih (fun j ↦ F j.succ), prodFin_succ', Fin.rev_last]

/-- One adjacent Givens factor of Engine's cascade, as a total function of the plane index. -/
noncomputable def adjFactor (N : ℕ) (φ : ℕ → ℝ) (p : ℕ) : Unitary (2 ^ N) :=
  if h : p + 1 < N then GivensOps.givensAdjUnitary N p h (φ p) else 1

theorem givensCascadePrefix_eq_prodFin (N : ℕ) (φ : ℕ → ℝ) :
    ∀ (k : ℕ) (hk : k < N),
      GivensOps.givensCascadePrefix N φ k hk = prodFin k fun i : Fin k ↦ adjFactor N φ i.rev.val
  | 0, _ => rfl
  | k + 1, hk => by
    rw [prodFin_rev_succ, ← givensCascadePrefix_eq_prodFin N φ k (by omega), adjFactor,
      dif_pos hk]
    rfl

/-! ## Ladder identities -/

theorem negLadder_eq_inv (a0 a1 : Fin 75 → ℝ) : negLadder a0 a1 = (posLadder a0 a1)⁻¹ := by
  rw [posLadder, prodFin_rev_inv 75 (fun j ↦
    (GivensOps.pairAdj 76 j.val (Nat.succ_lt_succ j.isLt)).embedUnitary
      (UnsignedGivens.genGivensPosUnitary (a0 j) (a1 j))), negLadder]
  refine congrArg (prodFin 75) (funext fun i ↦ ?_)
  rw [UnsignedGivens.genGivensNegUnitary_eq_inv, QRegister.embedUnitary_inv]

theorem posLadder_eq_prefix (a1 : Fin 75 → ℝ) :
    posLadder (fun _ ↦ 0) a1 =
      GivensOps.givensCascadePrefix 76 (fun p ↦ if h : p < 75 then a1 ⟨p, h⟩ else 0) 75
        (by norm_num) := by
  rw [givensCascadePrefix_eq_prodFin]
  unfold posLadder
  congr 1
  funext i
  have h1 : i.rev.val + 1 < 76 := by have := i.rev.isLt; omega
  have h2 : i.rev.val < 75 := i.rev.isLt
  rw [adjFactor, dif_pos h1, dif_pos h2, UnsignedGivens.genGivensPosUnitary_zero_left]
  rfl

theorem posLadder_eq_cascade (k : Fin 75 → ℕ) :
    posLadder (fun _ ↦ 0) (fun j ↦ liAngle (k j)) =
      GivensOps.givensCascadeUnitary 76 15
        (fun p ↦ if h : p.val < 75 then (k ⟨p.val, h⟩ : ℤ) else 0) := by
  rw [posLadder_eq_prefix]
  show _ = GivensOps.givensCascadePrefix 76 (GivensOps.givensLeafAngle 76 15 _) 75 (by norm_num)
  congr 1
  funext p
  unfold GivensOps.givensLeafAngle
  by_cases h : p < 75
  · have h' : p < 76 := by omega
    rw [dif_pos h, dif_pos h']
    simp only [Fin.val_mk, dif_pos h, Int.cast_natCast, liAngle]
    ring
  · by_cases h' : p < 76
    · rw [dif_neg h, dif_pos h']
      simp [h]
    · rw [dif_neg h, dif_neg h']

theorem inv_val_mul_val {d : ℕ} (U : Unitary d) : (U⁻¹).1 * U.1 = 1 :=
  congrArg Subtype.val (inv_mul_cancel U)

theorem reflectLadder_conj (act : Bool) (a0 a1 : Fin 75 → ℝ) :
    (negLadder a0 a1).1 * zMid act * (posLadder a0 a1).1 =
      if act then (posLadder a0 a1).1ᴴ * GivensOps.embedPauliZ 76 0 * (posLadder a0 a1).1
      else 1 := by
  rw [negLadder_eq_inv]
  cases act
  · show (posLadder a0 a1)⁻¹.1 * 1 * (posLadder a0 a1).1 = 1
    rw [Matrix.mul_one]
    exact inv_val_mul_val _
  · rfl

theorem reflectLadder (act : Bool) (k : Fin 75 → ℕ) :
    (negLadder (fun _ ↦ 0) (fun j ↦ liAngle (k j))).1 * zMid act *
        (posLadder (fun _ ↦ 0) (fun j ↦ liAngle (k j))).1 =
      if act then singleSpinReflection (liGivensLeaf k) else 1 := by
  rw [reflectLadder_conj]
  cases act
  · simp only [Bool.false_eq_true, if_false]
  · show (posLadder _ _).1ᴴ * GivensOps.embedPauliZ 76 0 * (posLadder _ _).1 =
      singleSpinReflection (liGivensLeaf k)
    rw [posLadder_eq_cascade]
    exact GivensOps.givensCascadeUnitary_conj_pauliZ0 76 15 _

theorem ctrlMuxCatalytic_planesPosDyn_ladder {Var : Type} [Fintype Var] [DecidableEq Var]
    {n k_ctrl G' m : ℕ} [NeZero (2 ^ n)] (v : Var) (row : Fin 75 → Fin (G' + 1) → Bool → ℕ)
    (rSpin : QRegister 76 n) (rCtrl : QRegister k_ctrl n) (hsc : rSpin.DisjointWires rCtrl)
    (selHot' : QRegister G' k_ctrl) (subIdx : Fin k_ctrl) (rCat : QRegister 11 n)
    (rWork : QRegister m n) (hm : 23 ≤ m) (hac : (rSpin.concat rCtrl hsc).DisjointWires rCat)
    (hdisj : ((rSpin.concat rCtrl hsc).concat rCat hac).DisjointWires rWork) :
    OneHotMux.CtrlMuxCatalyticWith (phaseGradientFineLow 11 3) rSpin rCat
      (OneHotMux.disj_sys_cat_of hsc hac) rCtrl (OneHotMux.disj_sysCat_ctrl_of hsc hac) rWork
      (fun c ↦ posLadder (planeAngle row selHot' subIdx 0 c) (planeAngle row selHot' subIdx 1 c))
      (planesPosDyn v row rSpin rCtrl hsc selHot' subIdx rCat rWork hm hac hdisj) := by
  exact ctrlMuxCatalytic_planesPosDyn v row rSpin rCtrl hsc selHot' subIdx rCat rWork hm hac hdisj

theorem ctrlMuxCatalytic_planesNegDyn_ladder {Var : Type} [Fintype Var] [DecidableEq Var]
    {n k_ctrl G' m : ℕ} [NeZero (2 ^ n)] (v : Var) (row : Fin 75 → Fin (G' + 1) → Bool → ℕ)
    (rSpin : QRegister 76 n) (rCtrl : QRegister k_ctrl n) (hsc : rSpin.DisjointWires rCtrl)
    (selHot' : QRegister G' k_ctrl) (subIdx : Fin k_ctrl) (rCat : QRegister 11 n)
    (rWork : QRegister m n) (hm : 23 ≤ m) (hac : (rSpin.concat rCtrl hsc).DisjointWires rCat)
    (hdisj : ((rSpin.concat rCtrl hsc).concat rCat hac).DisjointWires rWork) :
    OneHotMux.CtrlMuxCatalyticWith (phaseGradientFineLow 11 3) rSpin rCat
      (OneHotMux.disj_sys_cat_of hsc hac) rCtrl (OneHotMux.disj_sysCat_ctrl_of hsc hac) rWork
      (fun c ↦ negLadder (planeAngle row selHot' subIdx 0 c) (planeAngle row selHot' subIdx 1 c))
      (planesNegDyn v row rSpin rCtrl hsc selHot' subIdx rCat rWork hm hac hdisj) := by
  exact ctrlMuxCatalytic_planesNegDyn v row rSpin rCtrl hsc selHot' subIdx rCat rWork hm hac hdisj

/-! ## One-hot plane angles -/

theorem extendHot0_single {G' : ℕ} (g : Fin G') :
    extendHot0 (Pi.single g (1 : ZMod 2)) = Pi.single g.succ 1 := by
  funext i
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · show (1 + ∑ x, Pi.single g (1 : ZMod 2) x) = (Pi.single g.succ 1 : Fin (G' + 1) → ZMod 2) 0
    rw [Fintype.sum_pi_single', Pi.single_eq_of_ne (Fin.succ_ne_zero g).symm]
    decide
  · show (Pi.single g (1 : ZMod 2) : Fin G' → ZMod 2) j = (Pi.single g.succ 1 : Fin (G' + 1) → ZMod 2) j.succ
    by_cases h : j = g
    · subst h
      simp
    · rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne (fun e ↦ h (Fin.succ_injective _ e))]

theorem extendHot0_zero {G' : ℕ} :
    extendHot0 (fun _ : Fin G' ↦ (0 : ZMod 2)) = Pi.single 0 1 := by
  funext i
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · show (1 + ∑ _x : Fin G', (0 : ZMod 2)) = (Pi.single 0 1 : Fin (G' + 1) → ZMod 2) 0
    simp
  · show (0 : ZMod 2) = (Pi.single 0 1 : Fin (G' + 1) → ZMod 2) j.succ
    rw [Pi.single_eq_of_ne (Fin.succ_ne_zero j)]

theorem maskBitSum_single {G : ℕ} (t : Fin G) (m : Fin G → Bool) :
    UnsignedGivens.maskBitSum (Pi.single t (1 : ZMod 2)) m = if m t then 1 else 0 := by
  unfold UnsignedGivens.maskBitSum
  rw [Finset.sum_eq_single t]
  · simp
  · intro g _ hg
    rw [Pi.single_eq_of_ne hg]
    simp
  · intro h
    exact absurd (Finset.mem_univ t) h

theorem bitFormula_single0 {G : ℕ} (t : Fin G) (b0 b1 : Fin G → Bool) :
    UnsignedGivens.bilinearBitFormula 0 0 (Pi.single t (1 : ZMod 2)) b0 b1 = 0 := by
  unfold UnsignedGivens.bilinearBitFormula
  simp only [maskBitSum_single]
  cases b0 t <;> cases b1 t <;> decide

theorem bitFormula_single1 {G : ℕ} (t : Fin G) (s : Bool) (b0 b1 : Fin G → Bool) :
    UnsignedGivens.bilinearBitFormula (1 + (if s then 1 else 0)) (if s then 1 else 0)
        (Pi.single t (1 : ZMod 2)) b0 b1 =
      if (if s then b1 t else b0 t) then 1 else 0 := by
  unfold UnsignedGivens.bilinearBitFormula
  simp only [maskBitSum_single]
  cases s <;> cases b0 t <;> cases b1 t <;> decide

theorem bitSeqVal_zero (B : ℕ) : UnsignedGivens.bitSeqVal (fun _ : Fin B ↦ (0 : ZMod 2)) = 0 :=
  congrArg Fin.val (basisBits_symm_zero B)

theorem natBit_cast (x j : ℕ) :
    (if decide (x / 2 ^ j % 2 = 1) then (1 : ZMod 2) else 0) = ((x / 2 ^ j % 2 : ℕ) : ZMod 2) := by
  rcases Nat.mod_two_eq_zero_or_one (x / 2 ^ j) with h | h <;> rw [h] <;> simp

theorem div_pow_mod_two_of_mod (x B j : ℕ) (hj : j < B) :
    x % 2 ^ B / 2 ^ j % 2 = x / 2 ^ j % 2 := by
  rw [← Nat.toNat_testBit, ← Nat.toNat_testBit, Nat.testBit_mod_two_pow]
  simp [hj]

theorem bitSeqVal_bits (B x : ℕ) :
    UnsignedGivens.bitSeqVal (fun j : Fin B ↦ ((x / 2 ^ j.val % 2 : ℕ) : ZMod 2)) = x % 2 ^ B := by
  have hlt : x % 2 ^ B < 2 ^ B := Nat.mod_lt _ (by positivity)
  have h : (basisBits B).symm (fun j : Fin B ↦ ((x / 2 ^ j.val % 2 : ℕ) : ZMod 2)) =
      ⟨x % 2 ^ B, hlt⟩ := by
    rw [Equiv.symm_apply_eq]
    funext j
    rw [basisBits_eq_div_mod]
    exact congrArg (fun y : ℕ ↦ (y : ZMod 2)) (div_pow_mod_two_of_mod x B j.val j.isLt).symm
  unfold UnsignedGivens.bitSeqVal
  rw [h]

theorem rowBit_select {G : ℕ} (row : Fin G → Bool → ℕ) (t : Fin G) (s : Bool) (j : ℕ) :
    (if (if s then UnsignedGivens.rowBitMask row true j t
        else UnsignedGivens.rowBitMask row false j t) then (1 : ZMod 2) else 0) =
      ((row t s / 2 ^ j % 2 : ℕ) : ZMod 2) := by
  cases s <;> exact natBit_cast _ _

theorem affinePlaneEffK_oneHot {k_ctrl G' : ℕ} (row : Fin (G' + 1) → Bool → ℕ)
    (selHot' : QRegister G' k_ctrl) (subIdx : Fin k_ctrl) (c : Fin (2 ^ k_ctrl))
    (t : Fin (G' + 1)) (s : Bool)
    (hhot : extendHot0 (UnsignedGivens.ctrlHotBits selHot' c) = Pi.single t 1)
    (hsub : basisBits k_ctrl c subIdx = if s then 1 else 0) :
    affinePlaneEffK row selHot' subIdx 0 c = 0 ∧
      affinePlaneEffK row selHot' subIdx 1 c = row t s % 2 ^ 13 := by
  simp only [affinePlaneEffK, hhot, hsub, UnsignedGivens.bilinearRowLo,
    UnsignedGivens.bilinearRowBit, zero_mul, one_mul, bitFormula_single0, bitFormula_single1,
    rowBit_select]
  refine ⟨?_, ?_⟩
  · simp [bitSeqVal_zero]
  · rw [bitSeqVal_bits, ZMod.val_natCast, ZMod.val_natCast, Nat.mod_mod, Nat.mod_mod]
    have e : row t s % 2 ^ 11 + 2 ^ 11 * (row t s / 2 ^ 11 % 2) +
        2 ^ (11 + 1) * (row t s / 2 ^ 12 % 2) = row t s % 2 ^ 13 := by
      norm_num
      omega
    exact e

theorem liPlaneAngle_oneHot {k_ctrl : ℕ} (selHot' : QRegister 473 k_ctrl) (subIdx : Fin k_ctrl)
    (c : Fin (2 ^ k_ctrl)) (g : Fin 473) (s : Bool)
    (hhot : UnsignedGivens.ctrlHotBits selHot' c = Pi.single g 1)
    (hsub : basisBits k_ctrl c subIdx = if s then 1 else 0) :
    planeAngle liPlaneRow selHot' subIdx 0 c = (fun _ ↦ 0) ∧
      planeAngle liPlaneRow selHot' subIdx 1 c = fun j ↦ liAngle (lowWord g s j) := by
  have hhot' : extendHot0 (UnsignedGivens.ctrlHotBits selHot' c) = Pi.single g.succ 1 := by
    rw [hhot, extendHot0_single]
  refine ⟨?_, ?_⟩
  · funext p
    unfold planeAngle
    rw [(affinePlaneEffK_oneHot (liPlaneRow p) selHot' subIdx c g.succ s hhot' hsub).1]
    simp
  · funext p
    unfold planeAngle liAngle
    rw [(affinePlaneEffK_oneHot (liPlaneRow p) selHot' subIdx c g.succ s hhot' hsub).2]
    have hrow : liPlaneRow p g.succ s = lowWord g s p := (affine_tail g s p 0).1
    have hlt : lowWord g s p < 2 ^ 13 := by
      rw [(selected_correct g s p).2.1]
      exact Nat.mod_lt _ (by norm_num)
    rw [hrow, Nat.mod_eq_of_lt hlt]

end QC14.RouteA.Select.Reflect

end
