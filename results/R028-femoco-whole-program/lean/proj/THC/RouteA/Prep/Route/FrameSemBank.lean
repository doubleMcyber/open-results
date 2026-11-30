/-
QC14 route A, unit U5 phase D. Original work for the Li outer PREPARE.
-/
module

public import THC.RouteA.Prep.Route.FrameSem

/-!
# Li outer PREPARE, phase D: bank loads in family form (QC14 route A, unit U5)

A computable mirror `dwCode` of the controlled range swap `cswapRangeBits`, proved equal on basis
states that pass the `dWExpandDet1` precondition check `dwOk`, and the generic family lemmas for
`dWExpandDet1`, `liTreeDyn` and `liBankDyn`, by induction over the level list.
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
open _root_.Function (update update_of_ne update_self update_eq_self)

local instance (priority := 1000000) instNeZeroTwoPowRouteFrameSemBank (k : ℕ) :
    NeZero (2 ^ k) :=
  ⟨(Nat.two_pow_pos k).ne'⟩

open Solution.SelectSwapQROM (bitSign)

/-- Per-code precondition of one split level (`InvWSplitDet`). -/
def dwOk {n : ℕ} (L : WLevel n) (x : ℕ) : Bool :=
  !x.testBit L.qEnc.val && decide (∀ i : Fin L.R, x.testBit (L.w1 i).val = false) &&
    decide (∃ i : Fin L.R, x.testBit (L.w0 i).val = true ∧
      ∀ j : Fin L.R, j ≠ i → x.testBit (L.w0 j).val = false)

/-- `dWExpandDet1` on codes: if the control is set, move the single set `w0` bit to `w1`. -/
def dwCode {n : ℕ} (L : WLevel n) (x : ℕ) : ℕ :=
  if x.testBit L.ctrl.val then
    match (List.finRange L.R).find? (fun i ↦ x.testBit (L.w0 i).val) with
    | some i => x ^^^ 2 ^ (L.w0 i).val ^^^ 2 ^ (L.w1 i).val
    | none => x
  else x

theorem dwOk_spec {n : ℕ} (L : WLevel n) (x : ℕ) (h : dwOk L x = true) :
    x.testBit L.qEnc.val = false ∧ (∀ i : Fin L.R, x.testBit (L.w1 i).val = false) ∧
      ∃ i : Fin L.R, x.testBit (L.w0 i).val = true ∧
        ∀ j : Fin L.R, j ≠ i → x.testBit (L.w0 j).val = false := by
  simp only [dwOk, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

theorem toBA_dwCode {n : ℕ} (L : WLevel n) (x : ℕ) (h : dwOk L x = true) :
    (toBA (dwCode L x) : BitAssignment n) =
      cswapRangeBits L.R L.ctrl L.w0 L.w1 (toBA x) := by
  obtain ⟨_, h1, i0, hi0, huniq⟩ := dwOk_spec L x h
  have hd := L.valid.toWPairDisj
  have hfind : (List.finRange L.R).find? (fun i ↦ x.testBit (L.w0 i).val) = some i0 := by
    cases hf : (List.finRange L.R).find? (fun i ↦ x.testBit (L.w0 i).val) with
    | none =>
      exact absurd (List.find?_eq_none.1 hf i0 (List.mem_finRange i0)) (by simp [hi0])
    | some j =>
      have hj := List.find?_some hf
      by_contra hne
      have := huniq j (fun e ↦ hne (by rw [e]))
      simp [this] at hj
  unfold dwCode
  by_cases hc : x.testBit L.ctrl.val
  · have hc' : (toBA x : BitAssignment n) L.ctrl = 1 := by simp [toBA, hc]
    rw [if_pos hc, hfind]
    simp only
    rw [toBA_xor_two_pow, toBA_xor_two_pow]
    funext w
    by_cases h0 : ∃ i, w = L.w0 i
    · obtain ⟨i, rfl⟩ := h0
      rw [cswapRangeBits_w0 hd, if_pos hc', update_of_ne (hd.w01_ne i i0)]
      by_cases hi : i = i0
      · subst hi
        rw [update_self]
        simp only [toBA_apply, hi0, h1]
        decide
      · rw [update_of_ne (fun e ↦ hi (hd.w0_inj e))]
        simp only [toBA_apply, huniq i hi, h1]
    · by_cases h1' : ∃ i, w = L.w1 i
      · obtain ⟨i, rfl⟩ := h1'
        rw [cswapRangeBits_w1 hd, if_pos hc']
        by_cases hi : i = i0
        · subst hi
          rw [update_self, update_of_ne (fun e ↦ hd.w01_ne i i e.symm)]
          simp only [toBA_apply, hi0, h1]
          decide
        · rw [update_of_ne (fun e ↦ hi (hd.w1_inj e)),
            update_of_ne (fun e ↦ hd.w01_ne i0 i e.symm)]
          simp only [toBA_apply, huniq i hi, h1]
      · have hw0 : ∀ i, w ≠ L.w0 i := fun i e ↦ h0 ⟨i, e⟩
        have hw1 : ∀ i, w ≠ L.w1 i := fun i e ↦ h1' ⟨i, e⟩
        rw [cswapRangeBits_other _ hw0 hw1, update_of_ne (hw1 i0), update_of_ne (hw0 i0)]
  · have hc' : (toBA x : BitAssignment n) L.ctrl ≠ 1 := by simp [toBA, hc]
    rw [if_neg hc]
    unfold cswapRangeBits
    rw [if_neg hc']

section Bank
variable {Var : Type} [Fintype Var] [DecidableEq Var] {n K : ℕ} {v : Var}

/-- Family form of one split level. -/
theorem FamTR.dWExpandDet1 (L : WLevel n) (cc : Fin K → ℕ) (hok : ∀ y, dwOk L (cc y) = true) :
    FamTR v cc (fun y ↦ dwCode L (cc y)) (fun _ ↦ 0)
      (dWExpandDet1 v L.R L.ctrl L.w0 L.w1 L.qEnc L.valid) := by
  have hmir : ∀ y, (toBA (dwCode L (cc y)) : BitAssignment n) =
      cswapRangeBits L.R L.ctrl L.w0 L.w1 (toBA (cc y)) := fun y ↦ toBA_dwCode L (cc y) (hok y)
  have hinv := cswapRangeBits_involutive L.valid.toWPairDisj
  have hInv : ∀ β : BitAssignment n, famPred cc β = true →
      InvWSplitDet L.R L.w0 L.w1 L.qEnc β := by
    intro β hβ
    obtain ⟨y, rfl⟩ := (famPred_iff cc β).1 hβ
    obtain ⟨hq, h1, i0, hi0, huniq⟩ := dwOk_spec L (cc y) (hok y)
    refine ⟨by simp [toBA, hq], fun i ↦ by simp [toBA, h1 i], i0, by simp [toBA, hi0],
      fun i hi ↦ by simp [toBA, huniq i hi]⟩
  have hB := dWExpandDet1_bijectiveTransRealizes v L.R L.ctrl L.w0 L.w1 L.qEnc L.valid
    (famPred cc) hInv
  refine ⟨_, TransRealizes.congr_pred rfl ?_ hB, fun y ↦ ?_⟩
  · funext γ
    change famPred cc (cswapRangeBits L.R L.ctrl L.w0 L.w1 γ) = famPred _ γ
    apply Bool.eq_iff_iff.2
    rw [famPred_iff, famPred_iff]
    constructor
    · rintro ⟨y, hy⟩
      exact ⟨y, by rw [hmir y, hy, hinv γ]⟩
    · rintro ⟨y, hy⟩
      exact ⟨y, by rw [← hy, hmir y, hinv]⟩
  · rw [BijectiveBitMap.toUnitary_mulVec_ket, bitSign_zero', one_smul]
    change SelectSwapQROM.ket (cswapRangeBits L.R L.ctrl L.w0 L.w1 (toBA (cc y))) = _
    rw [hmir y]

/-- `liTreeDyn` on codes. -/
def treeCode {n : ℕ} : List (LiTreeStep n) → ℕ → ℕ
  | [], x => x
  | s :: ss, x => treeCode ss (dwCode s.lev (cnotsCode s.fix x))

/-- Per-code checks of `liTreeDyn`. -/
def treeOk {n : ℕ} : List (LiTreeStep n) → ℕ → Bool
  | [], _ => true
  | s :: ss, x => dwOk s.lev (cnotsCode s.fix x) && treeOk ss (dwCode s.lev (cnotsCode s.fix x))

theorem FamTR.liTreeDyn (ss : List (LiTreeStep n)) (cc : Fin K → ℕ)
    (hok : ∀ y, treeOk ss (cc y) = true) :
    FamTR v cc (fun y ↦ treeCode ss (cc y)) (fun _ ↦ 0) (liTreeDyn v ss) := by
  induction ss generalizing cc with
  | nil => exact FamTR.identity cc
  | cons s ss ih =>
    have hok1 : ∀ y, dwOk s.lev (cnotsCode s.fix (cc y)) = true :=
      fun y ↦ by have := hok y; simp only [treeOk, Bool.and_eq_true] at this; exact this.1
    have hok2 : ∀ y, treeOk ss (dwCode s.lev (cnotsCode s.fix (cc y))) = true :=
      fun y ↦ by have := hok y; simp only [treeOk, Bool.and_eq_true] at this; exact this.2
    refine ((FamTR.liCnots cc s.fix).seq
      ((FamTR.dWExpandDet1 s.lev _ hok1).seq (ih _ hok2))).congr
      (fun y ↦ rfl) (fun _ ↦ by simp)

/-- `liBankDyn` on codes. -/
def bankCode {n : ℕ} (top r0 r1 : Wire n) (ss : List (LiTreeStep n))
    (fin : List (Wire n × Wire n)) (x : ℕ) : ℕ :=
  cnotsCode fin (treeCode ss (cnotsCode [(top, r1), (top, r0)] x ^^^ 2 ^ r0.val))

/-- Per-code checks of `liBankDyn`. -/
def bankOk {n : ℕ} (top r0 r1 : Wire n) (ss : List (LiTreeStep n)) (x : ℕ) : Bool :=
  treeOk ss (cnotsCode [(top, r1), (top, r0)] x ^^^ 2 ^ r0.val)

/-- Generic bank load: `liBankDyn` transports any family passing the level checks along
`bankCode`, with no phase. -/
theorem FamTR.liBankDyn (top r0 r1 : Wire n) (ss : List (LiTreeStep n))
    (fin : List (Wire n × Wire n)) (cc : Fin K → ℕ)
    (hok : ∀ y, bankOk top r0 r1 ss (cc y) = true) :
    FamTR v cc (fun y ↦ bankCode top r0 r1 ss fin (cc y)) (fun _ ↦ 0)
      (liBankDyn v top r0 r1 ss fin) := by
  have hfirst : FamTR v cc (fun y ↦ cnotsCode [(top, r1), (top, r0)] (cc y) ^^^ 2 ^ r0.val)
      (fun _ ↦ 0)
      (.circuit (QC14.RouteA.Prep.Route.liCnots [(top, r1), (top, r0)] ;;ᶜ Circuit.X r0) : DynamicCircuit Var n) := by
    refine FamTR.circuit0 _ ?_ fun y ↦ ?_
    · rw [Circuit.count_seq, liCnots_count_toff]; rfl
    · rw [eval_seq_mv, ket_liCnots, ket_X_code]
  refine (hfirst.seq ((FamTR.liTreeDyn ss _ hok).seq (FamTR.liCnots _ fin))).congr
    (fun y ↦ rfl) (fun _ ↦ by simp)

end Bank

end QC14.RouteA.Prep.Route
