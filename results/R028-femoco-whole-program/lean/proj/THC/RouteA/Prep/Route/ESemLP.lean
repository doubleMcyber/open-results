/-
QC14 route A, unit U5 phase E. Original work for the Li outer PREPARE.
-/
module

public import THC.RouteA.Prep.Route.ESemX

/-!
# Li outer PREPARE, phase E: a leaf phase plane is a pure phase on codes

`liELeafPlaneDyn v t low` loads the paired bit into the clean target `t`, sweeps the affine wires
into `t`, applies `CZ(t, low)`, sweeps again and erases `t`. On a code with clear `t` it returns
the code and applies the Lempel sign plus `(paired bit XOR affine parity) AND low`.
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

local instance (priority := 1000000) instNeZeroTwoPowRouteESemLP (k : ℕ) :
    NeZero (2 ^ k) :=
  ⟨(Nat.two_pow_pos k).ne'⟩

open Solution.SelectSwapQROM (czCircuit bitSign)
open Solution.XMeasCircuit (xMeasUnloadWireDyn)

/-! ## Codes -/

theorem tb_xor_pow_ne {x t w : ℕ} (h : w ≠ t) : (x ^^^ 2 ^ t).testBit w = x.testBit w := by
  rw [Nat.testBit_xor, Nat.testBit_two_pow, decide_eq_false (Ne.symm h), Bool.xor_false]

theorem tb_xor_pow_self (x t : ℕ) : (x ^^^ 2 ^ t).testBit t = !x.testBit t := by
  rw [Nat.testBit_xor, Nat.testBit_two_pow, decide_eq_true rfl, Bool.xor_true]

theorem xor_pow_pow (x t : ℕ) : x ^^^ 2 ^ t ^^^ 2 ^ t = x := by
  rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]

/-- Affine parity of the wires other than `t` on a code. -/
def lpLin {n : ℕ} (t : Wire n) (aff : List (Wire n)) (x : ℕ) : Bool :=
  evLin (fun w : Wire n ↦ decide (w ≠ t) && x.testBit w.val) aff

theorem lpLin_xor_t {n : ℕ} (t : Wire n) (aff : List (Wire n)) (x : ℕ) :
    lpLin t aff (x ^^^ 2 ^ t.val) = lpLin t aff x := by
  unfold lpLin
  refine evLin_congr aff fun w _ ↦ ?_
  by_cases h : w = t
  · simp [h]
  · rw [tb_xor_pow_ne (fun e ↦ h (Fin.ext e))]

/-- A CNOT sweep into `t` flips `t` by the affine parity. -/
theorem cnotsCode_to_t {n : ℕ} (t : Wire n) :
    ∀ (aff : List (Wire n)) (x : ℕ), cnotsCode (aff.map fun w ↦ (w, t)) x =
      if lpLin t aff x then x ^^^ 2 ^ t.val else x
  | [], x => by simp [cnotsCode, lpLin, evLin]
  | w :: aff, x => by
    simp only [List.map_cons, cnotsCode]
    by_cases h : w = t
    · rw [if_pos h, cnotsCode_to_t t aff x]
      simp [lpLin, evLin, h]
    · rw [if_neg h, cnotsCode_to_t t aff]
      have hl : lpLin t (w :: aff) x = xor (x.testBit w.val) (lpLin t aff x) := by
        simp [lpLin, evLin, h]
      rw [hl]
      unfold cnotCode
      cases hw : x.testBit w.val <;> cases hl2 : lpLin t aff x <;>
        simp [hl2, lpLin_xor_t, xor_pow_pow]

/-- Load code of a plane: set `t` when the paired bit is set. -/
def lpLoad {n : ℕ} (t : Wire n) (ps : List (AffPair (CtrlWire n t))) (x : ℕ) : ℕ :=
  if planeBit t ps x then x ^^^ 2 ^ t.val else x

theorem pairsNd_ne {n : ℕ} (t : Wire n) (ps : List (AffPair (CtrlWire n t))) :
    pairsNd (fun w ↦ decide (w ≠ t.val)) ps = true := by
  unfold pairsNd
  refine List.all_eq_true.2 fun p _ ↦ ?_
  simp only [linNd, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
  exact ⟨fun c _ e ↦ c.2 (Fin.ext e), fun c _ e ↦ c.2 (Fin.ext e)⟩

theorem planeBit_xor_t {n : ℕ} (t : Wire n) (ps : List (AffPair (CtrlWire n t))) (x : ℕ) :
    planeBit t ps (x ^^^ 2 ^ t.val) = planeBit t ps x := by
  have he : ENd (fun w ↦ decide (w ≠ t.val)) (2 ^ t.val) := fun w hw ↦ by
    rw [Nat.testBit_two_pow]
    exact decide_eq_false fun h ↦ (of_decide_eq_true hw) h.symm
  exact planeBit_xe he (pairsNd_ne t ps)

theorem ket_hGadLempelC_code {n : ℕ} (t : Wire n) (ps : List (AffPair (CtrlWire n t))) (x : ℕ)
    (ht : x.testBit t.val = false) :
    (hGadLempelC t ps).eval.1.mulVec (SelectSwapQROM.ket (toBA x)) =
      bitSign (b2z (hGadLempelSign t ps (toBA x))) • SelectSwapQROM.ket (toBA (lpLoad t ps x)) := by
  have ht0 : (toBA x : BitAssignment n) t = 0 := (toBA_eq_zero x t).2 ht
  have h := ket_hGadLempelC t ps (toBA x) ht0
  rw [planeBit_eq] at h
  refine h.trans ?_
  congr 2
  unfold lpLoad
  cases planeBit t ps x
  · rw [if_neg Bool.false_ne_true, b2z_false, update_zero_of_eq _ t ht0]
  · rw [if_pos rfl, toBA_xor_two_pow, ht0, zero_add, b2z_true]

theorem planeBit_lpLoad {n : ℕ} (t : Wire n) (ps : List (AffPair (CtrlWire n t))) (x : ℕ) :
    planeBit t ps (lpLoad t ps x) = planeBit t ps x := by
  unfold lpLoad
  split_ifs
  · exact planeBit_xor_t t ps x
  · rfl

/-- Two equal CNOT sweeps into `t` cancel. -/
theorem lp_cnots2 {n : ℕ} (t : Wire n) (aff : List (Wire n)) (x1 : ℕ) :
    (if lpLin t aff (if lpLin t aff x1 then x1 ^^^ 2 ^ t.val else x1) then
      (if lpLin t aff x1 then x1 ^^^ 2 ^ t.val else x1) ^^^ 2 ^ t.val
      else (if lpLin t aff x1 then x1 ^^^ 2 ^ t.val else x1)) = x1 := by
  cases h : lpLin t aff x1 <;> simp [h, lpLin_xor_t, xor_pow_pow]

/-- The CZ phase between the sweeps. -/
theorem lp_mid_phase {n : ℕ} (t low : Wire n) (htl : t ≠ low) (aff : List (Wire n)) (x1 : ℕ) :
    (toBA (if lpLin t aff x1 then x1 ^^^ 2 ^ t.val else x1) : BitAssignment n) t *
      (toBA (if lpLin t aff x1 then x1 ^^^ 2 ^ t.val else x1) : BitAssignment n) low =
      b2z (xor (x1.testBit t.val) (lpLin t aff x1) && x1.testBit low.val) := by
  have hne : low.val ≠ t.val := fun e ↦ htl (Fin.ext e).symm
  rw [toBA_apply, toBA_apply, b2z_and]
  cases h : lpLin t aff x1 <;> simp [b2z, tb_xor_pow_self, tb_xor_pow_ne hne]

/-- Phase of one leaf plane on a code with clear target. -/
def lpTerm {n : ℕ} (t low : Wire n) (ps : List (AffPair (CtrlWire n t))) (aff : List (Wire n))
    (x : ℕ) : Bool :=
  xor (planeBit t ps x) (lpLin t aff x) && x.testBit low.val

section Planes
variable {Var : Type} [Fintype Var] [DecidableEq Var] {n K : ℕ} {v : Var}

theorem lp_mid_count (t low : Wire n) (htl : t ≠ low) (aff : List (Wire n)) :
    (liECnots (aff.map fun w ↦ (w, t)) ;;ᶜ czCircuit t low htl ;;ᶜ
      liECnots (aff.map fun w ↦ (w, t))).count .TOFF = 0 := by
  simp only [Circuit.count_seq, liECnots_count_toff,
    Solution.SelectSwapQROM.count_czCircuit_toff, Nat.add_zero]

/-- Generic family lemma for one leaf plane: identity on codes, phase Lempel sign plus `lpTerm`. -/
theorem FamTR.liELeafPlane (t low : Wire n) (htl : t ≠ low) (ps : List (AffPair (CtrlWire n t)))
    (aff : List (Wire n)) (cc : Fin K → ℕ) (hok : ∀ y, (cc y).testBit t.val = false) :
    FamTR v cc cc (fun y ↦ b2z (hGadLempelSign t ps (toBA (cc y))) +
        b2z (lpTerm t low ps aff (cc y)))
      (liELeafPlaneDyn v t low htl ps aff) := by
  have hlow0 : low.val ≠ t.val := fun e ↦ htl (Fin.ext e).symm
  have hload : FamTR v cc (fun y ↦ lpLoad t ps (cc y))
      (fun y ↦ b2z (hGadLempelSign t ps (toBA (cc y))))
      (.circuit (hGadLempelC t ps) : DynamicCircuit Var n) :=
    FamTR.circuit _ (count_hGadLempelC_toff t ps) fun y ↦ ket_hGadLempelC_code t ps (cc y) (hok y)
  have hlt : ∀ y, (lpLoad t ps (cc y)).testBit t.val = planeBit t ps (cc y) := fun y ↦ by
    unfold lpLoad
    cases hb : planeBit t ps (cc y)
    · rw [if_neg Bool.false_ne_true]; exact hok y
    · rw [if_pos rfl, tb_xor_pow_self, hok y, Bool.not_false]
  have hll : ∀ y, lpLin t aff (lpLoad t ps (cc y)) = lpLin t aff (cc y) := fun y ↦ by
    unfold lpLoad
    split_ifs
    · exact lpLin_xor_t t aff _
    · rfl
  have hlow : ∀ y, (lpLoad t ps (cc y)).testBit low.val = (cc y).testBit low.val := fun y ↦ by
    unfold lpLoad
    split_ifs
    · exact tb_xor_pow_ne hlow0
    · rfl
  have hmid : FamTR v (fun y ↦ lpLoad t ps (cc y)) (fun y ↦ lpLoad t ps (cc y))
      (fun y ↦ b2z (lpTerm t low ps aff (cc y)))
      (.circuit (liECnots (aff.map fun w ↦ (w, t)) ;;ᶜ czCircuit t low htl ;;ᶜ
        liECnots (aff.map fun w ↦ (w, t))) : DynamicCircuit Var n) := by
    refine FamTR.circuit _ (lp_mid_count t low htl aff) fun y ↦ ?_
    simp only [eval_seq_mv, liECnots_eq, ket_liCnots, Solution.SelectSwapQROM.ket_czCircuit,
      mulVec_smul, cnotsCode_to_t, lp_cnots2]
    rw [lp_mid_phase t low htl aff, hlt y, hll y, hlow y]
    rfl
  have herase := FamTR.ofErase (K := K) v t (pairsBitFn t ps) (pairsBitFn_update t ps)
    (xMeasUnloadWireDyn v t (.circuit (andPairsC t ps))) (fun y ↦ lpLoad t ps (cc y))
    (by rw [XMeasCircuit.count_xMeasUnloadWireDyn_toff]; simp)
    (fun Θ _ σ val ↦ XMeasCircuit.wp_xMeasUnloadWireDyn_update_self v t _ Θ σ val)
    (fun Θ hΘ ↦ restrict_wp_xorWire_xMeasUnload_andPairs v t ps {t}
      (Finset.mem_singleton_self t) Θ hΘ)
    (fun y ↦ by
      rw [pairsBitFn, planeBit_eq, planeBit_lpLoad, toBA_apply, hlt y]
      cases planeBit t ps (cc y) <;> rfl)
  refine (hload.seq (hmid.seq herase)).congr (fun y ↦ ?_) (fun y ↦ by simp)
  unfold lpLoad clearCode
  split_ifs with h1 h2 h2
  · exact xor_pow_pow _ _
  · simp [tb_xor_pow_self, hok y] at h2
  · simp [hok y] at h2
  · rfl

/-- Accumulated phase of a leaf-plane list on a code. -/
def lpSign (t d : Wire n) (hd : d ≠ t) (pl : List (LiPlane n)) (x : ℕ) : ZMod 2 :=
  (pl.map fun p ↦ b2z (hGadLempelSign t (liEPairs t d hd p.2.1) (toBA x)) +
    b2z (lpTerm t p.1 (liEPairs t d hd p.2.1) p.2.2 x)).sum

/-- Generic family lemma for a leaf-plane list without planes on `t`. -/
theorem FamTR.liELeafPlanes (t d : Wire n) (hd : d ≠ t) (pl : List (LiPlane n))
    (hne : ∀ p ∈ pl, t ≠ p.1) (cc : Fin K → ℕ) (hok : ∀ y, (cc y).testBit t.val = false) :
    FamTR v cc cc (fun y ↦ lpSign t d hd pl (cc y)) (liELeafPlanesDyn v t d hd pl) := by
  induction pl with
  | nil => exact (FamTR.identity cc).congr (fun _ ↦ rfl) (fun _ ↦ by simp [lpSign])
  | cons p ps ih =>
    have h1 : t ≠ p.1 := hne p List.mem_cons_self
    simp only [liELeafPlanesDyn]
    rw [dif_neg h1]
    exact ((FamTR.liELeafPlane t p.1 h1 _ p.2.2 cc hok).seq
      (ih fun q hq ↦ hne q (List.mem_cons_of_mem p hq))).congr (fun _ ↦ rfl)
      (fun y ↦ by simp [lpSign])

end Planes

end QC14.RouteA.Prep.Route
