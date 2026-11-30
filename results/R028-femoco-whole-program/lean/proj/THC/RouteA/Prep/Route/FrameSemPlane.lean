/-
QC14 route A, unit U5 phase D. Original work for the Li outer PREPARE.
-/
module

public import THC.RouteA.Prep.Route.FrameSem

/-!
# Li outer PREPARE, phase D: Lempel planes and CZ tables in family form (QC14 route A, unit U5)

Generic family lemmas for one table plane (`hLoadXorC`, the affine CNOT sweep and the measured
erase of the target with the `andPairsC` fixup, via `restrict_wp_xorWire_xMeasUnload_andPairs`),
for the plane list `liPlanesDyn` by induction, and for `czTableC` as a pure phase.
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

local instance (priority := 1000000) instNeZeroTwoPowRouteFrameSemPlane (k : ℕ) :
    NeZero (2 ^ k) :=
  ⟨(Nat.two_pow_pos k).ne'⟩

open Solution.SelectSwapQROM (bitSign)
open Solution.XMeasCircuit (xMeasUnloadWireDyn)

theorem z2b_toBA {n : ℕ} (x : ℕ) (w : Wire n) :
    z2b ((toBA x : BitAssignment n) w) = x.testBit w.val := z2b_b2z _

theorem toBA_eq_b2z {n : ℕ} (x : ℕ) (w : Wire n) :
    (toBA x : BitAssignment n) w = b2z (x.testBit w.val) := rfl

/-- The paired bit of a plane on a code. -/
def planeBit {n : ℕ} (t : Wire n) (ps : List (AffPair (CtrlWire n t))) (x : ℕ) : Bool :=
  xorPairs (fun c ↦ x.testBit c.1.val) ps

theorem planeBit_eq {n : ℕ} (t : Wire n) (ps : List (AffPair (CtrlWire n t))) (x : ℕ) :
    xorPairs (fun c ↦ z2b ((toBA x : BitAssignment n) c.1)) ps = planeBit t ps x := by
  unfold planeBit
  congr 1
  funext c
  exact z2b_toBA x c.1

/-- `hLoadXorC` on codes with a clear target: set the target and flip `out` by the paired bit. -/
def loadXorCode (t out : ℕ) (b : Bool) (x : ℕ) : ℕ := if b then x ^^^ 2 ^ t ^^^ 2 ^ out else x

theorem update_zero_of_eq {n : ℕ} (β : BitAssignment n) (t : Wire n) (h : β t = 0) :
    update β t 0 = β := by
  rw [← h, update_eq_self]

theorem ket_hLoadXorC_code {n : ℕ} (t out : Wire n) (hto : t ≠ out)
    (ps : List (AffPair (CtrlWire n t))) (x : ℕ) (ht : x.testBit t.val = false) :
    (hLoadXorC t out hto ps).eval.1.mulVec (SelectSwapQROM.ket (toBA x)) =
      bitSign (b2z (hGadLempelSign t ps (toBA x))) •
        SelectSwapQROM.ket (toBA (loadXorCode t.val out.val (planeBit t ps x) x)) := by
  have ht0 : (toBA x : BitAssignment n) t = 0 := (toBA_eq_zero x t).2 ht
  have h := ket_hLoadXorC t out hto ps (toBA x) ht0
  rw [planeBit_eq] at h
  refine h.trans ?_
  congr 2
  unfold loadXorCode
  cases planeBit t ps x
  · rw [if_neg Bool.false_ne_true, b2z_false, add_zero, update_zero_of_eq _ t ht0,
      update_eq_self]
  · rw [if_pos rfl, toBA_xor_two_pow, toBA_xor_two_pow, update_of_ne hto.symm, ht0, zero_add,
      b2z_true]

/-- One plane on codes. -/
def planeCode {n : ℕ} (t out : Wire n) (ps : List (AffPair (CtrlWire n t))) (aff : List (Wire n))
    (x : ℕ) : ℕ :=
  clearCode t.val (cnotsCode (aff.map fun w ↦ (w, out))
    (loadXorCode t.val out.val (planeBit t ps x) x))

/-- Per-code checks of one plane: clear target before, target equals the paired bit before the
erase. -/
def planeOk {n : ℕ} (t out : Wire n) (ps : List (AffPair (CtrlWire n t))) (aff : List (Wire n))
    (x : ℕ) : Bool :=
  !x.testBit t.val &&
    (let x2 := cnotsCode (aff.map fun w ↦ (w, out)) (loadXorCode t.val out.val (planeBit t ps x) x)
     x2.testBit t.val == planeBit t ps x2)

section Planes
variable {Var : Type} [Fintype Var] [DecidableEq Var] {n K : ℕ} {v : Var}

theorem hLoadXorC_count_toff (t out : Wire n) (hto : t ≠ out)
    (ps : List (AffPair (CtrlWire n t))) : (hLoadXorC t out hto ps).count .TOFF = 0 := by
  rw [hLoadXorC, Circuit.count_seq, count_hGadLempelC_toff]; rfl

/-- Generic family lemma for one table plane. -/
theorem FamTR.liPlaneDyn (t out : Wire n) (hto : t ≠ out) (ps : List (AffPair (CtrlWire n t)))
    (aff : List (Wire n)) (cc : Fin K → ℕ) (hok : ∀ y, planeOk t out ps aff (cc y) = true) :
    FamTR v cc (fun y ↦ planeCode t out ps aff (cc y))
      (fun y ↦ b2z (hGadLempelSign t ps (toBA (cc y)))) (liPlaneDyn v t out hto ps aff) := by
  have hok1 : ∀ y, (cc y).testBit t.val = false := fun y ↦ by
    have := hok y; simp only [planeOk, Bool.and_eq_true, Bool.not_eq_true'] at this; exact this.1
  have hok2 : ∀ y, (cnotsCode (aff.map fun w ↦ (w, out))
      (loadXorCode t.val out.val (planeBit t ps (cc y)) (cc y))).testBit t.val =
      planeBit t ps (cnotsCode (aff.map fun w ↦ (w, out))
        (loadXorCode t.val out.val (planeBit t ps (cc y)) (cc y))) := fun y ↦ by
    have := hok y; simp only [planeOk, Bool.and_eq_true, beq_iff_eq] at this; exact this.2
  have hload : FamTR v cc (fun y ↦ loadXorCode t.val out.val (planeBit t ps (cc y)) (cc y))
      (fun y ↦ b2z (hGadLempelSign t ps (toBA (cc y))))
      (.circuit (hLoadXorC t out hto ps) : DynamicCircuit Var n) :=
    FamTR.circuit _ (hLoadXorC_count_toff t out hto ps) fun y ↦
      ket_hLoadXorC_code t out hto ps (cc y) (hok1 y)
  have herase := FamTR.ofErase (K := K) v t (pairsBitFn t ps) (pairsBitFn_update t ps)
    (xMeasUnloadWireDyn v t (.circuit (andPairsC t ps)))
    (fun y ↦ cnotsCode (aff.map fun w ↦ (w, out))
      (loadXorCode t.val out.val (planeBit t ps (cc y)) (cc y)))
    (by rw [XMeasCircuit.count_xMeasUnloadWireDyn_toff]; simp)
    (fun Θ _ σ val ↦ XMeasCircuit.wp_xMeasUnloadWireDyn_update_self v t _ Θ σ val)
    (fun Θ hΘ ↦ restrict_wp_xorWire_xMeasUnload_andPairs v t ps {t}
      (Finset.mem_singleton_self t) Θ hΘ)
    (fun y ↦ by rw [pairsBitFn, planeBit_eq, ← hok2 y]; rfl)
  refine (hload.seq ((FamTR.liCnots _ _).seq herase)).congr (fun y ↦ rfl) (fun _ ↦ by simp)

/-- A plane-list entry: output wire, raw pairs, affine wires. -/
abbrev LiPlane (n : ℕ) := Wire n × List (List (Wire n) × List (Wire n)) × List (Wire n)

/-- `liPlanesDyn` on codes. -/
def planesCode {n : ℕ} (t d : Wire n) (hd : d ≠ t) : List (LiPlane n) → ℕ → ℕ
  | [], x => x
  | p :: ps, x => planesCode t d hd ps
      (if t = p.1 then x else planeCode t p.1 (liPairs t d hd p.2.1) p.2.2 x)

/-- Per-code checks of `liPlanesDyn`. -/
def planesOk {n : ℕ} (t d : Wire n) (hd : d ≠ t) : List (LiPlane n) → ℕ → Bool
  | [], _ => true
  | p :: ps, x => (decide (t = p.1) || planeOk t p.1 (liPairs t d hd p.2.1) p.2.2 x) &&
      planesOk t d hd ps (if t = p.1 then x else planeCode t p.1 (liPairs t d hd p.2.1) p.2.2 x)

/-- Accumulated Lempel sign of `liPlanesDyn` on a code. -/
def planesSign {n : ℕ} (t d : Wire n) (hd : d ≠ t) : List (LiPlane n) → ℕ → ZMod 2
  | [], _ => 0
  | p :: ps, x =>
      (if t = p.1 then 0 else b2z (hGadLempelSign t (liPairs t d hd p.2.1) (toBA x))) +
      planesSign t d hd ps
        (if t = p.1 then x else planeCode t p.1 (liPairs t d hd p.2.1) p.2.2 x)

/-- Generic family lemma for the plane list. -/
theorem FamTR.liPlanesDyn (t d : Wire n) (hd : d ≠ t) (pl : List (LiPlane n)) (cc : Fin K → ℕ)
    (hok : ∀ y, planesOk t d hd pl (cc y) = true) :
    FamTR v cc (fun y ↦ planesCode t d hd pl (cc y)) (fun y ↦ planesSign t d hd pl (cc y))
      (liPlanesDyn v t d hd pl) := by
  induction pl generalizing cc with
  | nil => exact FamTR.identity cc
  | cons p ps ih =>
    have hok1 : ∀ y, (decide (t = p.1) || planeOk t p.1 (liPairs t d hd p.2.1) p.2.2 (cc y)) =
        true := fun y ↦ by
      have := hok y; simp only [planesOk, Bool.and_eq_true] at this; exact this.1
    have hok2 : ∀ y, planesOk t d hd ps
        (if t = p.1 then cc y else planeCode t p.1 (liPairs t d hd p.2.1) p.2.2 (cc y)) = true :=
      fun y ↦ by have := hok y; simp only [planesOk, Bool.and_eq_true] at this; exact this.2
    simp only [_root_.QC14.RouteA.Prep.Route.liPlanesDyn]
    by_cases h : t = p.1
    · rw [dif_pos h]
      have hok2' : ∀ y, planesOk t d hd ps (cc y) = true := fun y ↦ by
        have := hok2 y; rwa [if_pos h] at this
      refine ((FamTR.identity cc).seq (ih cc hok2')).congr
        (fun y ↦ by simp only [planesCode, if_pos h]) (fun y ↦ by simp only [planesSign, if_pos h])
    · rw [dif_neg h]
      have hok1' : ∀ y, planeOk t p.1 (liPairs t d hd p.2.1) p.2.2 (cc y) = true := fun y ↦ by
        have := hok1 y; simpa [h] using this
      have hok2' : ∀ y, planesOk t d hd ps
          (planeCode t p.1 (liPairs t d hd p.2.1) p.2.2 (cc y)) = true := fun y ↦ by
        have := hok2 y; rwa [if_neg h] at this
      refine ((FamTR.liPlaneDyn t p.1 h (liPairs t d hd p.2.1) p.2.2 cc hok1').seq
        (ih _ hok2')).congr
        (fun y ↦ by simp only [planesCode, if_neg h]) (fun y ↦ by simp only [planesSign, if_neg h])

/-- `czTableC` is a pure phase on every family. -/
theorem FamTR.czTableC {H L : ℕ} (hR : QRegister H n) (lR : QRegister L n)
    (hne : ∀ i j, hR i ≠ lR j) (M : Fin H → Fin L → ZMod 2) (cc : Fin K → ℕ) :
    FamTR v cc cc
      (fun y ↦ ∑ i, (toBA (cc y) : BitAssignment n) (hR i) *
        ∑ j, M i j * (toBA (cc y) : BitAssignment n) (lR j))
      (.circuit (czTableC hR lR hne M) : DynamicCircuit Var n) :=
  FamTR.circuit _ (count_czTableC_toff hR lR hne M) fun y ↦ ket_czTableC hR lR hne M _

end Planes

end QC14.RouteA.Prep.Route
