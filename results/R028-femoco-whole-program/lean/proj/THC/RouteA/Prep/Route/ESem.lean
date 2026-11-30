/-
QC14 route A, unit U5 phase E. Original work for the Li outer PREPARE.
-/
module

public import THC.RouteA.Prep.Route.TagLoad
public import THC.RouteA.Prep.Route.FrameSemCheck

/-!
# Li outer PREPARE, phase E semantics: family lemmas for the tag XOR blocks

The `liE*` circuits of `TagLoadBase` coincide with the `li*` circuits of `FrameCircBase`, so the
family lemmas of `FrameSem*` apply to the banks, planes and bank inverses. This file adds family
lemmas for the remaining blocks: measured erases with a diagonal (`Z`/`CZ`) fixup, measured erases
with a CZ-table fixup, and the AND-XOR steps (`andSandwichDyn` around one `CNOT`).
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

local instance (priority := 1000000) instNeZeroTwoPowRouteESem (k : ℕ) :
    NeZero (2 ^ k) :=
  ⟨(Nat.two_pow_pos k).ne'⟩

open Solution.SelectSwapQROM (czCircuit bitSign bitSign_add bitSign_mul_self andSandwichDyn
  CleanRealizesSet)
open Solution.XMeasCircuit (xMeasUnloadWireDyn xorWireUnitary phaseFlipUnitary)

/-! ## 1. Bridges `liE*` = `li*` -/

/-- A `LiETreeStep` as a `LiTreeStep`. -/
def LiETreeStep.toL {n : ℕ} (s : LiETreeStep n) : LiTreeStep n := ⟨s.fix, s.lev⟩

theorem liECnots_eq {n : ℕ} (ps : List (Wire n × Wire n)) : liECnots ps = liCnots ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp only [liECnots, liCnots, ih]

theorem liETreeDyn_eq {Var : Type} {n : ℕ} (v : Var) (ss : List (LiETreeStep n)) :
    liETreeDyn v ss = liTreeDyn v (ss.map LiETreeStep.toL) := by
  induction ss with
  | nil => rfl
  | cons s ss ih =>
    simp only [liETreeDyn, liTreeDyn, List.map_cons, liECnots_eq, ih, LiETreeStep.toL]

theorem liEBankDyn_eq {Var : Type} {n : ℕ} (v : Var) (top r0 r1 : Wire n)
    (ss : List (LiETreeStep n)) (fin : List (Wire n × Wire n)) :
    liEBankDyn v top r0 r1 ss fin = liBankDyn v top r0 r1 (ss.map LiETreeStep.toL) fin := by
  simp only [liEBankDyn, liBankDyn, liECnots_eq, liETreeDyn_eq]

theorem liEEraseCz_eq {Var : Type} {n : ℕ} (v : Var) (c p r : Wire n) :
    liEEraseCz v c p r = liEraseCz v c p r := rfl

theorem liEUnsplit_eq {Var : Type} {n : ℕ} (v : Var) (ts : List (Wire n × Wire n × Wire n)) :
    liEUnsplit v ts = liUnsplit v ts := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simp only [liEUnsplit, liUnsplit, liECnots_eq, liEEraseCz_eq, ih]

theorem liEUnlevels_eq {Var : Type} {n : ℕ} (v : Var) (us : List (LiUnlevel n)) :
    liEUnlevels v us = liUnlevels v us := by
  induction us with
  | nil => rfl
  | cons u us ih => simp only [liEUnlevels, liUnlevels, liECnots_eq, liEUnsplit_eq, ih]

theorem liEUnbankDyn_eq {Var : Type} {n : ℕ} (v : Var) (top r0 r1 : Wire n)
    (us : List (LiUnlevel n)) (fin : List (Wire n × Wire n)) :
    liEUnbankDyn v top r0 r1 us fin = liUnbankDyn v top r0 r1 us fin := by
  simp only [liEUnbankDyn, liUnbankDyn, liECnots_eq, liEUnlevels_eq]

theorem liEPairs_eq {n : ℕ} (t d : Wire n) (hd : d ≠ t)
    (raw : List (List (Wire n) × List (Wire n))) : liEPairs t d hd raw = liPairs t d hd raw := rfl

theorem liEPlaneDyn_eq {Var : Type} {n : ℕ} (v : Var) (t out : Wire n) (hto : t ≠ out)
    (ps : List (AffPair (CtrlWire n t))) (aff : List (Wire n)) :
    liEPlaneDyn v t out hto ps aff = liPlaneDyn v t out hto ps aff := by
  simp only [liEPlaneDyn, liPlaneDyn, liECnots_eq]

theorem liEPlanesDyn_eq {Var : Type} {n : ℕ} (v : Var) (t d : Wire n) (hd : d ≠ t)
    (pl : List (LiPlane n)) : liEPlanesDyn v t d hd pl = liPlanesDyn v t d hd pl := by
  induction pl with
  | nil => rfl
  | cons p ps ih => simp only [liEPlanesDyn, liPlanesDyn, liEPlaneDyn_eq, liEPairs_eq, ih]

theorem liEPlaneVal_eq {n : ℕ} (t d : Wire n) (hd : d ≠ t)
    (raw : List (List (Wire n) × List (Wire n))) (aff : List (Wire n)) (β : BitAssignment n) :
    liEPlaneVal t d hd raw aff β =
      xor (xorPairs (fun c ↦ z2b (β c.1)) (liPairs t d hd raw)) (evLin (fun w ↦ z2b (β w)) aff) :=
  rfl

/-! ## 2. Phase-flip fixups and measured erases -/

/-- A circuit acting diagonally by `(-1)^{f β}` is the phase flip of `f`. -/
theorem eval_eq_phaseFlip_of_ket {n : ℕ} (C : Circuit n) (f : BitAssignment n → ZMod 2)
    (h : ∀ β, C.eval.1.mulVec (SelectSwapQROM.ket β) = bitSign (f β) • SelectSwapQROM.ket β) :
    C.eval = phaseFlipUnitary f := by
  apply Subtype.ext
  apply SelectSwapQROM.matrix_ext_ket
  intro β
  rw [h β]
  refine Eq.trans ?_ (XMeasCircuit.phaseFlipUnitary_mulVec_ket f β).symm
  simp only [SelectSwapQROM.bitSign, XMeasCircuit.bitSign]

section Erase
variable {Var : Type} [Fintype Var] [DecidableEq Var] {n K : ℕ} {v : Var}

/-- Measured erase of `q` with a circuit fixup that is the phase flip of `f`: transports a family
on which `q` holds `f`, clearing `q`, with no phase. -/
theorem FamTR.ofEraseCirc (q : Wire n) (C : Circuit n) (f : BitAssignment n → ZMod 2)
    (hf : ∀ β b, f (Function.update β q b) = f β) (hC : C.eval = phaseFlipUnitary f)
    (hCt : C.count .TOFF = 0) (cc : Fin K → ℕ)
    (hc : ∀ y, (toBA (cc y) : BitAssignment n) q = f (toBA (cc y))) :
    FamTR v cc (fun y ↦ clearCode q.val (cc y)) (fun _ ↦ 0)
      (xMeasUnloadWireDyn v q (.circuit C)) := by
  refine FamTR.ofErase v q f hf _ cc ?_ ?_ ?_ hc
  · rw [XMeasCircuit.count_xMeasUnloadWireDyn_toff]
    simp only [DynamicCircuit.count]
    exact hCt
  · intro Θ _ σ val
    exact XMeasCircuit.wp_xMeasUnloadWireDyn_update_self v q _ Θ σ val
  · intro Θ hΘ
    refine XMeasCircuit.restrictAssertionToCleanFinset_wp_xorWireUnitary_xMeasUnloadWireDyn
      v q {q} (Finset.mem_singleton_self q) _ _ _ Θ hΘ ?_
    rw [DynamicCircuit.compile_circuit, DynamicCircuit.qc_wp_circuit_compile, hC]

end Erase

/-- Phase of a `Z` list. -/
def zsFn {n : ℕ} : List (Wire n) → BitAssignment n → ZMod 2
  | [], _ => 0
  | w :: ws, β => β w + zsFn ws β

/-- Phase of a `CZ` list (equal pairs skipped). -/
def czsFn {n : ℕ} : List (Wire n × Wire n) → BitAssignment n → ZMod 2
  | [], _ => 0
  | p :: ps, β => (if p.1 = p.2 then 0 else β p.1 * β p.2) + czsFn ps β

/-- Phase of the `liEZs zs ;;ᶜ liECzs czs` fixup. -/
def diagFn {n : ℕ} (zs : List (Wire n)) (czs : List (Wire n × Wire n)) (β : BitAssignment n) :
    ZMod 2 := zsFn zs β + czsFn czs β

theorem ket_liEZs {n : ℕ} (ws : List (Wire n)) (β : BitAssignment n) :
    (liEZs ws).eval.1.mulVec (SelectSwapQROM.ket β) =
      bitSign (zsFn ws β) • SelectSwapQROM.ket β := by
  induction ws with
  | nil =>
    simp only [liEZs, zsFn]
    rw [SelectSwapQROM.ket_identity, bitSign_zero', one_smul]
  | cons w ws ih =>
    simp only [liEZs, zsFn]
    rw [SelectSwapQROM.eval_seq_mulVec, SelectSwapQROM.ket_Z, Matrix.mulVec_smul, ih, smul_smul,
      ← bitSign_add]

theorem ket_liECzs {n : ℕ} (ps : List (Wire n × Wire n)) (β : BitAssignment n) :
    (liECzs ps).eval.1.mulVec (SelectSwapQROM.ket β) =
      bitSign (czsFn ps β) • SelectSwapQROM.ket β := by
  induction ps with
  | nil =>
    simp only [liECzs, czsFn]
    rw [SelectSwapQROM.ket_identity, bitSign_zero', one_smul]
  | cons p ps ih =>
    simp only [liECzs, czsFn]
    by_cases h : p.1 = p.2
    · rw [dif_pos h, if_pos h, ih, zero_add]
    · rw [dif_neg h, if_neg h, SelectSwapQROM.eval_seq_mulVec, SelectSwapQROM.ket_czCircuit,
        Matrix.mulVec_smul, ih, smul_smul, ← bitSign_add]

theorem diagFix_eval_eq {n : ℕ} (zs : List (Wire n)) (czs : List (Wire n × Wire n)) :
    (liEZs zs ;;ᶜ liECzs czs).eval = phaseFlipUnitary (diagFn zs czs) := by
  refine eval_eq_phaseFlip_of_ket _ _ fun β ↦ ?_
  rw [SelectSwapQROM.eval_seq_mulVec, ket_liEZs, Matrix.mulVec_smul, ket_liECzs, smul_smul,
    ← bitSign_add]
  rfl

theorem zsFn_update {n : ℕ} {q : Wire n} (b : ZMod 2) (β : BitAssignment n) :
    ∀ (ws : List (Wire n)), q ∉ ws → zsFn ws (Function.update β q b) = zsFn ws β
  | [], _ => rfl
  | w :: ws, hq => by
    simp only [List.mem_cons, not_or] at hq
    simp only [zsFn, Function.update_of_ne (Ne.symm hq.1), zsFn_update b β ws hq.2]

theorem czsFn_update {n : ℕ} {q : Wire n} (b : ZMod 2) (β : BitAssignment n) :
    ∀ (ps : List (Wire n × Wire n)), (∀ p ∈ ps, p.1 ≠ q ∧ p.2 ≠ q) →
      czsFn ps (Function.update β q b) = czsFn ps β
  | [], _ => rfl
  | p :: ps, h => by
    have hp := h p (List.mem_cons.2 (Or.inl rfl))
    have hr : ∀ p' ∈ ps, p'.1 ≠ q ∧ p'.2 ≠ q := fun p' hp' ↦ h p' (List.mem_cons.2 (Or.inr hp'))
    simp only [czsFn, Function.update_of_ne hp.1, Function.update_of_ne hp.2, czsFn_update b β ps hr]

/-- Bool parity of a `Z` list on a code. -/
def zsB {n : ℕ} : List (Wire n) → ℕ → Bool
  | [], _ => false
  | w :: ws, x => xor (x.testBit w.val) (zsB ws x)

/-- Bool parity of a `CZ` list on a code. -/
def czsB {n : ℕ} : List (Wire n × Wire n) → ℕ → Bool
  | [], _ => false
  | p :: ps, x =>
      xor (if p.1 = p.2 then false else x.testBit p.1.val && x.testBit p.2.val) (czsB ps x)

theorem zsFn_toBA {n : ℕ} (x : ℕ) :
    ∀ (ws : List (Wire n)), zsFn ws (toBA x) = b2z (zsB ws x)
  | [] => rfl
  | w :: ws => by simp only [zsFn, zsB, b2z_xor, zsFn_toBA x ws, toBA_eq_b2z]

theorem czsFn_toBA {n : ℕ} (x : ℕ) :
    ∀ (ps : List (Wire n × Wire n)), czsFn ps (toBA x) = b2z (czsB ps x)
  | [] => rfl
  | p :: ps => by
    by_cases h : p.1 = p.2
    · simp only [czsFn, czsB, h, if_true, b2z_xor, czsFn_toBA x ps]; rfl
    · simp only [czsFn, czsB, h, if_false, b2z_xor, czsFn_toBA x ps, toBA_eq_b2z, b2z_and]

/-- Structural check of a measured erase `(q, zs, czs)`. -/
def measEraseWOk {n : ℕ} (q : Wire n) (zs : List (Wire n)) (czs : List (Wire n × Wire n)) :
    Bool :=
  decide (q ∉ zs) && czs.all fun p ↦ decide (p.1 ≠ q ∧ p.2 ≠ q)

/-- Per-code check of a measured erase: `q` holds the fixup parity. -/
def measEraseOk {n : ℕ} (q : Wire n) (zs : List (Wire n)) (czs : List (Wire n × Wire n))
    (x : ℕ) : Bool :=
  x.testBit q.val == xor (zsB zs x) (czsB czs x)

section MeasErase
variable {Var : Type} [Fintype Var] [DecidableEq Var] {n K : ℕ} {v : Var}

theorem FamTR.liEMeasErase (q : Wire n) (zs : List (Wire n)) (czs : List (Wire n × Wire n))
    (hw : measEraseWOk q zs czs = true) (cc : Fin K → ℕ)
    (hok : ∀ y, measEraseOk q zs czs (cc y) = true) :
    FamTR v cc (fun y ↦ clearCode q.val (cc y)) (fun _ ↦ 0)
      (xMeasUnloadWireDyn v q (.circuit (liEZs zs ;;ᶜ liECzs czs))) := by
  simp only [measEraseWOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hw
  refine FamTR.ofEraseCirc q _ (diagFn zs czs) ?_ (diagFix_eval_eq zs czs) ?_ cc ?_
  · intro β b
    simp only [diagFn, zsFn_update b β zs hw.1, czsFn_update b β czs hw.2]
  · rw [Circuit.count_seq, liEZs_count_toff, liECzs_count_toff]
  · intro y
    have hy := hok y
    unfold measEraseOk at hy
    rw [beq_iff_eq] at hy
    rw [toBA_eq_b2z]
    unfold diagFn
    rw [zsFn_toBA, czsFn_toBA, ← b2z_xor, hy]

/-- A measured erase entry. -/
abbrev LiMErase (n : ℕ) := Wire n × List (Wire n) × List (Wire n × Wire n)

def measErasesWOk {n : ℕ} (es : List (LiMErase n)) : Bool :=
  es.all fun e ↦ measEraseWOk e.1 e.2.1 e.2.2

def measErasesCode {n : ℕ} : List (LiMErase n) → ℕ → ℕ
  | [], x => x
  | e :: es, x => measErasesCode es (clearCode e.1.val x)

def measErasesOk {n : ℕ} : List (LiMErase n) → ℕ → Bool
  | [], _ => true
  | e :: es, x => measEraseOk e.1 e.2.1 e.2.2 x && measErasesOk es (clearCode e.1.val x)

theorem FamTR.liEMeasErases (es : List (LiMErase n)) (hw : measErasesWOk es = true)
    (cc : Fin K → ℕ) (hok : ∀ y, measErasesOk es (cc y) = true) :
    FamTR v cc (fun y ↦ measErasesCode es (cc y)) (fun _ ↦ 0) (liEMeasErases v es) := by
  induction es generalizing cc with
  | nil => exact (FamTR.identity cc).congr (fun _ ↦ rfl) (fun _ ↦ rfl)
  | cons e es ih =>
    simp only [measErasesWOk, List.all_cons, Bool.and_eq_true] at hw
    have h1 : ∀ y, measEraseOk e.1 e.2.1 e.2.2 (cc y) = true ∧
        measErasesOk es (clearCode e.1.val (cc y)) = true := by
      intro y
      have hy := hok y
      simp only [measErasesOk, Bool.and_eq_true] at hy
      exact hy
    rw [Route.liEMeasErases]
    exact ((FamTR.liEMeasErase e.1 e.2.1 e.2.2 hw.1 cc (fun y ↦ (h1 y).1)).seq
      (ih hw.2 _ (fun y ↦ (h1 y).2))).congr (fun _ ↦ rfl) (fun _ ↦ add_zero 0)

end MeasErase

/-! ## 3. Measured erases with a CZ-table fixup -/

/-- Phase of a CZ table. -/
def czFn {n H L : ℕ} (hR : QRegister H n) (lR : QRegister L n) (M : Fin H → Fin L → ZMod 2)
    (β : BitAssignment n) : ZMod 2 :=
  ∑ i, β (hR i) * ∑ j, M i j * β (lR j)

theorem czTableC_eval_eq {n H L : ℕ} (hR : QRegister H n) (lR : QRegister L n)
    (hne : ∀ i j, hR i ≠ lR j) (M : Fin H → Fin L → ZMod 2) :
    (czTableC hR lR hne M).eval = phaseFlipUnitary (czFn hR lR M) :=
  eval_eq_phaseFlip_of_ket _ _ fun β ↦ ket_czTableC hR lR hne M β

/-- Per-code check of a CZ-table erase of `q`: one-hot banks and `q` equal to the table bit. -/
def czEraseOk {n H L : ℕ} (hR : QRegister H n) (lR : QRegister L n) (d0 : Fin H) (e0 : Fin L)
    (g : Fin H → Fin L → Bool) (q : Wire n) (x : ℕ) : Bool :=
  liOneHotB hR (liHot hR x d0) x && liOneHotB lR (liHot lR x e0) x &&
    (x.testBit q.val == g (liHot hR x d0) (liHot lR x e0))

/-- Structural check of a CZ-table erase of `q`. -/
def czEraseWOk {n H L : ℕ} (hR : QRegister H n) (lR : QRegister L n) (q : Wire n) : Bool :=
  (List.finRange H).all (fun i ↦ decide (hR i ≠ q)) && (List.finRange L).all (fun j ↦ decide (lR j ≠ q))

section CzErase
variable {Var : Type} [Fintype Var] [DecidableEq Var] {n K : ℕ} {v : Var}

theorem FamTR.czErase {H L : ℕ} (q : Wire n) (hR : QRegister H n) (lR : QRegister L n)
    (hne : ∀ i j, hR i ≠ lR j) (d0 : Fin H) (e0 : Fin L) (g : Fin H → Fin L → Bool)
    (hw : czEraseWOk hR lR q = true) (cc : Fin K → ℕ)
    (hok : ∀ y, czEraseOk hR lR d0 e0 g q (cc y) = true) :
    FamTR v cc (fun y ↦ clearCode q.val (cc y)) (fun _ ↦ 0)
      (xMeasUnloadWireDyn v q (.circuit (Route.czTableC hR lR hne (fun i j ↦ b2z (g i j))))) := by
  simp only [czEraseWOk, Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies,
    decide_eq_true_eq] at hw
  refine FamTR.ofEraseCirc q _ (czFn hR lR (fun i j ↦ b2z (g i j))) ?_ (czTableC_eval_eq _ _ _ _)
    (count_czTableC_toff _ _ _ _) cc ?_
  · intro β b
    have h1 : ∀ i, Function.update β q b (hR i) = β (hR i) := fun i ↦
      Function.update_of_ne (hw.1 i) b β
    have h2 : ∀ j, Function.update β q b (lR j) = β (lR j) := fun j ↦
      Function.update_of_ne (hw.2 j) b β
    simp only [czFn, h1, h2]
  · intro y
    have hy := hok y
    simp only [czEraseOk, Bool.and_eq_true, beq_iff_eq] at hy
    rw [czFn, czPhase_oneHot hR lR _ (cc y) _ _ hy.1.1 hy.1.2, toBA_eq_b2z, hy.2]

/-- Per-code checks of `liEPlaneErases`. -/
def planeErasesOk {H L : ℕ} (t d : Wire n) (hd : d ≠ t) (hR : QRegister H n)
    (lR : QRegister L n) (d0 : Fin H) (e0 : Fin L) : List (LiPlane n) → ℕ → Bool
  | [], _ => true
  | p :: ps, x =>
      czEraseOk hR lR d0 e0 (fun i j ↦ liEPlaneVal t d hd p.2.1 p.2.2 (liEOneHot (hR i) (lR j)))
        p.1 x && planeErasesOk t d hd hR lR d0 e0 ps (clearCode p.1.val x)

def planeErasesWOk {H L : ℕ} (hR : QRegister H n) (lR : QRegister L n) (pl : List (LiPlane n)) :
    Bool :=
  pl.all fun p ↦ czEraseWOk hR lR p.1

def planeErasesCode : List (LiPlane n) → ℕ → ℕ
  | [], x => x
  | p :: ps, x => planeErasesCode ps (clearCode p.1.val x)

theorem FamTR.liEPlaneErases {H L : ℕ} (t d : Wire n) (hd : d ≠ t) (hR : QRegister H n)
    (lR : QRegister L n) (hne : ∀ i j, hR i ≠ lR j) (d0 : Fin H) (e0 : Fin L)
    (pl : List (LiPlane n)) (hw : planeErasesWOk hR lR pl = true) (cc : Fin K → ℕ)
    (hok : ∀ y, planeErasesOk t d hd hR lR d0 e0 pl (cc y) = true) :
    FamTR v cc (fun y ↦ planeErasesCode pl (cc y)) (fun _ ↦ 0)
      (liEPlaneErases v t d hd hR lR hne pl) := by
  induction pl generalizing cc with
  | nil => exact (FamTR.identity cc).congr (fun _ ↦ rfl) (fun _ ↦ rfl)
  | cons p ps ih =>
    simp only [planeErasesWOk, List.all_cons, Bool.and_eq_true] at hw
    have h1 : ∀ y, czEraseOk hR lR d0 e0
        (fun i j ↦ liEPlaneVal t d hd p.2.1 p.2.2 (liEOneHot (hR i) (lR j))) p.1 (cc y) = true ∧
        planeErasesOk t d hd hR lR d0 e0 ps (clearCode p.1.val (cc y)) = true := by
      intro y
      have hy := hok y
      simp only [planeErasesOk, Bool.and_eq_true] at hy
      exact hy
    rw [Route.liEPlaneErases]
    exact ((FamTR.czErase p.1 hR lR hne d0 e0 _ hw.1 cc (fun y ↦ (h1 y).1)).seq
      (ih hw.2 _ (fun y ↦ (h1 y).2))).congr (fun _ ↦ rfl) (fun _ ↦ add_zero 0)

end CzErase

/-! ## 4. AND-XOR steps -/

/-- `TOFF`-style update on codes: `t ⊕= c₁ ∧ c₂`. -/
def andCode (c1 c2 t x : ℕ) : ℕ := if x.testBit c1 && x.testBit c2 then x ^^^ 2 ^ t else x

theorem toBA_andCode {n : ℕ} (c1 c2 t : Wire n) (x : ℕ) :
    (toBA (andCode c1.val c2.val t.val x) : BitAssignment n) =
      update (toBA x) t (toBA x t + toBA x c1 * toBA x c2) := by
  unfold andCode
  rw [toBA_mul]
  split_ifs with h
  · exact toBA_xor_two_pow x t
  · rw [add_zero, Function.update_eq_self]

theorem ket_andSand {n : ℕ} (c1 c2 anc tgt : Wire n) (h12 : c1 ≠ c2) (h1a : c1 ≠ anc)
    (h2a : c2 ≠ anc) (hat : anc ≠ tgt) (h1t : c1 ≠ tgt) (h2t : c2 ≠ tgt) (β : BitAssignment n)
    (hβ : β anc = 0) :
    ((Circuit.TOFF c1 c2 anc h12 h1a h2a).eval * (Circuit.CNOT anc tgt hat).eval *
        (Circuit.TOFF c1 c2 anc h12 h1a h2a).eval).1.mulVec (SelectSwapQROM.ket β) =
      SelectSwapQROM.ket (update β tgt (β tgt + β c1 * β c2)) := by
  simp only [Submonoid.coe_mul, ← Matrix.mulVec_mulVec, SelectSwapQROM.ket_TOFF,
    SelectSwapQROM.ket_CNOT]
  congr 1
  funext w
  by_cases ha : w = anc
  · subst ha
    simp [Function.update_apply, hat, h1a, h2a, h1t, h2t, hβ, CharTwo.add_self_eq_zero]
  · by_cases ht : w = tgt
    · subst ht
      simp [ha, h1a, h2a, h1t, h2t, hat, hβ]
    · simp [Function.update_apply, ha, ht]

/-- From a clean-set realization and a family transport of the projectors, a `TransRealizes`. -/
theorem transRealizes_of_cleanSet {Var : Type} [Fintype Var] [DecidableEq Var] {n : ℕ} {v : Var}
    {S : Finset (Wire n)} {U : Unitary (2 ^ n)} {P : DynamicCircuit Var n}
    (h : CleanRealizesSet v S U P) (A B : BitAssignment n → Bool)
    (hA : ∀ β, A β = true → ∀ w ∈ S, β w = 0)
    (hmap : U.1 * GroupUnary.predProj A = GroupUnary.predProj B * U.1) :
    TransRealizes v A B U P where
  toff_zero := h.1
  map_proj := hmap
  update_self := h.2.1
  wp_eq Θ hΘ := by
    have hK : GroupUnary.predProj A * SelectSwapQROM.zeroProjOn S = GroupUnary.predProj A := by
      refine SelectSwapQROM.matrix_ext_ket fun β ↦ ?_
      rw [← Matrix.mulVec_mulVec, SelectSwapQROM.zeroProjOn_mulVec_ket]
      by_cases hβ : ∀ w ∈ S, β w = 0
      · rw [if_pos hβ]
      · rw [if_neg hβ, Matrix.mulVec_zero, predProj_mulVec_ket, if_neg]
        intro hAβ
        exact hβ (hA β hAβ)
    funext σ
    apply Subtype.ext
    have h1 := congrArg Subtype.val (congrFun (h.2.2.1 Θ hΘ) σ)
    simp only [SelectSwapQROM.restrictZeroSet_coe] at h1
    simp only [GroupUnary.restrictPred_coe]
    rw [← hK, ← conj_conj, ← conj_conj, h1]

section And
variable {Var : Type} [Fintype Var] [DecidableEq Var] {n K : ℕ} {v : Var}

theorem FamTR.andSand (c1 c2 anc tgt : Wire n) (h12 : c1 ≠ c2) (h1a : c1 ≠ anc)
    (h2a : c2 ≠ anc) (hat : anc ≠ tgt) (h1t : c1 ≠ tgt) (h2t : c2 ≠ tgt) (cc : Fin K → ℕ)
    (hok : ∀ y, (cc y).testBit anc.val = false) :
    FamTR v cc (fun y ↦ andCode c1.val c2.val tgt.val (cc y)) (fun _ ↦ 0)
      (andSandwichDyn v c1 c2 anc h12 h1a h2a (.circuit (Circuit.CNOT anc tgt hat))) := by
  have hBody : CleanRealizesSet v (({anc} : Finset (Wire n)).erase anc)
      (Circuit.CNOT anc tgt hat).eval (.circuit (Circuit.CNOT anc tgt hat)) := by
    apply Solution.SelectSwapQROM.CleanRealizesSet.ofCircuit v _ _ (by rfl)
    intro β _
    rw [SelectSwapQROM.ket_CNOT, SelectSwapQROM.zeroProjOn_mulVec_ket, if_pos]
    simp
  have hC := Solution.SelectSwapQROM.CleanRealizesSet.andSandwich (v := v)
    (S := ({anc} : Finset (Wire n))) h12 h1a h2a (Finset.mem_singleton_self _)
    (by simpa using h1a) (by simpa using h2a) hBody (by
      intro β hβ
      have h0 : β anc = 0 := hβ anc (Finset.mem_singleton_self _)
      dsimp only
      rw [ket_andSand c1 c2 anc tgt h12 h1a h2a hat h1t h2t β h0,
        SelectSwapQROM.singleton_projector_zero_mulVec_ket, if_pos]
      rw [Function.update_of_ne hat]
      exact h0)
  have hk : ∀ y, ((Circuit.TOFF c1 c2 anc h12 h1a h2a).eval * (Circuit.CNOT anc tgt hat).eval *
        (Circuit.TOFF c1 c2 anc h12 h1a h2a).eval).1.mulVec (SelectSwapQROM.ket (toBA (cc y))) =
      bitSign 0 • SelectSwapQROM.ket (toBA (andCode c1.val c2.val tgt.val (cc y))) := by
    intro y
    rw [ket_andSand c1 c2 anc tgt h12 h1a h2a hat h1t h2t _ ((toBA_eq_zero _ _).2 (hok y)),
      bitSign_zero', one_smul, toBA_andCode]
  refine ⟨_, transRealizes_of_cleanSet hC _ _ ?_ (mapProj_of_fam _ cc _ _ hk), hk⟩
  intro β hβ w hw
  obtain ⟨y, rfl⟩ := (famPred_iff cc β).1 hβ
  rw [Finset.mem_singleton.1 hw]
  exact (toBA_eq_zero _ _).2 (hok y)

/-- Structural check of an AND step. -/
def andWOk (a : LiEAnd n) : Bool :=
  decide (a.c₁ ≠ a.c₂ ∧ a.c₁ ≠ a.anc ∧ a.c₂ ≠ a.anc ∧ a.anc ≠ a.tgt ∧ a.c₁ ≠ a.tgt ∧
    a.c₂ ≠ a.tgt)

/-- An AND step on codes. -/
def andStepCode (a : LiEAnd n) (x : ℕ) : ℕ :=
  cnotsCode a.post (andCode a.c₁.val a.c₂.val a.tgt.val (cnotsCode a.pre x))

/-- Per-code check of an AND step: the ancilla is clean after the pre CNOTs. -/
def andStepOk (a : LiEAnd n) (x : ℕ) : Bool := !(cnotsCode a.pre x).testBit a.anc.val

theorem FamTR.liEAndDyn (a : LiEAnd n) (hw : andWOk a = true) (cc : Fin K → ℕ)
    (hok : ∀ y, andStepOk a (cc y) = true) :
    FamTR v cc (fun y ↦ andStepCode a (cc y)) (fun _ ↦ 0) (liEAndDyn v a) := by
  have hw' := of_decide_eq_true hw
  unfold Route.liEAndDyn
  rw [dif_pos ⟨hw'.1, hw'.2.1, hw'.2.2.1, hw'.2.2.2.1⟩, liECnots_eq, liECnots_eq]
  have hanc : ∀ y, (cnotsCode a.pre (cc y)).testBit a.anc.val = false := by
    intro y
    have hy := hok y
    unfold andStepOk at hy
    simpa using hy
  exact ((FamTR.liCnots cc a.pre).seq ((FamTR.andSand a.c₁ a.c₂ a.anc a.tgt hw'.1 hw'.2.1
    hw'.2.2.1 hw'.2.2.2.1 hw'.2.2.2.2.1 hw'.2.2.2.2.2 _ hanc).seq
      (FamTR.liCnots _ a.post))).congr (fun _ ↦ rfl) (fun _ ↦ by simp only [add_zero])

def andsWOk (as : List (LiEAnd n)) : Bool := as.all andWOk

def andsCode : List (LiEAnd n) → ℕ → ℕ
  | [], x => x
  | a :: as, x => andsCode as (andStepCode a x)

def andsOk : List (LiEAnd n) → ℕ → Bool
  | [], _ => true
  | a :: as, x => andStepOk a x && andsOk as (andStepCode a x)

theorem FamTR.liEAndsDyn (as : List (LiEAnd n)) (hw : andsWOk as = true) (cc : Fin K → ℕ)
    (hok : ∀ y, andsOk as (cc y) = true) :
    FamTR v cc (fun y ↦ andsCode as (cc y)) (fun _ ↦ 0) (liEAndsDyn v as) := by
  induction as generalizing cc with
  | nil => exact (FamTR.identity cc).congr (fun _ ↦ rfl) (fun _ ↦ rfl)
  | cons a as ih =>
    simp only [andsWOk, List.all_cons, Bool.and_eq_true] at hw
    have h1 : ∀ y, andStepOk a (cc y) = true ∧ andsOk as (andStepCode a (cc y)) = true := by
      intro y
      have hy := hok y
      simp only [andsOk, Bool.and_eq_true] at hy
      exact hy
    rw [Route.liEAndsDyn]
    exact ((FamTR.liEAndDyn a hw.1 cc (fun y ↦ (h1 y).1)).seq
      (ih hw.2 _ (fun y ↦ (h1 y).2))).congr (fun _ ↦ rfl) (fun _ ↦ add_zero 0)

end And

end QC14.RouteA.Prep.Route
