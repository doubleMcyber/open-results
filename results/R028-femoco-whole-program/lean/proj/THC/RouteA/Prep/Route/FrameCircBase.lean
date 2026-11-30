/-
QC14 route A, unit U5 phase D. Original work for the Li outer PREPARE.
-/
module

public import THC.RouteA.Prep.Route.FramePerm

/-!
# Li outer PREPARE, phase D: generic pieces of the 282-T frame circuits (QC14 route A, unit U5)

Data-driven building blocks over the phase C primitives, with exact `T` and `TOFF` counts:
CNOT lists, truncated unary banks (roots `[¬top, top]`, `dWExpandDet1` levels with Clifford
dummy-row fixes), their measured inverse (CNOT right to left, X-erase of the right child with
`CZ(ctrl, parent)` fixup), Lempel table planes (`hLoadXorC`, affine CNOT sweep, measured erase
with `andPairsC`), the plane sign table and the inverse-table phase table. Gates whose two wires
coincide are skipped, so generated data needs no per-gate proofs; the generator never emits one.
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

local instance (priority := 1000000) instNeZeroTwoPowRouteFrameCircBase (k : ℕ) :
    NeZero (2 ^ k) :=
  ⟨(Nat.two_pow_pos k).ne'⟩

open Solution.SelectSwapQROM (czCircuit)
open Solution.XMeasCircuit (xMeasUnloadWireDyn)

/-! ## CNOT lists -/

/-- CNOTs `(control, target)` in list order; a pair with equal wires is skipped. -/
def liCnots {n : ℕ} : List (Wire n × Wire n) → Circuit n
  | [] => .identity
  | p :: ps => if h : p.1 = p.2 then liCnots ps else Circuit.CNOT p.1 p.2 h ;;ᶜ liCnots ps

@[simp]
theorem liCnots_count_t {n : ℕ} (ps : List (Wire n × Wire n)) : (liCnots ps).count .T = 0 := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [liCnots]
    by_cases h : p.1 = p.2
    · rw [dif_pos h]; exact ih
    · rw [dif_neg h, Circuit.count_seq, ih]; rfl

@[simp]
theorem liCnots_count_toff {n : ℕ} (ps : List (Wire n × Wire n)) :
    (liCnots ps).count .TOFF = 0 := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [liCnots]
    by_cases h : p.1 = p.2
    · rw [dif_pos h]; exact ih
    · rw [dif_neg h, Circuit.count_seq, ih]; rfl

/-! ## Truncated unary banks -/

/-- One bank level: the Clifford dummy-row fix (run first), then the `dWExpandDet1` split. -/
structure LiTreeStep (n : ℕ) where
  /-- CNOTs folding the dropped rails into the dummy parent of this level. -/
  fix : List (Wire n × Wire n)
  /-- The split level. -/
  lev : WLevel n

/-- The bank levels in order. -/
def liTreeDyn {Var : Type} {n : ℕ} (v : Var) : List (LiTreeStep n) → DynamicCircuit Var n
  | [] => .circuit .identity
  | s :: ss => .seq (.circuit (liCnots s.fix))
      (.seq (dWExpandDet1 v s.lev.R s.lev.ctrl s.lev.w0 s.lev.w1 s.lev.qEnc s.lev.valid)
        (liTreeDyn v ss))

theorem liTreeDyn_count_t {Var : Type} {n : ℕ} (v : Var) (ss : List (LiTreeStep n)) :
    (liTreeDyn v ss).count .T = 2 * (ss.map fun s ↦ s.lev.R).sum := by
  induction ss with
  | nil => rfl
  | cons s ss ih =>
    simp only [liTreeDyn]
    simp only [DynamicCircuit.count, liCnots_count_t, dWExpandDet1_count_t, ih, List.map_cons,
      List.sum_cons]
    ring

theorem liTreeDyn_count_toff {Var : Type} {n : ℕ} (v : Var) (ss : List (LiTreeStep n)) :
    (liTreeDyn v ss).count .TOFF = 0 := by
  induction ss with
  | nil => rfl
  | cons s ss ih =>
    simp only [liTreeDyn]
    simp only [DynamicCircuit.count, liCnots_count_toff, dWExpandDet1_count_toff, ih]

/-- Bank load: roots `r1 = top`, `r0 = ¬top`, the levels, then the final dummy-row fix. -/
def liBankDyn {Var : Type} {n : ℕ} (v : Var) (top r0 r1 : Wire n) (ss : List (LiTreeStep n))
    (fin : List (Wire n × Wire n)) : DynamicCircuit Var n :=
  .seq (.circuit (liCnots [(top, r1), (top, r0)] ;;ᶜ Circuit.X r0))
    (.seq (liTreeDyn v ss) (.circuit (liCnots fin)))

theorem liBankDyn_count_t {Var : Type} {n : ℕ} (v : Var) (top r0 r1 : Wire n)
    (ss : List (LiTreeStep n)) (fin : List (Wire n × Wire n)) :
    (liBankDyn v top r0 r1 ss fin).count .T = 2 * (ss.map fun s ↦ s.lev.R).sum := by
  rw [liBankDyn]
  simp only [DynamicCircuit.count, Circuit.count_seq, liCnots_count_t, liTreeDyn_count_t]
  have hx : (Circuit.X r0).count .T = 0 := rfl
  rw [hx]
  ring

theorem liBankDyn_count_toff {Var : Type} {n : ℕ} (v : Var) (top r0 r1 : Wire n)
    (ss : List (LiTreeStep n)) (fin : List (Wire n × Wire n)) :
    (liBankDyn v top r0 r1 ss fin).count .TOFF = 0 := by
  rw [liBankDyn]
  simp only [DynamicCircuit.count, Circuit.count_seq, liCnots_count_toff, liTreeDyn_count_toff]
  have hx : (Circuit.X r0).count .TOFF = 0 := rfl
  rw [hx]

/-! ## Measured bank inverse -/

/-- X-erase of a right child `r = ctrl ∧ par` with the `CZ(ctrl, par)` fixup (`0 T`). -/
def liEraseCz {Var : Type} {n : ℕ} (v : Var) (c p r : Wire n) : DynamicCircuit Var n :=
  if h : c = p then .circuit .identity else xMeasUnloadWireDyn v r (.circuit (czCircuit c p h))

@[simp]
theorem liEraseCz_count_t {Var : Type} {n : ℕ} (v : Var) (c p r : Wire n) :
    (liEraseCz v c p r).count .T = 0 := by
  rw [liEraseCz]
  by_cases h : c = p
  · rw [dif_pos h]; rfl
  · rw [dif_neg h]; exact count_xMeasUnload_cz_t v r c p h

@[simp]
theorem liEraseCz_count_toff {Var : Type} {n : ℕ} (v : Var) (c p r : Wire n) :
    (liEraseCz v c p r).count .TOFF = 0 := by
  rw [liEraseCz]
  by_cases h : c = p
  · rw [dif_pos h]; rfl
  · rw [dif_neg h]; simp

/-- Inverse of one split level on triples `(ctrl, parent, right)`: `CNOT right → parent`, then
the measured erase of `right`. -/
def liUnsplit {Var : Type} {n : ℕ} (v : Var) :
    List (Wire n × Wire n × Wire n) → DynamicCircuit Var n
  | [] => .circuit .identity
  | t :: ts => .seq (.circuit (liCnots [(t.2.2, t.2.1)]))
      (.seq (liEraseCz v t.1 t.2.1 t.2.2) (liUnsplit v ts))

@[simp]
theorem liUnsplit_count_t {Var : Type} {n : ℕ} (v : Var) (ts : List (Wire n × Wire n × Wire n)) :
    (liUnsplit v ts).count .T = 0 := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    simp only [liUnsplit]
    simp only [DynamicCircuit.count, liCnots_count_t, liEraseCz_count_t, ih]

@[simp]
theorem liUnsplit_count_toff {Var : Type} {n : ℕ} (v : Var)
    (ts : List (Wire n × Wire n × Wire n)) : (liUnsplit v ts).count .TOFF = 0 := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    simp only [liUnsplit]
    simp only [DynamicCircuit.count, liCnots_count_toff, liEraseCz_count_toff, ih]

/-- Inverse levels, last level first: each level's unsplit, then the inverse of its fix. -/
def liUnlevels {Var : Type} {n : ℕ} (v : Var) :
    List (List (Wire n × Wire n × Wire n) × List (Wire n × Wire n)) → DynamicCircuit Var n
  | [] => .circuit .identity
  | u :: us => .seq (liUnsplit v u.1) (.seq (.circuit (liCnots u.2)) (liUnlevels v us))

@[simp]
theorem liUnlevels_count_t {Var : Type} {n : ℕ} (v : Var)
    (us : List (List (Wire n × Wire n × Wire n) × List (Wire n × Wire n))) :
    (liUnlevels v us).count .T = 0 := by
  induction us with
  | nil => rfl
  | cons u us ih =>
    simp only [liUnlevels]
    simp only [DynamicCircuit.count, liUnsplit_count_t, liCnots_count_t, ih]

@[simp]
theorem liUnlevels_count_toff {Var : Type} {n : ℕ} (v : Var)
    (us : List (List (Wire n × Wire n × Wire n) × List (Wire n × Wire n))) :
    (liUnlevels v us).count .TOFF = 0 := by
  induction us with
  | nil => rfl
  | cons u us ih =>
    simp only [liUnlevels]
    simp only [DynamicCircuit.count, liUnsplit_count_toff, liCnots_count_toff, ih]

/-- Measured bank inverse: undo the final fix, the levels in reverse, then the roots. -/
def liUnbankDyn {Var : Type} {n : ℕ} (v : Var) (top r0 r1 : Wire n)
    (us : List (List (Wire n × Wire n × Wire n) × List (Wire n × Wire n)))
    (fin : List (Wire n × Wire n)) : DynamicCircuit Var n :=
  .seq (.circuit (liCnots fin))
    (.seq (liUnlevels v us) (.circuit (Circuit.X r0 ;;ᶜ liCnots [(top, r0), (top, r1)])))

@[simp]
theorem liUnbankDyn_count_t {Var : Type} {n : ℕ} (v : Var) (top r0 r1 : Wire n)
    (us : List (List (Wire n × Wire n × Wire n) × List (Wire n × Wire n)))
    (fin : List (Wire n × Wire n)) : (liUnbankDyn v top r0 r1 us fin).count .T = 0 := by
  rw [liUnbankDyn]
  simp only [DynamicCircuit.count, Circuit.count_seq, liCnots_count_t, liUnlevels_count_t]
  have hx : (Circuit.X r0).count .T = 0 := rfl
  rw [hx]

@[simp]
theorem liUnbankDyn_count_toff {Var : Type} {n : ℕ} (v : Var) (top r0 r1 : Wire n)
    (us : List (List (Wire n × Wire n × Wire n) × List (Wire n × Wire n)))
    (fin : List (Wire n × Wire n)) : (liUnbankDyn v top r0 r1 us fin).count .TOFF = 0 := by
  rw [liUnbankDyn]
  simp only [DynamicCircuit.count, Circuit.count_seq, liCnots_count_toff, liUnlevels_count_toff]
  have hx : (Circuit.X r0).count .TOFF = 0 := rfl
  rw [hx]

/-! ## Lempel table planes -/

/-- Typed control wire for target `t`; the target itself (never emitted) maps to `d`. -/
def liCtrl {n : ℕ} (t d : Wire n) (hd : d ≠ t) (w : Wire n) : CtrlWire n t :=
  if h : w = t then ⟨d, hd⟩ else ⟨w, h⟩

/-- Constant-free affine pairs from raw wire lists. -/
def liPairs {n : ℕ} (t d : Wire n) (hd : d ≠ t) (raw : List (List (Wire n) × List (Wire n))) :
    List (AffPair (CtrlWire n t)) :=
  raw.map fun p ↦ ((false, p.1.map (liCtrl t d hd)), (false, p.2.map (liCtrl t d hd)))

@[simp]
theorem liPairs_length {n : ℕ} (t d : Wire n) (hd : d ≠ t)
    (raw : List (List (Wire n) × List (Wire n))) : (liPairs t d hd raw).length = raw.length := by
  simp [liPairs]

/-- One table plane: Lempel load of the paired bit into `out`, the affine CNOT sweep into `out`,
then the measured erase of `t` with the `andPairsC` fixup. -/
def liPlaneDyn {Var : Type} {n : ℕ} (v : Var) (t out : Wire n) (hto : t ≠ out)
    (ps : List (AffPair (CtrlWire n t))) (aff : List (Wire n)) : DynamicCircuit Var n :=
  .seq (.circuit (hLoadXorC t out hto ps))
    (.seq (.circuit (liCnots (aff.map fun w ↦ (w, out))))
      (xMeasUnloadWireDyn v t (.circuit (andPairsC t ps))))

theorem liPlaneDyn_count_t {Var : Type} {n : ℕ} (v : Var) (t out : Wire n) (hto : t ≠ out)
    (ps : List (AffPair (CtrlWire n t))) (aff : List (Wire n)) :
    (liPlaneDyn v t out hto ps aff).count .T = 2 * ps.length + 2 := by
  rw [liPlaneDyn]
  simp only [DynamicCircuit.count, count_hLoadXorC_t, liCnots_count_t,
    count_xMeasUnload_andPairs_t, Nat.add_zero]

theorem liPlaneDyn_count_toff {Var : Type} {n : ℕ} (v : Var) (t out : Wire n) (hto : t ≠ out)
    (ps : List (AffPair (CtrlWire n t))) (aff : List (Wire n)) :
    (liPlaneDyn v t out hto ps aff).count .TOFF = 0 := by
  rw [liPlaneDyn]
  have h1 : (hLoadXorC t out hto ps).count .TOFF = 0 := by
    rw [hLoadXorC, Circuit.count_seq, count_hGadLempelC_toff]; rfl
  simp only [DynamicCircuit.count, h1, liCnots_count_toff,
    Solution.XMeasCircuit.count_xMeasUnloadWireDyn_toff, count_andPairsCirc_toff, Nat.add_zero]

/-- Planes `(out, raw pairs, affine wires)` in order; a plane whose output is `t` is skipped. -/
def liPlanesDyn {Var : Type} {n : ℕ} (v : Var) (t d : Wire n) (hd : d ≠ t) :
    List (Wire n × List (List (Wire n) × List (Wire n)) × List (Wire n)) → DynamicCircuit Var n
  | [] => .circuit .identity
  | p :: ps => .seq
      (if h : t = p.1 then .circuit .identity else liPlaneDyn v t p.1 h (liPairs t d hd p.2.1) p.2.2)
      (liPlanesDyn v t d hd ps)

theorem liPlanesDyn_count_t {Var : Type} {n : ℕ} (v : Var) (t d : Wire n) (hd : d ≠ t)
    (ps : List (Wire n × List (List (Wire n) × List (Wire n)) × List (Wire n))) :
    (liPlanesDyn v t d hd ps).count .T =
      (ps.map fun p ↦ if t = p.1 then 0 else 2 * p.2.1.length + 2).sum := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [liPlanesDyn, DynamicCircuit.count, ih, List.map_cons, List.sum_cons]
    by_cases h : t = p.1
    · rw [dif_pos h, if_pos h]; rfl
    · rw [dif_neg h, if_neg h, liPlaneDyn_count_t, liPairs_length]

theorem liPlanesDyn_count_toff {Var : Type} {n : ℕ} (v : Var) (t d : Wire n) (hd : d ≠ t)
    (ps : List (Wire n × List (List (Wire n) × List (Wire n)) × List (Wire n))) :
    (liPlanesDyn v t d hd ps).count .TOFF = 0 := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [liPlanesDyn, DynamicCircuit.count, ih]
    by_cases h : t = p.1
    · rw [dif_pos h]; rfl
    · rw [dif_neg h, liPlaneDyn_count_toff]

/-! ## Phase tables -/

/-- The basis state with exactly the wires `a` and `b` set. -/
def liOneHot {n : ℕ} (a b : Wire n) : BitAssignment n := fun w ↦ if w = a ∨ w = b then 1 else 0

/-- The accumulated Lempel sign of a list of planes on the bank sector `(rows i, cols j)`. -/
def liSignTab {n H L : ℕ} (t d : Wire n) (hd : d ≠ t) (rows : QRegister H n)
    (cols : QRegister L n) (planes : List (List (List (Wire n) × List (Wire n)))) :
    Fin H → Fin L → ZMod 2 := fun i j ↦
  b2z ((planes.map fun raw ↦
    hGadLempelSign t (liPairs t d hd raw) (liOneHot (rows i) (cols j))).foldr xor false)

/-- Inverse-table phase of the X-measurement outcome `m` on the sector `16 i + j`:
the parity of `m ∧ liResidTable perm (16 i + j)`. -/
def liUnloadTab {H L : ℕ} (perm : Equiv.Perm (Fin (2 ^ 9))) (m : Fin (2 ^ 9)) (i : Fin H)
    (j : Fin L) : ZMod 2 :=
  b2z ((List.finRange 9).foldr
    (fun b acc ↦ xor acc (m.val.testBit b.val && liResidTable perm (L * i.val + j.val) b)) false)

/-! ## Certificate helpers -/

/-- Value loaded into a plane's output on a basis input: paired bit XOR affine parity. -/
def liPlaneVal {n : ℕ} (t d : Wire n) (hd : d ≠ t) (raw : List (List (Wire n) × List (Wire n)))
    (aff : List (Wire n)) (β : BitAssignment n) : Bool :=
  xor (xorPairs (fun c ↦ z2b (β c.1)) (liPairs t d hd raw)) (evLin (fun w ↦ z2b (β w)) aff)

/-- Every `x` of the chunk `[16 c, 16 c + 16)` satisfies `f`. -/
def liChunk16 (c : ℕ) (f : ℕ → Bool) : Bool := (List.range 16).all fun i ↦ f (16 * c + i)

theorem liChunk16_all {f : ℕ → Bool} {K : ℕ} (h : ∀ c, c < K → liChunk16 c f = true) (x : ℕ)
    (hx : x < 16 * K) : f x = true := by
  have hc := h (x / 16) (by omega)
  rw [liChunk16, List.all_eq_true] at hc
  have := hc (x % 16) (List.mem_range.mpr (Nat.mod_lt _ (by omega)))
  rwa [Nat.div_add_mod] at this

end QC14.RouteA.Prep.Route
