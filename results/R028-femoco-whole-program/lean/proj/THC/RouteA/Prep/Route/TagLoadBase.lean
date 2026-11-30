/-
QC14 route A, unit U5 phase E. Original work for the Li outer PREPARE.
-/
module

public import THC.RouteA.Prep.Route.FramePerm
public import THC.RouteA.Prep.Route.XErase
public import THC.RouteA.Prep.Layout

/-!
# Li outer PREPARE, phase E: circuit pieces of the tag XOR and the phase leaf (QC14 route A, unit U5)

Data-driven building blocks with exact `T` and `TOFF` counts. The first part is a renamed copy of
the phase D pieces in `FrameCircBase` (CNOT lists, truncated unary banks and their measured
inverses, Lempel table planes, sign tables), kept separate so that phase E does not import the
phase D circuits. New here: diagonal Clifford fixups (`Z`, `CZ`), measured erases with those
fixups, AND-XOR steps over `andSandwichDyn` (`4 T` each), measured erases with a CZ-table fixup,
and the leaf phase plane (Lempel load, affine sweep, `CZ` with a low-bank leaf, unload). Gates
whose wires coincide are skipped, so generated data needs no per-gate proofs; the generator never emits one.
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

local instance (priority := 1000000) instNeZeroTwoPowRouteTagLoadBase (k : ℕ) :
    NeZero (2 ^ k) :=
  ⟨(Nat.two_pow_pos k).ne'⟩

open Solution.SelectSwapQROM (czCircuit andSandwichDyn count_andSandwichDyn_t
  count_andSandwichDyn_toff)
open Solution.XMeasCircuit (xMeasUnloadWireDyn count_xMeasUnloadWireDyn_t
  count_xMeasUnloadWireDyn_toff)

/-! ## CNOT lists -/

/-- CNOTs `(control, target)` in list order; a pair with equal wires is skipped. -/
def liECnots {n : ℕ} : List (Wire n × Wire n) → Circuit n
  | [] => .identity
  | p :: ps => if h : p.1 = p.2 then liECnots ps else Circuit.CNOT p.1 p.2 h ;;ᶜ liECnots ps

@[simp]
theorem liECnots_count_t {n : ℕ} (ps : List (Wire n × Wire n)) : (liECnots ps).count .T = 0 := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [liECnots]
    by_cases h : p.1 = p.2
    · rw [dif_pos h]; exact ih
    · rw [dif_neg h, Circuit.count_seq, ih]; rfl

@[simp]
theorem liECnots_count_toff {n : ℕ} (ps : List (Wire n × Wire n)) :
    (liECnots ps).count .TOFF = 0 := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [liECnots]
    by_cases h : p.1 = p.2
    · rw [dif_pos h]; exact ih
    · rw [dif_neg h, Circuit.count_seq, ih]; rfl

/-! ## Truncated unary banks -/

/-- One bank level: the Clifford dummy-row fix (run first), then the `dWExpandDet1` split. -/
structure LiETreeStep (n : ℕ) where
  /-- CNOTs folding the dropped rails into the dummy parent of this level. -/
  fix : List (Wire n × Wire n)
  /-- The split level. -/
  lev : WLevel n

/-- The bank levels in order. -/
def liETreeDyn {Var : Type} {n : ℕ} (v : Var) : List (LiETreeStep n) → DynamicCircuit Var n
  | [] => .circuit .identity
  | s :: ss => .seq (.circuit (liECnots s.fix))
      (.seq (dWExpandDet1 v s.lev.R s.lev.ctrl s.lev.w0 s.lev.w1 s.lev.qEnc s.lev.valid)
        (liETreeDyn v ss))

theorem liETreeDyn_count_t {Var : Type} {n : ℕ} (v : Var) (ss : List (LiETreeStep n)) :
    (liETreeDyn v ss).count .T = 2 * (ss.map fun s ↦ s.lev.R).sum := by
  induction ss with
  | nil => rfl
  | cons s ss ih =>
    simp only [liETreeDyn]
    simp only [DynamicCircuit.count, liECnots_count_t, dWExpandDet1_count_t, ih, List.map_cons,
      List.sum_cons]
    ring

theorem liETreeDyn_count_toff {Var : Type} {n : ℕ} (v : Var) (ss : List (LiETreeStep n)) :
    (liETreeDyn v ss).count .TOFF = 0 := by
  induction ss with
  | nil => rfl
  | cons s ss ih =>
    simp only [liETreeDyn]
    simp only [DynamicCircuit.count, liECnots_count_toff, dWExpandDet1_count_toff, ih]

/-- Bank load: roots `r1 = top`, `r0 = ¬top`, the levels, then the final dummy-row fix. -/
def liEBankDyn {Var : Type} {n : ℕ} (v : Var) (top r0 r1 : Wire n) (ss : List (LiETreeStep n))
    (fin : List (Wire n × Wire n)) : DynamicCircuit Var n :=
  .seq (.circuit (liECnots [(top, r1), (top, r0)] ;;ᶜ Circuit.X r0))
    (.seq (liETreeDyn v ss) (.circuit (liECnots fin)))

theorem liEBankDyn_count_t {Var : Type} {n : ℕ} (v : Var) (top r0 r1 : Wire n)
    (ss : List (LiETreeStep n)) (fin : List (Wire n × Wire n)) :
    (liEBankDyn v top r0 r1 ss fin).count .T = 2 * (ss.map fun s ↦ s.lev.R).sum := by
  rw [liEBankDyn]
  simp only [DynamicCircuit.count, Circuit.count_seq, liECnots_count_t, liETreeDyn_count_t]
  have hx : (Circuit.X r0).count .T = 0 := rfl
  rw [hx]
  ring

theorem liEBankDyn_count_toff {Var : Type} {n : ℕ} (v : Var) (top r0 r1 : Wire n)
    (ss : List (LiETreeStep n)) (fin : List (Wire n × Wire n)) :
    (liEBankDyn v top r0 r1 ss fin).count .TOFF = 0 := by
  rw [liEBankDyn]
  simp only [DynamicCircuit.count, Circuit.count_seq, liECnots_count_toff, liETreeDyn_count_toff]
  have hx : (Circuit.X r0).count .TOFF = 0 := rfl
  rw [hx]

/-! ## Measured bank inverse -/

/-- X-erase of a right child `r = ctrl ∧ par` with the `CZ(ctrl, par)` fixup (`0 T`). -/
def liEEraseCz {Var : Type} {n : ℕ} (v : Var) (c p r : Wire n) : DynamicCircuit Var n :=
  if h : c = p then .circuit .identity else xMeasUnloadWireDyn v r (.circuit (czCircuit c p h))

@[simp]
theorem liEEraseCz_count_t {Var : Type} {n : ℕ} (v : Var) (c p r : Wire n) :
    (liEEraseCz v c p r).count .T = 0 := by
  rw [liEEraseCz]
  by_cases h : c = p
  · rw [dif_pos h]; rfl
  · rw [dif_neg h]; exact count_xMeasUnload_cz_t v r c p h

@[simp]
theorem liEEraseCz_count_toff {Var : Type} {n : ℕ} (v : Var) (c p r : Wire n) :
    (liEEraseCz v c p r).count .TOFF = 0 := by
  rw [liEEraseCz]
  by_cases h : c = p
  · rw [dif_pos h]; rfl
  · rw [dif_neg h]; simp

/-- Inverse of one split level on triples `(ctrl, parent, right)`: `CNOT right → parent`, then
the measured erase of `right`. -/
def liEUnsplit {Var : Type} {n : ℕ} (v : Var) :
    List (Wire n × Wire n × Wire n) → DynamicCircuit Var n
  | [] => .circuit .identity
  | t :: ts => .seq (.circuit (liECnots [(t.2.2, t.2.1)]))
      (.seq (liEEraseCz v t.1 t.2.1 t.2.2) (liEUnsplit v ts))

@[simp]
theorem liEUnsplit_count_t {Var : Type} {n : ℕ} (v : Var) (ts : List (Wire n × Wire n × Wire n)) :
    (liEUnsplit v ts).count .T = 0 := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    simp only [liEUnsplit]
    simp only [DynamicCircuit.count, liECnots_count_t, liEEraseCz_count_t, ih]

@[simp]
theorem liEUnsplit_count_toff {Var : Type} {n : ℕ} (v : Var)
    (ts : List (Wire n × Wire n × Wire n)) : (liEUnsplit v ts).count .TOFF = 0 := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    simp only [liEUnsplit]
    simp only [DynamicCircuit.count, liECnots_count_toff, liEEraseCz_count_toff, ih]

/-- Inverse levels, last level first: each level's unsplit, then the inverse of its fix. -/
def liEUnlevels {Var : Type} {n : ℕ} (v : Var) :
    List (List (Wire n × Wire n × Wire n) × List (Wire n × Wire n)) → DynamicCircuit Var n
  | [] => .circuit .identity
  | u :: us => .seq (liEUnsplit v u.1) (.seq (.circuit (liECnots u.2)) (liEUnlevels v us))

@[simp]
theorem liEUnlevels_count_t {Var : Type} {n : ℕ} (v : Var)
    (us : List (List (Wire n × Wire n × Wire n) × List (Wire n × Wire n))) :
    (liEUnlevels v us).count .T = 0 := by
  induction us with
  | nil => rfl
  | cons u us ih =>
    simp only [liEUnlevels]
    simp only [DynamicCircuit.count, liEUnsplit_count_t, liECnots_count_t, ih]

@[simp]
theorem liEUnlevels_count_toff {Var : Type} {n : ℕ} (v : Var)
    (us : List (List (Wire n × Wire n × Wire n) × List (Wire n × Wire n))) :
    (liEUnlevels v us).count .TOFF = 0 := by
  induction us with
  | nil => rfl
  | cons u us ih =>
    simp only [liEUnlevels]
    simp only [DynamicCircuit.count, liEUnsplit_count_toff, liECnots_count_toff, ih]

/-- Measured bank inverse: undo the final fix, the levels in reverse, then the roots. -/
def liEUnbankDyn {Var : Type} {n : ℕ} (v : Var) (top r0 r1 : Wire n)
    (us : List (List (Wire n × Wire n × Wire n) × List (Wire n × Wire n)))
    (fin : List (Wire n × Wire n)) : DynamicCircuit Var n :=
  .seq (.circuit (liECnots fin))
    (.seq (liEUnlevels v us) (.circuit (Circuit.X r0 ;;ᶜ liECnots [(top, r0), (top, r1)])))

@[simp]
theorem liEUnbankDyn_count_t {Var : Type} {n : ℕ} (v : Var) (top r0 r1 : Wire n)
    (us : List (List (Wire n × Wire n × Wire n) × List (Wire n × Wire n)))
    (fin : List (Wire n × Wire n)) : (liEUnbankDyn v top r0 r1 us fin).count .T = 0 := by
  rw [liEUnbankDyn]
  simp only [DynamicCircuit.count, Circuit.count_seq, liECnots_count_t, liEUnlevels_count_t]
  have hx : (Circuit.X r0).count .T = 0 := rfl
  rw [hx]

@[simp]
theorem liEUnbankDyn_count_toff {Var : Type} {n : ℕ} (v : Var) (top r0 r1 : Wire n)
    (us : List (List (Wire n × Wire n × Wire n) × List (Wire n × Wire n)))
    (fin : List (Wire n × Wire n)) : (liEUnbankDyn v top r0 r1 us fin).count .TOFF = 0 := by
  rw [liEUnbankDyn]
  simp only [DynamicCircuit.count, Circuit.count_seq, liECnots_count_toff, liEUnlevels_count_toff]
  have hx : (Circuit.X r0).count .TOFF = 0 := rfl
  rw [hx]

/-! ## Lempel table planes -/

/-- Typed control wire for target `t`; the target itself (never emitted) maps to `d`. -/
def liECtrl {n : ℕ} (t d : Wire n) (hd : d ≠ t) (w : Wire n) : CtrlWire n t :=
  if h : w = t then ⟨d, hd⟩ else ⟨w, h⟩

/-- Constant-free affine pairs from raw wire lists. -/
def liEPairs {n : ℕ} (t d : Wire n) (hd : d ≠ t) (raw : List (List (Wire n) × List (Wire n))) :
    List (AffPair (CtrlWire n t)) :=
  raw.map fun p ↦ ((false, p.1.map (liECtrl t d hd)), (false, p.2.map (liECtrl t d hd)))

@[simp]
theorem liEPairs_length {n : ℕ} (t d : Wire n) (hd : d ≠ t)
    (raw : List (List (Wire n) × List (Wire n))) : (liEPairs t d hd raw).length = raw.length := by
  simp [liEPairs]

/-- One table plane: Lempel load of the paired bit into `out`, the affine CNOT sweep into `out`,
then the measured erase of `t` with the `andPairsC` fixup. -/
def liEPlaneDyn {Var : Type} {n : ℕ} (v : Var) (t out : Wire n) (hto : t ≠ out)
    (ps : List (AffPair (CtrlWire n t))) (aff : List (Wire n)) : DynamicCircuit Var n :=
  .seq (.circuit (hLoadXorC t out hto ps))
    (.seq (.circuit (liECnots (aff.map fun w ↦ (w, out))))
      (xMeasUnloadWireDyn v t (.circuit (andPairsC t ps))))

theorem liEPlaneDyn_count_t {Var : Type} {n : ℕ} (v : Var) (t out : Wire n) (hto : t ≠ out)
    (ps : List (AffPair (CtrlWire n t))) (aff : List (Wire n)) :
    (liEPlaneDyn v t out hto ps aff).count .T = 2 * ps.length + 2 := by
  rw [liEPlaneDyn]
  simp only [DynamicCircuit.count, count_hLoadXorC_t, liECnots_count_t,
    count_xMeasUnload_andPairs_t, Nat.add_zero]

theorem liEPlaneDyn_count_toff {Var : Type} {n : ℕ} (v : Var) (t out : Wire n) (hto : t ≠ out)
    (ps : List (AffPair (CtrlWire n t))) (aff : List (Wire n)) :
    (liEPlaneDyn v t out hto ps aff).count .TOFF = 0 := by
  rw [liEPlaneDyn]
  have h1 : (hLoadXorC t out hto ps).count .TOFF = 0 := by
    rw [hLoadXorC, Circuit.count_seq, count_hGadLempelC_toff]; rfl
  simp only [DynamicCircuit.count, h1, liECnots_count_toff,
    count_xMeasUnloadWireDyn_toff, count_andPairsCirc_toff, Nat.add_zero]

/-- Planes `(out, raw pairs, affine wires)` in order; a plane whose output is `t` is skipped. -/
def liEPlanesDyn {Var : Type} {n : ℕ} (v : Var) (t d : Wire n) (hd : d ≠ t) :
    List (Wire n × List (List (Wire n) × List (Wire n)) × List (Wire n)) → DynamicCircuit Var n
  | [] => .circuit .identity
  | p :: ps => .seq
      (if h : t = p.1 then .circuit .identity else liEPlaneDyn v t p.1 h (liEPairs t d hd p.2.1) p.2.2)
      (liEPlanesDyn v t d hd ps)

theorem liEPlanesDyn_count_t {Var : Type} {n : ℕ} (v : Var) (t d : Wire n) (hd : d ≠ t)
    (ps : List (Wire n × List (List (Wire n) × List (Wire n)) × List (Wire n))) :
    (liEPlanesDyn v t d hd ps).count .T =
      (ps.map fun p ↦ if t = p.1 then 0 else 2 * p.2.1.length + 2).sum := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [liEPlanesDyn, DynamicCircuit.count, ih, List.map_cons, List.sum_cons]
    by_cases h : t = p.1
    · rw [dif_pos h, if_pos h]; rfl
    · rw [dif_neg h, if_neg h, liEPlaneDyn_count_t, liEPairs_length]

theorem liEPlanesDyn_count_toff {Var : Type} {n : ℕ} (v : Var) (t d : Wire n) (hd : d ≠ t)
    (ps : List (Wire n × List (List (Wire n) × List (Wire n)) × List (Wire n))) :
    (liEPlanesDyn v t d hd ps).count .TOFF = 0 := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [liEPlanesDyn, DynamicCircuit.count, ih]
    by_cases h : t = p.1
    · rw [dif_pos h]; rfl
    · rw [dif_neg h, liEPlaneDyn_count_toff]

/-! ## Phase tables -/

/-- The basis state with exactly the wires `a` and `b` set. -/
def liEOneHot {n : ℕ} (a b : Wire n) : BitAssignment n := fun w ↦ if w = a ∨ w = b then 1 else 0

/-- The accumulated Lempel sign of a list of planes on the bank sector `(rows i, cols j)`. -/
def liESignTab {n H L : ℕ} (t d : Wire n) (hd : d ≠ t) (rows : QRegister H n)
    (cols : QRegister L n) (planes : List (List (List (Wire n) × List (Wire n)))) :
    Fin H → Fin L → ZMod 2 := fun i j ↦
  b2z ((planes.map fun raw ↦
    hGadLempelSign t (liEPairs t d hd raw) (liEOneHot (rows i) (cols j))).foldr xor false)

/-! ## Certificate helpers -/

/-- Value loaded into a plane's output on a basis input: paired bit XOR affine parity. -/
def liEPlaneVal {n : ℕ} (t d : Wire n) (hd : d ≠ t) (raw : List (List (Wire n) × List (Wire n)))
    (aff : List (Wire n)) (β : BitAssignment n) : Bool :=
  xor (xorPairs (fun c ↦ z2b (β c.1)) (liEPairs t d hd raw)) (evLin (fun w ↦ z2b (β w)) aff)

/-- Every `x` of the chunk `[w c, w c + w)` satisfies `f`. -/
def liEChunk (w c : ℕ) (f : ℕ → Bool) : Bool := (List.range w).all fun i ↦ f (w * c + i)

theorem liEChunk_all {f : ℕ → Bool} {w K : ℕ} (hw : 0 < w)
    (h : ∀ c, c < K → liEChunk w c f = true) (x : ℕ) (hx : x < w * K) : f x = true := by
  have hc := h (x / w) (by
    rcases Nat.lt_or_ge (x / w) K with h1 | h1
    · exact h1
    · exfalso
      have := Nat.div_mul_le_self x w
      have := Nat.mul_le_mul_right w h1
      have := (Nat.div_lt_iff_lt_mul hw).2 (by rw [Nat.mul_comm] at hx; exact hx)
      omega)
  rw [liEChunk, List.all_eq_true] at hc
  have := hc (x % w) (List.mem_range.mpr (Nat.mod_lt _ hw))
  rwa [Nat.div_add_mod] at this

/-! ## Diagonal Clifford fixups and measured erases -/

/-- `Z` on each wire, in list order (`0 T`). -/
def liEZs {n : ℕ} : List (Wire n) → Circuit n
  | [] => .identity
  | w :: ws => Circuit.Z w ;;ᶜ liEZs ws

@[simp]
theorem liEZs_count_t {n : ℕ} (ws : List (Wire n)) : (liEZs ws).count .T = 0 := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    rw [liEZs, Circuit.count_seq, ih]
    rfl

@[simp]
theorem liEZs_count_toff {n : ℕ} (ws : List (Wire n)) : (liEZs ws).count .TOFF = 0 := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    rw [liEZs, Circuit.count_seq, ih]
    rfl

/-- `CZ` on each pair, in list order; a pair with equal wires is skipped (`0 T`). -/
def liECzs {n : ℕ} : List (Wire n × Wire n) → Circuit n
  | [] => .identity
  | p :: ps => if h : p.1 = p.2 then liECzs ps else czCircuit p.1 p.2 h ;;ᶜ liECzs ps

@[simp]
theorem liECzs_count_t {n : ℕ} (ps : List (Wire n × Wire n)) : (liECzs ps).count .T = 0 := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [liECzs]
    by_cases h : p.1 = p.2
    · rw [dif_pos h]; exact ih
    · rw [dif_neg h, Circuit.count_seq, ih, Solution.SelectSwapQROM.count_czCircuit_t]

@[simp]
theorem liECzs_count_toff {n : ℕ} (ps : List (Wire n × Wire n)) :
    (liECzs ps).count .TOFF = 0 := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [liECzs]
    by_cases h : p.1 = p.2
    · rw [dif_pos h]; exact ih
    · rw [dif_neg h, Circuit.count_seq, ih, Solution.SelectSwapQROM.count_czCircuit_toff]

/-- Measured erases `(wire, Z wires, CZ pairs)` in list order: X-measurement of the wire with the
diagonal fixup `Z zs; CZ czs` (`0 T`). -/
def liEMeasErases {Var : Type} {n : ℕ} (v : Var) :
    List (Wire n × List (Wire n) × List (Wire n × Wire n)) → DynamicCircuit Var n
  | [] => .circuit .identity
  | e :: es => .seq (xMeasUnloadWireDyn v e.1 (.circuit (liEZs e.2.1 ;;ᶜ liECzs e.2.2)))
      (liEMeasErases v es)

@[simp]
theorem liEMeasErases_count_t {Var : Type} {n : ℕ} (v : Var)
    (es : List (Wire n × List (Wire n) × List (Wire n × Wire n))) :
    (liEMeasErases v es).count .T = 0 := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    simp only [liEMeasErases, DynamicCircuit.count, count_xMeasUnloadWireDyn_t,
      Circuit.count_seq, liEZs_count_t, liECzs_count_t, ih]

@[simp]
theorem liEMeasErases_count_toff {Var : Type} {n : ℕ} (v : Var)
    (es : List (Wire n × List (Wire n) × List (Wire n × Wire n))) :
    (liEMeasErases v es).count .TOFF = 0 := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    simp only [liEMeasErases, DynamicCircuit.count, count_xMeasUnloadWireDyn_toff,
      Circuit.count_seq, liEZs_count_toff, liECzs_count_toff, ih]

/-! ## AND-XOR steps -/

/-- One AND-XOR step: CNOTs `pre`, then `tgt ⊕= c₁ ∧ c₂` through the clean ancilla `anc`
(`andSandwichDyn` with body `CNOT anc → tgt`), then CNOTs `post`. -/
structure LiEAnd (n : ℕ) where
  /-- CNOTs before the AND. -/
  pre : List (Wire n × Wire n)
  /-- First AND control. -/
  c₁ : Wire n
  /-- Second AND control. -/
  c₂ : Wire n
  /-- Clean ancilla. -/
  anc : Wire n
  /-- XOR target. -/
  tgt : Wire n
  /-- CNOTs after the AND. -/
  post : List (Wire n × Wire n)

/-- The AND-XOR step; the AND is skipped unless the four wires are distinct as required. -/
def liEAndDyn {Var : Type} {n : ℕ} (v : Var) (a : LiEAnd n) : DynamicCircuit Var n :=
  .seq (.circuit (liECnots a.pre))
    (.seq (if h : a.c₁ ≠ a.c₂ ∧ a.c₁ ≠ a.anc ∧ a.c₂ ≠ a.anc ∧ a.anc ≠ a.tgt then
        andSandwichDyn v a.c₁ a.c₂ a.anc h.1 h.2.1 h.2.2.1
          (.circuit (Circuit.CNOT a.anc a.tgt h.2.2.2))
      else .circuit .identity)
      (.circuit (liECnots a.post)))

theorem liEAndDyn_count_t {Var : Type} {n : ℕ} (v : Var) (a : LiEAnd n) :
    (liEAndDyn v a).count .T =
      if a.c₁ ≠ a.c₂ ∧ a.c₁ ≠ a.anc ∧ a.c₂ ≠ a.anc ∧ a.anc ≠ a.tgt then 4 else 0 := by
  rw [liEAndDyn]
  by_cases h : a.c₁ ≠ a.c₂ ∧ a.c₁ ≠ a.anc ∧ a.c₂ ≠ a.anc ∧ a.anc ≠ a.tgt
  · rw [dif_pos h, if_pos h]
    simp only [DynamicCircuit.count, liECnots_count_t, count_andSandwichDyn_t]
    rfl
  · rw [dif_neg h, if_neg h]
    simp only [DynamicCircuit.count, liECnots_count_t]
    rfl

theorem liEAndDyn_count_toff {Var : Type} {n : ℕ} (v : Var) (a : LiEAnd n) :
    (liEAndDyn v a).count .TOFF = 0 := by
  rw [liEAndDyn]
  by_cases h : a.c₁ ≠ a.c₂ ∧ a.c₁ ≠ a.anc ∧ a.c₂ ≠ a.anc ∧ a.anc ≠ a.tgt
  · rw [dif_pos h]
    simp only [DynamicCircuit.count, liECnots_count_toff, count_andSandwichDyn_toff]
    rfl
  · rw [dif_neg h]
    simp only [DynamicCircuit.count, liECnots_count_toff]
    rfl

/-- AND-XOR steps in list order. -/
def liEAndsDyn {Var : Type} {n : ℕ} (v : Var) : List (LiEAnd n) → DynamicCircuit Var n
  | [] => .circuit .identity
  | a :: as => .seq (liEAndDyn v a) (liEAndsDyn v as)

theorem liEAndsDyn_count_t {Var : Type} {n : ℕ} (v : Var) (as : List (LiEAnd n)) :
    (liEAndsDyn v as).count .T = (as.map fun a ↦
      if a.c₁ ≠ a.c₂ ∧ a.c₁ ≠ a.anc ∧ a.c₂ ≠ a.anc ∧ a.anc ≠ a.tgt then 4 else 0).sum := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    simp only [liEAndsDyn, DynamicCircuit.count, liEAndDyn_count_t, ih, List.map_cons,
      List.sum_cons]

theorem liEAndsDyn_count_toff {Var : Type} {n : ℕ} (v : Var) (as : List (LiEAnd n)) :
    (liEAndsDyn v as).count .TOFF = 0 := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    simp only [liEAndsDyn, DynamicCircuit.count, liEAndDyn_count_toff, ih]

/-! ## Plane erases with a CZ-table fixup -/

/-- Measured erases of the plane outputs, in list order: X-measurement of `out` with the CZ table
of the plane's value on the bank sectors `(rows i, cols j)` (`0 T`). -/
def liEPlaneErases {Var : Type} {n H L : ℕ} (v : Var) (t d : Wire n) (hd : d ≠ t)
    (rows : QRegister H n) (cols : QRegister L n) (hne : ∀ i j, rows i ≠ cols j) :
    List (Wire n × List (List (Wire n) × List (Wire n)) × List (Wire n)) → DynamicCircuit Var n
  | [] => .circuit .identity
  | p :: ps => .seq
      (xMeasUnloadWireDyn v p.1 (.circuit (czTableC rows cols hne
        (fun i j ↦ b2z (liEPlaneVal t d hd p.2.1 p.2.2 (liEOneHot (rows i) (cols j)))))))
      (liEPlaneErases v t d hd rows cols hne ps)

@[simp]
theorem liEPlaneErases_count_t {Var : Type} {n H L : ℕ} (v : Var) (t d : Wire n) (hd : d ≠ t)
    (rows : QRegister H n) (cols : QRegister L n) (hne : ∀ i j, rows i ≠ cols j)
    (ps : List (Wire n × List (List (Wire n) × List (Wire n)) × List (Wire n))) :
    (liEPlaneErases v t d hd rows cols hne ps).count .T = 0 := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [liEPlaneErases, DynamicCircuit.count, count_xMeasUnloadWireDyn_t,
      count_czTableC_t, ih]

@[simp]
theorem liEPlaneErases_count_toff {Var : Type} {n H L : ℕ} (v : Var) (t d : Wire n)
    (hd : d ≠ t) (rows : QRegister H n) (cols : QRegister L n) (hne : ∀ i j, rows i ≠ cols j)
    (ps : List (Wire n × List (List (Wire n) × List (Wire n)) × List (Wire n))) :
    (liEPlaneErases v t d hd rows cols hne ps).count .TOFF = 0 := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [liEPlaneErases, DynamicCircuit.count, count_xMeasUnloadWireDyn_toff,
      count_czTableC_toff, ih]

/-! ## Leaf phase planes -/

/-- One leaf phase plane: Lempel load of the paired bit into `t`, the affine CNOT sweep into `t`,
`CZ(t, low)`, the sweep again, then the measured erase of `t` with the `andPairsC` fixup. The
net phase is `(-1)^(value ∧ low)` up to the Lempel sign. -/
def liELeafPlaneDyn {Var : Type} {n : ℕ} (v : Var) (t low : Wire n) (htl : t ≠ low)
    (ps : List (AffPair (CtrlWire n t))) (aff : List (Wire n)) : DynamicCircuit Var n :=
  .seq (.circuit (hGadLempelC t ps))
    (.seq (.circuit (liECnots (aff.map fun w ↦ (w, t)) ;;ᶜ czCircuit t low htl ;;ᶜ
        liECnots (aff.map fun w ↦ (w, t))))
      (xMeasUnloadWireDyn v t (.circuit (andPairsC t ps))))

theorem liELeafPlaneDyn_count_t {Var : Type} {n : ℕ} (v : Var) (t low : Wire n) (htl : t ≠ low)
    (ps : List (AffPair (CtrlWire n t))) (aff : List (Wire n)) :
    (liELeafPlaneDyn v t low htl ps aff).count .T = 2 * ps.length + 2 := by
  rw [liELeafPlaneDyn]
  simp only [DynamicCircuit.count, count_hGadLempelC_t, Circuit.count_seq, liECnots_count_t,
    Solution.SelectSwapQROM.count_czCircuit_t, count_xMeasUnload_andPairs_t, Nat.add_zero]

theorem liELeafPlaneDyn_count_toff {Var : Type} {n : ℕ} (v : Var) (t low : Wire n)
    (htl : t ≠ low) (ps : List (AffPair (CtrlWire n t))) (aff : List (Wire n)) :
    (liELeafPlaneDyn v t low htl ps aff).count .TOFF = 0 := by
  rw [liELeafPlaneDyn]
  simp only [DynamicCircuit.count, count_hGadLempelC_toff, Circuit.count_seq, liECnots_count_toff,
    Solution.SelectSwapQROM.count_czCircuit_toff, count_xMeasUnloadWireDyn_toff, count_andPairsCirc_toff, Nat.add_zero]

/-- Leaf planes `(low leaf, raw pairs, affine wires)` in order; a plane on `t` is skipped. -/
def liELeafPlanesDyn {Var : Type} {n : ℕ} (v : Var) (t d : Wire n) (hd : d ≠ t) :
    List (Wire n × List (List (Wire n) × List (Wire n)) × List (Wire n)) → DynamicCircuit Var n
  | [] => .circuit .identity
  | p :: ps => .seq
      (if h : t = p.1 then .circuit .identity
        else liELeafPlaneDyn v t p.1 h (liEPairs t d hd p.2.1) p.2.2)
      (liELeafPlanesDyn v t d hd ps)

theorem liELeafPlanesDyn_count_t {Var : Type} {n : ℕ} (v : Var) (t d : Wire n) (hd : d ≠ t)
    (ps : List (Wire n × List (List (Wire n) × List (Wire n)) × List (Wire n))) :
    (liELeafPlanesDyn v t d hd ps).count .T =
      (ps.map fun p ↦ if t = p.1 then 0 else 2 * p.2.1.length + 2).sum := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [liELeafPlanesDyn, DynamicCircuit.count, ih, List.map_cons, List.sum_cons]
    by_cases h : t = p.1
    · rw [dif_pos h, if_pos h]; rfl
    · rw [dif_neg h, if_neg h, liELeafPlaneDyn_count_t, liEPairs_length]

theorem liELeafPlanesDyn_count_toff {Var : Type} {n : ℕ} (v : Var) (t d : Wire n) (hd : d ≠ t)
    (ps : List (Wire n × List (List (Wire n) × List (Wire n)) × List (Wire n))) :
    (liELeafPlanesDyn v t d hd ps).count .TOFF = 0 := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [liELeafPlanesDyn, DynamicCircuit.count, ih]
    by_cases h : t = p.1
    · rw [dif_pos h]; rfl
    · rw [dif_neg h, liELeafPlaneDyn_count_toff]

/-- The basis state with exactly the wires `a`, `b` and `c` set. -/
def liEThreeHot {n : ℕ} (a b c : Wire n) : BitAssignment n :=
  fun w ↦ if w = a ∨ w = b ∨ w = c then 1 else 0

end QC14.RouteA.Prep.Route
