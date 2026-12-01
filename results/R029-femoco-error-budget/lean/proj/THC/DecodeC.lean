/-
Copyright 2026 QC14 contributors. Licensed under the Apache License, Version 2.0.
-/
module

public import THC.CompactWord
public import THC.DecodeM

/-! P4.9a skeleton (lead, from Codex cx_p48f DecodeC.lean with every proof replaced by sorry).
Measured triangular decoder for the compact alias word. FROZEN on lead approval: every `def`,
`abbrev`, `inductive` and `structure` body, and the statements of `runList_decodeSteps`,
`runList_decodeSteps_inverse`, `dcKraus`, `dcGenerated_count_T`, `decodeSteps_count_T`,
`decodeSteps_count_TOFF`. Other theorem statements are draft helpers the worker may change.
`decodeTC` is the generated network's AND count (lead change, replaces the closed-form contract). -/
@[expose] public section

namespace QC14.DecodeC

open QuantumComputation QuantumComputation.Specs Matrix Finset
open QuantumComputation.Specs.TableLookupSteps
open QuantumComputation.Specs.SelectSwapImpl (ac aci ac_append aci_append)
open QC14.WeightsC QC14.PairPrep QC14.PairBlock QC14.AliasCircuitS QC14.CompactWord
open QC14.AliasCircuit (bitN)

inductive dcRef where
  | zero | one | seed (i : ℕ) | raw (i : ℕ) | node (i : ℕ)
  deriving Inhabited, DecidableEq

inductive dcOp where
  | add (x y : dcRef)
  | mul (x y : dcRef)
  deriving Inhabited

abbrev dcBits := Array dcRef
abbrev dcBuild := StateM (Array dcOp)

def dcNode (op : dcOp) : dcBuild dcRef := do
  let ns ← get
  set (ns.push op)
  return .node ns.size

def dcXor (x y : dcRef) := dcNode (.add x y)
def dcAnd (x y : dcRef) := dcNode (.mul x y)
def dcNot (x : dcRef) := dcXor x .one
def dcBit (c i : ℕ) : dcRef := if c.testBit i then .one else .zero
def dcVec (k : ℕ) (f : ℕ → dcRef) : dcBits := (Array.range k).map f
def dcGet (v : dcBits) (k : ℕ) := v[k]?.getD .zero

def dcMux (c u v : dcRef) : dcBuild dcRef := do
  dcXor v (← dcAnd c (← dcXor u v))

def dcBorrow (x y c : dcRef) : dcBuild dcRef := do
  let a ← dcXor (← dcNot x) c
  let b ← dcXor y c
  dcXor c (← dcAnd a b)

def dcSub (u v : dcBits) : dcBuild (dcBits × dcRef) := do
  let mut r := #[]
  let mut c := dcRef.zero
  for b in [:u.size] do
    let x := dcGet u b
    let y := dcGet v b
    r := r.push (← dcXor x (← dcXor y c))
    c ← dcBorrow x y c
  return (r, c)

def dcAddConst (u : dcBits) (constant h : ℕ) : dcBuild dcBits := do
  let mut r := #[]
  let mut c := dcRef.zero
  for b in [:h] do
    let x := dcGet u b
    let y := dcBit constant b
    r := r.push (← dcXor x (← dcXor y c))
    if b+1 < h then
      c ← dcXor c (← dcAnd (← dcXor x c) (← dcXor y c))
  return r

def dcPick (N M a : ℕ) : dcBuild (dcBits × dcRef) := do
  let m := slotBitsS N M
  let t := dcSlotWidth N M
  let (_, c) ← dcSub (dcVec a fun b ↦ .seed (2+m+b)) (dcVec a fun b ↦ .raw (t+2+b))
  let mut y := #[]
  for k in [:t] do
    let x := if k < m then dcRef.seed (2+k) else .zero
    let v ← dcXor (.raw k) (dcBit (dC N M) k)
    y := y.push (← dcMux c x v)
  let z ← dcXor (.raw t) (← dcAnd c (.raw (t+1)))
  return (y, z)

/-- Integer reference behind the truncated bit registers. -/
def dcGreedy : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, j, r => (r,j)
  | k+1, j, r =>
      let v := 2^k
      let step := j*v + dcTri v
      if step ≤ r then dcGreedy k (j+v) (r-step) else dcGreedy k j r

theorem dcTri_add (j v : ℕ) : dcTri (j+v) = dcTri j + j*v + dcTri v := by
  induction v with
  | zero => simp [dcTri]
  | succ v ih =>
    change dcTri ((j+v)+1) = dcTri j + j*(v+1) + dcTri (v+1)
    rw [dcTri_succ, ih, dcTri_succ]
    ring

theorem dcGreedy_spec (k j r i z : ℕ) (hlo : j ≤ z) (hhi : z < j+2^k)
    (hi : i ≤ z) (he : dcTri j + r = dcTri z + i) : dcGreedy k j r = (i,z) := by
  induction k generalizing j r with
  | zero =>
    simp only [pow_zero] at hhi
    have e : j = z := by omega
    subst z
    have hr : r = i := by omega
    simp [dcGreedy, hr]
  | succ k ih =>
    have hbound : z < j+2^k+2^k := by rw [pow_succ] at hhi; omega
    have had := dcTri_add j (2^k)
    have test : j*2^k + dcTri (2^k) ≤ r ↔ j+2^k ≤ z := by
      constructor
      · intro h
        by_contra! low
        have hnext := dcTri_mono.monotone (show z+1 ≤ j+2^k by omega)
        rw [dcTri_succ] at hnext
        omega
      · intro h
        have hprev := dcTri_mono.monotone h
        omega
    change (if j*2^k+dcTri (2^k) ≤ r then dcGreedy k (j+2^k) (r-(j*2^k+dcTri (2^k)))
      else dcGreedy k j r) = _
    by_cases take : j*2^k+dcTri (2^k) ≤ r
    · rw [if_pos take]
      exact ih _ _ (test.mp take) hbound (by omega)
    · rw [if_neg take]
      have small : z < j+2^k := Nat.lt_of_not_ge fun h ↦ take (test.mpr h)
      exact ih _ _ hlo small he

/-- Each of the v increments is at most the final column index. -/
theorem dcGapBound (j v : ℕ) : dcTri (j+v) ≤ dcTri j + v*(j+v) := by
  induction v with
  | zero => simp
  | succ v ih =>
    change dcTri ((j+v)+1) ≤ dcTri j + (v+1)*(j+(v+1))
    rw [dcTri_succ]
    nlinarith

/-- Justifies dropping all bits above q=ell+k+1 on a genuine pair row. -/
theorem dcResidualFits (ell k j z i r : ℕ) (hz : z < 2^ell)
    (hlo : j ≤ z) (hhi : z < j+2^(k+1)) (hi : i ≤ z)
    (he : dcTri j + r = dcTri z + i) : r < 2^(ell+k+1) := by
  have hg := dcGapBound j (z+1-j)
  rw [show j+(z+1-j) = z+1 by omega, dcTri_succ] at hg
  have hv : z+1-j ≤ 2^(k+1) := by omega
  have hp := Nat.mul_le_mul hv (show z+1 ≤ 2^ell from hz)
  have exp : 2^(k+1)*2^ell = 2^(ell+k+1) := by rw [← pow_add]; congr 1; omega
  rw [exp] at hp
  omega

def dcUnrank (ell : ℕ) (diff : dcBits) : dcBuild (dcBits × dcBits) := do
  let mut j := dcVec ell fun _ ↦ .zero
  let mut r := diff
  for k in (List.range ell).reverse do
    let q := ell+k+1
    let lo := k-1
    let mut borrow ← dcNot (dcGet r lo)
    let mut flips := #[]
    for b in [lo+1:q] do
      let x := dcGet r b
      let v ← dcXor (dcGet j (b-k)) (dcBit (dcTri (2^k)) b)
      flips := flips.push (← dcXor v borrow)
      borrow ← dcBorrow x v borrow
    let take ← dcNot borrow
    let mut next := dcVec lo (dcGet r)
    next := next.push (← dcXor (dcGet r lo) take)
    for b in [lo+1:q] do
      next := next.push (← dcXor (dcGet r b) (← dcAnd take (dcGet flips (b-(lo+1)))))
    r := next
    j := dcVec ell fun b ↦ if b = k then take else dcGet j b
  return (dcVec ell (dcGet r), j)

def dcNetwork (N M a : ℕ) : dcBuild dcBits := do
  let m := slotBitsS N M
  let t := dcSlotWidth N M
  let h := highBitsS N M
  let ell := Nat.clog 2 M
  let (y, z) ← dcPick N M a
  let (r, one) ← dcSub y (dcVec t (dcBit N))
  let (_, valid) ← dcSub y (dcVec t (dcBit (dC N M)))
  let (i, j) ← dcUnrank ell r
  let aa ← dcAddConst i N h
  let bb ← dcAddConst j N h
  let mut eqBits := #[]
  for b in [:ell] do
    eqBits := eqBits.push (← dcNot (← dcXor (dcGet i b) (dcGet j b)))
  let mut eq := eqBits[0]?.getD .one
  for b in [1:ell] do
    eq ← dcAnd eq (dcGet eqBits b)
  let spin := dcRef.seed 1
  let tau := dcRef.seed 0
  let diag ← dcAnd (← dcNot one) eq
  let kill ← dcAnd diag (← dcNot (← dcXor spin tau))
  let mut en ← dcAnd valid (← dcNot kill)
  for b in [:extraS N M a] do
    en ← dcAnd en (← dcNot (.seed (2+m+a+b)))
  let first ← dcAnd en one
  let pair ← dcXor en first
  let diagonal ← dcAnd pair eq
  let off ← dcXor pair diagonal
  let spinA ← dcAnd spin (← dcXor first off)
  let spinB ← dcXor (← dcAnd tau off) diagonal
  let mut A := #[spinA]
  let mut B := #[spinB]
  for b in [:h] do
    let c := dcBit (N+M) b
    let u ← dcAnd first (← dcXor (dcGet y b) c)
    let v ← dcAnd pair (← dcXor (dcGet aa b) c)
    A := A.push (← dcXor c (← dcXor u v))
    B := B.push (← dcXor c (← dcAnd pair (← dcXor (dcGet bb b) c)))
  let sign ← dcAnd en z
  return A ++ B ++ #[sign, .zero]

def dcProgram (N M a : ℕ) : dcBits × Array dcOp := (dcNetwork N M a).run #[]

/-- Zero, seeded one, shuttle, then one fresh target per scalar operation. -/
def decWorkC (N M a : ℕ) := 3 + (dcProgram N M a).2.size

def dcAnds (N M a : ℕ) : ℕ :=
  let t := dcSlotWidth N M
  let ell := Nat.clog 2 M
  let h := highBitsS N M
  let trials := ∑ k ∈ Finset.range ell, 2*((ell+k+1)-(k-1)-1)
  a+(t+1)+t+t+trials+2*(h-1)+(ell-1)+(8+extraS N M a)+3*h


/-! Pure semantics of the generated network (worker p49a). A read of a node that is not yet
written evaluates to false, which matches the clean work wire it is placed on. -/

def dcVal (σ w : ℕ) (vs : List Bool) : dcRef → Bool
  | .zero => false
  | .one => true
  | .seed i => σ.testBit i
  | .raw i => w.testBit i
  | .node j => vs.getD j false

def dcEvalOp (E : dcRef → Bool) : dcOp → Bool
  | .add x y => xor (E x) (E y)
  | .mul x y => E x && E y

def dcFold (σ w : ℕ) : List Bool → List dcOp → List Bool
  | vs, [] => vs
  | vs, op :: ops => dcFold σ w (vs ++ [dcEvalOp (dcVal σ w vs) op]) ops

theorem dcFold_length (σ w : ℕ) (vs : List Bool) (l : List dcOp) :
    (dcFold σ w vs l).length = vs.length + l.length := by
  induction l generalizing vs with
  | nil => rfl
  | cons op ops ih =>
    rw [dcFold, ih]
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega

theorem dcGetD_left (vs : List Bool) (e : Bool) {j : ℕ} (hj : j < vs.length) :
    (vs ++ [e]).getD j false = vs.getD j false := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hj]

theorem dcGetD_last (vs : List Bool) (e : Bool) : (vs ++ [e]).getD vs.length false = e := by
  simp [List.getD_eq_getElem?_getD]

theorem dcGetD_out (vs : List Bool) {j : ℕ} (hj : vs.length ≤ j) : vs.getD j false = false := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hj]

/-- Final value of every reference after the whole generated program. -/
def dcEnvP (N M a σ w : ℕ) : dcRef → Bool :=
  dcVal σ w (dcFold σ w [] (dcProgram N M a).2.toList)


/-! Builder semantics (worker p49a). `dcEnv σ w s` evaluates every node of the op array `s`;
`dcEnv_ext` says that values of readable references never change when the array grows. -/

def dcRun {α : Type} (m : dcBuild α) (s : Array dcOp) : α × Array dcOp := m.run s

theorem dcRun_bind {α β : Type} (m : dcBuild α) (f : α → dcBuild β) (s : Array dcOp) :
    dcRun (m >>= f) s = dcRun (f (dcRun m s).1) (dcRun m s).2 := rfl

theorem dcRun_pure {α : Type} (x : α) (s : Array dcOp) :
    dcRun (pure x : dcBuild α) s = (x, s) := rfl

theorem dcRun_node (op : dcOp) (s : Array dcOp) :
    dcRun (dcNode op) s = (.node s.size, s.push op) := rfl

theorem dcFold_append (σ w : ℕ) : ∀ (l₁ l₂ : List dcOp) (vs : List Bool),
    dcFold σ w vs (l₁ ++ l₂) = dcFold σ w (dcFold σ w vs l₁) l₂
  | [], _, _ => rfl
  | _ :: l₁, l₂, _ => dcFold_append σ w l₁ l₂ _

theorem dcFold_ext (σ w : ℕ) : ∀ (l : List dcOp) (vs : List Bool), ∃ t, dcFold σ w vs l = vs ++ t
  | [], vs => ⟨[], by simp [dcFold]⟩
  | op :: l, vs => by
    obtain ⟨t, ht⟩ := dcFold_ext σ w l (vs ++ [dcEvalOp (dcVal σ w vs) op])
    exact ⟨_ :: t, by rw [dcFold, ht, List.append_assoc]; rfl⟩

/-- A reference that is readable once `k` nodes exist. -/
def dcOk (k : ℕ) : dcRef → Prop
  | .node j => j < k
  | _ => True

theorem dcOk_mono {k k' : ℕ} (h : k ≤ k') : ∀ {r : dcRef}, dcOk k r → dcOk k' r
  | .node _, hr => lt_of_lt_of_le hr h
  | .zero, _ => trivial
  | .one, _ => trivial
  | .seed _, _ => trivial
  | .raw _, _ => trivial

def dcOpOk (k : ℕ) : dcOp → Prop
  | .add x y => dcOk k x ∧ dcOk k y
  | .mul x y => dcOk k x ∧ dcOk k y

def dcEnv (σ w : ℕ) (s : Array dcOp) : dcRef → Bool := dcVal σ w (dcFold σ w [] s.toList)

theorem dcFold_size (σ w : ℕ) (s : Array dcOp) : (dcFold σ w [] s.toList).length = s.size := by
  rw [dcFold_length]
  simp

theorem dcEnv_ext (σ w : ℕ) {s s' : Array dcOp} (h : s.toList <+: s'.toList) {r : dcRef}
    (hr : dcOk s.size r) : dcEnv σ w s' r = dcEnv σ w s r := by
  obtain ⟨t, ht⟩ := h
  obtain ⟨u, hu⟩ := dcFold_ext σ w t (dcFold σ w [] s.toList)
  unfold dcEnv
  rw [← ht, dcFold_append, hu]
  cases r with
  | node j =>
    have hl : j < (dcFold σ w [] s.toList).length := by
      rw [dcFold_size]
      exact hr
    simp only [dcVal, List.getD_eq_getElem?_getD, List.getElem?_append_left hl]
  | zero => rfl
  | one => rfl
  | seed i => rfl
  | raw i => rfl

theorem dcEnv_push (σ w : ℕ) (s : Array dcOp) (op : dcOp) :
    dcEnv σ w (s.push op) (.node s.size) = dcEvalOp (dcEnv σ w s) op := by
  unfold dcEnv
  rw [Array.toList_push, dcFold_append]
  simp only [dcFold, dcVal]
  rw [← dcFold_size σ w s, dcGetD_last]

/-- The array `s` is a prefix of the finished array `Q`. -/
def dcIn (Q s : Array dcOp) : Prop := s.toList <+: Q.toList

theorem dcIn_of_push {Q s : Array dcOp} {op : dcOp} (h : dcIn Q (s.push op)) : dcIn Q s := by
  unfold dcIn at h ⊢
  rw [Array.toList_push] at h
  exact (List.prefix_append _ _).trans h

theorem dcIn_of_grow {Q s s' : Array dcOp} (hg : s.toList <+: s'.toList) (h : dcIn Q s') :
    dcIn Q s := hg.trans h

theorem dcGrow_push (s : Array dcOp) (op : dcOp) : s.toList <+: (s.push op).toList := by
  rw [Array.toList_push]
  exact List.prefix_append _ _

/-- The basic rule: in the finished program a node computes its operation. -/
theorem dcNode_sem (σ w : ℕ) {Q s : Array dcOp} {op : dcOp} (h : dcIn Q (s.push op))
    (hop : dcOpOk s.size op) : dcEnv σ w Q (.node s.size) = dcEvalOp (dcEnv σ w Q) op := by
  have h0 : s.toList <+: Q.toList := dcIn_of_push h
  rw [dcEnv_ext σ w h (show dcOk (s.push op).size (.node s.size) by
    simp only [dcOk, Array.size_push]
    omega), dcEnv_push]
  cases op with
  | add x y =>
    simp only [dcEvalOp]
    rw [dcEnv_ext σ w h0 hop.1, dcEnv_ext σ w h0 hop.2]
  | mul x y =>
    simp only [dcEvalOp]
    rw [dcEnv_ext σ w h0 hop.1, dcEnv_ext σ w h0 hop.2]

theorem dcXor_sem (σ w : ℕ) {Q s : Array dcOp} {x y : dcRef}
    (h : dcIn Q (dcRun (dcXor x y) s).2) (hx : dcOk s.size x) (hy : dcOk s.size y) :
    dcEnv σ w Q (dcRun (dcXor x y) s).1 = xor (dcEnv σ w Q x) (dcEnv σ w Q y) :=
  dcNode_sem σ w h ⟨hx, hy⟩

theorem dcAnd_sem (σ w : ℕ) {Q s : Array dcOp} {x y : dcRef}
    (h : dcIn Q (dcRun (dcAnd x y) s).2) (hx : dcOk s.size x) (hy : dcOk s.size y) :
    dcEnv σ w Q (dcRun (dcAnd x y) s).1 = (dcEnv σ w Q x && dcEnv σ w Q y) :=
  dcNode_sem σ w h ⟨hx, hy⟩

theorem dcOk_push {s : Array dcOp} {op : dcOp} {r : dcRef} (h : dcOk s.size r) :
    dcOk (s.push op).size r :=
  dcOk_mono (by simp) h

theorem dcOk_node (s : Array dcOp) (op : dcOp) : dcOk (s.push op).size (.node s.size) := by
  simp [dcOk]

syntax "dc_ok" : tactic
macro_rules
  | `(tactic| dc_ok) => `(tactic| first | assumption | trivial | exact dcOk_node _ _ |
      (apply dcOk_push; dc_ok))

theorem dcGrow_trans {s₁ s₂ s₃ : Array dcOp} (h₁ : s₁.toList <+: s₂.toList)
    (h₂ : s₂.toList <+: s₃.toList) : s₁.toList <+: s₃.toList := h₁.trans h₂

syntax "dc_grow" : tactic
macro_rules
  | `(tactic| dc_grow) => `(tactic| first | exact List.prefix_refl _ |
      (refine dcGrow_trans ?_ (dcGrow_push _ _); dc_grow))

/-- Borrow out of one subtractor bit. -/
theorem dcBorrow_spec (σ w : ℕ) (Q : Array dcOp) (x y c : dcRef) (s : Array dcOp)
    (hx : dcOk s.size x) (hy : dcOk s.size y) (hc : dcOk s.size c) :
    (dcRun (dcBorrow x y c) s).2.size = s.size + 5 ∧
    s.toList <+: (dcRun (dcBorrow x y c) s).2.toList ∧
    dcOk (dcRun (dcBorrow x y c) s).2.size (dcRun (dcBorrow x y c) s).1 ∧
    (dcIn Q (dcRun (dcBorrow x y c) s).2 →
      dcEnv σ w Q (dcRun (dcBorrow x y c) s).1 =
        xor (dcEnv σ w Q c) ((xor (!dcEnv σ w Q x) (dcEnv σ w Q c)) &&
          (xor (dcEnv σ w Q y) (dcEnv σ w Q c)))) := by
  simp only [dcBorrow, dcNot, dcXor, dcAnd, dcRun_bind, dcRun_node]
  refine ⟨by simp, ?_, by dc_ok, fun h ↦ ?_⟩
  · exact dcGrow_trans (dcGrow_push _ _) (dcGrow_trans (dcGrow_push _ _) (dcGrow_trans
      (dcGrow_push _ _) (dcGrow_trans (dcGrow_push _ _) (dcGrow_push _ _))))
  have h4 := dcIn_of_push h
  have h3 := dcIn_of_push h4
  have h2 := dcIn_of_push h3
  have h1 := dcIn_of_push h2
  rw [dcNode_sem σ w h (by constructor <;> dc_ok), dcEvalOp, dcNode_sem σ w h4 (by constructor <;> dc_ok),
    dcEvalOp, dcNode_sem σ w h3 (by constructor <;> dc_ok), dcEvalOp,
    dcNode_sem σ w h2 (by constructor <;> dc_ok), dcEvalOp, dcNode_sem σ w h1 (by constructor <;> dc_ok),
    dcEvalOp]
  simp only [dcEnv, dcVal]
  cases dcVal σ w (dcFold σ w [] Q.toList) x <;> rfl

/-- One subtractor bit: x + 2 c' = y + c + r. -/
theorem dcSubBit (x y c : Bool) :
    x.toNat + 2 * (xor c ((xor (!x) c) && (xor y c))).toNat =
      y.toNat + c.toNat + (xor x (xor y c)).toNat := by
  cases x <;> cases y <;> cases c <;> rfl

theorem dcGet_push (r : dcBits) (x : dcRef) (b : ℕ) :
    dcGet (r.push x) b = if b < r.size then dcGet r b else if b = r.size then x else .zero := by
  unfold dcGet
  rw [Array.getElem?_push]
  by_cases h1 : b < r.size
  · rw [if_neg (by omega), if_pos h1]
  · rw [if_neg h1]
    by_cases h2 : b = r.size
    · rw [if_pos h2, if_pos h2]
      rfl
    · rw [if_neg h2, if_neg h2, Array.getElem?_eq_none (by omega)]
      rfl

/-- Little-endian value of the first `j` references `f 0, ..., f (j-1)`. -/
def dcNum (F : dcRef → Bool) (f : ℕ → dcRef) (j : ℕ) : ℕ :=
  ∑ b ∈ Finset.range j, (F (f b)).toNat * 2^b

theorem dcNum_succ (F : dcRef → Bool) (f : ℕ → dcRef) (j : ℕ) :
    dcNum F f (j+1) = dcNum F f j + (F (f j)).toNat * 2^j :=
  Finset.sum_range_succ _ _

theorem dcNum_congr (F : dcRef → Bool) {f g : ℕ → dcRef} {j : ℕ}
    (h : ∀ b < j, F (f b) = F (g b)) : dcNum F f j = dcNum F g j :=
  Finset.sum_congr rfl (fun b hb ↦ by rw [h b (Finset.mem_range.mp hb)])

theorem dcNum_lt (F : dcRef → Bool) (f : ℕ → dcRef) (j : ℕ) : dcNum F f j < 2^j := by
  induction j with
  | zero => simp [dcNum]
  | succ j ih =>
    rw [dcNum_succ, pow_succ]
    have := Bool.toNat_le (F (f j))
    nlinarith

theorem dcRun_forIn_concat {β : Type} (f : ℕ → β → dcBuild (ForInStep β))
    (hy : ∀ a p s, ∃ q, (dcRun (f a p) s).1 = ForInStep.yield q) (x : ℕ) :
    ∀ (l : List ℕ) (b : β) (s : Array dcOp), dcRun (forIn (l ++ [x]) b f) s =
      dcRun (forIn [x] (dcRun (forIn l b f) s).1 f) (dcRun (forIn l b f) s).2
  | [], b, s => rfl
  | a :: l, b, s => by
    obtain ⟨q, hq⟩ := hy a b s
    have e1 : dcRun (forIn (a :: l) b f) s = dcRun (forIn l q f) (dcRun (f a b) s).2 := by
      rw [List.forIn_cons, dcRun_bind, hq]
    have e2 : dcRun (forIn (a :: l ++ [x]) b f) s = dcRun (forIn (l ++ [x]) q f) (dcRun (f a b) s).2 := by
      rw [List.cons_append, List.forIn_cons, dcRun_bind, hq]
    rw [e1, e2]
    exact dcRun_forIn_concat f hy x l q _

def dcSubBody (u v : dcBits) (b : ℕ) (p : dcBits × dcRef) :
    dcBuild (ForInStep (dcBits × dcRef)) := do
  let n ← dcXor (dcGet u b) (← dcXor (dcGet v b) p.2)
  let c ← dcBorrow (dcGet u b) (dcGet v b) p.2
  pure (ForInStep.yield (p.1.push n, c))

theorem dcSub_eq (u v : dcBits) (s : Array dcOp) :
    dcRun (dcSub u v) s =
      dcRun (forIn (List.range' 0 u.size) ((#[] : dcBits), dcRef.zero) (dcSubBody u v)) s := by
  show dcRun (forIn [:u.size] ((#[] : dcBits), dcRef.zero) (dcSubBody u v) >>=
    fun p ↦ pure (p.1, p.2)) s = _
  have hs : [:u.size].size = u.size := by simp [Std.Legacy.Range.size]
  simp only [dcRun_bind, dcRun_pure, Std.Legacy.Range.forIn_eq_forIn_range', Prod.mk.eta]
  rw [hs]

theorem dcSub_loop (σ w : ℕ) (Q : Array dcOp) (u v : dcBits) (s : Array dcOp)
    (hu : ∀ b, dcOk s.size (dcGet u b)) (hv : ∀ b, dcOk s.size (dcGet v b)) (j : ℕ) :
    let p := dcRun (forIn (List.range' 0 j) ((#[] : dcBits), dcRef.zero) (dcSubBody u v)) s
    p.2.size = s.size + 7*j ∧ s.toList <+: p.2.toList ∧ p.1.1.size = j ∧
      (∀ b, dcOk p.2.size (dcGet p.1.1 b)) ∧ dcOk p.2.size p.1.2 ∧
      (dcIn Q p.2 → dcNum (dcEnv σ w Q) (dcGet u) j + 2^j * (dcEnv σ w Q p.1.2).toNat =
        dcNum (dcEnv σ w Q) (dcGet v) j + dcNum (dcEnv σ w Q) (dcGet p.1.1) j) := by
  induction j with
  | zero =>
    simp only [List.range'_zero, List.forIn_nil, dcRun_pure]
    refine ⟨by simp, List.prefix_refl _, rfl, fun b ↦ by simp [dcGet, dcOk], trivial,
      fun _ ↦ by simp [dcNum, dcEnv, dcVal]⟩
  | succ j ih =>
    rw [List.range'_concat, dcRun_forIn_concat _ (fun _ _ _ ↦ ⟨_, rfl⟩)]
    generalize hp : dcRun (forIn (List.range' 0 j) ((#[] : dcBits), dcRef.zero) (dcSubBody u v)) s
      = p at ih
    obtain ⟨⟨r, c⟩, s₁⟩ := p
    obtain ⟨hsz, hg, hr, hrok, hcok, hval⟩ := ih
    simp only [Nat.zero_add, Nat.one_mul, List.forIn_cons, List.forIn_nil, dcRun_bind,
      dcSubBody, dcXor, dcRun_node, dcRun_pure] at *
    have hu₁ : dcOk s₁.size (dcGet u j) := dcOk_mono (by omega) (hu j)
    have hv₁ : dcOk s₁.size (dcGet v j) := dcOk_mono (by omega) (hv j)
    set s₂ := (s₁.push (.add (dcGet v j) c)).push (.add (dcGet u j) (.node s₁.size)) with hs₂def
    have hu₂ : dcOk s₂.size (dcGet u j) := by dc_ok
    have hv₂ : dcOk s₂.size (dcGet v j) := by dc_ok
    have hc₂ : dcOk s₂.size c := by dc_ok
    obtain ⟨bsz, bg, bok, bval⟩ := dcBorrow_spec σ w Q (dcGet u j) (dcGet v j) c s₂ hu₂ hv₂ hc₂
    have g₂ : s₁.toList <+: s₂.toList :=
      dcGrow_trans (dcGrow_push _ _) (dcGrow_push _ _)
    have hs₂ : s₂.size = s₁.size + 2 := by simp [hs₂def]
    refine ⟨by omega, dcGrow_trans hg (dcGrow_trans g₂ bg), by simp [hr], fun b ↦ ?_, bok, fun hQ ↦ ?_⟩
    · rw [dcGet_push]
      split_ifs with h1 h2
      · exact dcOk_mono (by omega) (hrok b)
      · have hn : dcOk s₂.size (.node (s₁.push (.add (dcGet v j) c)).size) := dcOk_node _ _
        exact dcOk_mono (by omega) hn
      · trivial
    · have hQ₂ : dcIn Q s₂ := dcIn_of_grow bg hQ
      have hQ₁ : dcIn Q s₁ := dcIn_of_push (dcIn_of_push hQ₂)
      have e2 := dcNode_sem σ w hQ₂ (show dcOpOk (s₁.push (.add (dcGet v j) c)).size
        (.add (dcGet u j) (.node s₁.size)) by constructor <;> dc_ok)
      have e1 := dcNode_sem σ w (dcIn_of_push hQ₂) (show dcOpOk s₁.size (.add (dcGet v j) c) by
        constructor <;> dc_ok)
      simp only [dcEvalOp] at e1 e2
      have hb := bval hQ
      have hv0 := hval hQ₁
      have hrn : dcNum (dcEnv σ w Q) (dcGet (r.push (.node (s₁.push (.add (dcGet v j) c)).size)))
          (j+1) = dcNum (dcEnv σ w Q) (dcGet r) j +
            (dcEnv σ w Q (.node (s₁.push (.add (dcGet v j) c)).size)).toNat * 2^j := by
        rw [dcNum_succ, dcGet_push, if_neg (by omega), if_pos hr.symm]
        congr 1
        exact dcNum_congr _ (fun b hb ↦ by rw [dcGet_push, if_pos (by omega)])
      rw [hrn, dcNum_succ, dcNum_succ, hb, e2, e1]
      have hbit := dcSubBit (dcEnv σ w Q (dcGet u j)) (dcEnv σ w Q (dcGet v j)) (dcEnv σ w Q c)
      have hbit' := congrArg (· * 2^j) hbit
      rw [pow_succ]
      nlinarith [hv0, hbit']

/-- Ripple subtractor: `r = u - v mod 2^k` and borrow `c = (u < v)` on `k = u.size` bits. -/
theorem dcSub_spec (σ w : ℕ) (Q : Array dcOp) (u v : dcBits) (s : Array dcOp)
    (hu : ∀ b, dcOk s.size (dcGet u b)) (hv : ∀ b, dcOk s.size (dcGet v b)) :
    let p := dcRun (dcSub u v) s
    p.2.size = s.size + 7*u.size ∧ s.toList <+: p.2.toList ∧ p.1.1.size = u.size ∧
      (∀ b, dcOk p.2.size (dcGet p.1.1 b)) ∧ dcOk p.2.size p.1.2 ∧
      (dcIn Q p.2 →
        dcEnv σ w Q p.1.2 = decide (dcNum (dcEnv σ w Q) (dcGet u) u.size <
          dcNum (dcEnv σ w Q) (dcGet v) u.size) ∧
        dcNum (dcEnv σ w Q) (dcGet u) u.size + 2^u.size * (dcEnv σ w Q p.1.2).toNat =
          dcNum (dcEnv σ w Q) (dcGet v) u.size + dcNum (dcEnv σ w Q) (dcGet p.1.1) u.size) := by
  intro p
  have hp : p = dcRun (forIn (List.range' 0 u.size) ((#[] : dcBits), dcRef.zero) (dcSubBody u v)) s :=
    dcSub_eq u v s
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := dcSub_loop σ w Q u v s hu hv u.size
  rw [← hp] at h1 h2 h3 h4 h5 h6
  refine ⟨h1, h2, h3, h4, h5, fun hQ ↦ ⟨?_, h6 hQ⟩⟩
  have e := h6 hQ
  have lu := dcNum_lt (dcEnv σ w Q) (dcGet u) u.size
  have lv := dcNum_lt (dcEnv σ w Q) (dcGet v) u.size
  have lr := dcNum_lt (dcEnv σ w Q) (dcGet p.1.1) u.size
  cases hc : dcEnv σ w Q p.1.2
  · rw [hc] at e
    simp only [Bool.toNat_false, mul_zero, add_zero] at e
    symm
    simp only [decide_eq_false_iff_not, not_lt]
    omega
  · rw [hc] at e
    simp only [Bool.toNat_true, mul_one] at e
    symm
    simp only [decide_eq_true_eq]
    omega

theorem dcRun_forIn_one {β : Type} (f : ℕ → β → dcBuild (ForInStep β)) (x : ℕ) (b : β)
    (s : Array dcOp) (q : β) (hq : (dcRun (f x b) s).1 = ForInStep.yield q) :
    dcRun (forIn [x] b f) s = (q, (dcRun (f x b) s).2) := by
  rw [List.forIn_cons, dcRun_bind, hq]
  rfl

/-- Generic loop invariant over `0, ..., j-1` for a body that always yields. -/
theorem dcLoop {β : Type} (f : ℕ → β → dcBuild (ForInStep β))
    (hy : ∀ a p s, ∃ q, (dcRun (f a p) s).1 = ForInStep.yield q)
    (I : ℕ → β → Array dcOp → Prop) (b₀ : β) (s₀ : Array dcOp) (h0 : I 0 b₀ s₀)
    (hstep : ∀ j p s q, I j p s → (dcRun (f j p) s).1 = ForInStep.yield q →
      I (j+1) q (dcRun (f j p) s).2) :
    ∀ j, I j (dcRun (forIn (List.range' 0 j) b₀ f) s₀).1
      (dcRun (forIn (List.range' 0 j) b₀ f) s₀).2
  | 0 => h0
  | j+1 => by
    rw [List.range'_concat, dcRun_forIn_concat f hy, show 0 + 1 * j = j by omega]
    obtain ⟨q, hq⟩ := hy j (dcRun (forIn (List.range' 0 j) b₀ f) s₀).1
      (dcRun (forIn (List.range' 0 j) b₀ f) s₀).2
    rw [dcRun_forIn_one f j _ _ q hq]
    exact hstep _ _ _ q (dcLoop f hy I b₀ s₀ h0 hstep j) hq

/-- Multiplexer: `if c then u else v`, three nodes. -/
theorem dcMux_spec (σ w : ℕ) (Q : Array dcOp) (c u v : dcRef) (s : Array dcOp)
    (hc : dcOk s.size c) (hu : dcOk s.size u) (hv : dcOk s.size v) :
    (dcRun (dcMux c u v) s).2.size = s.size + 3 ∧
    s.toList <+: (dcRun (dcMux c u v) s).2.toList ∧
    dcOk (dcRun (dcMux c u v) s).2.size (dcRun (dcMux c u v) s).1 ∧
    (dcIn Q (dcRun (dcMux c u v) s).2 → dcEnv σ w Q (dcRun (dcMux c u v) s).1 =
      if dcEnv σ w Q c then dcEnv σ w Q u else dcEnv σ w Q v) := by
  simp only [dcMux, dcXor, dcAnd, dcRun_bind, dcRun_node]
  refine ⟨by simp, dcGrow_trans (dcGrow_push _ _) (dcGrow_trans (dcGrow_push _ _)
    (dcGrow_push _ _)), by dc_ok, fun h ↦ ?_⟩
  have h2 := dcIn_of_push h
  have h1 := dcIn_of_push h2
  rw [dcNode_sem σ w h (by constructor <;> dc_ok), dcEvalOp,
    dcNode_sem σ w h2 (by constructor <;> dc_ok), dcEvalOp,
    dcNode_sem σ w h1 (by constructor <;> dc_ok), dcEvalOp]
  cases dcEnv σ w Q c <;> cases dcEnv σ w Q u <;> cases dcEnv σ w Q v <;> rfl

theorem dcRange {β : Type} (k : ℕ) (init : β) (f : ℕ → β → dcBuild (ForInStep β)) :
    forIn [:k] init f = forIn (List.range' 0 k) init f := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  simp [Std.Legacy.Range.size]

theorem dcOk_grow {s s' : Array dcOp} (h : s.toList <+: s'.toList) {r : dcRef}
    (hr : dcOk s.size r) : dcOk s'.size r :=
  dcOk_mono (by simpa using h.length_le) hr

theorem dcGet_vec (k : ℕ) (f : ℕ → dcRef) (b : ℕ) :
    dcGet (dcVec k f) b = if b < k then f b else .zero := by
  unfold dcGet dcVec
  split_ifs with h <;> simp [h]

theorem dcOk_vec (k : ℕ) (f : ℕ → dcRef) (j : ℕ) (h : ∀ b < k, dcOk j (f b)) (b : ℕ) :
    dcOk j (dcGet (dcVec k f) b) := by
  rw [dcGet_vec]
  split_ifs with hb
  · exact h b hb
  · trivial

theorem dcEnv_bit (σ w : ℕ) (Q : Array dcOp) (c k : ℕ) :
    dcEnv σ w Q (dcBit c k) = c.testBit k := by
  unfold dcBit
  split_ifs with h <;> simp [dcEnv, dcVal, h]

theorem dcBitsNum (x o j : ℕ) :
    ∑ b ∈ Finset.range j, (x.testBit (o+b)).toNat * 2^b = x / 2^o % 2^j := by
  induction j with
  | zero => simp [Nat.mod_one]
  | succ j ih =>
    rw [Finset.sum_range_succ, ih, pow_succ, Nat.mod_mul, Nat.toNat_testBit,
      Nat.div_div_eq_div_mul, ← pow_add, mul_comm]

theorem dcNum_eq (F : dcRef → Bool) (f : ℕ → dcRef) (x o j : ℕ)
    (h : ∀ b < j, F (f b) = x.testBit (o+b)) : dcNum F f j = x / 2^o % 2^j := by
  rw [dcNum, ← dcBitsNum]
  exact Finset.sum_congr rfl (fun b hb ↦ by rw [h b (Finset.mem_range.mp hb)])

def dcPickBody (N M : ℕ) (c : dcRef) (k : ℕ) (y : dcBits) : dcBuild (ForInStep dcBits) := do
  let v ← dcXor (.raw k) (dcBit (dC N M) k)
  let d ← dcMux c (if k < slotBitsS N M then dcRef.seed (2+k) else .zero) v
  pure (ForInStep.yield (y.push d))

/-- The alias choice: slot bits and sign of the kept or the alternative row. -/
theorem dcPick_spec (N M a σ w : ℕ) (Q s : Array dcOp) :
    s.toList <+: (dcRun (dcPick N M a) s).2.toList ∧
    (dcRun (dcPick N M a) s).1.1.size = dcSlotWidth N M ∧
    (∀ b, dcOk (dcRun (dcPick N M a) s).2.size (dcGet (dcRun (dcPick N M a) s).1.1 b)) ∧
    dcOk (dcRun (dcPick N M a) s).2.size (dcRun (dcPick N M a) s).1.2 ∧
    (dcIn Q (dcRun (dcPick N M a) s).2 →
      (∀ k < dcSlotWidth N M, dcEnv σ w Q (dcGet (dcRun (dcPick N M a) s).1.1 k) =
        (if σ / 2^(2+slotBitsS N M) % 2^a < dcKeep (dcSlotWidth N M) a w then
          (slotS N M σ).val else dcAlt (dcSlotWidth N M) (dC N M) w).testBit k) ∧
      dcEnv σ w Q (dcRun (dcPick N M a) s).1.2 =
        if σ / 2^(2+slotBitsS N M) % 2^a < dcKeep (dcSlotWidth N M) a w then
          dcPriSign (dcSlotWidth N M) w else dcAltSign (dcSlotWidth N M) w) := by
  obtain ⟨-, sg, -, -, scok, sval⟩ := dcSub_spec σ w Q
    (dcVec a fun b ↦ .seed (2 + slotBitsS N M + b))
    (dcVec a fun b ↦ .raw (dcSlotWidth N M + 2 + b)) s
    (dcOk_vec _ _ _ (fun _ _ ↦ trivial)) (dcOk_vec _ _ _ (fun _ _ ↦ trivial))
  generalize hS : dcRun (dcSub (dcVec a fun b ↦ .seed (2 + slotBitsS N M + b))
    (dcVec a fun b ↦ .raw (dcSlotWidth N M + 2 + b))) s = S at sg scok sval
  obtain ⟨⟨r₀, c₀⟩, s₁⟩ := S
  have hL := dcLoop (dcPickBody N M c₀) (fun _ _ _ ↦ ⟨_, rfl⟩)
    (fun j y s' ↦ s₁.toList <+: s'.toList ∧ y.size = j ∧ (∀ b, dcOk s'.size (dcGet y b)) ∧
      (dcIn Q s' → ∀ k < j, dcEnv σ w Q (dcGet y k) = if dcEnv σ w Q c₀ then
        (decide (k < slotBitsS N M) && σ.testBit (2+k))
        else xor (w.testBit k) ((dC N M).testBit k)))
    #[] s₁ ⟨List.prefix_refl _, rfl, fun b ↦ by simp [dcGet, dcOk],
      fun _ k hk ↦ absurd hk (Nat.not_lt_zero _)⟩
    (by
      intro j y s' q ⟨hg, hys, hyok, hval⟩ hq
      have hc' : dcOk s'.size c₀ := dcOk_grow hg scok
      have hx : dcOk (s'.push (.add (.raw j) (dcBit (dC N M) j))).size
          (if j < slotBitsS N M then dcRef.seed (2+j) else .zero) := by split <;> trivial
      obtain ⟨msz, mg, mok, mval⟩ := dcMux_spec σ w Q c₀
        (if j < slotBitsS N M then dcRef.seed (2+j) else .zero) (.node s'.size)
        (s'.push (.add (.raw j) (dcBit (dC N M) j))) (dcOk_push hc') hx (dcOk_node _ _)
      simp only [dcPickBody, dcXor, dcRun_bind, dcRun_node, dcRun_pure] at hq ⊢
      injection hq with hq
      subst hq
      have g1 : s'.toList <+: (dcRun (dcMux c₀ (if j < slotBitsS N M then dcRef.seed (2+j)
          else .zero) (.node s'.size)) (s'.push (.add (.raw j) (dcBit (dC N M) j)))).2.toList :=
        dcGrow_trans (dcGrow_push _ _) mg
      refine ⟨dcGrow_trans hg g1, by simp [hys], fun b ↦ ?_, fun hQ k hk ↦ ?_⟩
      · rw [dcGet_push]
        by_cases h1 : b < y.size
        · rw [if_pos h1]
          exact dcOk_grow g1 (hyok b)
        · rw [if_neg h1]
          by_cases h2 : b = y.size
          · rw [if_pos h2]
            exact mok
          · rw [if_neg h2]
            trivial
      · rw [dcGet_push]
        by_cases h1 : k < y.size
        · rw [if_pos h1]
          exact hval (dcIn_of_grow g1 hQ) k (by omega)
        · rw [if_neg h1]
          have h2 : k = y.size := by omega
          rw [if_pos h2, mval hQ, dcNode_sem σ w (dcIn_of_grow mg hQ)
            ⟨trivial, by unfold dcBit; split <;> trivial⟩,
            dcEvalOp, dcEnv_bit, dcEnv_ext σ w (dcIn_of_grow g1 hQ) hc']
          obtain rfl : k = j := by omega
          by_cases h3 : k < slotBitsS N M
          · simp only [h3, if_true, decide_true, Bool.true_and]
            rfl
          · simp only [h3, if_false, decide_false, Bool.false_and]
            rfl)
    (dcSlotWidth N M)
  rw [← dcRange] at hL
  obtain ⟨lg, lsz, lok, lval⟩ := hL
  have hp : dcRun (dcPick N M a) s = (fun L : dcBits × Array dcOp ↦
      (((L.1, dcRef.node (L.2.push (.mul c₀ (.raw (dcSlotWidth N M + 1)))).size) : dcBits × dcRef),
        (L.2.push (.mul c₀ (.raw (dcSlotWidth N M + 1)))).push
          (.add (.raw (dcSlotWidth N M)) (.node L.2.size))))
      (dcRun (forIn [:dcSlotWidth N M] (#[] : dcBits) (dcPickBody N M c₀)) s₁) := by
    show dcRun (dcSub _ _ >>= _) s = _
    rw [dcRun_bind, hS]
    rfl
  rw [hp]
  generalize dcRun (forIn [:dcSlotWidth N M] (#[] : dcBits) (dcPickBody N M c₀)) s₁ = L
    at lg lsz lok lval ⊢
  obtain ⟨y, s₂⟩ := L
  dsimp only at lg lsz lok lval ⊢
  have g2 : s₂.toList <+: ((s₂.push (.mul c₀ (.raw (dcSlotWidth N M + 1)))).push
      (.add (.raw (dcSlotWidth N M)) (.node s₂.size))).toList :=
    dcGrow_trans (dcGrow_push _ _) (dcGrow_push _ _)
  have hc₂ : dcOk s₂.size c₀ := dcOk_grow lg scok
  refine ⟨dcGrow_trans sg (dcGrow_trans lg g2), lsz, fun b ↦ dcOk_grow g2 (lok b),
    dcOk_node _ _, fun hQ ↦ ?_⟩
  have hQ₂ : dcIn Q s₂ := dcIn_of_grow g2 hQ
  have hQ₁ : dcIn Q s₁ := dcIn_of_grow lg hQ₂
  have hkeep : dcKeep (dcSlotWidth N M) a w = w / 2^(dcSlotWidth N M + 2) % 2^a := by
    unfold dcKeep
    rw [Nat.div_div_eq_div_mul, pow_add]
    norm_num
  have hFc : dcEnv σ w Q c₀ =
      decide (σ / 2^(2+slotBitsS N M) % 2^a < dcKeep (dcSlotWidth N M) a w) := by
    rw [(sval hQ₁).1, hkeep]
    have hvs : ∀ f : ℕ → dcRef, (dcVec a f).size = a := fun f ↦ by simp [dcVec]
    rw [hvs, dcNum_eq _ _ σ (2 + slotBitsS N M) a (fun b hb ↦ by rw [dcGet_vec, if_pos hb]; rfl),
      dcNum_eq _ _ w (dcSlotWidth N M + 2) a (fun b hb ↦ by rw [dcGet_vec, if_pos hb]; rfl)]
  have hA : dcAltSign (dcSlotWidth N M) w = w.testBit (dcSlotWidth N M) := by
    unfold dcAltSign
    rw [Nat.testBit_eq_decide_div_mod_eq]
  have hP : dcPriSign (dcSlotWidth N M) w =
      xor (w.testBit (dcSlotWidth N M)) (w.testBit (dcSlotWidth N M + 1)) := by
    unfold dcPriSign
    rw [hA, Nat.testBit_eq_decide_div_mod_eq (i := dcSlotWidth N M + 1), pow_succ,
      ← Nat.div_div_eq_div_mul]
  have h4 : ∀ k, (σ / 4).testBit k = σ.testBit (2+k) := fun k ↦ by
    rw [show (4:ℕ) = 2^2 by norm_num, Nat.testBit_div_two_pow, add_comm]
  constructor
  · intro k hk
    rw [lval hQ₂ k (lsz ▸ hk), hFc]
    by_cases hcc : σ / 2^(2+slotBitsS N M) % 2^a < dcKeep (dcSlotWidth N M) a w
    · simp [hcc, slotS, Nat.testBit_mod_two_pow, h4]
    · simp [hcc, dcAlt, Nat.testBit_xor, Nat.testBit_mod_two_pow, hk, Bool.xor_comm]
  · rw [dcNode_sem σ w hQ ⟨trivial, dcOk_node _ _⟩, dcEvalOp,
      dcNode_sem σ w (dcIn_of_push hQ) ⟨hc₂, trivial⟩, dcEvalOp, hFc, hA, hP]
    by_cases hcc : σ / 2^(2+slotBitsS N M) % 2^a < dcKeep (dcSlotWidth N M) a w
    · simp [hcc, dcEnv, dcVal]
    · simp [hcc, dcEnv, dcVal]

theorem dcAddBit (x y c : Bool) :
    x.toNat + y.toNat + c.toNat =
      (xor x (xor y c)).toNat + 2 * (xor c ((xor x c) && (xor y c))).toNat := by
  cases x <;> cases y <;> cases c <;> rfl

theorem dcModSucc (K j : ℕ) : K % 2^(j+1) = K % 2^j + 2^j * (K.testBit j).toNat := by
  rw [pow_succ, Nat.mod_mul, Nat.toNat_testBit]

theorem dcRun_map {α β : Type} (f : α → β) (m : dcBuild α) (s : Array dcOp) :
    dcRun (f <$> m) s = (f (dcRun m s).1, (dcRun m s).2) := rfl

def dcAddBody (u : dcBits) (K h b : ℕ) (p : dcBits × dcRef) :
    dcBuild (ForInStep (dcBits × dcRef)) := do
  let n ← dcXor (dcGet u b) (← dcXor (dcBit K b) p.2)
  if b + 1 < h then
    let c ← dcXor p.2 (← dcAnd (← dcXor (dcGet u b) p.2) (← dcXor (dcBit K b) p.2))
    pure (ForInStep.yield (p.1.push n, c))
  else pure (ForInStep.yield (p.1.push n, p.2))

theorem dcAddConst_eq (u : dcBits) (K h : ℕ) (s : Array dcOp) :
    dcRun (dcAddConst u K h) s =
      ((dcRun (forIn [:h] ((#[] : dcBits), dcRef.zero) (dcAddBody u K h)) s).1.1,
       (dcRun (forIn [:h] ((#[] : dcBits), dcRef.zero) (dcAddBody u K h)) s).2) := rfl

theorem dcBit_ok (K j k : ℕ) : dcOk k (dcBit K j) := by
  unfold dcBit
  split <;> trivial

/-- Constant adder on `h` bits: `r = u + K mod 2^h`. -/
theorem dcAdd_spec (σ w : ℕ) (Q : Array dcOp) (u : dcBits) (K h : ℕ) (s : Array dcOp)
    (hu : ∀ b, dcOk s.size (dcGet u b)) :
    s.toList <+: (dcRun (dcAddConst u K h) s).2.toList ∧
    (dcRun (dcAddConst u K h) s).1.size = h ∧
    (∀ b, dcOk (dcRun (dcAddConst u K h) s).2.size (dcGet (dcRun (dcAddConst u K h) s).1 b)) ∧
    (dcIn Q (dcRun (dcAddConst u K h) s).2 →
      dcNum (dcEnv σ w Q) (dcGet (dcRun (dcAddConst u K h) s).1) h =
        (dcNum (dcEnv σ w Q) (dcGet u) h + K) % 2^h) := by
  have hL := dcLoop (dcAddBody u K h) (fun j p s' ↦ by
      unfold dcAddBody
      simp only [dcXor, dcAnd, dcRun_bind, dcRun_node]
      split
      · exact ⟨_, rfl⟩
      · exact ⟨_, rfl⟩)
    (fun j p s' ↦ s.toList <+: s'.toList ∧ p.1.size = j ∧ (∀ b, dcOk s'.size (dcGet p.1 b)) ∧
      dcOk s'.size p.2 ∧ (dcIn Q s' →
        (j < h → dcNum (dcEnv σ w Q) (dcGet p.1) j + 2^j * (dcEnv σ w Q p.2).toNat =
          dcNum (dcEnv σ w Q) (dcGet u) j + K % 2^j) ∧
        (j = h → dcNum (dcEnv σ w Q) (dcGet p.1) j =
          (dcNum (dcEnv σ w Q) (dcGet u) j + K) % 2^j)))
    ((#[] : dcBits), dcRef.zero) s
    ⟨List.prefix_refl _, rfl, fun b ↦ by simp [dcGet, dcOk], trivial,
      fun _ ↦ ⟨fun _ ↦ by simp [dcNum, dcEnv, dcVal, Nat.mod_one], fun _ ↦ by simp [dcNum, Nat.mod_one]⟩⟩
    (by
      rintro j ⟨r, c⟩ s' q ⟨hg, hrs, hrok, hcok, hval⟩ hq
      dsimp only at hrs hrok hcok hval ⊢
      have hu' : dcOk s'.size (dcGet u j) := dcOk_grow hg (hu j)
      have hn : ∀ k, (s'.push (.add (dcBit K j) c)).size < k →
          dcOk k (.node (s'.push (.add (dcBit K j) c)).size) := fun k hk ↦ hk
      have hbit : dcIn Q ((s'.push (.add (dcBit K j) c)).push
          (.add (dcGet u j) (.node s'.size))) →
          dcEnv σ w Q (.node (s'.push (.add (dcBit K j) c)).size) =
            xor (dcEnv σ w Q (dcGet u j)) (xor (K.testBit j) (dcEnv σ w Q c)) := by
        intro hQ'
        rw [dcNode_sem σ w hQ' ⟨dcOk_push hu', dcOk_node _ _⟩, dcEvalOp,
          dcNode_sem σ w (dcIn_of_push hQ') ⟨dcBit_ok _ _ _, hcok⟩, dcEvalOp, dcEnv_bit]
      have hrn : dcNum (dcEnv σ w Q) (dcGet (r.push (.node (s'.push (.add (dcBit K j) c)).size)))
          (j+1) = dcNum (dcEnv σ w Q) (dcGet r) j +
            (dcEnv σ w Q (.node (s'.push (.add (dcBit K j) c)).size)).toNat * 2^j := by
        rw [dcNum_succ, dcGet_push, if_neg (by omega), if_pos hrs.symm]
        congr 1
        exact dcNum_congr _ (fun b hb ↦ by rw [dcGet_push, if_pos (by omega)])
      have hok : ∀ k, s'.size + 2 ≤ k → ∀ b,
          dcOk k (dcGet (r.push (.node (s'.push (.add (dcBit K j) c)).size)) b) := by
        intro k hk b
        rw [dcGet_push]
        by_cases h1 : b < r.size
        · rw [if_pos h1]
          exact dcOk_mono (by omega) (hrok b)
        · rw [if_neg h1]
          by_cases h2 : b = r.size
          · rw [if_pos h2]
            show _ < k
            simp only [Array.size_push]
            omega
          · rw [if_neg h2]
            trivial
      have hKm := dcModSucc K j
      have hU := dcNum_succ (dcEnv σ w Q) (dcGet u) j
      unfold dcAddBody at hq ⊢
      simp only [dcXor, dcAnd, dcRun_bind, dcRun_node, dcRun_map] at hq ⊢
      by_cases hj : j + 1 < h
      · rw [if_pos hj] at hq ⊢
        simp only [dcXor, dcAnd, dcRun_bind, dcRun_node, dcRun_map, dcRun_pure] at hq ⊢
        injection hq with hq
        subst hq
        refine ⟨dcGrow_trans hg (by dc_grow), by simp [hrs],
          fun b ↦ hok _ (by simp only [Array.size_push]; omega) b,
          dcOk_node _ _, fun hQ ↦ ⟨fun _ ↦ ?_, fun h' ↦ absurd h' (by omega)⟩⟩
        have h6 := hQ
        have h5 := dcIn_of_push h6
        have h4 := dcIn_of_push h5
        have h3 := dcIn_of_push h4
        have h2 := dcIn_of_push h3
        have hb := hbit h2
        have hv := (hval (dcIn_of_push (dcIn_of_push h2))).1 (by omega)
        rw [hrn, dcNode_sem σ w h6 (by constructor <;> dc_ok), dcEvalOp,
          dcNode_sem σ w h5 (by constructor <;> dc_ok), dcEvalOp,
          dcNode_sem σ w h4 (by constructor <;> first | dc_ok | exact dcBit_ok _ _ _), dcEvalOp,
          dcNode_sem σ w h3 (by constructor <;> dc_ok), dcEvalOp, dcEnv_bit, hb, hU, hKm]
        have e := dcAddBit (dcEnv σ w Q (dcGet u j)) (K.testBit j) (dcEnv σ w Q c)
        have e' := congrArg (· * 2^j) e
        try simp only at e'
        rw [pow_succ]
        nlinarith [hv, e']
      · rw [if_neg hj] at hq ⊢
        try simp only [dcRun_pure] at hq ⊢
        injection hq with hq
        subst hq
        refine ⟨dcGrow_trans hg (by simp), by simp [hrs], fun b ↦ hok _ (by simp) b,
          dcOk_push (dcOk_push hcok), fun hQ ↦ ⟨fun h' ↦ absurd h' hj, fun h' ↦ ?_⟩⟩
        have hb := hbit hQ
        have hv := (hval (dcIn_of_push (dcIn_of_push hQ))).1 (by omega)
        rw [hrn, hb, hU, ← Nat.add_mod_mod, hKm]
        have e := dcAddBit (dcEnv σ w Q (dcGet u j)) (K.testBit j) (dcEnv σ w Q c)
        have hlt := dcNum_lt (dcEnv σ w Q) (dcGet (r.push (.node (s'.push (.add (dcBit K j) c)).size))) (j+1)
        rw [hrn, hb] at hlt
        set R := dcNum (dcEnv σ w Q) (dcGet r) j +
          (xor (dcEnv σ w Q (dcGet u j)) (xor (K.testBit j) (dcEnv σ w Q c))).toNat * 2^j with hR
        have key : dcNum (dcEnv σ w Q) (dcGet u) j + (dcEnv σ w Q (dcGet u j)).toNat * 2^j +
            (K % 2^j + 2^j * (K.testBit j).toNat) =
            R + 2^(j+1) * (xor (dcEnv σ w Q c) ((xor (dcEnv σ w Q (dcGet u j)) (dcEnv σ w Q c)) &&
              (xor (K.testBit j) (dcEnv σ w Q c)))).toNat := by
          have e' := congrArg (· * 2^j) e
          try simp only at e'
          rw [pow_succ]
          nlinarith [hv, e', hR]
        rw [key, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt])
    h
  rw [← dcRange] at hL
  rw [dcAddConst_eq]
  obtain ⟨lg, lsz, lok, -, lval⟩ := hL
  exact ⟨lg, lsz, lok, fun hQ ↦ (lval hQ).2 rfl⟩

theorem dcNum_testBit (F : dcRef → Bool) (f : ℕ → dcRef) :
    ∀ j b, b < j → (dcNum F f j).testBit b = F (f b)
  | 0, b, hb => absurd hb (Nat.not_lt_zero _)
  | j+1, b, hb => by
    rw [dcNum_succ, show dcNum F f j + (F (f j)).toNat * 2^j =
      2^j * (F (f j)).toNat + dcNum F f j by ring,
      Nat.testBit_two_pow_mul_add _ (dcNum_lt _ _ _)]
    by_cases h : b < j
    · rw [if_pos h]
      exact dcNum_testBit F f j b h
    · rw [if_neg h, show b - j = 0 by omega]
      obtain rfl : b = j := by omega
      cases F (f b) <;> rfl

theorem dcNum_inj (F : dcRef → Bool) (f g : ℕ → dcRef) (j : ℕ) :
    dcNum F f j = dcNum F g j ↔ ∀ b < j, F (f b) = F (g b) := by
  constructor
  · intro h b hb
    rw [← dcNum_testBit F f j b hb, ← dcNum_testBit F g j b hb, h]
  · exact dcNum_congr F

theorem dcLoopAt {β : Type} (o : ℕ) (f : ℕ → β → dcBuild (ForInStep β))
    (hy : ∀ a p s, ∃ q, (dcRun (f a p) s).1 = ForInStep.yield q)
    (I : ℕ → β → Array dcOp → Prop) (b₀ : β) (s₀ : Array dcOp) (h0 : I 0 b₀ s₀)
    (hstep : ∀ j p s q, I j p s → (dcRun (f (o+j) p) s).1 = ForInStep.yield q →
      I (j+1) q (dcRun (f (o+j) p) s).2) :
    ∀ j, I j (dcRun (forIn (List.range' o j) b₀ f) s₀).1
      (dcRun (forIn (List.range' o j) b₀ f) s₀).2
  | 0 => h0
  | j+1 => by
    rw [List.range'_concat, dcRun_forIn_concat f hy, show o + 1 * j = o + j by omega]
    obtain ⟨q, hq⟩ := hy (o+j) (dcRun (forIn (List.range' o j) b₀ f) s₀).1
      (dcRun (forIn (List.range' o j) b₀ f) s₀).2
    rw [dcRun_forIn_one f (o+j) _ _ q hq]
    exact hstep _ _ _ q (dcLoopAt o f hy I b₀ s₀ h0 hstep j) hq

def dcEqBody (i j : dcBits) (b : ℕ) (e : dcBits) : dcBuild (ForInStep dcBits) := do
  let d ← dcXor (dcGet i b) (dcGet j b)
  let n ← dcNot d
  pure (ForInStep.yield (e.push n))

/-- Bitwise equality flags `E b = (i b == j b)`. -/
theorem dcEqBits_spec (σ w : ℕ) (Q : Array dcOp) (i j : dcBits) (ell : ℕ) (s : Array dcOp)
    (hi : ∀ b, dcOk s.size (dcGet i b)) (hj : ∀ b, dcOk s.size (dcGet j b)) :
    let p := dcRun (forIn (List.range' 0 ell) (#[] : dcBits) (dcEqBody i j)) s
    s.toList <+: p.2.toList ∧ p.1.size = ell ∧ (∀ b, dcOk p.2.size (dcGet p.1 b)) ∧
      (dcIn Q p.2 → ∀ b < ell, dcEnv σ w Q (dcGet p.1 b) =
        !(xor (dcEnv σ w Q (dcGet i b)) (dcEnv σ w Q (dcGet j b)))) := by
  intro p
  have hL := dcLoopAt 0 (dcEqBody i j) (fun _ _ _ ↦ ⟨_, rfl⟩)
    (fun k e s' ↦ s.toList <+: s'.toList ∧ e.size = k ∧ (∀ b, dcOk s'.size (dcGet e b)) ∧
      (dcIn Q s' → ∀ b < k, dcEnv σ w Q (dcGet e b) =
        !(xor (dcEnv σ w Q (dcGet i b)) (dcEnv σ w Q (dcGet j b)))))
    #[] s ⟨List.prefix_refl _, rfl, fun b ↦ by simp [dcGet, dcOk],
      fun _ b hb ↦ absurd hb (Nat.not_lt_zero _)⟩
    (by
      intro k e s' q ⟨hg, hes, heok, hval⟩ hq
      rw [Nat.zero_add] at hq ⊢
      simp only [dcEqBody, dcNot, dcXor, dcRun_bind, dcRun_node, dcRun_map] at hq ⊢
      injection hq with hq
      subst hq
      have g1 : s'.toList <+: ((s'.push (.add (dcGet i k) (dcGet j k))).push
          (.add (.node s'.size) .one)).toList := dcGrow_trans (dcGrow_push _ _) (dcGrow_push _ _)
      have hi' := dcOk_grow hg (hi k)
      have hj' := dcOk_grow hg (hj k)
      refine ⟨dcGrow_trans hg g1, by simp [hes], fun b ↦ ?_, fun hQ b hb ↦ ?_⟩
      · rw [dcGet_push]
        by_cases h1 : b < e.size
        · rw [if_pos h1]
          exact dcOk_grow g1 (heok b)
        · rw [if_neg h1]
          by_cases h2 : b = e.size
          · rw [if_pos h2]
            exact dcOk_node _ _
          · rw [if_neg h2]
            trivial
      · rw [dcGet_push]
        by_cases h1 : b < e.size
        · rw [if_pos h1]
          exact hval (dcIn_of_grow g1 hQ) b (by omega)
        · rw [if_neg h1, if_pos (by omega)]
          obtain rfl : b = k := by omega
          rw [dcNode_sem σ w hQ ⟨dcOk_node _ _, trivial⟩, dcEvalOp,
            dcNode_sem σ w (dcIn_of_push hQ) ⟨hi', hj'⟩, dcEvalOp]
          simp [dcEnv, dcVal])
    ell
  exact hL

def dcAndBody (E : dcBits) (b : ℕ) (e : dcRef) : dcBuild (ForInStep dcRef) := do
  let x ← dcAnd e (dcGet E b)
  pure (ForInStep.yield x)

/-- AND of the flags `E 0, ..., E (ell-1)`, seeded with `E 0` (or `one` if `ell = 0`). -/
theorem dcAndAll_spec (σ w : ℕ) (Q : Array dcOp) (E : dcBits) (ell : ℕ) (s : Array dcOp)
    (hE : ∀ b, dcOk s.size (dcGet E b)) (hsz : E.size = ell) :
    let p := dcRun (forIn (List.range' 1 (ell - 1)) (E[0]?.getD .one) (dcAndBody E)) s
    s.toList <+: p.2.toList ∧ dcOk p.2.size p.1 ∧
      (dcIn Q p.2 → dcEnv σ w Q p.1 = decide (∀ b < ell, dcEnv σ w Q (dcGet E b) = true)) := by
  intro p
  have h0ok : dcOk s.size (E[0]?.getD .one) := by
    by_cases h : 0 < E.size
    · have := hE 0
      unfold dcGet at this
      rw [Array.getElem?_eq_getElem h, Option.getD_some] at this ⊢
      exact this
    · rw [Array.getElem?_eq_none (by omega)]
      trivial
  have hL := dcLoopAt 1 (dcAndBody E) (fun _ _ _ ↦ ⟨_, rfl⟩)
    (fun k e s' ↦ s.toList <+: s'.toList ∧ dcOk s'.size e ∧
      (k ≤ ell - 1 → dcIn Q s' → dcEnv σ w Q e =
        decide (∀ b < min (k+1) ell, dcEnv σ w Q (dcGet E b) = true)))
    (E[0]?.getD .one) s ⟨List.prefix_refl _, h0ok, fun _ hQ ↦ ?_⟩
    (by
      intro k e s' q ⟨hg, heok, hval⟩ hq
      simp only [dcAndBody, dcAnd, dcRun_bind, dcRun_node, dcRun_map] at hq ⊢
      injection hq with hq
      subst hq
      refine ⟨dcGrow_trans hg (dcGrow_push _ _), dcOk_node _ _, fun hk hQ ↦ ?_⟩
      rw [dcNode_sem σ w hQ ⟨heok, dcOk_grow hg (hE _)⟩, dcEvalOp,
        hval (by omega) (dcIn_of_push hQ), min_eq_left (by omega : k + 1 ≤ ell),
        min_eq_left (by omega : k + 1 + 1 ≤ ell)]
      by_cases hall : ∀ b < k + 1, dcEnv σ w Q (dcGet E b) = true
      · have e1 : (∀ b < k + 1 + 1, dcEnv σ w Q (dcGet E b) = true) ↔
            dcEnv σ w Q (dcGet E (1 + k)) = true := by
          constructor
          · intro h
            exact h _ (by omega)
          · intro h b hb
            by_cases hb' : b < k + 1
            · exact hall b hb'
            · rw [show b = 1 + k by omega]
              exact h
        rw [decide_eq_true hall, Bool.true_and]
        by_cases hx : dcEnv σ w Q (dcGet E (1 + k)) = true
        · rw [hx, decide_eq_true (e1.2 hx)]
        · rw [Bool.not_eq_true] at hx
          rw [hx, decide_eq_false (fun h ↦ by
            have := h (1+k) (by omega)
            rw [hx] at this
            exact Bool.false_ne_true this)]
      · rw [decide_eq_false hall, Bool.false_and,
          decide_eq_false (fun h ↦ hall (fun b hb ↦ h b (by omega)))])
    (ell - 1)
  · obtain ⟨lg, lok, lval⟩ := hL
    refine ⟨lg, lok, fun hQ ↦ ?_⟩
    rw [lval le_rfl hQ]
    congr 1
    apply propext
    rcases Nat.eq_zero_or_pos ell with h | h
    · subst h
      simp
    · rw [min_eq_right (by omega)]
  · rcases Nat.eq_zero_or_pos ell with h | h
    · subst h
      rw [Array.getElem?_eq_none (by omega)]
      simp [dcEnv, dcVal]
    · rw [min_eq_left (by omega)]
      have e0 : E[0]?.getD dcRef.one = dcGet E 0 := by
        simp [dcGet, Array.getElem?_eq_getElem (show 0 < E.size by omega)]
      rw [e0]
      by_cases hx : dcEnv σ w Q (dcGet E 0) = true
      · rw [hx, decide_eq_true (fun b hb ↦ by rw [show b = 0 by omega]; exact hx)]
      · rw [Bool.not_eq_true] at hx
        rw [hx, decide_eq_false (fun h ↦ by have := h 0 (by omega); simp [hx] at this)]

/-! dcSem proof chain (worker p49s, from the Codex cx_p49s draft). -/

open QC14.SpatialAlias (labelAt address)

-- The state argument of a postcondition is the actual end of the builder.
-- Readability makes the observed value stable under every subsequent extension.
def dcRead (σ w : ℕ) (s : Array dcOp) (r : dcRef) (x : Bool) : Prop :=
  dcOk s.size r ∧ dcEnv σ w s r = x

def dcBus (σ w : ℕ) (s : Array dcOp) (v : dcBits) (n : ℕ) (bits : ℕ → Bool) : Prop :=
  v.size = n ∧ ∀ b < n, dcRead σ w s (dcGet v b) (bits b)

def dcWord (σ w : ℕ) (s : Array dcOp) (v : dcBits) (n x : ℕ) : Prop :=
  x < 2^n ∧ dcBus σ w s v n (Nat.testBit x)

def dcEns {α : Type} (s : Array dcOp) (m : dcBuild α)
    (P : Array dcOp → α → Prop) : Prop :=
  dcIn (dcRun m s).2 s ∧ P (dcRun m s).2 (dcRun m s).1

theorem dcIn.trans {s t u : Array dcOp} (hg : dcIn t s) (hh : dcIn u t) : dcIn u s :=
  dcGrow_trans hg hh

theorem dcPureE {α : Type} {s} {x : α} {P : Array dcOp → α → Prop}
    (hx : P s x) : dcEns s (pure x) P := ⟨List.prefix_refl _, hx⟩

theorem dcBindE {α β : Type} {s} {m : dcBuild α} {f : α → dcBuild β}
    {P : Array dcOp → α → Prop} {T : Array dcOp → β → Prop}
    (hm : dcEns s m P) (hf : ∀ t x, dcIn t s → P t x → dcEns t (f x) T) :
    dcEns s (m >>= f) T := by
  obtain ⟨hg, hv⟩ := hf _ _ hm.1 hm.2
  exact ⟨hm.1.trans hg, hv⟩

theorem dcReadLater {σ w s t r x} (hg : dcIn t s) (h : dcRead σ w s r x) :
    dcRead σ w t r x :=
  ⟨dcOk_grow hg h.1, (dcEnv_ext σ w hg h.1).trans h.2⟩

theorem dcBusLater {σ w s t v n f} (hg : dcIn t s) (h : dcBus σ w s v n f) :
    dcBus σ w t v n f := ⟨h.1, fun b hb ↦ dcReadLater hg (h.2 b hb)⟩

theorem dcWordLater {σ w s t v n x} (hg : dcIn t s) (h : dcWord σ w s v n x) :
    dcWord σ w t v n x := ⟨h.1, dcBusLater hg h.2⟩

theorem dcReadZero (σ w s) : dcRead σ w s .zero false := ⟨trivial, rfl⟩
theorem dcReadOne (σ w s) : dcRead σ w s .one true := ⟨trivial, rfl⟩
theorem dcReadSeed (σ w s b) : dcRead σ w s (.seed b) (σ.testBit b) := ⟨trivial, rfl⟩
theorem dcReadConst (σ w s c b) : dcRead σ w s (dcBit c b) (c.testBit b) :=
  ⟨dcBit_ok _ _ _, dcEnv_bit _ _ _ _ _⟩

theorem dcWordGet {σ w s v n x} (h : dcWord σ w s v n x) (b : ℕ) :
    dcRead σ w s (dcGet v b) (x.testBit b) := by
  by_cases hb : b < n
  · exact h.2.2 b hb
  · have hx : x < 2^b := h.1.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
    simp only [dcGet, Array.getElem?_eq_none (show v.size ≤ b by rw [h.2.1]; omega),
      Option.getD_none, Nat.testBit_lt_two_pow hx]
    exact dcReadZero _ _ _

theorem dcBusGetOk {σ w s v n f} (h : dcBus σ w s v n f) (b : ℕ) :
    dcOk s.size (dcGet v b) := by
  by_cases hb : b < n
  · exact (h.2 b hb).1
  · simp [dcGet, Array.getElem?_eq_none (show v.size ≤ b by rw [h.1]; omega), dcOk]

theorem dcWordNum {σ w s v n x} (h : dcWord σ w s v n x) (k : ℕ) :
    dcNum (dcEnv σ w s) (dcGet v) k = x % 2^k := by
  simpa using dcNum_eq (dcEnv σ w s) (dcGet v) x 0 k
    (fun b _ ↦ by simpa using (dcWordGet h b).2)

theorem dcBusVec {σ w s n} (f : ℕ → dcRef) (bits : ℕ → Bool)
    (hf : ∀ b < n, dcRead σ w s (f b) (bits b)) : dcBus σ w s (dcVec n f) n bits :=
  ⟨by simp [dcVec], fun b hb ↦ by rw [dcGet_vec, if_pos hb]; exact hf b hb⟩

theorem dcBusPush {σ w s v x n} {bits : ℕ → Bool}
    (h : dcBus σ w s v n bits) (hx : dcRead σ w s x (bits n)) :
    dcBus σ w s (v.push x) (n+1) bits := by
  refine ⟨by simp [h.1], fun b hb ↦ ?_⟩
  rw [dcGet_push, h.1]
  by_cases hl : b < n
  · simpa [hl] using h.2 b hl
  · obtain rfl : b = n := by omega
    simpa using hx

theorem dcBusEmpty (σ w s) (f : ℕ → Bool) : dcBus σ w s #[] 0 f :=
  ⟨rfl, fun b h ↦ (Nat.not_lt_zero b h).elim⟩

theorem dcXorE {σ w s u v x y} (hu : dcRead σ w s u x) (hv : dcRead σ w s v y) :
    dcEns s (dcXor u v) (fun t r ↦ dcRead σ w t r (xor x y)) := by
  refine ⟨dcGrow_push _ _, dcOk_node _ _, ?_⟩
  change dcEnv σ w (s.push (.add u v)) (.node s.size) = _
  rw [dcEnv_push, dcEvalOp, hu.2, hv.2]

theorem dcAndE {σ w s u v x y} (hu : dcRead σ w s u x) (hv : dcRead σ w s v y) :
    dcEns s (dcAnd u v) (fun t r ↦ dcRead σ w t r (x && y)) := by
  refine ⟨dcGrow_push _ _, dcOk_node _ _, ?_⟩
  change dcEnv σ w (s.push (.mul u v)) (.node s.size) = _
  rw [dcEnv_push, dcEvalOp, hu.2, hv.2]

theorem dcNotE {σ w s u x} (hu : dcRead σ w s u x) :
    dcEns s (dcNot u) (fun t r ↦ dcRead σ w t r (!x)) := by
  simpa [dcNot] using dcXorE hu (dcReadOne σ w s)

def dcBorrowBool (x y c : Bool) := xor c ((xor (!x) c) && (xor y c))

theorem dcBorrowE {σ w s u v r x y c}
    (hu : dcRead σ w s u x) (hv : dcRead σ w s v y) (hr : dcRead σ w s r c) :
    dcEns s (dcBorrow u v r) (fun t a ↦ dcRead σ w t a (dcBorrowBool x y c)) := by
  obtain ⟨_, hg, hok, hv'⟩ := dcBorrow_spec σ w (dcRun (dcBorrow u v r) s).2 u v r s hu.1 hv.1 hr.1
  refine ⟨hg, hok, ?_⟩
  rw [hv' (List.prefix_refl _), (dcReadLater hg hu).2, (dcReadLater hg hv).2,
    (dcReadLater hg hr).2]
  rfl

-- Only inspect hypotheses earlier in the state chain. All growth conclusions
-- are explicit arguments of dcBindE. No evaluation of the generated op array.
syntax "dc_later" : tactic
macro_rules
  | `(tactic| dc_later) => `(tactic|
      first
      | assumption
      | exact dcReadSeed _ _ _ _
      | exact dcReadConst _ _ _ _ _
      | exact dcReadZero _ _ _
      | exact dcReadOne _ _ _
      | (apply dcWordGet; dc_later)
      | (apply dcReadLater (by assumption); dc_later)
      | (apply dcWordLater (by assumption); dc_later))

def dcEach {α : Type} (l : List ℕ) (x : α) (f : ℕ → α → dcBuild α) : dcBuild α :=
  forIn l x (fun b p ↦ do pure (.yield (← f b p)))

theorem dcEachNil {α : Type} (x : α) (f : ℕ → α → dcBuild α) :
    dcEach [] x f = pure x := rfl

theorem dcEachCons {α : Type} (b : ℕ) (l : List ℕ) (x : α) (f : ℕ → α → dcBuild α) :
    dcEach (b::l) x f = (f b x >>= fun p ↦ dcEach l p f) := by
  simp only [dcEach, List.forIn_cons, bind_assoc, pure_bind]

theorem dcEachRange {α : Type} (o n : ℕ) (f : ℕ → α → dcBuild α)
    (P : ℕ → Array dcOp → α → Prop) (s x)
    (h0 : P o s x)
    (hs : ∀ b t p, o ≤ b → b < o+n → dcIn t s → P b t p →
      dcEns t (f b p) (P (b+1))) :
    dcEns s (dcEach (List.range' o n) x f) (P (o+n)) := by
  induction n generalizing o s x with
  | zero => simpa [dcEachNil] using dcPureE h0
  | succ n ih =>
    rw [List.range'_succ, dcEachCons]
    apply dcBindE (hs o s x le_rfl (by omega) (List.prefix_refl _) h0)
    intro t p hg hp
    simpa only [Nat.add_assoc, Nat.add_comm 1 n] using
      ih (o+1) t p hp (fun b u v h₁ h₂ gu hv ↦ hs b u v (by omega) (by omega) (hg.trans gu) hv)

theorem dcRangeFrom {α : Type} (o q : ℕ) (x : α) (f : ℕ → α → dcBuild α) :
    forIn [o:q] x (fun b p ↦ do pure (.yield (← f b p))) =
      dcEach (List.range' o (q-o)) x f := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  simp [dcEach, Std.Legacy.Range.size]

-- Arithmetic of one trial. c(b) is the borrow entering column b.
def dcCarryAt (R D b : ℕ) := decide (R % 2^b < D % 2^b)

theorem dcCarryNext (R D b : ℕ) :
    dcBorrowBool (R.testBit b) (D.testBit b) (dcCarryAt R D b) = dcCarryAt R D (b+1) := by
  have hr := Nat.mod_lt R (Nat.two_pow_pos b)
  have hd := Nat.mod_lt D (Nat.two_pow_pos b)
  unfold dcCarryAt dcBorrowBool
  rw [dcModSucc R, dcModSucc D]
  cases R.testBit b <;> cases D.testBit b <;>
    by_cases h : R % 2^b < D % 2^b <;> simp [h] <;> omega

theorem dcResidueBorrow (D X b : ℕ) :
    (D+X) % 2^b + 2^b * (dcCarryAt (D+X) D b).toNat = D % 2^b + X % 2^b := by
  let p := 2^b
  have hd := Nat.mod_lt D (Nat.two_pow_pos b)
  have hx := Nat.mod_lt X (Nat.two_pow_pos b)
  have e := Nat.add_mod D X p
  change (D+X)%p + p*(decide ((D+X)%p < D%p)).toNat = D%p + X%p
  change D%p < p at hd
  change X%p < p at hx
  by_cases h : D%p + X%p < p
  · rw [Nat.mod_eq_of_lt h] at e
    simp [e, show ¬ D%p + X%p < D%p by omega]
  · have ee : (D%p + X%p)%p = D%p + X%p-p := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [ee] at e
    rw [e, decide_eq_true (by omega)]
    simp only [Bool.toNat_true, mul_one]
    omega

theorem dcDiffBit {R D : ℕ} (h : D ≤ R) (b : ℕ) :
    (R-D).testBit b = xor (R.testBit b) (xor (D.testBit b) (dcCarryAt R D b)) := by
  let X := R-D
  have e : D+X = R := by (try dsimp only [X]); omega
  have h0 := dcResidueBorrow D X b
  have h1 := dcResidueBorrow D X (b+1)
  rw [e] at h0 h1
  rw [dcModSucc R, dcModSucc D, dcModSucc X, pow_succ, ← dcCarryNext] at h1
  change X.testBit b = _
  have hp := Nat.two_pow_pos b
  cases er : R.testBit b <;> cases ed : D.testBit b <;> cases ec : dcCarryAt R D b <;>
    cases ex : X.testBit b <;>
    simp_all [dcBorrowBool] <;> omega

def dcStepD (k J : ℕ) := J * 2^k + dcTri (2^k)

theorem dcTriPowSucc (k : ℕ) : dcTri (2^(k+1)) = 2^k*(2^(k+1)+1) := by
  unfold dcTri
  rw [show 2^(k+1)*(2^(k+1)+1) = (2^k*(2^(k+1)+1))*2 by rw [pow_succ]; ring]
  omega

theorem dcStepLow (k u : ℕ) :
    dcStepD k (2^(k+1)*u) % 2^(k-1+1) = 2^(k-1) := by
  cases k with
  | zero =>
    show (2^(0+1)*u * 2^0 + dcTri (2^0)) % 2^1 = 1
    have h1 : dcTri (2^0) = 1 := rfl
    rw [h1]
    simp only [zero_add, pow_one, pow_zero, mul_one]
    omega
  | succ k =>
    simp only [Nat.add_sub_cancel, Nat.succ_eq_add_one, dcStepD, dcTriPowSucc]
    have e : 2^(k+1+1)*u*2^(k+1) + 2^k*(2^(k+1)+1) =
        2^k + 2^(k+1)*(2^(k+1+1)*u+2^k) := by ring
    rw [e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt]
    rw [pow_succ]
    have := Nat.two_pow_pos k
    omega

theorem dcStepFits {ell k J : ℕ} (hk : k < ell) (hJ : J < 2^ell) :
    dcStepD k J < 2^(ell+k+1) := by
  have ht := dcGapBound 0 (2^k)
  have ht' : dcTri (2^k) ≤ 2^k * 2^k := by simpa [show dcTri 0 = 0 by rfl] using ht
  have hv : 2^k ≤ 2^ell := Nat.pow_le_pow_right (by decide) hk.le
  have h1 := Nat.mul_lt_mul_of_pos_right hJ (Nat.two_pow_pos k)
  have h2 := Nat.mul_le_mul_right (2^k) hv
  unfold dcStepD
  rw [pow_succ, pow_add]
  omega

theorem dcStepHighBit {k J b : ℕ} (hu : ∃ u, J = 2^(k+1)*u) (hb : k-1 < b) :
    (dcStepD k J).testBit b = xor (J.testBit (b-k)) ((dcTri (2^k)).testBit b) := by
  obtain ⟨u, rfl⟩ := hu
  let L := k+1+k
  have ht : dcTri (2^k) < 2^L := by
    have h := dcGapBound 0 (2^k)
    have h' : dcTri (2^k) ≤ 2^k*2^k := by simpa [show dcTri 0 = 0 by rfl] using h
    dsimp [L]
    rw [pow_add, pow_succ]
    nlinarith [Nat.two_pow_pos k]
  have hd : dcStepD k (2^(k+1)*u) = 2^L*u + dcTri (2^k) := by
    dsimp only [dcStepD, L]
    rw [pow_add (2:ℕ) (k+1) k]
    ring
  have hj : 2^(k+1)*u = 2^(k+1)*u + 0 := by simp
  rw [hd, Nat.testBit_two_pow_mul_add _ ht]
  conv_rhs => lhs; rw [hj, Nat.testBit_two_pow_mul_add _ (Nat.two_pow_pos (k+1))]
  by_cases h : b < L
  · have hl : b-k < k+1 := by (try dsimp only [L] at h); omega
    simp [h, hl]
  · have hl : ¬ b-k < k+1 := by (try dsimp only [L] at h); omega
    have htb := Nat.testBit_lt_two_pow (ht.trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt h)))
    have he : b-L = b-k-(k+1) := by (try dsimp only [L]); omega
    simp [h, hl, htb, he]

theorem dcPowerBit (k b : ℕ) : (2^k : ℕ).testBit b = decide (b=k) := by
  have e := Nat.testBit_two_pow_mul_add 1 (Nat.two_pow_pos k) b
  have h1 : (1 : ℕ).testBit (b-k) = decide (b-k=0) := by
    simpa [bnS] using acsNatBit true (b-k)
  by_cases hb : b < k
  · simpa [hb, show b ≠ k by omega] using e
  · simpa [hb, h1, show (b-k=0) ↔ b=k by omega] using e

theorem dcColumnBit {k J : ℕ} (hu : ∃ u, J = 2^(k+1)*u) (take : Bool) (b : ℕ) :
    (if take then J+2^k else J).testBit b = if b=k then take else J.testBit b := by
  obtain ⟨u,rfl⟩ := hu
  have h : 2^k < 2^(k+1) := by rw [pow_succ]; have := Nat.two_pow_pos k; omega
  have old : (2^(k+1)*u).testBit b =
      if b < k+1 then false else u.testBit (b-(k+1)) := by
    simpa using Nat.testBit_two_pow_mul_add u (Nat.two_pow_pos (k+1)) b
  cases take <;> by_cases hb : b=k <;> by_cases hc : b<k+1 <;>
    simp_all [Nat.testBit_two_pow_mul_add _ h, dcPowerBit] <;> omega

def dcTrialR (ell k J R : ℕ) :=
  let r := R % 2^(ell+k+1)
  if dcStepD k J ≤ r then r-dcStepD k J else r

def dcTrialJ (ell k J R : ℕ) :=
  if dcStepD k J ≤ R % 2^(ell+k+1) then J+2^k else J

theorem dcLowBit {R q b : ℕ} (hb : b < q) :
    (R % 2^q).testBit b = R.testBit b := by simp [Nat.testBit_mod_two_pow, hb]

theorem dcStepBelow {k J : ℕ} (hu : ∃ u, J = 2^(k+1)*u) {b : ℕ} (hb : b ≤ k-1) :
    dcStepD k J % 2^b = 0 := by
  obtain ⟨u,rfl⟩ := hu
  have h := dcStepLow k u
  have hd : 2^b ∣ (2^(k-1+1) : ℕ) := pow_dvd_pow 2 (by omega)
  rw [← Nat.mod_mod_of_dvd _ hd, h]
  exact Nat.mod_eq_zero_of_dvd (pow_dvd_pow 2 hb)

theorem dcStepBottomBit {k J : ℕ} (hu : ∃ u, J = 2^(k+1)*u) {b : ℕ} (hb : b ≤ k-1) :
    (dcStepD k J).testBit b = decide (b=k-1) := by
  obtain ⟨u,rfl⟩ := hu
  rw [← dcLowBit (q := k-1+1) (by omega), dcStepLow, dcPowerBit]

theorem dcInitBorrow {k J R : ℕ} (hu : ∃ u, J = 2^(k+1)*u) :
    (!(R.testBit (k-1))) = dcCarryAt R (dcStepD k J) (k-1+1) := by
  obtain ⟨u,rfl⟩ := hu
  unfold dcCarryAt
  rw [dcStepLow, dcModSucc]
  have h := Nat.mod_lt R (Nat.two_pow_pos (k-1))
  cases R.testBit (k-1) <;> simp [h]

def dcFor {α : Type} (o q : ℕ) (x : α) (f : ℕ → α → dcBuild α) : dcBuild α :=
  forIn [o:q] x fun b p ↦ do pure (.yield (← f b p))

theorem dcForE {α : Type} {o q : ℕ} {x : α} {s} {f : ℕ → α → dcBuild α}
    (P : ℕ → Array dcOp → α → Prop) (ho : o ≤ q) (h0 : P o s x)
    (hs : ∀ b t p, o ≤ b → b < q → dcIn t s → P b t p → dcEns t (f b p) (P (b+1))) :
    dcEns s (dcFor o q x f) (P q) := by
  rw [dcFor, dcRangeFrom]
  simpa only [Nat.add_sub_of_le ho] using
    dcEachRange o (q-o) f P s x h0 (fun b t p h1 h2 hg hp ↦ hs b t p h1 (by omega) hg hp)

def dcFlipStep (k : ℕ) (j r : dcBits) (b : ℕ) (p : dcRef × dcBits) :
    dcBuild (dcRef × dcBits) := do
  let v ← dcXor (dcGet j (b-k)) (dcBit (dcTri (2^k)) b)
  let f ← dcXor v p.1
  let c ← dcBorrow (dcGet r b) v p.1
  return (c,p.2.push f)

def dcSelectStep (o : ℕ) (r flips : dcBits) (take : dcRef) (b : ℕ) (out : dcBits) :
    dcBuild dcBits := do
  let f ← dcAnd take (dcGet flips (b-o))
  let v ← dcXor (dcGet r b) f
  return out.push v

def dcTrial (ell k : ℕ) (p : dcBits × dcBits) : dcBuild (dcBits × dcBits) := do
  let lo := k-1
  let o := lo+1
  let q := ell+k+1
  let c ← dcNot (dcGet p.2 lo)
  let cf ← dcFor o q (c,#[]) (dcFlipStep k p.1 p.2)
  let take ← dcNot cf.1
  let v ← dcXor (dcGet p.2 lo) take
  let next ← dcFor o q ((dcVec lo (dcGet p.2)).push v) (dcSelectStep o p.2 cf.2 take)
  return (dcVec ell (fun b ↦ if b=k then take else dcGet p.1 b), next)

theorem dcUnrankSplit (ell : ℕ) (r : dcBits) :
    dcUnrank ell r = (do
      let p ← dcEach (List.range ell).reverse (dcVec ell (fun _ ↦ .zero), r) (dcTrial ell)
      pure (dcVec ell (dcGet p.2), p.1)) := by
  simp only [dcUnrank, dcEach, dcTrial, dcFor, dcFlipStep, dcSelectStep, bind_assoc,
    pure_bind, bind_pure_comp, Functor.map_map, Function.comp_def]
  <;> rfl

def dcFlipAt (R D b : ℕ) := xor (D.testBit b) (dcCarryAt R D b)

theorem dcFlipLoopE {σ w s ell k n J R} {j r : dcBits} {c : dcRef}
    (hj : dcWord σ w s j ell J) (hr : dcWord σ w s r n R)
    (hu : ∃ u, J = 2^(k+1)*u)
    (hc : dcRead σ w s c (dcCarryAt R (dcStepD k J) (k-1+1))) :
    let o := k-1+1
    let q := ell+k+1
    dcEns s (dcFor o q (c,#[]) (dcFlipStep k j r)) (fun t p ↦
      dcRead σ w t p.1 (dcCarryAt R (dcStepD k J) q) ∧
      dcBus σ w t p.2 (q-o) (fun a ↦ dcFlipAt R (dcStepD k J) (o+a))) := by
  dsimp only
  let o := k-1+1
  let D := dcStepD k J
  apply dcForE (fun b t (p : dcRef × dcBits) ↦ dcRead σ w t p.1 (dcCarryAt R D b) ∧
    dcBus σ w t p.2 (b-o) (fun a ↦ dcFlipAt R D (o+a))) (by (try dsimp only [o]); omega)
  · exact ⟨hc, by simpa [o] using dcBusEmpty σ w s (fun a ↦ dcFlipAt R D (o+a))⟩
  intro b t p hob hb hg hp
  have hd := dcStepHighBit (b := b) hu (by (try dsimp only [o] at hob); omega)
  unfold dcFlipStep
  apply dcBindE (dcXorE (dcWordGet (dcWordLater hg hj) _) (dcReadConst σ w t _ _))
  intro t₁ v g₁ hv
  rw [← hd] at hv
  apply dcBindE (dcXorE hv (dcReadLater g₁ hp.1))
  intro t₂ f g₂ hf
  apply dcBindE (dcBorrowE (dcWordGet (dcWordLater (hg.trans (g₁.trans g₂)) hr) _)
    (dcReadLater g₂ hv) (dcReadLater (g₁.trans g₂) hp.1))
  intro t₃ c' g₃ hc'
  apply dcPureE
  refine ⟨by rw [← dcCarryNext]; exact hc', ?_⟩
  rw [show b+1-o = (b-o)+1 by omega]
  apply dcBusPush (dcBusLater (g₁.trans (g₂.trans g₃)) hp.2)
  simpa only [show o+(b-o)=b by omega, dcFlipAt, D] using dcReadLater g₃ hf

theorem dcTrialDigit {ell k J R b : ℕ} (hk : k < ell) (hJ : J < 2^ell)
    (hu : ∃ u, J = 2^(k+1)*u) (hb : b < ell+k+1) :
    let D := dcStepD k J
    let take := decide (D ≤ R % 2^(ell+k+1))
    (dcTrialR ell k J R).testBit b =
      if b < k-1 then R.testBit b else if b=k-1 then xor (R.testBit b) take
      else xor (R.testBit b) (take && dcFlipAt R D b) := by
  dsimp only
  let q := ell+k+1
  let X := R % 2^q
  let D := dcStepD k J
  have hc : dcCarryAt X D b = dcCarryAt R D b := by
    unfold dcCarryAt X
    rw [Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 hb.le)]
  change (if D ≤ X then X-D else X).testBit b =
    if b < k-1 then R.testBit b else if b=k-1 then xor (R.testBit b) (decide (D≤X))
    else xor (R.testBit b) (decide (D≤X) && dcFlipAt R D b)
  by_cases ht : D ≤ X
  · have hd := dcDiffBit ht b
    rw [dcLowBit hb, hc] at hd
    rw [if_pos ht, hd, decide_eq_true ht]
    by_cases h : b ≤ k-1
    · have h0 : dcCarryAt R D b = false := by simp [dcCarryAt, D, dcStepBelow hu h]
      have hd' : D.testBit b = decide (b=k-1) := dcStepBottomBit hu h
      by_cases he : b=k-1
      · rw [he] at hd' h0
        simp [he, hd', h0]
      · simp [show b < k-1 by omega, hd', he, h0]
    · simp [show ¬ b < k-1 by omega, show b ≠ k-1 by omega, dcFlipAt]
  · rw [if_neg ht, dcLowBit hb, decide_eq_false ht]
    split_ifs <;> simp

theorem dcTrialE {σ w s ell k n J R} {j r : dcBits}
    (hk : k < ell) (hu : ∃ u, J = 2^(k+1)*u)
    (hj : dcWord σ w s j ell J) (hr : dcWord σ w s r n R) :
    dcEns s (dcTrial ell k (j,r)) (fun t p ↦
      dcWord σ w t p.1 ell (dcTrialJ ell k J R) ∧
      dcWord σ w t p.2 (ell+k+1) (dcTrialR ell k J R)) := by
  let q := ell+k+1
  let lo := k-1
  let o := lo+1
  let D := dcStepD k J
  let take := decide (D ≤ R % 2^q)
  let R' := dcTrialR ell k J R
  have ho : o ≤ q := by (try dsimp only [o,lo,q]); omega
  have hD : D < 2^q := dcStepFits hk hj.1
  have hR' : R' < 2^q := by
    have h := Nat.mod_lt R (Nat.two_pow_pos q)
    change (if D ≤ R%2^q then R%2^q-D else R%2^q) < 2^q
    split <;> omega
  have hJ' : dcTrialJ ell k J R < 2^ell := by
    obtain ⟨u,eu⟩ := hu
    obtain ⟨b,eb⟩ : ∃ b, ell = k+1+b := ⟨ell-(k+1), by omega⟩
    have old := hj.1
    rw [eu, eb, pow_add (2:ℕ) (k+1) b] at old
    have small : u < 2^b := by
      by_contra! hn
      have hh := Nat.mul_le_mul_left (2^(k+1)) hn
      omega
    unfold dcTrialJ
    split
    · calc
        J+2^k < 2^(k+1)*(u+1) := by
          rw [eu, Nat.mul_succ]
          have bitlt : (2:ℕ)^k < 2^(k+1) := by rw [pow_succ]; have := Nat.two_pow_pos k; omega
          omega
        _ ≤ 2^ell := by
          rw [eb, pow_add (2:ℕ) (k+1) b]
          exact Nat.mul_le_mul_left _ small
    · exact hj.1
  unfold dcTrial
  apply dcBindE (dcNotE (dcWordGet hr lo))
  intro s₁ c g₁ hc
  replace hc : dcRead σ w s₁ c (dcCarryAt R (dcStepD k J) (k-1+1)) := by
    rw [← dcInitBorrow hu]; exact hc
  apply dcBindE (dcFlipLoopE (dcWordLater g₁ hj) (dcWordLater g₁ hr) hu hc)
  intro s₂ cf g₂ hf
  apply dcBindE (dcNotE hf.1)
  intro s₃ tr g₃ htr
  have ht : dcRead σ w s₃ tr take := by
    have eh : (!(dcCarryAt R D q)) = take := by
      unfold dcCarryAt take
      rw [Nat.mod_eq_of_lt hD]
      by_cases ht' : D ≤ R%2^q
      · simp [ht', Nat.not_lt_of_ge ht']
      · simp [ht', Nat.lt_of_not_ge ht']
    exact eh ▸ htr
  apply dcBindE (dcXorE (dcReadLater (g₁.trans (g₂.trans g₃)) (dcWordGet hr lo)) ht)
  intro s₄ v g₄ hv
  have g : dcIn s₄ s := g₁.trans (g₂.trans (g₃.trans g₄))
  have hinit : dcBus σ w s₄ ((dcVec lo (dcGet r)).push v) o R'.testBit := by
    apply dcBusPush
    · apply dcBusVec
      intro b hb
      rw [dcTrialDigit hk hj.1 hu (by (try dsimp only [q,lo] at *); omega), if_pos hb]
      exact dcWordGet (dcWordLater g hr) b
    · simpa [R', dcTrialDigit hk hj.1 hu (b := lo) (by (try dsimp only [lo]); omega), lo, take, D, q] using hv
  have hnext := dcForE (o := o) (q := q) (f := dcSelectStep o r cf.2 tr)
    (fun b t out ↦ dcBus σ w t out b R'.testBit) ho hinit (by
      intro b t out hob hb gg hout
      have hidx : b-o < q-o := by omega
      have hfv := (dcBusLater (g₃.trans (g₄.trans gg)) hf.2).2 (b-o) hidx
      beta_reduce at hfv
      rw [show k-1+1+(b-o)=b by (try dsimp only [o,lo] at hob ⊢); omega] at hfv
      unfold dcSelectStep
      apply dcBindE (dcAndE (dcReadLater (g₄.trans gg) ht) hfv)
      intro t₁ f gf hff
      apply dcBindE (dcXorE (dcWordGet (dcWordLater (g.trans (gg.trans gf)) hr) b) hff)
      intro t₂ d gd hd
      apply dcPureE
      apply dcBusPush (dcBusLater (gf.trans gd) hout)
      change dcRead _ _ _ _ ((dcTrialR ell k J R).testBit b)
      rw [dcTrialDigit hk hj.1 hu hb, if_neg (by (try dsimp only [o,lo] at hob); omega),
        if_neg (by (try dsimp only [o,lo] at hob); omega)]
      exact hd)
  apply dcBindE hnext
  intro s₅ out g₅ hout
  apply dcPureE
  refine ⟨⟨hJ', dcBusVec _ _ ?_⟩, hR', hout⟩
  intro b hb
  have he : dcTrialJ ell k J R = (if take then J+2^k else J) := by simp [dcTrialJ, take, D, q]
  rw [he, dcColumnBit hu take]
  by_cases h : b=k
  · simpa [h] using dcReadLater (g₄.trans g₅) ht
  · simpa [h] using dcWordGet (dcWordLater (g.trans g₅) hj) b

-- The pure model also describes unused unrank outputs on invalid or one-body rows.
def dcModel (ell : ℕ) : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, J, R => (R % 2^ell, J)
  | k+1, J, R => dcModel ell k (dcTrialJ ell k J R) (dcTrialR ell k J R)

theorem dcTrialAligned {ell k J R} (hu : ∃ u, J=2^(k+1)*u) :
    ∃ u, dcTrialJ ell k J R = 2^k*u := by
  obtain ⟨u,rfl⟩ := hu
  unfold dcTrialJ
  split
  · exact ⟨2*u+1, by rw [pow_succ]; ring⟩
  · exact ⟨2*u, by rw [pow_succ]; ring⟩

theorem dcTrialsE {σ w ell} (k : ℕ) (hk : k ≤ ell) {s j r n J R}
    (hu : ∃ u, J = 2^k*u) (hj : dcWord σ w s j ell J) (hr : dcWord σ w s r n R) :
    dcEns s (do
      let p ← dcEach (List.range k).reverse (j,r) (dcTrial ell)
      pure (dcVec ell (dcGet p.2), p.1)) (fun t p ↦
        dcWord σ w t p.1 ell (dcModel ell k J R).1 ∧
        dcWord σ w t p.2 ell (dcModel ell k J R).2) := by
  induction k generalizing s j r n J R with
  | zero =>
    apply dcPureE
    refine ⟨⟨Nat.mod_lt _ (Nat.two_pow_pos _), dcBusVec _ _ ?_⟩, hj⟩
    intro b hb
    change dcRead _ _ _ _ ((R % 2^ell).testBit b)
    rw [dcLowBit hb]
    exact dcWordGet hr b
  | succ k ih =>
    rw [List.range_succ, List.reverse_append]
    simp only [List.reverse_singleton, List.singleton_append, dcEachCons, bind_assoc]
    apply dcBindE (dcTrialE (by omega) hu hj hr)
    intro t p hg hp
    obtain ⟨j',r'⟩ := p
    exact ih (by omega) (dcTrialAligned hu) hp.1 hp.2

theorem dcUnrankE {σ w s n R} (ell : ℕ) {r : dcBits} (hr : dcWord σ w s r n R) :
    dcEns s (dcUnrank ell r) (fun t p ↦
      dcWord σ w t p.1 ell (dcModel ell ell 0 R).1 ∧
      dcWord σ w t p.2 ell (dcModel ell ell 0 R).2) := by
  rw [dcUnrankSplit]
  apply dcTrialsE ell le_rfl (J := 0) ⟨0, by simp⟩ _ hr
  exact ⟨Nat.two_pow_pos _, dcBusVec _ _ (fun b _ ↦ by simpa using dcReadZero σ w s)⟩

theorem dcModelGreedy (ell k J R i z : ℕ) (hz : z < 2^ell)
    (hlo : J ≤ z) (hhi : z < J+2^k) (hi : i ≤ z)
    (he : dcTri J + R = dcTri z + i) :
    dcModel ell k J R = dcGreedy k J R := by
  induction k generalizing J R with
  | zero =>
    have ej : J = z := by simp only [pow_zero] at hhi; omega
    have er : R = i := by rw [ej] at he; omega
    simp [dcModel, dcGreedy, er, Nat.mod_eq_of_lt (hi.trans_lt hz)]
  | succ k ih =>
    have fit := dcResidualFits ell k J z i R hz hlo hhi hi he
    have step := dcTri_add J (2^k)
    have test : dcStepD k J ≤ R ↔ J+2^k ≤ z := by
      unfold dcStepD
      constructor
      · intro h
        by_contra! hn
        have hh := dcTri_mono.monotone (show z+1 ≤ J+2^k by omega)
        rw [dcTri_succ] at hh
        omega
      · intro h
        have hh := dcTri_mono.monotone h
        omega
    unfold dcModel dcTrialR dcTrialJ
    rw [Nat.mod_eq_of_lt fit]
    change dcModel ell k (if dcStepD k J ≤ R then _ else _) (if dcStepD k J ≤ R then _ else _) =
      if dcStepD k J ≤ R then _ else _
    by_cases h : dcStepD k J ≤ R
    · simp only [h, if_true]
      apply ih _ _ (test.mp h)
      · rw [pow_succ] at hhi
        omega
      · unfold dcStepD at *
        omega
    · simp only [h, if_false]
      exact ih J R hlo (by have := mt test.mpr h; omega) he

theorem dcModelPair (ell i z : ℕ) (hi : i ≤ z) (hz : z < 2^ell) :
    dcModel ell ell 0 (dcTri z+i) = (i,z) := by
  have hlo : z < 0+2^ell := by omega
  have he : dcTri 0 + (dcTri z+i) = dcTri z+i := Nat.zero_add _
  rw [dcModelGreedy ell ell 0 _ i z hz (Nat.zero_le _) hlo hi he]
  exact dcGreedy_spec ell 0 _ i z (Nat.zero_le _) hlo hi he

def dcChosenSlot (N M a σ w : ℕ) :=
  if σ / 2^(2+slotBitsS N M) % 2^a < dcKeep (dcSlotWidth N M) a w
  then (slotS N M σ).val else dcAlt (dcSlotWidth N M) (dC N M) w

def dcChosenSign (N M a σ w : ℕ) :=
  if σ / 2^(2+slotBitsS N M) % 2^a < dcKeep (dcSlotWidth N M) a w
  then dcPriSign (dcSlotWidth N M) w else dcAltSign (dcSlotWidth N M) w

theorem dcPickE (N M a σ w : ℕ) (s : Array dcOp) :
    dcEns s (dcPick N M a) (fun t p ↦
      dcWord σ w t p.1 (dcSlotWidth N M) (dcChosenSlot N M a σ w) ∧
      dcRead σ w t p.2 (dcChosenSign N M a σ w)) := by
  let t := (dcRun (dcPick N M a) s).2
  obtain ⟨hg,hs,ho,hz,hv⟩ := dcPick_spec N M a σ w t s
  obtain ⟨hy,hsign⟩ := hv (List.prefix_refl _)
  refine ⟨hg, ⟨?_, hs, fun b hb ↦ ⟨ho b, hy b hb⟩⟩, hz, hsign⟩
  unfold dcChosenSlot
  split
  · exact (slotS N M σ).isLt.trans_le (Nat.pow_le_pow_right (by decide)
      (Nat.clog_mono_right 2 (Nat.le_succ _)))
  · exact Nat.xor_lt_two_pow (dcSlotFits _ _) (Nat.mod_lt _ (Nat.two_pow_pos _))

def dcMinus (t Y K : ℕ) := Y + 2^t * (decide (Y<K)).toNat - K

theorem dcSubKE {σ w s t Y} {y : dcBits} (K : ℕ) (hK : K < 2^t)
    (hy : dcWord σ w s y t Y) :
    dcEns s (dcSub y (dcVec t (dcBit K))) (fun u p ↦
      dcWord σ w u p.1 t (dcMinus t Y K) ∧ dcRead σ w u p.2 (decide (Y<K))) := by
  let v := dcVec t (dcBit K)
  let p := dcRun (dcSub y v) s
  have hc : dcWord σ w s v t K := ⟨hK, dcBusVec _ _ (fun b _ ↦ dcReadConst _ _ _ _ _)⟩
  obtain ⟨_,hg,hs,ho,hb,hv⟩ := dcSub_spec σ w p.2 y v s
    (dcBusGetOk hy.2) (dcBusGetOk hc.2)
  obtain ⟨hbv,he⟩ := hv (List.prefix_refl _)
  rw [hy.2.1, dcWordNum (dcWordLater hg hy), dcWordNum (dcWordLater hg hc),
    Nat.mod_eq_of_lt hy.1, Nat.mod_eq_of_lt hK] at hbv he
  rw [hbv] at he
  have hm : dcNum (dcEnv σ w p.2) (dcGet p.1.1) t = dcMinus t Y K := by
    have he' : Y + 2^t * (decide (Y<K)).toNat = K + dcNum (dcEnv σ w p.2) (dcGet p.1.1) t := he
    unfold dcMinus
    generalize 2^t * (decide (Y<K)).toNat = P at he' ⊢
    omega
  refine ⟨hg, ⟨by rw [← hm]; exact dcNum_lt _ _ _, hs.trans hy.2.1, ?_⟩, hb, hbv⟩
  intro b h
  exact ⟨ho b, by rw [← hm, dcNum_testBit _ _ _ _ h]⟩

theorem dcAddE {σ w s n X} {x : dcBits} (K h : ℕ) (hx : dcWord σ w s x n X) :
    dcEns s (dcAddConst x K h) (fun t v ↦ dcWord σ w t v h ((X+K)%2^h)) := by
  let p := dcRun (dcAddConst x K h) s
  obtain ⟨hg,hs,ho,hv⟩ := dcAdd_spec σ w p.2 x K h s (dcBusGetOk hx.2)
  have he := hv (List.prefix_refl _)
  rw [dcWordNum (dcWordLater hg hx), Nat.mod_add_mod] at he
  refine ⟨hg, Nat.mod_lt _ (Nat.two_pow_pos _), hs, fun b hb ↦ ⟨ho b, ?_⟩⟩
  rw [← he, dcNum_testBit _ _ _ _ hb]

def dcEqualBuild (i j : dcBits) (ell : ℕ) : dcBuild dcRef := do
  let E ← forIn [:ell] (#[] : dcBits) (dcEqBody i j)
  forIn [1:ell] (E[0]?.getD .one) (dcAndBody E)

theorem dcRangeAny {α : Type} (o q : ℕ) (x : α) (f : ℕ → α → dcBuild (ForInStep α)) :
    forIn [o:q] x f = forIn (List.range' o (q-o)) x f := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  simp [Std.Legacy.Range.size]

theorem dcEqualE {σ w s ell I J} {i j : dcBits}
    (hi : dcWord σ w s i ell I) (hj : dcWord σ w s j ell J) :
    dcEns s (dcEqualBuild i j ell) (fun t x ↦ dcRead σ w t x (decide (I=J))) := by
  classical
  let q := (dcRun (dcEqualBuild i j ell) s).2
  let E := dcRun (forIn (List.range' 0 ell) (#[] : dcBits) (dcEqBody i j)) s
  let A := dcRun (forIn (List.range' 1 (ell-1)) (E.1[0]?.getD .one) (dcAndBody E.1)) E.2
  have splitRun : dcRun (dcEqualBuild i j ell) s = A := by
    simp only [dcEqualBuild, dcRange, dcRun_bind, dcRangeAny 1, A, E]
  have hq : dcIn q A.2 := by rw [show q=A.2 from congrArg Prod.snd splitRun]; exact List.prefix_refl _
  obtain ⟨ge,sz,ok,ev⟩ := dcEqBits_spec σ w q i j ell s (dcBusGetOk hi.2) (dcBusGetOk hj.2)
  obtain ⟨ga,oa,va⟩ := dcAndAll_spec σ w q E.1 ell E.2 ok sz
  have flags := ev (ga.trans hq)
  have hval := va hq
  have gi : dcIn q s := ge.trans (ga.trans hq)
  have iffEq : (∀ b < ell, dcEnv σ w q (dcGet E.1 b) = true) ↔ I=J := by
    constructor
    · intro h
      have hbits : ∀ b < ell, dcEnv σ w q (dcGet i b) = dcEnv σ w q (dcGet j b) := by
        intro b hb
        have hh := h b hb
        rw [flags b hb] at hh
        revert hh
        cases dcEnv σ w q (dcGet i b) <;> cases dcEnv σ w q (dcGet j b) <;> decide
      have e := (dcNum_inj _ _ _ ell).2 hbits
      simpa [dcWordNum (dcWordLater gi hi), dcWordNum (dcWordLater gi hj),
        Nat.mod_eq_of_lt hi.1, Nat.mod_eq_of_lt hj.1] using e
    · rintro rfl b hb
      rw [flags b hb, (dcWordGet (dcWordLater gi hi) b).2, (dcWordGet (dcWordLater gi hj) b).2]
      simp
  unfold dcEns
  rw [splitRun]
  refine ⟨ge.trans ga, oa, ?_⟩
  rw [← show q=A.2 from congrArg Prod.snd splitRun]
  rw [hval]
  by_cases he : I=J
  · rw [decide_eq_true he, decide_eq_true (iffEq.mpr he)]
  · rw [decide_eq_false he, decide_eq_false (mt iffEq.mp he)]

def dcEnable0 (one valid eq spin tau : Bool) :=
  valid && !((!one && eq) && !(xor spin tau))

def dcEnableBuild (N M a : ℕ) (one valid eq : dcRef) : dcBuild dcRef := do
  let d ← dcAnd (← dcNot one) eq
  let k ← dcAnd d (← dcNot (← dcXor (.seed 1) (.seed 0)))
  let e ← dcAnd valid (← dcNot k)
  dcFor 0 (extraS N M a) e fun b p ↦ do
    dcAnd p (← dcNot (.seed (2+slotBitsS N M+a+b)))

-- Each use consumes just one bind, leaving a new prefix and a wire value in scope.
syntax "dc_gate " ident ident ident ident ident ident : tactic
macro_rules
  | `(tactic| dc_gate $ss:ident $ww:ident $t:ident $r:ident $g:ident $h:ident) => `(tactic|
    (apply dcBindE
     · first
       | apply dcNotE (σ := $ss) (w := $ww) <;> dc_later
       | apply dcXorE (σ := $ss) (w := $ww) <;> dc_later
       | apply dcAndE (σ := $ss) (w := $ww) <;> dc_later
     intro $t $r $g $h))

theorem dcTicketStep (σ o b : ℕ) :
    (decide (σ / 2^o % 2^b = 0) && !(σ.testBit (o+b))) =
      decide (σ / 2^o % 2^(b+1) = 0) := by
  rw [dcModSucc, Nat.testBit_div_two_pow, Nat.add_comm b o]
  have := Nat.two_pow_pos b
  cases σ.testBit (o+b) <;> simp [*]

theorem dcTicketEnd {N M a σ : ℕ} [NeZero N] (hσ : σ < 2^gP N M a) :
    (σ / 2^(2+slotBitsS N M+a) % 2^extraS N M a = 0) ↔
      σ / 2^(2+slotBitsS N M) < 2^a := by
  let o := 2+slotBitsS N M
  have h : σ / 2^(o+a) < 2^extraS N M a := by
    apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).2
    rw [Nat.mul_comm, ← pow_add]
    simpa only [acsSeedWidth, o] using hσ
  rw [Nat.mod_eq_of_lt h, pow_add (2:ℕ) (2+slotBitsS N M) a, ← Nat.div_div_eq_div_mul]
  exact Nat.div_eq_zero_iff_lt (Nat.two_pow_pos _)

theorem dcEnableE {N M a σ w : ℕ} [NeZero N] {s one valid eq O V E}
    (hσ : σ < 2^gP N M a) (ho : dcRead σ w s one O)
    (hv : dcRead σ w s valid V) (he : dcRead σ w s eq E) :
    dcEns s (dcEnableBuild N M a one valid eq) (fun t r ↦ dcRead σ w t r
      (dcEnable0 O V E (σ.testBit 1) (σ.testBit 0) &&
        decide (σ / 2^(2+slotBitsS N M) < 2^a))) := by
  unfold dcEnableBuild
  dc_gate σ w s1 n1 g1 v1
  dc_gate σ w s2 d g2 v2
  dc_gate σ w s3 x g3 v3
  dc_gate σ w s4 nx g4 v4
  dc_gate σ w s5 k g5 v5
  dc_gate σ w s6 nk g6 v6
  dc_gate σ w s7 e g7 v7
  let base := dcEnable0 O V E (σ.testBit 1) (σ.testBit 0)
  let o := 2+slotBitsS N M+a
  have hloop := dcForE (s := s7) (o := 0) (q := extraS N M a) (x := e)
    (f := fun b p ↦ do dcAnd p (← dcNot (.seed (o+b))))
    (fun b t p ↦ dcRead σ w t p (base && decide (σ / 2^o % 2^b = 0)))
    (Nat.zero_le _) (by
      show dcRead σ w s7 e (base && decide (σ / 2^o % 2^0 = 0))
      rw [show σ / 2^o % 2^0 = 0 by rw [pow_zero, Nat.mod_one],
        show decide ((0:ℕ) = 0) = true from rfl, Bool.and_true]
      first | exact v7 | simpa [base, dcEnable0] using v7) (by
      intro b t p _ _ _ hp
      apply dcBindE (dcNotE (dcReadSeed σ w t (o+b)))
      intro t' r hg hr
      simpa only [Bool.and_assoc, dcTicketStep] using dcAndE (dcReadLater hg hp) hr)
  simpa only [o, base, dcTicketEnd hσ] using hloop

def dcHalf (h U : ℕ) (bit : Bool) := 2*(U % 2^h)+bnS bit
def dcHalfBit (U : ℕ) (bit : Bool) (j : ℕ) := if j=0 then bit else U.testBit (j-1)

theorem dcHalfFits (h U : ℕ) (bit : Bool) : dcHalf h U bit < 2^(h+1) := by
  have hh := Nat.mod_lt U (Nat.two_pow_pos h)
  cases bit <;> simp [dcHalf, bnS, pow_succ] <;> omega

theorem dcHalfDigit {h j : ℕ} (hj : j < h+1) (U : ℕ) (bit : Bool) :
    (dcHalf h U bit).testBit j = dcHalfBit U bit j := by
  have hb : bnS bit < 2^1 := by cases bit <;> decide
  unfold dcHalf
  rw [show 2*(U%2^h)+bnS bit = 2^1*(U%2^h)+bnS bit by rfl,
    Nat.testBit_two_pow_mul_add _ hb, dcHalfBit]
  cases j with
  | zero => cases bit <;> rfl
  | succ j => simp [dcLowBit (R := U) (show j < h by omega)]

def dcPacked (h A B : ℕ) (loA loB sign : Bool) :=
  dcHalf h A loA + 2^(h+1)*dcHalf h B loB + 2^(2*(h+1))*bnS sign

def dcRowsStep (J : ℕ) (y aa bb : dcBits) (first pair : dcRef) (b : ℕ)
    (p : dcBits × dcBits) : dcBuild (dcBits × dcBits) := do
  let c := dcBit J b
  let u ← dcAnd first (← dcXor (dcGet y b) c)
  let v ← dcAnd pair (← dcXor (dcGet aa b) c)
  let A ← dcXor c (← dcXor u v)
  let B ← dcXor c (← dcAnd pair (← dcXor (dcGet bb b) c))
  return (p.1.push A, p.2.push B)

theorem dcRowSelectA (base y a : ℕ) (first pair : Bool) (h : (first && pair) = false) (b : ℕ) :
    xor (base.testBit b) (xor (first && xor (y.testBit b) (base.testBit b))
      (pair && xor (a.testBit b) (base.testBit b))) =
      (if first then y else if pair then a else base).testBit b := by
  have e : (if first then y else if pair then a else base).testBit b =
      if first then y.testBit b else if pair then a.testBit b else base.testBit b := by
    split_ifs <;> rfl
  rw [e]
  generalize base.testBit b = X at *
  generalize y.testBit b = Y' at *
  generalize a.testBit b = A' at *
  revert h
  cases first <;> cases pair <;> cases X <;> cases Y' <;> cases A' <;> decide

theorem dcRowSelectB (base v : ℕ) (pair : Bool) (b : ℕ) :
    xor (base.testBit b) (pair && xor (v.testBit b) (base.testBit b)) =
      (if pair then v else base).testBit b := by
  have e : (if pair then v else base).testBit b = if pair then v.testBit b else base.testBit b := by
    split_ifs <;> rfl
  rw [e]
  generalize base.testBit b = X
  generalize v.testBit b = V'
  cases pair <;> cases X <;> cases V' <;> decide

theorem dcRowsE {σ w s y aa bb first pair t m n Y A B F P loA loB L H}
    (h J : ℕ) (hy : dcWord σ w s y t Y) (ha : dcWord σ w s aa m A)
    (hb : dcWord σ w s bb n B) (hf : dcRead σ w s first F) (hp : dcRead σ w s pair P)
    (hfp : (F && P) = false) (hL : dcRead σ w s loA L) (hH : dcRead σ w s loB H) :
    let u := if F then Y else if P then A else J
    let v := if P then B else J
    dcEns s (dcFor 0 h (#[loA],#[loB]) (dcRowsStep J y aa bb first pair)) (fun t p ↦
      dcBus σ w t p.1 (h+1) (dcHalfBit u L) ∧ dcBus σ w t p.2 (h+1) (dcHalfBit v H)) := by
  dsimp only
  let u := if F then Y else if P then A else J
  let v := if P then B else J
  apply dcForE (fun b t (p : dcBits × dcBits) ↦ dcBus σ w t p.1 (b+1) (dcHalfBit u L) ∧
    dcBus σ w t p.2 (b+1) (dcHalfBit v H)) (Nat.zero_le _)
  · exact ⟨dcBusPush (dcBusEmpty _ _ _ _) hL, dcBusPush (dcBusEmpty _ _ _ _) hH⟩
  intro b t p _ _ g hbus
  unfold dcRowsStep
  dc_gate σ w s1 yc g1 v1
  dc_gate σ w s2 ub g2 v2
  dc_gate σ w s3 ac g3 v3
  dc_gate σ w s4 vb g4 v4
  dc_gate σ w s5 uv g5 v5
  dc_gate σ w s6 a' g6 v6
  dc_gate σ w s7 bc g7 v7
  dc_gate σ w s8 pb g8 v8
  dc_gate σ w s9 b' g9 v9
  apply dcPureE
  have gg := g1.trans (g2.trans (g3.trans (g4.trans (g5.trans (g6.trans (g7.trans (g8.trans g9)))))))
  constructor
  · apply dcBusPush (dcBusLater gg hbus.1)
    simpa [dcHalfBit, u, dcRowSelectA _ _ _ _ _ hfp] using dcReadLater (g7.trans (g8.trans g9)) v6
  · apply dcBusPush (dcBusLater gg hbus.2)
    simpa [dcHalfBit, v, dcRowSelectB] using v9

theorem dcGetAppend (v u : dcBits) (b : ℕ) :
    dcGet (v++u) b = if b < v.size then dcGet v b else dcGet u (b-v.size) := by
  unfold dcGet
  by_cases hb : b < v.size
  · simp [hb, Array.getElem?_append]
  · simp [hb, Array.getElem?_append]

theorem dcPackBus {σ w s h u v A B L H z Z}
    (ha : dcBus σ w s u (h+1) (dcHalfBit A L)) (hb : dcBus σ w s v (h+1) (dcHalfBit B H))
    (hz : dcRead σ w s z Z) :
    dcBus σ w s (u++v++#[z,.zero]) (2*(h+1)+2) (dcPacked h A B L H Z).testBit := by
  try rw [← Array.append_assoc u v #[z,.zero]]
  refine ⟨by simp [ha.1, hb.1] <;> omega, ?_⟩
  intro b hn
  rw [dcPacked, acsPackedBit (dcHalfFits h A L) (dcHalfFits h B H), dcGetAppend,
    Array.size_append, ha.1, hb.1]
  by_cases h1 : b < h+1
  · rw [if_pos (by omega), dcGetAppend, ha.1, if_pos h1, if_pos h1, dcHalfDigit h1]
    exact ha.2 b h1
  · rw [if_neg h1]
    by_cases h2 : b < 2*(h+1)
    · have h3 : b-(h+1) < h+1 := by omega
      rw [if_pos (by omega), dcGetAppend, ha.1, if_neg h1, if_pos h2, dcHalfDigit h3]
      exact hb.2 _ h3
    · rw [if_neg (by omega), if_neg h2]
      by_cases ht : b=2*(h+1)
      · rw [show b-(h+1+(h+1))=0 by omega]
        simpa [ht, dcGet] using hz
      · rw [show b-(h+1+(h+1))=1 by omega]
        simpa [ht, dcGet] using dcReadZero σ w s

def dcTailCode (h base Y A B : ℕ) (one eq en spin tau z : Bool) :=
  let first := en && one
  let pair := xor en first
  let diag := pair && eq
  let off := xor pair diag
  dcPacked h (if first then Y else if pair then A else base) (if pair then B else base)
    (spin && xor first off) (xor (tau && off) diag) (en && z)

def dcTailBuild (h base : ℕ) (y aa bb : dcBits) (one eq en z : dcRef) : dcBuild dcBits := do
  let first ← dcAnd en one
  let pair ← dcXor en first
  let diagonal ← dcAnd pair eq
  let off ← dcXor pair diagonal
  let spinA ← dcAnd (.seed 1) (← dcXor first off)
  let spinB ← dcXor (← dcAnd (.seed 0) off) diagonal
  let p ← dcFor 0 h (#[spinA],#[spinB]) (dcRowsStep base y aa bb first pair)
  let sign ← dcAnd en z
  pure (p.1 ++ p.2 ++ #[sign, .zero])

theorem dcTailE {σ w s y aa bb one eq en z t m n Y A B O E V Z}
    (h base : ℕ) (hy : dcWord σ w s y t Y) (ha : dcWord σ w s aa m A)
    (hb : dcWord σ w s bb n B) (ho : dcRead σ w s one O) (he : dcRead σ w s eq E)
    (hv : dcRead σ w s en V) (hz : dcRead σ w s z Z) :
    dcEns s (dcTailBuild h base y aa bb one eq en z) (fun t v ↦
      dcBus σ w t v (2*(h+1)+2) (dcTailCode h base Y A B O E V
        (σ.testBit 1) (σ.testBit 0) Z).testBit) := by
  unfold dcTailBuild
  dc_gate σ w s1 first g1 h1
  dc_gate σ w s2 pair g2 h2
  dc_gate σ w s3 diag g3 h3
  dc_gate σ w s4 off g4 h4
  dc_gate σ w s5 sel g5 h5
  dc_gate σ w s6 spinA g6 h6
  dc_gate σ w s7 low g7 h7
  dc_gate σ w s8 spinB g8 h8
  have dis : ((V && O) && xor V (V && O)) = false := by cases V <;> cases O <;> rfl
  apply dcBindE (dcRowsE (s := s8) (y := y) (aa := aa) (bb := bb) (first := first)
    (pair := pair) (loA := spinA) h base (by dc_later) (by dc_later) (by dc_later)
    (by dc_later) (by dc_later) dis (by dc_later) h8)
  intro s9 p g9 h9
  dc_gate σ w s10 sign g10 hz'
  apply dcPureE
  exact dcPackBus (dcBusLater g10 h9.1) (dcBusLater g10 h9.2) hz'

theorem dcNetworkSplit (N M a : ℕ) :
    dcNetwork N M a = (do
      let t := dcSlotWidth N M
      let ell := Nat.clog 2 M
      let h := highBitsS N M
      let (y,z) ← dcPick N M a
      let (r,one) ← dcSub y (dcVec t (dcBit N))
      let (_,valid) ← dcSub y (dcVec t (dcBit (dC N M)))
      let (i,j) ← dcUnrank ell r
      let aa ← dcAddConst i N h
      let bb ← dcAddConst j N h
      let eq ← dcEqualBuild i j ell
      let en ← dcEnableBuild N M a one valid eq
      dcTailBuild h (N+M) y aa bb one eq en z) := by
  first | rfl
        | simp only [dcNetwork, dcEqualBuild, dcEqBody, dcAndBody, dcEnableBuild,
            dcTailBuild, dcFor, dcRowsStep, bind_assoc, pure_bind, bind_pure_comp,
            Function.comp_def] <;> rfl

def dcReference (N M a σ w : ℕ) :=
  let Y := dcChosenSlot N M a σ w
  let O := decide (Y<N)
  let valid := decide (Y<dC N M)
  let t := dcSlotWidth N M
  let h := highBitsS N M
  let ell := Nat.clog 2 M
  let p := dcModel ell ell 0 (dcMinus t Y N)
  let eq := decide (p.1=p.2)
  let spin := σ.testBit 1
  let tau := σ.testBit 0
  let en := dcEnable0 O valid eq spin tau && decide (σ / 2^(2+slotBitsS N M) < 2^a)
  dcTailCode h (N+M) Y ((p.1+N)%2^h) ((p.2+N)%2^h) O eq en spin tau (dcChosenSign N M a σ w)

theorem dcNetworkE (N M a σ w : ℕ) [NeZero N] (hσ : σ < 2^gP N M a) (s : Array dcOp) :
    dcEns s (dcNetwork N M a) (fun t v ↦ dcBus σ w t v
      (2*(highBitsS N M+1)+2) (dcReference N M a σ w).testBit) := by
  have hN : N < 2^dcSlotWidth N M :=
    (show N ≤ dC N M by unfold dC; omega).trans_lt (dcSlotFits _ _)
  rw [dcNetworkSplit]
  apply dcBindE (dcPickE N M a σ w s)
  rintro s1 ⟨y,z⟩ g1 ⟨hy,hz⟩
  apply dcBindE (dcSubKE N hN hy)
  rintro s2 ⟨r,one⟩ g2 ⟨hr,ho⟩
  apply dcBindE (dcSubKE (dC N M) (dcSlotFits N M) (dcWordLater g2 hy))
  rintro s3 ⟨_,valid⟩ g3 ⟨_,hv⟩
  apply dcBindE (dcUnrankE (Nat.clog 2 M) (dcWordLater g3 hr))
  rintro s4 ⟨i,j⟩ g4 ⟨hi,hj⟩
  apply dcBindE (dcAddE N (highBitsS N M) hi)
  intro s5 aa g5 ha
  apply dcBindE (dcAddE N (highBitsS N M) (dcWordLater g5 hj))
  intro s6 bb g6 hb
  apply dcBindE (dcEqualE (dcWordLater (g5.trans g6) hi) (dcWordLater (g5.trans g6) hj))
  intro s7 eq g7 he
  apply dcBindE (dcEnableE (one := one) (valid := valid) hσ (by dc_later) (by dc_later) he)
  intro s8 en g8 hen
  exact dcTailE _ _ (by dc_later) (by dc_later) (by dc_later) (by dc_later)
    (by dc_later) hen (by dc_later)

-- Interpret the gates after identifying a label. I and J here are the
-- decoded column coordinates, even on branches that ignore them.
def dcFromRow (N M Y I J : ℕ) (z s t ok : Bool) :=
  let h := highBitsS N M
  let O := decide (Y<N)
  let E := decide (I=J)
  dcTailCode h (N+M) Y ((I+N)%2^h) ((J+N)%2^h) O E
    (dcEnable0 O (decide (Y<dC N M)) E s t && ok) s t z

theorem dcFromAbsent {N M Y I J : ℕ} [NeZero N] (hy : dC N M ≤ Y) (z s t ok : Bool) :
    dcFromRow N M Y I J z s t ok = acsEmit N M (dcDesc (N := N) (M := M) z none) s t ok := by
  have h := acsWidth N M
  have hn : ¬ Y<N := by unfold dC at hy; omega
  cases ok <;> simp [dcFromRow, dcTailCode, dcEnable0, dcPacked, dcHalf, dcDesc, acsEmit,
    h.1, Nat.mod_eq_of_lt h.2, hn, Nat.not_lt_of_ge hy, bnS]

theorem dcFromOne {N M I J : ℕ} [NeZero N] (x : Fin N) (z s t ok : Bool) :
    dcFromRow N M x.val I J z s t ok = acsEmit N M (dcDesc (M := M) z (some (.inl x))) s t ok := by
  have h := acsWidth N M
  have hx := x.isLt
  have hv : x.val < dC N M := by unfold dC; omega
  have hx' : x.val < 2^highBitsS N M := by have := h.2; omega
  unfold dcDesc
  rw [acsEmitEncode hx' h.2]
  cases ok <;> simp [dcFromRow, dcTailCode, dcEnable0, dcPacked, dcHalf, h.1,
    Nat.mod_eq_of_lt hx', Nat.mod_eq_of_lt h.2, hx, hv, rowI, bnS]

theorem dcFromPair {N M : ℕ} [NeZero N] (i j : Fin M) (hij : i ≤ j) (z s t ok : Bool) :
    dcFromRow N M (N+dcTri j.val+i.val) i.val j.val z s t ok =
      acsEmit N M (dcDesc (N := N) z (some (.inr ⟨(i,j),hij⟩))) s t ok := by
  have h := acsWidth N M
  have hi := i.isLt
  have hj := j.isLt
  have ha : N+i.val < 2^highBitsS N M := by have := h.2; omega
  have hb : N+j.val < 2^highBitsS N M := by have := h.2; omega
  have hv : N+dcTri j.val+i.val < dC N M :=
    dcRank_lt (N := N) (M := M) (.inr ⟨(i,j),hij⟩)
  have hn : ¬ N+dcTri j.val+i.val < N := by omega
  unfold dcDesc
  rw [acsEmitEncode ha hb]
  by_cases he : i=j
  · subst j
    cases s <;> cases t <;> cases ok <;>
      simp [dcFromRow, dcTailCode, dcEnable0, dcPacked, dcHalf, h.1, hn, hv,
        Nat.add_comm i.val N, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt h.2, rowI, bnS]
  · have hn' : i.val ≠ j.val := fun hh ↦ he (Fin.ext hh)
    cases s <;> cases t <;> cases ok <;>
      simp [dcFromRow, dcTailCode, dcEnable0, dcPacked, dcHalf, h.1, hn, hv, he, hn',
        Nat.add_comm i.val N, Nat.add_comm j.val N, Nat.mod_eq_of_lt ha,
        Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt h.2, rowI, bnS]

theorem dcRowEmit (N M Y : ℕ) [NeZero N] (z s t ok : Bool) :
    let ell := Nat.clog 2 M
    let p := dcModel ell ell 0 (dcMinus (dcSlotWidth N M) Y N)
    dcFromRow N M Y p.1 p.2 z s t ok = acsEmit N M (dcDesc z (labelAt N M Y)) s t ok := by
  dsimp only
  by_cases hy : Y < dC N M
  · let x : Fin (dC N M) := ⟨Y,hy⟩
    let l := (address N M).symm x
    have hr : dcRank l = Y := by
      rw [← dcAddress]
      exact congrArg Fin.val ((address N M).apply_symm_apply x)
    have hl : labelAt N M Y = some l := dif_pos hy
    rw [hl, ← hr]
    rcases l with i | ⟨⟨i,j⟩,hij⟩
    · exact dcFromOne i z s t ok
    · have hm : dcMinus (dcSlotWidth N M) (N+dcTri j.val+i.val) N = dcTri j.val+i.val := by
        simp only [dcMinus, decide_eq_false (show ¬ N+dcTri j.val+i.val < N by omega),
          Bool.toNat_false, mul_zero, add_zero]
        omega
      have hz := j.isLt.trans_le (Nat.le_pow_clog (by decide : 1<2) M)
      simp only [dcRank, hm, dcModelPair _ _ _ hij hz]
      exact dcFromPair i j hij z s t ok
  · rw [labelAt, dif_neg hy]
    exact dcFromAbsent (Nat.le_of_not_lt hy) z s t ok

theorem dcReference_eq (N M a σ w : ℕ) [NeZero N] :
    dcReference N M a σ w = outNatC N M a w σ := by
  rw [dcOut_emit]
  exact dcRowEmit N M (dcChosenSlot N M a σ w) (dcChosenSign N M a σ w)
    (σ.testBit 1) (σ.testBit 0) (decide (σ / 2^(2+slotBitsS N M) < 2^a))


/-- The arithmetic heart: the generated network computes the compact-word output bits. -/
theorem dcSem (N M a σ w : ℕ) [NeZero N] (hσ : σ < 2^gP N M a) (hw : w < 2^wordBitsC N M a)
    (i : ℕ) (hi : i < bP N M) :
    dcEnvP N M a σ w (dcGet (dcProgram N M a).1 i) = (outNatC N M a w σ).testBit i := by
  have hwidth : bP N M = 2*(highBitsS N M+1)+2 := by
    change 2*bIC N M+1+1 = _
    rw [(acsWidth N M).1]
  have bit := ((dcNetworkE N M a σ w hσ #[]).2.2 i (hwidth ▸ hi)).2
  exact bit.trans (congrArg (fun x : ℕ ↦ x.testBit i) (dcReference_eq N M a σ w))


variable {n : ℕ}

/-- Width-generic placement disjointness, including the dirty output field. -/
structure dcDisj {b g w k : ℕ} (idx : QRegister b n) (seed : QRegister g n)
    (raw : QRegister w n) (work : QRegister k n) : Prop where
  iseed : idx.DisjointWires seed
  iraw : idx.DisjointWires raw
  iwork : idx.DisjointWires work
  sr : seed.DisjointWires raw
  sw : seed.DisjointWires work
  rwires : raw.DisjointWires work

def dcWire {k : ℕ} (r : QRegister k n) (i : ℕ) (fallback : Wire n) : Wire n :=
  if hi : i < k then r ⟨i, hi⟩ else fallback

def dcLower (P : dcRef → Wire n) (shuttle : Wire n) (i : ℕ) : dcOp → List (Step n)
  | .add u v => [.cnot (P u) (P (.node i)), .cnot (P v) (P (.node i))]
  | .mul u v => [.cnot (P u) shuttle, .and4t shuttle (P v) (P (.node i)), .cnot (P u) shuttle]

def dcWeight : dcOp → ℕ
  | .add _ _ => 0
  | .mul _ _ => 1

def dcRows (P : dcRef → Wire n) (shuttle : Wire n) : ℕ → List dcOp → List (Step n)
  | _, [] => []
  | i, op :: ops => dcLower P shuttle i op ++ dcRows P shuttle (i+1) ops

theorem dcRows_cost (P : dcRef → Wire n) (shuttle : Wire n) (i : ℕ) (ops : List dcOp) :
    ac (dcRows P shuttle i ops) = (ops.map dcWeight).sum ∧ aci (dcRows P shuttle i ops) = 0 := by
  induction ops generalizing i with
  | nil => exact ⟨rfl, rfl⟩
  | cons op ops ih =>
    obtain ⟨hf, hb⟩ := ih (i+1)
    simp only [dcRows, ac_append, aci_append, hf, hb, List.map_cons, List.sum_cons]
    cases op <;> simp [dcWeight, dcLower, aci, ac, Step.andCount, Step.inv]

def dcBudget (N M a : ℕ) := ((dcProgram N M a).2.toList.map dcWeight).sum

/-- Lead (P4.9a skeleton): the decoder's T budget is the generated network's AND count, so no
general closed-form count contract is needed. Pins by #eval in THC.Debug.P49aSkel. -/
def decodeTC (N M a : ℕ) := 4 * dcBudget N M a

def dcCopies {b : ℕ} (idx : QRegister b n) (P : dcRef → Wire n) (out : dcBits) :
    List (Fin b) → List (Step n)
  | [] => []
  | i :: is => .cnot (P (dcGet out i.val)) (idx i) :: dcCopies idx P out is

theorem dcCopies_cost {b : ℕ} (idx : QRegister b n) (P : dcRef → Wire n)
    (out : dcBits) (is : List (Fin b)) : ac (dcCopies idx P out is) = 0 := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    change 0 + ac (dcCopies idx P out is) = 0
    rw [ih]

section Action
variable {N M a : ℕ} [NeZero N]
variable (idx : QRegister (bP N M) n) (seed : QRegister (gP N M a) n)
  (raw : QRegister (wordBitsC N M a) n) (work : QRegister (decWorkC N M a) n)

def dcWork (i : ℕ) : Wire n :=
  dcWire work i (work ⟨0, by unfold decWorkC; omega⟩)

def dcPlace : dcRef → Wire n
  | .zero => dcWork work 0
  | .one => dcWork work 1
  | .seed i => dcWire seed i (dcWork work 0)
  | .raw i => dcWire raw i (dcWork work 0)
  | .node i => dcWork work (3+i)

def dcPre : List (Step n) :=
  [.x (dcWork work 1)] ++ dcRows (dcPlace seed raw work) (dcWork work 2) 0 (dcProgram N M a).2.toList

def decodeSteps (hd : dcDisj idx seed raw work) : List (Step n) :=
  let _ := hd
  let pre := dcPre seed raw work
  let write := dcCopies idx (dcPlace seed raw work) (dcProgram N M a).1 (List.finRange (bP N M))
  (pre ++ write) ++ pre.reverse.map Step.inv

theorem dcSchedule_ac (hd : dcDisj idx seed raw work) :
    ac (decodeSteps idx seed raw work hd) = dcBudget N M a := by
  let P := dcPlace seed raw work
  let sh := dcWork work 2
  obtain ⟨hf, hb⟩ := dcRows_cost P sh 0 (dcProgram N M a).2.toList
  have forward : ac (dcPre seed raw work) = dcBudget N M a := by
    rw [dcPre, ac_append]
    change 0 + ac (dcRows P sh 0 _) = _
    simpa only [zero_add, dcBudget] using hf
  have back : aci (dcPre seed raw work) = 0 := by
    rw [dcPre, aci_append]
    change aci (dcRows P sh 0 _) + 0 = 0
    rw [hb]
  unfold decodeSteps
  simp only [ac_append, dcCopies_cost, forward, add_zero]
  change dcBudget N M a + aci (dcPre seed raw work) = dcBudget N M a
  rw [back, add_zero]

noncomputable def dcDelta (β : BitAssignment n) : BitAssignment n :=
  ∑ i : Fin (bP N M), Pi.single (idx i)
    (bitN (outNatC N M a (localIdx raw β).val (localIdx seed β).val) i.val)


/-! Physical run of the generated network (worker p49a). -/

theorem dcB_zero {b : Bool} (h : acsB b = 0) : b = false := by
  cases b
  · rfl
  · exact absurd h (by decide)

theorem dcUpd_self (γ : BitAssignment n) (q : Wire n) (v : ZMod 2) (h : γ q = v) :
    Function.update γ q v = γ := by
  rw [← h, Function.update_eq_self]

theorem dcCnot_run (c t : Wire n) (γ : BitAssignment n) (h : c ≠ t ∨ γ c = 0) :
    (Step.cnot c t).run γ = some (Function.update γ t (γ t + γ c)) := by
  by_cases hct : c = t
  · subst hct
    have h0 : γ c = 0 := h.resolve_left (fun h' ↦ h' rfl)
    rw [h0, add_zero, dcUpd_self γ c 0 h0]
    simp [Step.run]
  · simp [Step.run, hct]

theorem dcRun1 {s : Step n} {ss : List (Step n)} {γ γ' : BitAssignment n}
    (h : s.run γ = some γ') : runList (s :: ss) γ = runList ss γ' := by
  rw [runList_cons, h, Option.bind_some]

theorem dcLower_run (P : dcRef → Wire n) (sh : Wire n) (i : ℕ) (op : dcOp)
    (γ : BitAssignment n) (E : dcRef → Bool)
    (hread : ∀ r, γ (P r) = acsB (E r)) (hsh : ∀ r, P r ≠ sh) (hz : γ sh = 0)
    (ht : γ (P (.node i)) = 0) :
    runList (dcLower P sh i op) γ =
      some (Function.update γ (P (.node i)) (acsB (dcEvalOp E op))) := by
  have hts : P (.node i) ≠ sh := hsh _
  have zero_of (r : dcRef) (h : P r = P (.node i)) : E r = false :=
    dcB_zero (by rw [← hread r, h, ht])
  have hf0 : acsB false = 0 := rfl
  cases op with
  | add x y =>
    have c1 : P x ≠ P (.node i) ∨ γ (P x) = 0 := by
      by_cases h : P x = P (.node i)
      · exact Or.inr (by rw [h, ht])
      · exact Or.inl h
    show runList [Step.cnot (P x) (P (.node i)), Step.cnot (P y) (P (.node i))] γ = _
    rw [dcRun1 (dcCnot_run _ _ γ c1), ht, zero_add, hread x]
    by_cases hy : P y = P (.node i)
    · have ey := zero_of y hy
      have hr : (Step.cnot (P y) (P (.node i))).run (Function.update γ (P (.node i)) (acsB (E x)))
          = some (Function.update γ (P (.node i)) (acsB (E x))) := by
        simp [Step.run, hy]
      rw [dcRun1 hr, runList_nil]
      simp [dcEvalOp, ey]
    · rw [dcRun1 (dcCnot_run _ _ _ (Or.inl hy)), runList_nil, Function.update_self,
        Function.update_of_ne hy, hread y, Function.update_idem]
      simp only [dcEvalOp, acsBoolXor]
  | mul x y =>
    have hxs := hsh x
    have hys := hsh y
    show runList [Step.cnot (P x) sh, Step.and4t sh (P y) (P (.node i)), Step.cnot (P x) sh] γ = _
    rw [dcRun1 (dcCnot_run _ _ γ (Or.inl hxs)), hz, zero_add, hread x]
    by_cases hyt : P y = P (.node i)
    · have ey := zero_of y hyt
      have hrun : (Step.and4t sh (P y) (P (.node i))).run
          (Function.update γ sh (acsB (E x))) = some (Function.update γ sh (acsB (E x))) := by
        simp [Step.run, hyt]
      rw [dcRun1 hrun, dcRun1 (dcCnot_run _ _ _ (Or.inl hxs)), runList_nil,
        Function.update_self, Function.update_of_ne hxs, hread x, CharTwo.add_self_eq_zero,
        Function.update_idem, dcUpd_self γ sh 0 hz]
      simp only [dcEvalOp, ey, Bool.and_false]
      rw [hf0, dcUpd_self γ _ _ ht]
    · have h1 : (Function.update γ sh (acsB (E x))) (P (.node i)) = 0 := by
        rw [Function.update_of_ne hts, ht]
      have hrun : (Step.and4t sh (P y) (P (.node i))).run
          (Function.update γ sh (acsB (E x))) = some (Function.update
            (Function.update γ sh (acsB (E x))) (P (.node i)) (acsB (E x) * acsB (E y))) := by
        have hc : sh ≠ P y ∧ sh ≠ P (.node i) ∧ P y ≠ P (.node i) := ⟨hys.symm, hts.symm, hyt⟩
        simp only [Step.run]
        rw [if_pos hc, if_pos h1, Function.update_self, Function.update_of_ne hys, hread y]
      have h2 : (Function.update (Function.update γ sh (acsB (E x))) (P (.node i))
          (acsB (E x) * acsB (E y))) (P x) = acsB (E x) := by
        by_cases hxt : P x = P (.node i)
        · rw [hxt, Function.update_self, zero_of x hxt, hf0, zero_mul]
        · rw [Function.update_of_ne hxt, Function.update_of_ne hxs, hread x]
      rw [dcRun1 hrun, dcRun1 (dcCnot_run _ _ _ (Or.inl hxs)), runList_nil, h2,
        Function.update_of_ne hts.symm, Function.update_self, CharTwo.add_self_eq_zero,
        Function.update_comm hts, Function.update_idem, dcUpd_self γ sh 0 hz]
      simp only [dcEvalOp, acsBoolAnd]

theorem dcRows_plain (P : dcRef → Wire n) (sh : Wire n) :
    ∀ (i : ℕ) (ops : List dcOp), ∀ s ∈ dcRows P sh i ops, s.NoUnxor
  | _, [] => by simp [dcRows]
  | i, op :: ops => by
    intro s hs
    rw [dcRows, List.mem_append] at hs
    rcases hs with hs | hs
    · cases op with
      | add x y =>
        simp only [dcLower, List.mem_cons, List.not_mem_nil, or_false] at hs
        rcases hs with rfl | rfl <;> exact trivial
      | mul x y =>
        simp only [dcLower, List.mem_cons, List.not_mem_nil, or_false] at hs
        rcases hs with rfl | rfl | rfl <;> exact trivial
    · exact dcRows_plain P sh (i+1) ops s hs

theorem dcCopies_run {b : ℕ} (idx : QRegister b n) (P : dcRef → Wire n) (out : dcBits)
    (f : Fin b → ZMod 2) (hne : ∀ r i, P r ≠ idx i) :
    ∀ (is : List (Fin b)) (γ : BitAssignment n), (∀ i, γ (P (dcGet out i.val)) = f i) →
      runList (dcCopies idx P out is) γ =
        some (γ + (is.map fun i ↦ Pi.single (idx i) (f i)).sum)
  | [], γ, _ => by simp [dcCopies]
  | i :: is, γ, hread => by
    rw [dcCopies, runList_cons, dcCnot_run _ _ γ (Or.inl (hne _ i)), Option.bind_some,
      hread i, AliasCircuit.upd_add]
    let γ' : BitAssignment n := γ + Pi.single (idx i) (f i)
    have hr : ∀ j, γ' (P (dcGet out j.val)) = f j := by
      intro j
      simp only [γ', Pi.add_apply]
      rw [Pi.single_apply, if_neg (hne _ i), add_zero, hread j]
    rw [dcCopies_run idx P out f hne is _ hr, List.map_cons, List.sum_cons, add_assoc]

variable (hd : dcDisj idx seed raw work)

/-! Concrete placement facts. -/

theorem dcWork_eq {i : ℕ} (h : i < decWorkC N M a) : dcWork work i = work ⟨i, h⟩ := by
  unfold dcWork dcWire
  rw [dif_pos h]

theorem dcWork_inj {i j : ℕ} (hi : i < decWorkC N M a) (hj : j < decWorkC N M a)
    (h : dcWork work i = dcWork work j) : i = j := by
  rw [dcWork_eq work hi, dcWork_eq work hj] at h
  exact congrArg Fin.val (work.wires.injective h)

theorem dcWork_mem (k : ℕ) : ∃ i, dcWork work k = work i := by
  unfold dcWork dcWire
  split
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩

theorem dcWork_ne2 (k : ℕ) (hk : k ≠ 2) :
    ∃ i : Fin (decWorkC N M a), dcWork work k = work i ∧ i.val ≠ 2 := by
  unfold dcWork dcWire
  split
  · exact ⟨_, rfl, hk⟩
  · exact ⟨_, rfl, by simp⟩

theorem dcPlace_cases (r : dcRef) :
    (∃ i, dcPlace seed raw work r = seed i) ∨ (∃ i, dcPlace seed raw work r = raw i) ∨
      ∃ i : Fin (decWorkC N M a), dcPlace seed raw work r = work i ∧ i.val ≠ 2 := by
  cases r with
  | zero => exact Or.inr (Or.inr (dcWork_ne2 work 0 (by decide)))
  | one => exact Or.inr (Or.inr (dcWork_ne2 work 1 (by decide)))
  | seed i =>
    simp only [dcPlace, dcWire]
    split
    · exact Or.inl ⟨_, rfl⟩
    · exact Or.inr (Or.inr (dcWork_ne2 work 0 (by decide)))
  | raw i =>
    simp only [dcPlace, dcWire]
    split
    · exact Or.inr (Or.inl ⟨_, rfl⟩)
    · exact Or.inr (Or.inr (dcWork_ne2 work 0 (by decide)))
  | node j => exact Or.inr (Or.inr (dcWork_ne2 work (3+j) (by omega)))

include hd in
theorem dcPlace_sh (r : dcRef) : dcPlace seed raw work r ≠ dcWork work 2 := by
  rw [dcWork_eq work (show 2 < decWorkC N M a by unfold decWorkC; omega)]
  rcases dcPlace_cases seed raw work r with ⟨i, h⟩ | ⟨i, h⟩ | ⟨i, h, h2⟩ <;> rw [h]
  · exact hd.sw.ne _ _
  · exact hd.rwires.ne _ _
  · intro e
    exact h2 (congrArg Fin.val (work.wires.injective e))

include hd in
theorem dcPlace_idx (r : dcRef) (i : Fin (bP N M)) : dcPlace seed raw work r ≠ idx i := by
  rcases dcPlace_cases seed raw work r with ⟨j, h⟩ | ⟨j, h⟩ | ⟨j, h, _⟩ <;> rw [h]
  · exact (hd.iseed.ne i j).symm
  · exact (hd.iraw.ne i j).symm
  · exact (hd.iwork.ne i j).symm

/-- Clean work after the seeded one and the first `vs.length` scalar nodes. -/
def dcState (β : BitAssignment n) (vs : List Bool) : BitAssignment n :=
  β + Pi.single (dcWork work 1) 1 +
    acsSum (fun j ↦ dcWork work (3+j)) (fun j ↦ acsB (vs.getD j false)) vs.length

theorem dcSum_at (vs : List Bool) (hl : vs.length ≤ (dcProgram N M a).2.size) (k : ℕ)
    (hk : k < decWorkC N M a) :
    acsSum (fun j ↦ dcWork work (3+j)) (fun j ↦ acsB (vs.getD j false)) vs.length
      (work ⟨k, hk⟩) = if 3 ≤ k then acsB (vs.getD (k-3) false) else 0 := by
  have hK : decWorkC N M a = 3 + (dcProgram N M a).2.size := rfl
  by_cases h3 : 3 ≤ k ∧ k - 3 < vs.length
  · have e : work ⟨k, hk⟩ = dcWork work (3 + (k-3)) := by
      rw [dcWork_eq work (show 3 + (k-3) < decWorkC N M a by omega)]
      exact congrArg work.wires (Fin.ext (show k = 3 + (k-3) by omega))
    rw [e, acsSumOn (fun j ↦ dcWork work (3+j)) _ h3.2 (fun j hj hne e ↦ hne (by
      have := dcWork_inj work (by omega) (by omega) e
      omega)), if_pos h3.1]
  · rw [acsSumOff]
    · by_cases hk3 : 3 ≤ k
      · rw [if_pos hk3, dcGetD_out (j := k-3) vs (by omega)]
        rfl
      · rw [if_neg hk3]
    · intro j hj e
      rw [dcWork_eq work (show 3 + j < decWorkC N M a by omega)] at e
      have := congrArg Fin.val (work.wires.injective e)
      simp only at this
      omega

theorem dcState_work (β : BitAssignment n) (hz : localIdx work β = 0) (vs : List Bool)
    (hl : vs.length ≤ (dcProgram N M a).2.size) (k : ℕ) (hk : k < decWorkC N M a) :
    dcState work β vs (work ⟨k, hk⟩) =
      (if k = 1 then 1 else 0) + (if 3 ≤ k then acsB (vs.getD (k-3) false) else 0) := by
  have hβw := (QC14.localIdx_eq_zero_iff work β).1 hz
  unfold dcState
  rw [Pi.add_apply, Pi.add_apply, hβw, zero_add, dcSum_at work vs hl k hk,
    dcWork_eq work (show 1 < decWorkC N M a by unfold decWorkC; omega), Pi.single_apply]
  congr 1
  by_cases h1 : k = 1
  · subst h1
    simp
  · rw [if_neg h1, if_neg]
    intro e
    exact h1 (congrArg Fin.val (work.wires.injective e))

theorem dcState_off (β : BitAssignment n) (vs : List Bool) (q : Wire n)
    (hq : ∀ k, q ≠ work k) : dcState work β vs q = β q := by
  have h1 : q ≠ dcWork work 1 := by
    obtain ⟨i, hi⟩ := dcWork_mem work 1
    rw [hi]
    exact hq i
  have h2 := acsSumOff (fun j ↦ dcWork work (3+j)) (fun j ↦ acsB (vs.getD j false)) vs.length q
    (fun j _ ↦ by
      show q ≠ dcWork work (3+j)
      obtain ⟨i, hi⟩ := dcWork_mem work (3+j)
      rw [hi]
      exact hq i)
  unfold dcState
  rw [Pi.add_apply, Pi.add_apply, Pi.single_apply, if_neg h1, h2, add_zero, add_zero]

include hd in
theorem dcState_read (β : BitAssignment n) (hz : localIdx work β = 0) (vs : List Bool)
    (hl : vs.length ≤ (dcProgram N M a).2.size) (r : dcRef) :
    dcState work β vs (dcPlace seed raw work r) =
      acsB (dcVal (localIdx seed β).val (localIdx raw β).val vs r) := by
  have hK : decWorkC N M a = 3 + (dcProgram N M a).2.size := rfl
  have h0 : dcWork work 0 = work ⟨0, by omega⟩ := dcWork_eq work _
  cases r with
  | zero =>
    show dcState work β vs (dcWork work 0) = _
    rw [h0, dcState_work work β hz vs hl]
    simp [dcVal, acsB]
  | one =>
    show dcState work β vs (dcWork work 1) = _
    rw [dcWork_eq work (show 1 < decWorkC N M a by omega), dcState_work work β hz vs hl]
    simp [dcVal, acsB]
  | seed i =>
    simp only [dcPlace, dcWire]
    split
    · next hi =>
      rw [dcState_off work β vs _ (fun k ↦ hd.sw.ne _ _)]
      have h := acsLocalRead seed i (by omega) hi β
      have hat : acsAt seed i (by omega) = seed ⟨i, hi⟩ := by
        unfold acsAt
        apply congrArg seed.wires
        exact Fin.ext (Nat.mod_eq_of_lt hi)
      rw [hat] at h
      exact h
    · next hi =>
      rw [h0, dcState_work work β hz vs hl]
      have hf : (localIdx seed β).val.testBit i = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le (localIdx seed β).isLt
          (Nat.pow_le_pow_right (by decide) (by omega)))
      simp [dcVal, hf, acsB]
  | raw i =>
    simp only [dcPlace, dcWire]
    split
    · next hi =>
      rw [dcState_off work β vs _ (fun k ↦ hd.rwires.ne _ _)]
      have h := acsLocalRead raw i (by omega) hi β
      have hat : acsAt raw i (by omega) = raw ⟨i, hi⟩ := by
        unfold acsAt
        apply congrArg raw.wires
        exact Fin.ext (Nat.mod_eq_of_lt hi)
      rw [hat] at h
      exact h
    · next hi =>
      rw [h0, dcState_work work β hz vs hl]
      have hf : (localIdx raw β).val.testBit i = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le (localIdx raw β).isLt
          (Nat.pow_le_pow_right (by decide) (by omega)))
      simp [dcVal, hf, acsB]
  | node j =>
    show dcState work β vs (dcWork work (3+j)) = acsB (vs.getD j false)
    by_cases hj : 3 + j < decWorkC N M a
    · rw [dcWork_eq work hj, dcState_work work β hz vs hl, if_neg (by omega), if_pos (by omega),
        zero_add, Nat.add_sub_cancel_left]
    · have e : dcWork work (3+j) = work ⟨0, by omega⟩ := by
        unfold dcWork dcWire
        rw [dif_neg hj]
      rw [e, dcState_work work β hz vs hl, dcGetD_out (j := j) vs (by omega)]
      simp [acsB]

theorem dcUpd_add (γ : BitAssignment n) (q : Wire n) (v : ZMod 2) (h : γ q = 0) :
    Function.update γ q v = γ + Pi.single q v := by
  have e := AliasCircuit.upd_add γ q v
  rw [h, zero_add] at e
  exact e

include hd in
theorem dcRows_run (β : BitAssignment n) (hz : localIdx work β = 0) :
    ∀ (ops : List dcOp) (vs : List Bool), vs.length + ops.length ≤ (dcProgram N M a).2.size →
      runList (dcRows (dcPlace seed raw work) (dcWork work 2) vs.length ops) (dcState work β vs) =
        some (dcState work β (dcFold (localIdx seed β).val (localIdx raw β).val vs ops))
  | [], vs, _ => by simp [dcRows, dcFold]
  | op :: ops, vs, hl => by
    have hl1 : vs.length < (dcProgram N M a).2.size := by
      simp only [List.length_cons] at hl
      omega
    have hK : decWorkC N M a = 3 + (dcProgram N M a).2.size := rfl
    have hsh0 : dcState work β vs (dcWork work 2) = 0 := by
      rw [dcWork_eq work (show 2 < decWorkC N M a by omega), dcState_work work β hz vs hl1.le]
      simp
    have ht0 : dcState work β vs (dcPlace seed raw work (.node vs.length)) = 0 := by
      rw [dcState_read idx seed raw work hd β hz vs hl1.le, dcVal, dcGetD_out vs le_rfl]
      rfl
    rw [dcRows, runList_append, dcLower_run _ _ _ op _ _ (dcState_read idx seed raw work hd β hz vs hl1.le)
      (dcPlace_sh idx seed raw work hd) hsh0 ht0, Option.bind_some, dcUpd_add _ _ _ ht0]
    have hsum : dcState work β vs + Pi.single (dcPlace seed raw work (.node vs.length))
        (acsB (dcEvalOp (dcVal (localIdx seed β).val (localIdx raw β).val vs) op)) =
        dcState work β (vs ++ [dcEvalOp (dcVal (localIdx seed β).val (localIdx raw β).val vs) op]) := by
      unfold dcState
      simp only [acsSum, List.length_append, List.length_singleton]
      rw [Finset.sum_range_succ, dcGetD_last, add_assoc]
      congr 2
      exact Finset.sum_congr rfl (fun j hj ↦ by rw [dcGetD_left vs _ (Finset.mem_range.mp hj)])
    rw [hsum]
    have := dcRows_run β hz ops (vs ++ [dcEvalOp (dcVal (localIdx seed β).val (localIdx raw β).val vs) op])
      (by simp only [List.length_append, List.length_cons, List.length_nil] at hl ⊢; omega)
    rw [List.length_append, List.length_singleton] at this
    exact this

/-- Values of all scalar nodes on the seed and raw words of `β`. -/
noncomputable def dcVals (β : BitAssignment n) : List Bool :=
  dcFold (localIdx seed β).val (localIdx raw β).val [] (dcProgram N M a).2.toList

theorem dcVals_length (β : BitAssignment n) : (dcVals seed raw β).length = (dcProgram N M a).2.size := by
  simp [dcVals, dcFold_length]

include hd in
theorem dcPre_run (β : BitAssignment n) (hz : localIdx work β = 0) :
    runList (dcPre seed raw work) β = some (dcState work β (dcVals seed raw β)) := by
  rw [dcPre, runList_append]
  have hx : runList [Step.x (dcWork work 1)] β = some (dcState work β []) := by
    simp only [runList_cons, runList_nil, Step.run, Option.bind_some]
    rw [AliasCircuit.upd_add]
    simp [dcState, acsSum]
  rw [hx, Option.bind_some]
  exact dcRows_run idx seed raw work hd β hz (dcProgram N M a).2.toList [] (by simp)

theorem dcPre_plain : ∀ s ∈ dcPre seed raw work, s.NoUnxor := by
  intro s hs
  rw [dcPre, List.mem_append] at hs
  rcases hs with hs | hs
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    subst hs
    exact trivial
  · exact dcRows_plain _ _ _ _ s hs

include hd in
theorem dcCopies_final (β : BitAssignment n) (hz : localIdx work β = 0) :
    runList (dcCopies idx (dcPlace seed raw work) (dcProgram N M a).1 (List.finRange (bP N M)))
      (dcState work β (dcVals seed raw β)) =
      some (dcState work β (dcVals seed raw β) + dcDelta idx seed raw β) := by
  rw [dcCopies_run idx (dcPlace seed raw work) _
    (fun i ↦ acsB (dcVal (localIdx seed β).val (localIdx raw β).val (dcVals seed raw β)
      (dcGet (dcProgram N M a).1 i.val))) (dcPlace_idx idx seed raw work hd) _ _
    (fun i ↦ dcState_read idx seed raw work hd β hz _ (dcVals_length seed raw β).le _)]
  refine congrArg (fun x ↦ some (dcState work β (dcVals seed raw β) + x)) ?_
  rw [← Fin.sum_univ_def]
  unfold dcDelta
  refine Finset.sum_congr rfl (fun i _ ↦ ?_)
  rw [acsBit, ← dcSem N M a _ _ (localIdx seed β).isLt (localIdx raw β).isLt i.val i.isLt]
  rfl


section Consequences
theorem runList_decodeSteps (β : BitAssignment n) (hz : localIdx work β = 0) :
    runList (decodeSteps idx seed raw work hd) β = some (β + dcDelta idx seed raw β) := by
  let δ := dcDelta idx seed raw β
  have off (q : Wire n) (hq : ∀ i, q ≠ idx i) : δ q = 0 := by
    unfold δ dcDelta
    rw [Finset.sum_apply]
    exact Finset.sum_eq_zero (fun i _ ↦ by rw [Pi.single_apply, if_neg (hq i)])
  have loc {k : ℕ} (r : QRegister k n) (hr : idx.DisjointWires r) :
      localIdx r (β + δ) = localIdx r β := by
    apply congrArg (basisBits k).symm
    funext i
    exact (show β (r i) + δ (r i) = β (r i) by rw [off _ (fun j ↦ (hr.ne j i).symm), add_zero])
  have hz' : localIdx work (β + δ) = 0 := (loc work hd.iwork).trans hz
  have h1 := dcPre_run idx seed raw work hd β hz
  have h2 := dcCopies_final idx seed raw work hd β hz
  have h3 := dcPre_run idx seed raw work hd (β + δ) hz'
  have hv : dcVals seed raw (β + δ) = dcVals seed raw β := by
    unfold dcVals
    rw [loc seed hd.iseed, loc raw hd.iraw]
  rw [hv] at h3
  have h4 := runList_inv (dcPre_plain seed raw work) h3
  have e : dcState work (β + δ) (dcVals seed raw β) = dcState work β (dcVals seed raw β) + δ := by
    unfold dcState
    abel
  rw [e] at h4
  show runList ((dcPre seed raw work ++ dcCopies idx (dcPlace seed raw work) (dcProgram N M a).1
    (List.finRange (bP N M))) ++ (dcPre seed raw work).reverse.map Step.inv) β = _
  rw [runList_append, runList_append, h1, Option.bind_some, h2, Option.bind_some]
  exact h4

theorem runList_decodeSteps_inverse (β : BitAssignment n) (hz : localIdx work β = 0) :
    runList (decodeSteps idx seed raw work hd) (β + dcDelta idx seed raw β) = some β := by
  let δ := dcDelta idx seed raw β
  have off (q : Wire n) (hq : ∀ i, q ≠ idx i) : δ q = 0 := by
    unfold δ dcDelta
    rw [Finset.sum_apply]
    exact Finset.sum_eq_zero (fun i _ ↦ by rw [Pi.single_apply, if_neg (hq i)])
  have loc {k : ℕ} (r : QRegister k n) (hr : idx.DisjointWires r) :
      localIdx r (β + δ) = localIdx r β := by
    apply congrArg (basisBits k).symm
    funext i
    exact (show β (r i) + δ (r i) = β (r i) by rw [off _ (fun j ↦ (hr.ne j i).symm), add_zero])
  have same : dcDelta idx seed raw (β+δ) = δ := by
    change (∑ i : Fin (bP N M), Pi.single (idx i)
      (bitN (outNatC N M a (localIdx raw (β+δ)).val (localIdx seed (β+δ)).val) i.val)) = δ
    rw [loc raw hd.iraw, loc seed hd.iseed]
    rfl
  have result := runList_decodeSteps idx seed raw work hd (β+δ) ((loc work hd.iwork).trans hz)
  have cancel : β+δ+δ = β := by
    funext q
    simp only [Pi.add_apply, add_assoc, CharTwo.add_self_eq_zero, add_zero]
  rw [same, cancel] at result
  exact result

theorem dcKraus {Var : Type} [DecidableEq Var] [NeZero (2^n)] (v : Var) :
    ∃ R, LowerKraus (compileList v (decodeSteps idx seed raw work hd)).compile R ∧
      ∀ β, localIdx work β = 0 → R.mulVec (ket β) = ket (β + dcDelta idx seed raw β) := by
  obtain ⟨R, hR, hrun, _⟩ := exists_lowerKraus_compileList v (decodeSteps idx seed raw work hd)
  exact ⟨R, hR, fun β hz ↦ hrun _ _ (runList_decodeSteps idx seed raw work hd β hz)⟩

theorem dcGenerated_count_T {Var : Type} (v : Var) :
    (compileList v (decodeSteps idx seed raw work hd)).count PrimitiveGate.T ≤ 4*dcBudget N M a := by
  have h := count_T_compileList v (decodeSteps idx seed raw work hd)
  change _ ≤ 4*ac (decodeSteps idx seed raw work hd) at h
  rwa [dcSchedule_ac] at h

theorem decodeSteps_count_T {Var : Type} (v : Var) :
    (compileList v (decodeSteps idx seed raw work hd)).count PrimitiveGate.T ≤ decodeTC N M a := by
  exact dcGenerated_count_T idx seed raw work hd v

theorem decodeSteps_count_TOFF {Var : Type} (v : Var) :
    (compileList v (decodeSteps idx seed raw work hd)).count PrimitiveGate.TOFF = 0 := by
  exact count_TOFF_compileList _ _

end Consequences
end Action
end QC14.DecodeC
