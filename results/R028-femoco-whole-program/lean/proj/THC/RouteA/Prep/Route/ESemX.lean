/-
QC14 route A, unit U5 phase E. Original work for the Li outer PREPARE.
-/
module

public import THC.RouteA.Prep.Route.ESem

/-!
# Li outer PREPARE, phase E semantics: transparency of the bank, plane and erase walkers

The tag XOR reads the packet bits `9..12` only in the selector stage. Every other block reads
wires outside `9..17` (`nd w`), so XOR-ing a code with any `e` supported on `9..17` (`ENd nd e`)
commutes with the block's code map and leaves its per-code check unchanged. This lets the
per-coordinate checks run on the 512 private coordinates only. All lemmas take the read-set
predicate `N` as a parameter (`nd` is the instance for the tag XOR).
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

variable {N : ℕ → Bool}

/-- Wires read outside the packet and tag block `9..17`. -/
def nd (w : ℕ) : Bool := decide (w < 9) || decide (18 ≤ w)

/-- `e` is supported on `9..17`. -/
def ENd (N : ℕ → Bool) (e : ℕ) : Prop := ∀ w, N w = true → e.testBit w = false

section X
variable {x e : ℕ}

theorem tb_xe (he : ENd N e) {w : ℕ} (hw : N w = true) : (x ^^^ e).testBit w = x.testBit w := by
  rw [Nat.testBit_xor, he w hw, Bool.xor_false]

theorem xor_xe_comm (x e a : ℕ) : x ^^^ e ^^^ a = x ^^^ a ^^^ e := by
  rw [Nat.xor_assoc, Nat.xor_comm e a, ← Nat.xor_assoc]

theorem xor_xe_comm2 (x e a b : ℕ) : x ^^^ e ^^^ a ^^^ b = x ^^^ a ^^^ b ^^^ e := by
  rw [xor_xe_comm x e a, xor_xe_comm (x ^^^ a) e b]

theorem cnotCode_xe (he : ENd N e) {c : ℕ} (t : ℕ) (hc : N c = true) :
    cnotCode c t (x ^^^ e) = cnotCode c t x ^^^ e := by
  unfold cnotCode
  rw [tb_xe he hc]
  split_ifs
  · exact xor_xe_comm _ _ _
  · rfl

theorem clearCode_xe (he : ENd N e) {q : ℕ} (hq : N q = true) :
    clearCode q (x ^^^ e) = clearCode q x ^^^ e := by
  unfold clearCode
  rw [tb_xe he hq]
  split_ifs
  · exact xor_xe_comm _ _ _
  · rfl

theorem loadXorCode_xe (t out : ℕ) (b : Bool) :
    loadXorCode t out b (x ^^^ e) = loadXorCode t out b x ^^^ e := by
  unfold loadXorCode
  split_ifs
  · exact xor_xe_comm2 _ _ _ _
  · rfl

end X

/-- CNOT controls avoid `9..17`. -/
def cnotsNd (N : ℕ → Bool) {n : ℕ} (ps : List (Wire n × Wire n)) : Bool := ps.all fun p ↦ N p.1.val

theorem cnotsCode_xe {n : ℕ} {e : ℕ} (he : ENd N e) :
    ∀ (ps : List (Wire n × Wire n)) (x : ℕ), cnotsNd N ps = true →
      cnotsCode ps (x ^^^ e) = cnotsCode ps x ^^^ e
  | [], _, _ => rfl
  | p :: ps, x, h => by
    simp only [cnotsNd, List.all_cons, Bool.and_eq_true] at h
    simp only [cnotsCode]
    split_ifs
    · exact cnotsCode_xe he ps x h.2
    · rw [cnotCode_xe he _ h.1]
      exact cnotsCode_xe he ps _ h.2

/-! ## Banks -/

def lvNd (N : ℕ → Bool) {n : ℕ} (L : WLevel n) : Bool :=
  N L.ctrl.val && N L.qEnc.val &&
    (List.finRange L.R).all fun i ↦ N (L.w0 i).val && N (L.w1 i).val

theorem dwCode_xe {n : ℕ} (L : WLevel n) {x e : ℕ} (he : ENd N e) (h : lvNd N L = true) :
    dwCode L (x ^^^ e) = dwCode L x ^^^ e := by
  simp only [lvNd, Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies] at h
  obtain ⟨⟨hc, -⟩, hw⟩ := h
  have hf : (fun i ↦ (x ^^^ e).testBit (L.w0 i).val) = fun i ↦ x.testBit (L.w0 i).val :=
    funext fun i ↦ tb_xe he (hw i).1
  unfold dwCode
  rw [tb_xe he hc, hf]
  split_ifs
  · rcases (List.finRange L.R).find? (fun i ↦ x.testBit (L.w0 i).val) with _ | i
    · rfl
    · dsimp only
      exact xor_xe_comm2 _ _ _ _
  · rfl

theorem dwOk_xe {n : ℕ} (L : WLevel n) {x e : ℕ} (he : ENd N e) (h : lvNd N L = true) :
    dwOk L (x ^^^ e) = dwOk L x := by
  simp only [lvNd, Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies] at h
  obtain ⟨⟨-, hq⟩, hw⟩ := h
  have h0 : ∀ i, (x ^^^ e).testBit (L.w0 i).val = x.testBit (L.w0 i).val :=
    fun i ↦ tb_xe he (hw i).1
  have h1 : ∀ i, (x ^^^ e).testBit (L.w1 i).val = x.testBit (L.w1 i).val :=
    fun i ↦ tb_xe he (hw i).2
  unfold dwOk
  simp only [tb_xe he hq, h0, h1]

def stepNd (N : ℕ → Bool) {n : ℕ} (s : LiTreeStep n) : Bool := cnotsNd N s.fix && lvNd N s.lev

def treeNd (N : ℕ → Bool) {n : ℕ} (ss : List (LiTreeStep n)) : Bool := ss.all (stepNd N)

theorem treeCode_xe {n : ℕ} {e : ℕ} (he : ENd N e) :
    ∀ (ss : List (LiTreeStep n)) (x : ℕ), treeNd N ss = true →
      treeCode ss (x ^^^ e) = treeCode ss x ^^^ e
  | [], _, _ => rfl
  | s :: ss, x, h => by
    simp only [treeNd, List.all_cons, Bool.and_eq_true, stepNd] at h
    simp only [treeCode]
    rw [cnotsCode_xe he _ _ h.1.1, dwCode_xe _ he h.1.2]
    exact treeCode_xe he ss _ h.2

theorem treeOk_xe {n : ℕ} {e : ℕ} (he : ENd N e) :
    ∀ (ss : List (LiTreeStep n)) (x : ℕ), treeNd N ss = true →
      treeOk ss (x ^^^ e) = treeOk ss x
  | [], _, _ => rfl
  | s :: ss, x, h => by
    simp only [treeNd, List.all_cons, Bool.and_eq_true, stepNd] at h
    simp only [treeOk]
    rw [cnotsCode_xe he _ _ h.1.1, dwOk_xe _ he h.1.2, dwCode_xe _ he h.1.2,
      treeOk_xe he ss _ h.2]

/-- Structural transparency check of a bank. -/
def bankNd (N : ℕ → Bool) {n : ℕ} (top r0 r1 : Wire n) (ss : List (LiTreeStep n))
    (fin : List (Wire n × Wire n)) : Bool :=
  cnotsNd N [(top, r1), (top, r0)] && treeNd N ss && cnotsNd N fin

theorem bankCode_xe {n : ℕ} {top r0 r1 : Wire n} {ss : List (LiTreeStep n)}
    {fin : List (Wire n × Wire n)} {x e : ℕ} (he : ENd N e) (h : bankNd N top r0 r1 ss fin = true) :
    bankCode top r0 r1 ss fin (x ^^^ e) = bankCode top r0 r1 ss fin x ^^^ e := by
  simp only [bankNd, Bool.and_eq_true] at h
  unfold bankCode
  rw [cnotsCode_xe he _ _ h.1.1, xor_xe_comm, treeCode_xe he _ _ h.1.2, cnotsCode_xe he _ _ h.2]

theorem bankOk_xe {n : ℕ} {top r0 r1 : Wire n} {ss : List (LiTreeStep n)}
    {fin : List (Wire n × Wire n)} {x e : ℕ} (he : ENd N e) (h : bankNd N top r0 r1 ss fin = true) :
    bankOk top r0 r1 ss (x ^^^ e) = bankOk top r0 r1 ss x := by
  simp only [bankNd, Bool.and_eq_true] at h
  unfold bankOk
  rw [cnotsCode_xe he _ _ h.1.1, xor_xe_comm, treeOk_xe he _ _ h.1.2]

/-! ## Lempel planes -/

theorem evLin_congr {α : Type} {f g : α → Bool} :
    ∀ (l : List α), (∀ a ∈ l, f a = g a) → evLin f l = evLin g l
  | [], _ => rfl
  | a :: l, h => by
    simp only [evLin]
    rw [h a (List.mem_cons_self), evLin_congr l fun b hb ↦ h b (List.mem_cons_of_mem a hb)]

theorem evStep_congr {α : Type} {f g : α → Bool} (st : AffForm α) (h : ∀ a ∈ st.2, f a = g a) :
    evStep f st = evStep g st := by
  unfold evStep
  rw [evLin_congr _ h]

theorem runSignG_congr {α : Type} (neg : Bool) {f g : α → Bool} :
    ∀ (sts : List (AffForm α)) (acc : Bool) (s : Bool × Bool × Bool),
      (∀ st ∈ sts, ∀ a ∈ st.2, f a = g a) → runSignG neg f sts acc s = runSignG neg g sts acc s
  | [], _, _, _ => rfl
  | st :: sts, acc, s, h => by
    simp only [runSignG]
    rw [evStep_congr st (h st List.mem_cons_self)]
    exact runSignG_congr neg sts _ _ fun st' hst ↦ h st' (List.mem_cons_of_mem st hst)

theorem evalHGad_congr {α : Type} {f g : α → Bool} (ps ns : List (AffForm α)) (uc : Bool)
    (ul : List α) (hp : ∀ st ∈ ps, ∀ a ∈ st.2, f a = g a) (hn : ∀ st ∈ ns, ∀ a ∈ st.2, f a = g a)
    (hu : ∀ a ∈ ul, f a = g a) : evalHGad f ps ns uc ul = evalHGad g ps ns uc ul := by
  have h1 : runSignG false f ps false (false, false, false) =
      runSignG false g ps false (false, false, false) := runSignG_congr false ps _ _ hp
  have h2 : ∀ acc s, runSignG true f ns acc s = runSignG true g ns acc s :=
    fun acc s ↦ runSignG_congr true ns acc s hn
  unfold evalHGad
  simp only [h1, h2, evStep_congr (uc, ul) hu]

def linNd (N : ℕ → Bool) {n : ℕ} {t : Wire n} (l : List (CtrlWire n t)) : Bool := l.all fun c ↦ N c.1.val

def pairsNd (N : ℕ → Bool) {n : ℕ} {t : Wire n} (ps : List (AffPair (CtrlWire n t))) : Bool :=
  ps.all fun p ↦ linNd N p.1.2 && linNd N p.2.2

def lempNd (N : ℕ → Bool) {n : ℕ} {t : Wire n} (ps : List (AffPair (CtrlWire n t))) : Bool :=
  (lempelSch ps).1.all (fun st ↦ linNd N st.2) && (lempelSch ps).2.1.all (fun st ↦ linNd N st.2) &&
    linNd N (lempelSch ps).2.2.2

theorem linNd_mem {n : ℕ} {t : Wire n} {l : List (CtrlWire n t)} (h : linNd N l = true)
    {c : CtrlWire n t} (hc : c ∈ l) : N c.1.val = true :=
  List.all_eq_true.1 h c hc

theorem planeBit_xe {n : ℕ} {t : Wire n} {ps : List (AffPair (CtrlWire n t))} {x e : ℕ}
    (he : ENd N e) (h : pairsNd N ps = true) : planeBit t ps (x ^^^ e) = planeBit t ps x := by
  unfold planeBit
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [pairsNd, List.all_cons, Bool.and_eq_true] at h
    simp only [xorPairs]
    rw [ih h.2, evStep_congr p.1 fun c hc ↦ tb_xe he (linNd_mem h.1.1 hc),
      evStep_congr p.2 fun c hc ↦ tb_xe he (linNd_mem h.1.2 hc)]

theorem hGadLempelSign_xe {n : ℕ} {t : Wire n} {ps : List (AffPair (CtrlWire n t))} {x e : ℕ}
    (he : ENd N e) (h : lempNd N ps = true) :
    hGadLempelSign t ps (toBA (x ^^^ e)) = hGadLempelSign t ps (toBA x) := by
  simp only [lempNd, Bool.and_eq_true, List.all_eq_true] at h
  have key : ∀ c : CtrlWire n t, N c.1.val = true →
      z2b ((toBA (x ^^^ e) : BitAssignment n) c.1) = z2b ((toBA x : BitAssignment n) c.1) := by
    intro c hc
    rw [z2b_toBA, z2b_toBA, tb_xe he hc]
  unfold hGadLempelSign
  rw [evalHGad_congr _ _ _ _ (fun st hst a ha ↦ key a (linNd_mem (h.1.1 st hst) ha))
    (fun st hst a ha ↦ key a (linNd_mem (h.1.2 st hst) ha)) (fun a ha ↦ key a (linNd_mem h.2 ha))]

def planeNd (N : ℕ → Bool) {n : ℕ} (t out : Wire n) (ps : List (AffPair (CtrlWire n t))) (aff : List (Wire n)) :
    Bool :=
  N t.val && pairsNd N ps && cnotsNd N (aff.map fun w ↦ (w, out))

theorem planeCode_xe {n : ℕ} {t out : Wire n} {ps : List (AffPair (CtrlWire n t))}
    {aff : List (Wire n)} {x e : ℕ} (he : ENd N e) (h : planeNd N t out ps aff = true) :
    planeCode t out ps aff (x ^^^ e) = planeCode t out ps aff x ^^^ e := by
  simp only [planeNd, Bool.and_eq_true] at h
  unfold planeCode
  rw [planeBit_xe he h.1.2, loadXorCode_xe, cnotsCode_xe he _ _ h.2, clearCode_xe he h.1.1]

theorem planeOk_xe {n : ℕ} {t out : Wire n} {ps : List (AffPair (CtrlWire n t))}
    {aff : List (Wire n)} {x e : ℕ} (he : ENd N e) (h : planeNd N t out ps aff = true) :
    planeOk t out ps aff (x ^^^ e) = planeOk t out ps aff x := by
  simp only [planeNd, Bool.and_eq_true] at h
  have hc : ∀ y, cnotsCode (aff.map fun w ↦ (w, out)) (y ^^^ e) =
      cnotsCode (aff.map fun w ↦ (w, out)) y ^^^ e := fun y ↦ cnotsCode_xe he _ y h.2
  have hb : ∀ y, planeBit t ps (y ^^^ e) = planeBit t ps y := fun y ↦ planeBit_xe he h.1.2
  have ht : ∀ y, (y ^^^ e).testBit t.val = y.testBit t.val := fun y ↦ tb_xe he h.1.1
  unfold planeOk
  simp only [hb, loadXorCode_xe, hc, ht]

def planesNd (N : ℕ → Bool) {n : ℕ} (t d : Wire n) (hd : d ≠ t) (pl : List (LiPlane n)) : Bool :=
  pl.all fun p ↦ planeNd N t p.1 (liPairs t d hd p.2.1) p.2.2 && lempNd N (liPairs t d hd p.2.1)

theorem planesCode_xe {n : ℕ} {t d : Wire n} {hd : d ≠ t} {e : ℕ} (he : ENd N e) :
    ∀ (pl : List (LiPlane n)) (x : ℕ), planesNd N t d hd pl = true →
      planesCode t d hd pl (x ^^^ e) = planesCode t d hd pl x ^^^ e
  | [], _, _ => rfl
  | p :: ps, x, h => by
    simp only [planesNd, List.all_cons, Bool.and_eq_true] at h
    simp only [planesCode]
    split_ifs
    · exact planesCode_xe he ps x h.2
    · rw [planeCode_xe he h.1.1]
      exact planesCode_xe he ps _ h.2

theorem planesOk_xe {n : ℕ} {t d : Wire n} {hd : d ≠ t} {e : ℕ} (he : ENd N e) :
    ∀ (pl : List (LiPlane n)) (x : ℕ), planesNd N t d hd pl = true →
      planesOk t d hd pl (x ^^^ e) = planesOk t d hd pl x
  | [], _, _ => rfl
  | p :: ps, x, h => by
    simp only [planesNd, List.all_cons, Bool.and_eq_true] at h
    simp only [planesOk]
    split_ifs with ht
    · rw [planesOk_xe he ps x h.2]; simp [ht]
    · rw [planeOk_xe he h.1.1, planeCode_xe he h.1.1, planesOk_xe he ps _ h.2]

theorem planesSign_xe {n : ℕ} {t d : Wire n} {hd : d ≠ t} {e : ℕ} (he : ENd N e) :
    ∀ (pl : List (LiPlane n)) (x : ℕ), planesNd N t d hd pl = true →
      planesSign t d hd pl (x ^^^ e) = planesSign t d hd pl x
  | [], _, _ => rfl
  | p :: ps, x, h => by
    simp only [planesNd, List.all_cons, Bool.and_eq_true] at h
    simp only [planesSign]
    split_ifs
    · rw [planesSign_xe he ps x h.2]
    · rw [hGadLempelSign_xe he h.1.2, planeCode_xe he h.1.1, planesSign_xe he ps _ h.2]

/-! ## Bank inverses -/

def tripNd (N : ℕ → Bool) {n : ℕ} (ts : List (Wire n × Wire n × Wire n)) : Bool :=
  ts.all fun t ↦ N t.1.val && N t.2.1.val && N t.2.2.val

theorem eraseCzCode_xe {n : ℕ} {c p r : Wire n} {x e : ℕ} (he : ENd N e) (hr : N r.val = true) :
    eraseCzCode c p r (x ^^^ e) = eraseCzCode c p r x ^^^ e := by
  unfold eraseCzCode
  split_ifs
  · rfl
  · exact clearCode_xe he hr

theorem eraseCzOk_xe {n : ℕ} {c p r : Wire n} {x e : ℕ} (he : ENd N e) (hc : N c.val = true)
    (hp : N p.val = true) (hr : N r.val = true) :
    eraseCzOk c p r (x ^^^ e) = eraseCzOk c p r x := by
  unfold eraseCzOk
  rw [tb_xe he hc, tb_xe he hp, tb_xe he hr]

theorem unsplitCode_xe {n : ℕ} {e : ℕ} (he : ENd N e) :
    ∀ (ts : List (Wire n × Wire n × Wire n)) (x : ℕ), tripNd N ts = true →
      unsplitCode ts (x ^^^ e) = unsplitCode ts x ^^^ e
  | [], _, _ => rfl
  | t :: ts, x, h => by
    simp only [tripNd, List.all_cons, Bool.and_eq_true] at h
    have hc : cnotsNd N [(t.2.2, t.2.1)] = true := by simp [cnotsNd, h.1.2]
    simp only [unsplitCode]
    rw [cnotsCode_xe he _ _ hc, eraseCzCode_xe he h.1.2]
    exact unsplitCode_xe he ts _ h.2

theorem unsplitOk_xe {n : ℕ} {e : ℕ} (he : ENd N e) :
    ∀ (ts : List (Wire n × Wire n × Wire n)) (x : ℕ), tripNd N ts = true →
      unsplitOk ts (x ^^^ e) = unsplitOk ts x
  | [], _, _ => rfl
  | t :: ts, x, h => by
    simp only [tripNd, List.all_cons, Bool.and_eq_true] at h
    have hc : cnotsNd N [(t.2.2, t.2.1)] = true := by simp [cnotsNd, h.1.2]
    simp only [unsplitOk]
    rw [cnotsCode_xe he _ _ hc, eraseCzOk_xe he h.1.1.1 h.1.1.2 h.1.2, eraseCzCode_xe he h.1.2,
      unsplitOk_xe he ts _ h.2]

def unlevNd (N : ℕ → Bool) {n : ℕ} (us : List (LiUnlevel n)) : Bool := us.all fun u ↦ tripNd N u.1 && cnotsNd N u.2

theorem unlevelsCode_xe {n : ℕ} {e : ℕ} (he : ENd N e) :
    ∀ (us : List (LiUnlevel n)) (x : ℕ), unlevNd N us = true →
      unlevelsCode us (x ^^^ e) = unlevelsCode us x ^^^ e
  | [], _, _ => rfl
  | u :: us, x, h => by
    simp only [unlevNd, List.all_cons, Bool.and_eq_true] at h
    simp only [unlevelsCode]
    rw [unsplitCode_xe he _ _ h.1.1, cnotsCode_xe he _ _ h.1.2]
    exact unlevelsCode_xe he us _ h.2

theorem unlevelsOk_xe {n : ℕ} {e : ℕ} (he : ENd N e) :
    ∀ (us : List (LiUnlevel n)) (x : ℕ), unlevNd N us = true →
      unlevelsOk us (x ^^^ e) = unlevelsOk us x
  | [], _, _ => rfl
  | u :: us, x, h => by
    simp only [unlevNd, List.all_cons, Bool.and_eq_true] at h
    simp only [unlevelsOk]
    rw [unsplitOk_xe he _ _ h.1.1, unsplitCode_xe he _ _ h.1.1, cnotsCode_xe he _ _ h.1.2,
      unlevelsOk_xe he us _ h.2]

def unbankNd (N : ℕ → Bool) {n : ℕ} (top r0 r1 : Wire n) (us : List (LiUnlevel n))
    (fin : List (Wire n × Wire n)) : Bool :=
  cnotsNd N fin && unlevNd N us && cnotsNd N [(top, r0), (top, r1)]

theorem unbankCode_xe {n : ℕ} {top r0 r1 : Wire n} {us : List (LiUnlevel n)}
    {fin : List (Wire n × Wire n)} {x e : ℕ} (he : ENd N e) (h : unbankNd N top r0 r1 us fin = true) :
    unbankCode top r0 r1 us fin (x ^^^ e) = unbankCode top r0 r1 us fin x ^^^ e := by
  simp only [unbankNd, Bool.and_eq_true] at h
  unfold unbankCode
  rw [cnotsCode_xe he _ _ h.1.1, unlevelsCode_xe he _ _ h.1.2, xor_xe_comm,
    cnotsCode_xe he _ _ h.2]

theorem unbankOk_xe {n : ℕ} {top r0 r1 : Wire n} {us : List (LiUnlevel n)}
    {fin : List (Wire n × Wire n)} {x e : ℕ} (he : ENd N e) (h : unbankNd N top r0 r1 us fin = true) :
    unlevelsOk us (cnotsCode fin (x ^^^ e)) = unlevelsOk us (cnotsCode fin x) := by
  simp only [unbankNd, Bool.and_eq_true] at h
  rw [cnotsCode_xe he _ _ h.1.1, unlevelsOk_xe he _ _ h.1.2]

/-! ## One-hot banks and CZ-table erases -/

def regNd (N : ℕ → Bool) {n H : ℕ} (r : QRegister H n) : Bool := (List.finRange H).all fun i ↦ N (r i).val

theorem liHot_xe {n H : ℕ} {r : QRegister H n} {x e : ℕ} (he : ENd N e) (h : regNd N r = true)
    (d : Fin H) : liHot r (x ^^^ e) d = liHot r x d := by
  simp only [regNd, List.all_eq_true, List.mem_finRange, true_implies] at h
  have hf : (fun i ↦ (x ^^^ e).testBit (r i).val) = fun i ↦ x.testBit (r i).val :=
    funext fun i ↦ tb_xe he (h i)
  unfold liHot
  rw [hf]

theorem liOneHotB_xe {n H : ℕ} {r : QRegister H n} {x e : ℕ} (he : ENd N e) (h : regNd N r = true)
    (i0 : Fin H) : liOneHotB r i0 (x ^^^ e) = liOneHotB r i0 x := by
  simp only [regNd, List.all_eq_true, List.mem_finRange, true_implies] at h
  have hf : ∀ i, (x ^^^ e).testBit (r i).val = x.testBit (r i).val := fun i ↦ tb_xe he (h i)
  unfold liOneHotB
  simp only [hf]

theorem czEraseOk_xe {n H L : ℕ} {hR : QRegister H n} {lR : QRegister L n} {d0 : Fin H}
    {e0 : Fin L} {g : Fin H → Fin L → Bool} {q : Wire n} {x e : ℕ} (he : ENd N e)
    (hr : regNd N hR = true) (hl : regNd N lR = true) (hq : N q.val = true) :
    czEraseOk hR lR d0 e0 g q (x ^^^ e) = czEraseOk hR lR d0 e0 g q x := by
  unfold czEraseOk
  rw [liHot_xe he hr, liHot_xe he hl, liOneHotB_xe he hr, liOneHotB_xe he hl, tb_xe he hq]

def outsNd (N : ℕ → Bool) {n : ℕ} (pl : List (LiPlane n)) : Bool := pl.all fun p ↦ N p.1.val

theorem planeErasesCode_xe {n : ℕ} {e : ℕ} (he : ENd N e) :
    ∀ (pl : List (LiPlane n)) (x : ℕ), outsNd N pl = true →
      planeErasesCode pl (x ^^^ e) = planeErasesCode pl x ^^^ e
  | [], _, _ => rfl
  | p :: ps, x, h => by
    simp only [outsNd, List.all_cons, Bool.and_eq_true] at h
    simp only [planeErasesCode]
    rw [clearCode_xe he h.1]
    exact planeErasesCode_xe he ps _ h.2

theorem planeErasesOk_xe {n H L : ℕ} {t d : Wire n} {hd : d ≠ t} {hR : QRegister H n}
    {lR : QRegister L n} {d0 : Fin H} {e0 : Fin L} {e : ℕ} (he : ENd N e) (hr : regNd N hR = true)
    (hl : regNd N lR = true) :
    ∀ (pl : List (LiPlane n)) (x : ℕ), outsNd N pl = true →
      planeErasesOk t d hd hR lR d0 e0 pl (x ^^^ e) = planeErasesOk t d hd hR lR d0 e0 pl x
  | [], _, _ => rfl
  | p :: ps, x, h => by
    simp only [outsNd, List.all_cons, Bool.and_eq_true] at h
    simp only [planeErasesOk]
    rw [czEraseOk_xe he hr hl h.1, clearCode_xe he h.1,
      planeErasesOk_xe he hr hl ps _ h.2]

/-! ## AND steps and measured erases -/

theorem andCode_xe {c1 c2 t x e : ℕ} (he : ENd N e) (h1 : N c1 = true) (h2 : N c2 = true) :
    andCode c1 c2 t (x ^^^ e) = andCode c1 c2 t x ^^^ e := by
  unfold andCode
  rw [tb_xe he h1, tb_xe he h2]
  split_ifs
  · exact xor_xe_comm _ _ _
  · rfl

def andNd (N : ℕ → Bool) {n : ℕ} (a : LiEAnd n) : Bool :=
  cnotsNd N a.pre && N a.c₁.val && N a.c₂.val && N a.anc.val && cnotsNd N a.post

theorem andStepCode_xe {n : ℕ} {a : LiEAnd n} {x e : ℕ} (he : ENd N e) (h : andNd N a = true) :
    andStepCode a (x ^^^ e) = andStepCode a x ^^^ e := by
  simp only [andNd, Bool.and_eq_true] at h
  unfold andStepCode
  rw [cnotsCode_xe he _ _ h.1.1.1.1, andCode_xe he h.1.1.1.2 h.1.1.2, cnotsCode_xe he _ _ h.2]

theorem andStepOk_xe {n : ℕ} {a : LiEAnd n} {x e : ℕ} (he : ENd N e) (h : andNd N a = true) :
    andStepOk a (x ^^^ e) = andStepOk a x := by
  simp only [andNd, Bool.and_eq_true] at h
  unfold andStepOk
  rw [cnotsCode_xe he _ _ h.1.1.1.1, tb_xe he h.1.2]

def andsNd (N : ℕ → Bool) {n : ℕ} (as : List (LiEAnd n)) : Bool := as.all (andNd N)

theorem andsCode_xe {n : ℕ} {e : ℕ} (he : ENd N e) :
    ∀ (as : List (LiEAnd n)) (x : ℕ), andsNd N as = true →
      andsCode as (x ^^^ e) = andsCode as x ^^^ e
  | [], _, _ => rfl
  | a :: as, x, h => by
    simp only [andsNd, List.all_cons, Bool.and_eq_true] at h
    simp only [andsCode]
    rw [andStepCode_xe he h.1]
    exact andsCode_xe he as _ h.2

theorem andsOk_xe {n : ℕ} {e : ℕ} (he : ENd N e) :
    ∀ (as : List (LiEAnd n)) (x : ℕ), andsNd N as = true →
      andsOk as (x ^^^ e) = andsOk as x
  | [], _, _ => rfl
  | a :: as, x, h => by
    simp only [andsNd, List.all_cons, Bool.and_eq_true] at h
    simp only [andsOk]
    rw [andStepOk_xe he h.1, andStepCode_xe he h.1, andsOk_xe he as _ h.2]

def zsNd (N : ℕ → Bool) {n : ℕ} (ws : List (Wire n)) : Bool := ws.all fun w ↦ N w.val

def czsNd (N : ℕ → Bool) {n : ℕ} (ps : List (Wire n × Wire n)) : Bool :=
  ps.all fun p ↦ N p.1.val && N p.2.val

theorem zsB_xe {n : ℕ} {e : ℕ} (he : ENd N e) :
    ∀ (ws : List (Wire n)) (x : ℕ), zsNd N ws = true → zsB ws (x ^^^ e) = zsB ws x
  | [], _, _ => rfl
  | w :: ws, x, h => by
    simp only [zsNd, List.all_cons, Bool.and_eq_true] at h
    simp only [zsB]
    rw [tb_xe he h.1, zsB_xe he ws x h.2]

theorem czsB_xe {n : ℕ} {e : ℕ} (he : ENd N e) :
    ∀ (ps : List (Wire n × Wire n)) (x : ℕ), czsNd N ps = true → czsB ps (x ^^^ e) = czsB ps x
  | [], _, _ => rfl
  | p :: ps, x, h => by
    simp only [czsNd, List.all_cons, Bool.and_eq_true] at h
    simp only [czsB]
    rw [tb_xe he h.1.1, tb_xe he h.1.2, czsB_xe he ps x h.2]

def measNd (N : ℕ → Bool) {n : ℕ} (es : List (LiMErase n)) : Bool :=
  es.all fun m ↦ N m.1.val && zsNd N m.2.1 && czsNd N m.2.2

theorem measErasesCode_xe {n : ℕ} {e : ℕ} (he : ENd N e) :
    ∀ (es : List (LiMErase n)) (x : ℕ), measNd N es = true →
      measErasesCode es (x ^^^ e) = measErasesCode es x ^^^ e
  | [], _, _ => rfl
  | m :: es, x, h => by
    simp only [measNd, List.all_cons, Bool.and_eq_true] at h
    simp only [measErasesCode]
    rw [clearCode_xe he h.1.1.1]
    exact measErasesCode_xe he es _ h.2

theorem measErasesOk_xe {n : ℕ} {e : ℕ} (he : ENd N e) :
    ∀ (es : List (LiMErase n)) (x : ℕ), measNd N es = true →
      measErasesOk es (x ^^^ e) = measErasesOk es x
  | [], _, _ => rfl
  | m :: es, x, h => by
    simp only [measNd, List.all_cons, Bool.and_eq_true] at h
    simp only [measErasesOk, measEraseOk]
    rw [tb_xe he h.1.1.1, zsB_xe he _ _ h.1.1.2, czsB_xe he _ _ h.1.2, clearCode_xe he h.1.1.1,
      measErasesOk_xe he es _ h.2]

end QC14.RouteA.Prep.Route
