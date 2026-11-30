/-
QC14 route A, unit U6 phase 3: Li inner row and column class banks and the paired-plane leaf.
-/
module

public import THC.RouteA.Select.PrefixStep

/-!
# Li inner PREP, phase 3: generic class bank

A class bank over a `w`-bit address `A 0, ..., A (w - 1)` (MSB first) is a preorder class tree
given as a linear certificate. Slots `0, 1` hold `[a₀ = 0]`, `[a₀ = 1]` (Clifford copies). Split
`i = (p, d, j)` reads parent slot `p` holding `[top d bits = j]`, computes slot `2i + 2` as
`P ∧ a_d` (one temporary AND, 4 T) and slot `2i + 3` as `P ⊕ R` (two CNOTs). Aggregate `a` is the
XOR of its source slots into slot `nTree + a`. `lab k` lists the intervals `(d, j)` whose
indicators XOR to slot `k`; `rails c` is the slot of class `c`. The erase undoes the aggregates and
CNOTs and X-measures each AND target with a `CZ(P, a_d)` fix (0 T). Slot `k` is wire `S k`.

The paired-plane leaf is the accepted Lempel Hadamard gadget of `Prep/Route/PairedPlanes` on the
pair forms `U = A ⊕ v`, `V = B ⊕ u`.
-/

@[expose] public section

namespace QC14.RouteA.Prep.Inner
open QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution
open QC14.RouteA.Select.Prefix (ketPredProj ketMapOp SubspaceStepU)
open Operator Matrix QProg
open scoped Matrix ComplexOrder MatrixOrder Circuit.Notation

/-! ## Address value and interval indicators -/

/-- Value of the top `d` address bits (MSB first, `A 0` is the top bit); bits past `w` read `0`. -/
def topVal {n w : ℕ} (A : Fin w → Wire n) (β : BitAssignment n) : ℕ → ℕ
  | 0 => 0
  | d + 1 => 2 * topVal A β d + (if h : d < w then (β (A ⟨d, h⟩)).val else 0)

/-- Full address value. -/
def addrNum {n w : ℕ} (A : Fin w → Wire n) (β : BitAssignment n) : ℕ := topVal A β w

/-- Indicator of interval `(d, j)` of a `w`-bit value `x`: its top `d` bits equal `j`. -/
def ivBit (w x : ℕ) (iv : ℕ × ℕ) : ZMod 2 := if x / 2 ^ (w - iv.1) = iv.2 then 1 else 0

/-! ## Class bank certificate -/

/-- Linear certificate of a class tree bank (see the module docstring). -/
structure ClassBank where
  w : ℕ
  splits : List (ℕ × ℕ × ℕ)
  xs : List (List ℕ)
  lab : List (List (ℕ × ℕ))
  rails : List ℕ

namespace ClassBank

/-- Slots of the tree part (two root halves and two per split). -/
def nTree (B : ClassBank) : ℕ := 2 * B.splits.length + 2

/-- All slots (tree plus aggregates). -/
def nSlots (B : ClassBank) : ℕ := B.nTree + B.xs.length

/-- Bit held by slot `k` on address value `x`. -/
def slotVal (B : ClassBank) (k x : ℕ) : ZMod 2 := ((B.lab.getD k []).map (ivBit B.w x)).sum

/-- Slot of class `c`. -/
def rail (B : ClassBank) (c : ℕ) : ℕ := B.rails.getD c 0

/-- Split checks from slot `r` on. -/
def splitsOk (B : ClassBank) : ℕ → List (ℕ × ℕ × ℕ) → Bool
  | _, [] => true
  | r, (p, d, j) :: t =>
      decide (p < r) && decide (d < B.w) && decide (B.lab.getD p [] = [(d, j)]) &&
        decide (B.lab.getD r [] = [(d + 1, 2 * j + 1)]) &&
        decide (B.lab.getD (r + 1) [] = [(d + 1, 2 * j)]) && splitsOk B (r + 2) t

/-- Aggregate checks from slot `k` on. -/
def xsOk (B : ClassBank) : ℕ → List (List ℕ) → Bool
  | _, [] => true
  | k, l :: ls =>
      l.all (fun s ↦ decide (s < k)) && decide (B.lab.getD k [] = l.flatMap (B.lab.getD · [])) &&
        xsOk B (k + 1) ls

/-- Well-formed certificate. -/
def ok (B : ClassBank) : Bool :=
  decide (0 < B.w) && decide (B.lab.getD 0 [] = [(1, 0)]) && decide (B.lab.getD 1 [] = [(1, 1)]) &&
    splitsOk B 2 B.splits && xsOk B B.nTree B.xs && B.rails.all (fun k ↦ decide (k < B.nSlots))

/-- Contiguous cover of `[a, 2 ^ w)` by intervals `(c, d, j)`. -/
def ivChain (w : ℕ) : ℕ → List (ℕ × ℕ × ℕ) → Bool
  | a, [] => decide (a = 2 ^ w)
  | a, (_, d, j) :: t => decide (d ≤ w) && decide (j * 2 ^ (w - d) = a) && ivChain w (a + 2 ^ (w - d)) t

/-- Intervals of the class rails, tagged with their class. -/
def railIvs (B : ClassBank) : List (ℕ × ℕ × ℕ) :=
  (List.range B.rails.length).flatMap fun c ↦ (B.lab.getD (B.rail c) []).map fun iv ↦ (c, iv.1, iv.2)

/-- The rail intervals tile `[0, 2 ^ w)` and every address in a class-`c` interval has class `c`. -/
def covers (B : ClassBank) (cls : ℕ → ℕ) : Bool :=
  ivChain B.w 0 B.railIvs && B.railIvs.all fun e ↦
    (List.range (2 ^ (B.w - e.2.1))).all fun y ↦ decide (cls (e.2.2 * 2 ^ (B.w - e.2.1) + y) = e.1)

/-- Placement of the slots: injective on `0, ..., nSlots - 1` and off the address wires. -/
structure Placed {n : ℕ} (B : ClassBank) (A : Fin B.w → Wire n) (S : ℕ → Wire n) : Prop where
  inj : ∀ a b, a < B.nSlots → b < B.nSlots → S a = S b → a = b
  disj : ∀ (i : Fin B.w) (k : ℕ), k < B.nSlots → A i ≠ S k

/-- Clean bank scratch. -/
def clean {n : ℕ} (B : ClassBank) (S : ℕ → Wire n) (β : BitAssignment n) : Prop :=
  ∀ k, k < B.nSlots → β (S k) = 0

/-- Slots `0, ..., m - 1` set to their values on the address of `β`. -/
def fill {n : ℕ} (B : ClassBank) (A : Fin B.w → Wire n) (S : ℕ → Wire n) (β : BitAssignment n) :
    ℕ → BitAssignment n
  | 0 => β
  | m + 1 => Function.update (B.fill A S β m) (S m) (B.slotVal m (addrNum A β))

/-- Bank output: every slot set. -/
def out {n : ℕ} (B : ClassBank) (A : Fin B.w → Wire n) (S : ℕ → Wire n) (β : BitAssignment n) :
    BitAssignment n :=
  B.fill A S β B.nSlots

end ClassBank

/-! ## Circuits -/

/-- Root halves: `S 1 ← a₀`, `S 0 ← ¬a₀` (Clifford). -/
def bankRootC {n w : ℕ} (A : Fin w → Wire n) (S : ℕ → Wire n) : Circuit n :=
  if h : 0 < w then
    if hg : A ⟨0, h⟩ ≠ S 1 ∧ A ⟨0, h⟩ ≠ S 0 then
      Circuit.CNOT (A ⟨0, h⟩) (S 1) hg.1 ;;ᶜ Circuit.CNOT (A ⟨0, h⟩) (S 0) hg.2 ;;ᶜ Circuit.X (S 0)
    else .identity
  else .identity

/-- Inverse of `bankRootC`. -/
def bankRootUnC {n w : ℕ} (A : Fin w → Wire n) (S : ℕ → Wire n) : Circuit n :=
  if h : 0 < w then
    if hg : A ⟨0, h⟩ ≠ S 1 ∧ A ⟨0, h⟩ ≠ S 0 then
      Circuit.X (S 0) ;;ᶜ Circuit.CNOT (A ⟨0, h⟩) (S 0) hg.2 ;;ᶜ Circuit.CNOT (A ⟨0, h⟩) (S 1) hg.1
    else .identity
  else .identity

/-- Distinctness guard of a split with parent `p`, bit `d`, targets `r`, `r + 1`. -/
def splitGuard {n w : ℕ} (A : Fin w → Wire n) (S : ℕ → Wire n) (p r : ℕ) (u : Fin w) : Prop :=
  S p ≠ A u ∧ S p ≠ S r ∧ A u ≠ S r ∧ S p ≠ S (r + 1) ∧ S r ≠ S (r + 1)

instance {n w : ℕ} (A : Fin w → Wire n) (S : ℕ → Wire n) (p r : ℕ) (u : Fin w) :
    Decidable (splitGuard A S p r u) := by
  unfold splitGuard; infer_instance

/-- Split: `S r ← S p ∧ a_d` (temporary AND), `S (r + 1) ← S p ⊕ S r`. -/
def splitDyn {Var : Type} {n w : ℕ} (A : Fin w → Wire n) (S : ℕ → Wire n) (p d r : ℕ) :
    DynamicCircuit Var n :=
  if h : d < w then
    if hg : splitGuard A S p r ⟨d, h⟩ then
      .seq (.circuit (Circuit.andCompute (S p) (A ⟨d, h⟩) (S r) hg.2.1 hg.2.2.1))
        (.circuit (Circuit.CNOT (S p) (S (r + 1)) hg.2.2.2.1 ;;ᶜ
          Circuit.CNOT (S r) (S (r + 1)) hg.2.2.2.2))
    else .identity
  else .identity

/-- Split erase: undo the CNOTs, X-measure `S r` with fix `CZ(S p, a_d)`. -/
def unsplitDyn {Var : Type} {n w : ℕ} (v : Var) (A : Fin w → Wire n) (S : ℕ → Wire n)
    (p d r : ℕ) : DynamicCircuit Var n :=
  if h : d < w then
    if hg : splitGuard A S p r ⟨d, h⟩ then
      .seq (.circuit (Circuit.CNOT (S r) (S (r + 1)) hg.2.2.2.2 ;;ᶜ
          Circuit.CNOT (S p) (S (r + 1)) hg.2.2.2.1))
        (XMeasCircuit.xMeasUnloadWireDyn v (S r)
          (.circuit (SelectSwapQROM.czCircuit (S p) (A ⟨d, h⟩) hg.1)))
    else .identity
  else .identity

/-- Splits of the list, first one producing slots `r`, `r + 1`. -/
def splitsEnc {Var : Type} {n w : ℕ} (A : Fin w → Wire n) (S : ℕ → Wire n) :
    ℕ → List (ℕ × ℕ × ℕ) → DynamicCircuit Var n
  | _, [] => .identity
  | r, (p, d, _) :: t => .seq (splitDyn A S p d r) (splitsEnc A S (r + 2) t)

/-- Split erases in reverse order. -/
def splitsDec {Var : Type} {n w : ℕ} (v : Var) (A : Fin w → Wire n) (S : ℕ → Wire n) :
    ℕ → List (ℕ × ℕ × ℕ) → DynamicCircuit Var n
  | _, [] => .identity
  | r, (p, d, _) :: t => .seq (splitsDec v A S (r + 2) t) (unsplitDyn v A S p d r)

/-- XOR of the source slots into slot `k`. -/
def xorSlotsC {n : ℕ} (S : ℕ → Wire n) (k : ℕ) : List ℕ → Circuit n
  | [] => .identity
  | s :: l => (if h : S s ≠ S k then Circuit.CNOT (S s) (S k) h else .identity) ;;ᶜ xorSlotsC S k l

/-- Aggregates, first one into slot `k`. -/
def xsEncC {n : ℕ} (S : ℕ → Wire n) : ℕ → List (List ℕ) → Circuit n
  | _, [] => .identity
  | k, l :: ls => xorSlotsC S k l ;;ᶜ xsEncC S (k + 1) ls

/-- Aggregate erase in reverse order. -/
def xsDecC {n : ℕ} (S : ℕ → Wire n) : ℕ → List (List ℕ) → Circuit n
  | _, [] => .identity
  | k, l :: ls => xsDecC S (k + 1) ls ;;ᶜ xorSlotsC S k l

namespace ClassBank

/-- Bank compute: root halves, paid splits, aggregates. -/
def encDyn {Var : Type} {n : ℕ} (B : ClassBank) (A : Fin B.w → Wire n) (S : ℕ → Wire n) :
    DynamicCircuit Var n :=
  .seq (.circuit (bankRootC A S)) (.seq (splitsEnc A S 2 B.splits) (.circuit (xsEncC S B.nTree B.xs)))

/-- Bank erase: aggregates, measured split erases, root halves. -/
def decDyn {Var : Type} {n : ℕ} (v : Var) (B : ClassBank) (A : Fin B.w → Wire n)
    (S : ℕ → Wire n) : DynamicCircuit Var n :=
  .seq (.circuit (xsDecC S B.nTree B.xs)) (.seq (splitsDec v A S 2 B.splits) (.circuit (bankRootUnC A S)))

end ClassBank

/-! ## Proof helpers -/

open QC14.RouteA.Select.Prefix (ket_CNOT ket_TOFF eval_seq_mulVec mul_ketMapOp ketMapOp_congr
  ketMapOp_mulVec_ket ketMapOp_eq_ketPredProj zmod2_cases czCircuit_eval_eq_phaseFlip)

namespace ClassBank

theorem zmod2_add_self (a : ZMod 2) : a + a = 0 := by
  rcases zmod2_cases a with rfl | rfl <;> decide

theorem zmod2_ite_val_zero (b : ZMod 2) : (if b.val = 0 then (1 : ZMod 2) else 0) = b + 1 := by
  rcases zmod2_cases b with rfl | rfl <;> decide

theorem zmod2_ite_val_one (b : ZMod 2) : (if b.val = 1 then (1 : ZMod 2) else 0) = b := by
  rcases zmod2_cases b with rfl | rfl <;> decide

/-! ### Address value -/

theorem topVal_lt {n w : ℕ} (A : Fin w → Wire n) (β : BitAssignment n) :
    ∀ d, topVal A β d < 2 ^ d
  | 0 => by simp [topVal]
  | d + 1 => by
      have ih := topVal_lt A β d
      have hb : (if h : d < w then (β (A ⟨d, h⟩)).val else 0) < 2 := by
        split_ifs
        · exact ZMod.val_lt _
        · omega
      rw [topVal, pow_succ]; omega

theorem topVal_add {n w : ℕ} (A : Fin w → Wire n) (β : BitAssignment n) (d : ℕ) :
    ∀ k, ∃ r, r < 2 ^ k ∧ topVal A β (d + k) = 2 ^ k * topVal A β d + r
  | 0 => ⟨0, by simp⟩
  | k + 1 => by
      obtain ⟨r, hr, he⟩ := topVal_add A β d k
      have hb : (if h : d + k < w then (β (A ⟨d + k, h⟩)).val else 0) < 2 := by
        split_ifs
        · exact ZMod.val_lt _
        · omega
      refine ⟨2 * r + (if h : d + k < w then (β (A ⟨d + k, h⟩)).val else 0), ?_, ?_⟩
      · rw [pow_succ]; omega
      · rw [← Nat.add_assoc, topVal, he, pow_succ]; ring

theorem topVal_eq_div {n w : ℕ} (A : Fin w → Wire n) (β : BitAssignment n) (d : ℕ)
    (hd : d ≤ w) : topVal A β d = addrNum A β / 2 ^ (w - d) := by
  obtain ⟨r, hr, he⟩ := topVal_add A β d (w - d)
  have h2 : topVal A β w = 2 ^ (w - d) * topVal A β d + r := by
    rw [← he, Nat.add_sub_cancel' hd]
  rw [addrNum, h2, Nat.mul_add_div (by positivity), Nat.div_eq_of_lt hr, Nat.add_zero]

theorem topVal_succ_of_lt {n w : ℕ} (A : Fin w → Wire n) (β : BitAssignment n) (d : ℕ)
    (hd : d < w) : topVal A β (d + 1) = 2 * topVal A β d + (β (A ⟨d, hd⟩)).val := by
  rw [topVal, dif_pos hd]

theorem topVal_one {n w : ℕ} (A : Fin w → Wire n) (β : BitAssignment n) (hw : 0 < w) :
    topVal A β 1 = (β (A ⟨0, hw⟩)).val := by
  show topVal A β (0 + 1) = _
  rw [topVal_succ_of_lt A β 0 hw]; simp [topVal]

theorem topVal_congr {n w : ℕ} (A : Fin w → Wire n) {β γ : BitAssignment n}
    (h : ∀ i, γ (A i) = β (A i)) : ∀ d, topVal A γ d = topVal A β d
  | 0 => rfl
  | d + 1 => by rw [topVal, topVal, topVal_congr A h d]; simp only [h]

theorem ivBit_addr {n w : ℕ} (A : Fin w → Wire n) (β : BitAssignment n) (d j : ℕ) (hd : d ≤ w) :
    ivBit w (addrNum A β) (d, j) = if topVal A β d = j then 1 else 0 := by
  show (if addrNum A β / 2 ^ (w - d) = j then (1 : ZMod 2) else 0) = _
  rw [← topVal_eq_div A β d hd]

theorem ivBit_child_one {n w : ℕ} (A : Fin w → Wire n) (β : BitAssignment n) (d j : ℕ)
    (hd : d < w) :
    ivBit w (addrNum A β) (d + 1, 2 * j + 1) = ivBit w (addrNum A β) (d, j) * β (A ⟨d, hd⟩) := by
  rw [ivBit_addr A β (d + 1) _ hd, ivBit_addr A β d _ hd.le, topVal_succ_of_lt A β d hd]
  generalize topVal A β d = t
  rcases zmod2_cases (β (A ⟨d, hd⟩)) with h | h <;> rw [h] <;>
    simp only [ZMod.val_zero, show (1 : ZMod 2).val = 1 from rfl] <;>
    split_ifs <;> first | decide | (exfalso; omega)

theorem ivBit_child_zero {n w : ℕ} (A : Fin w → Wire n) (β : BitAssignment n) (d j : ℕ)
    (hd : d < w) :
    ivBit w (addrNum A β) (d + 1, 2 * j) =
      ivBit w (addrNum A β) (d, j) + ivBit w (addrNum A β) (d + 1, 2 * j + 1) := by
  rw [ivBit_addr A β (d + 1) _ hd, ivBit_addr A β (d + 1) _ hd, ivBit_addr A β d _ hd.le,
    topVal_succ_of_lt A β d hd]
  generalize topVal A β d = t
  rcases zmod2_cases (β (A ⟨d, hd⟩)) with h | h <;> rw [h] <;>
    simp only [ZMod.val_zero, show (1 : ZMod 2).val = 1 from rfl] <;>
    split_ifs <;> first | decide | (exfalso; omega)

theorem ivBit_iff (w x d j : ℕ) :
    ivBit w x (d, j) =
      if j * 2 ^ (w - d) ≤ x ∧ x < j * 2 ^ (w - d) + 2 ^ (w - d) then 1 else 0 := by
  show (if x / 2 ^ (w - d) = j then (1 : ZMod 2) else 0) = _
  have hK : 0 < 2 ^ (w - d) := by positivity
  have e : x / 2 ^ (w - d) = j ↔ j * 2 ^ (w - d) ≤ x ∧ x < j * 2 ^ (w - d) + 2 ^ (w - d) := by
    rw [← Nat.le_div_iff_mul_le hK,
      show j * 2 ^ (w - d) + 2 ^ (w - d) = (j + 1) * 2 ^ (w - d) by ring,
      ← Nat.div_lt_iff_lt_mul hK]
    omega
  by_cases h : x / 2 ^ (w - d) = j
  · rw [if_pos h, if_pos (e.1 h)]
  · rw [if_neg h, if_neg (mt e.2 h)]

/-! ### Certificate checks in chunks -/

theorem splitsOk_append (B : ClassBank) : ∀ (l₁ l₂ : List (ℕ × ℕ × ℕ)) (r : ℕ),
    B.splitsOk r (l₁ ++ l₂) = (B.splitsOk r l₁ && B.splitsOk (r + 2 * l₁.length) l₂)
  | [], l₂, r => by simp [splitsOk]
  | (p, d, j) :: t, l₂, r => by
      have e : r + 2 * (t.length + 1) = r + 2 + 2 * t.length := by ring
      simp only [List.cons_append, splitsOk, splitsOk_append B t l₂ (r + 2), List.length_cons, e,
        Bool.and_assoc]

theorem splitsOk_split (B : ClassBank) (r k : ℕ) (l : List (ℕ × ℕ × ℕ)) (hk : k ≤ l.length)
    (h1 : B.splitsOk r (l.take k) = true) (h2 : B.splitsOk (r + 2 * k) (l.drop k) = true) :
    B.splitsOk r l = true := by
  rw [← List.take_append_drop k l, splitsOk_append, h1, List.length_take, Nat.min_eq_left hk, h2]
    <;> rfl

/-! ### Slot values -/

theorem slotVal_single (B : ClassBank) (k x : ℕ) (iv : ℕ × ℕ) (h : B.lab.getD k [] = [iv]) :
    B.slotVal k x = ivBit B.w x iv := by
  rw [slotVal, h, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]

theorem sum_map_flatMap {α γ : Type} (l : List ℕ) (f : ℕ → List α) (g : α → γ) [AddCommMonoid γ] :
    ((l.flatMap f).map g).sum = (l.map fun s ↦ ((f s).map g).sum).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.flatMap_cons, List.sum_append, ih]

theorem slotVal_agg (B : ClassBank) (k x : ℕ) (l : List ℕ)
    (h : B.lab.getD k [] = l.flatMap (B.lab.getD · [])) :
    B.slotVal k x = (l.map fun s ↦ B.slotVal s x).sum := by
  rw [slotVal, h, sum_map_flatMap]; rfl

/-! ### Partial fills -/

theorem fill_succ {n : ℕ} (B : ClassBank) (A : Fin B.w → Wire n) (S : ℕ → Wire n)
    (β : BitAssignment n) (m : ℕ) :
    B.fill A S β (m + 1) = Function.update (B.fill A S β m) (S m) (B.slotVal m (addrNum A β)) :=
  rfl

theorem fill_off {n : ℕ} (B : ClassBank) (A : Fin B.w → Wire n) (S : ℕ → Wire n)
    (β : BitAssignment n) (q : Wire n) : ∀ m, (∀ k, k < m → S k ≠ q) → B.fill A S β m q = β q
  | 0, _ => rfl
  | m + 1, h => by
      rw [fill_succ, Function.update_of_ne (h m (by omega)).symm,
        fill_off B A S β q m (fun k hk ↦ h k (by omega))]

theorem fill_slot {n : ℕ} (B : ClassBank) (A : Fin B.w → Wire n) (S : ℕ → Wire n)
    (β : BitAssignment n) (hP : B.Placed A S) (k : ℕ) (hk : k < B.nSlots) :
    ∀ m, m ≤ B.nSlots →
      B.fill A S β m (S k) = if k < m then B.slotVal k (addrNum A β) else β (S k)
  | 0, _ => by rw [if_neg (Nat.not_lt_zero k)]; rfl
  | m + 1, hm => by
      rw [fill_succ]
      by_cases hkm : k = m
      · rw [hkm, Function.update_self, if_pos (Nat.lt_succ_self m)]
      · rw [Function.update_of_ne (fun h ↦ hkm (hP.inj _ _ hk (by omega) h)),
          fill_slot B A S β hP k hk m (by omega)]
        by_cases hlt : k < m
        · rw [if_pos hlt, if_pos (show k < m + 1 by omega)]
        · rw [if_neg hlt, if_neg (show ¬ k < m + 1 by omega)]

theorem fill_slot_lt {n : ℕ} (B : ClassBank) (A : Fin B.w → Wire n) (S : ℕ → Wire n)
    (β : BitAssignment n) (hP : B.Placed A S) (k m : ℕ) (hkm : k < m) (hm : m ≤ B.nSlots) :
    B.fill A S β m (S k) = B.slotVal k (addrNum A β) := by
  rw [fill_slot B A S β hP k (by omega) m hm, if_pos hkm]

theorem fill_slot_ge {n : ℕ} (B : ClassBank) (A : Fin B.w → Wire n) (S : ℕ → Wire n)
    (β : BitAssignment n) (hP : B.Placed A S) (k : ℕ) (hk : k < B.nSlots) (m : ℕ) (hkm : m ≤ k) :
    B.fill A S β m (S k) = β (S k) := by
  rw [fill_slot B A S β hP k hk m (by omega), if_neg (by omega)]

theorem fill_addr {n : ℕ} (B : ClassBank) (A : Fin B.w → Wire n) (S : ℕ → Wire n)
    (β : BitAssignment n) (hP : B.Placed A S) (i : Fin B.w) (m : ℕ) (hm : m ≤ B.nSlots) :
    B.fill A S β m (A i) = β (A i) :=
  fill_off B A S β (A i) m fun k hk ↦ (hP.disj i k (by omega)).symm

theorem fill_update {n : ℕ} (B : ClassBank) (A : Fin B.w → Wire n) (S : ℕ → Wire n)
    (β : BitAssignment n) (q : Wire n) (b : ZMod 2) (hq : ∀ k, k < B.nSlots → S k ≠ q)
    (hqA : ∀ i, A i ≠ q) :
    ∀ m, m ≤ B.nSlots → B.fill A S (Function.update β q b) m = Function.update (B.fill A S β m) q b
  | 0, _ => rfl
  | m + 1, hm => by
      have hx : addrNum A (Function.update β q b) = addrNum A β :=
        topVal_congr A (fun i ↦ Function.update_of_ne (hqA i) _ _) _
      rw [fill_succ, fill_succ, hx, fill_update B A S β q b hq hqA m (by omega),
        Function.update_comm (hq m (by omega)).symm]

/-! ### Context operators -/

/-- Context operator `φ β • |G β⟩` on `Q`. -/
noncomputable def ctxOp {n : ℕ} (Q : BitAssignment n → Prop) (φ : BitAssignment n → ℂ)
    (G : BitAssignment n → BitAssignment n) : Operator (2 ^ n) :=
  ketMapOp Q fun β ↦ φ β • XMeasCircuit.ket (G β)

theorem ctx_mul {n : ℕ} (Q : BitAssignment n → Prop) (φ : BitAssignment n → ℂ)
    (G₀ G₁ : BitAssignment n → BitAssignment n) (U : Operator (2 ^ n))
    (h : ∀ β, Q β → U.mulVec (XMeasCircuit.ket (G₀ β)) = XMeasCircuit.ket (G₁ β)) :
    U * ctxOp Q φ G₀ = ctxOp Q φ G₁ := by
  unfold ctxOp
  rw [mul_ketMapOp]
  exact ketMapOp_congr fun β hβ ↦ by rw [Matrix.mulVec_smul, h β hβ]

theorem ctx_circuit {Var : Type} [Fintype Var] [DecidableEq Var] {n : ℕ}
    (Q : BitAssignment n → Prop) (φ : BitAssignment n → ℂ)
    (G₀ G₁ : BitAssignment n → BitAssignment n) (c : Circuit n)
    (h : ∀ β, Q β → c.eval.1.mulVec (XMeasCircuit.ket (G₀ β)) = XMeasCircuit.ket (G₁ β)) :
    SubspaceStepU (Var := Var) (ctxOp Q φ G₀) (ctxOp Q φ G₁) (.circuit c) :=
  Select.Prefix.SubspaceStepU.of_circuit c (ctx_mul Q φ G₀ G₁ _ h)

theorem ctx_and {Var : Type} [Fintype Var] [DecidableEq Var] {n : ℕ}
    (Q : BitAssignment n → Prop) (φ : BitAssignment n → ℂ)
    (G₀ G₁ : BitAssignment n → BitAssignment n) (c₁ c₂ anc : Wire n)
    (h₁₂ : c₁ ≠ c₂) (h₁a : c₁ ≠ anc) (h₂a : c₂ ≠ anc)
    (h0 : ∀ β, Q β → G₀ β anc = 0)
    (h : ∀ β, Q β → Function.update (G₀ β) anc (G₀ β anc + G₀ β c₁ * G₀ β c₂) = G₁ β) :
    SubspaceStepU (Var := Var) (ctxOp Q φ G₀) (ctxOp Q φ G₁)
      (.circuit (Circuit.andCompute c₁ c₂ anc h₁a h₂a)) :=
  Select.Prefix.SubspaceStepU.congr rfl
    (ctx_mul Q φ G₀ G₁ _ fun β hβ ↦ by rw [ket_TOFF, h β hβ])
    (Select.Prefix.SubspaceStepU.of_andCompute c₁ c₂ anc h₁₂ h₁a h₂a
      (ctx_mul Q φ G₀ G₀ _ fun β hβ ↦ by
        rw [XMeasCircuit.ket_projector_zero, if_pos (h0 β hβ)]))

theorem ctx_unload {Var : Type} [Fintype Var] [DecidableEq Var] {n : ℕ} (v : Var)
    (Q : BitAssignment n → Prop) (φ : BitAssignment n → ℂ)
    (G₀ G₁ : BitAssignment n → BitAssignment n) (q : Wire n)
    (f : BitAssignment n → ZMod 2) (hf : ∀ β b, f (Function.update β q b) = f β)
    (cFix : Circuit n) (hcFix : cFix.eval = XMeasCircuit.phaseFlipUnitary f)
    (h0 : ∀ β, Q β → G₁ β q = 0)
    (h : ∀ β, Q β → Function.update (G₁ β) q (G₁ β q + f (G₁ β)) = G₀ β) :
    SubspaceStepU (Var := Var) (ctxOp Q φ G₀) (ctxOp Q φ G₁)
      (XMeasCircuit.xMeasUnloadWireDyn v q (.circuit cFix)) :=
  Select.Prefix.SubspaceStepU.congr
    (ctx_mul Q φ G₁ G₀ _ fun β hβ ↦ by rw [XMeasCircuit.xorWireUnitary_mulVec_ket, h β hβ]) rfl
    (Select.Prefix.SubspaceStepU.xMeasUnload_circuit v q f hf cFix hcFix
      (ctx_mul Q φ G₁ G₁ _ fun β hβ ↦ by
        rw [XMeasCircuit.ket_cleanFinsetProj, if_pos]
        intro w hw
        rw [Finset.mem_singleton.1 hw]
        exact h0 β hβ))

/-! ### Gate effects on basis states -/

theorem cnot2_ket {n : ℕ} (a b q : Wire n) (ha : a ≠ q) (hb : b ≠ q) (F : BitAssignment n) :
    (Circuit.CNOT a q ha ;;ᶜ Circuit.CNOT b q hb).eval.1.mulVec (XMeasCircuit.ket F) =
      XMeasCircuit.ket (Function.update F q (F q + F a + F b)) := by
  rw [eval_seq_mulVec, ket_CNOT, ket_CNOT, Function.update_self, Function.update_of_ne hb,
    Function.update_idem]

theorem xorSlotsC_ket {n : ℕ} (S : ℕ → Wire n) (k : ℕ) :
    ∀ (l : List ℕ) (F : BitAssignment n), (∀ s ∈ l, S s ≠ S k) →
      (xorSlotsC S k l).eval.1.mulVec (XMeasCircuit.ket F) =
        XMeasCircuit.ket (Function.update F (S k) (F (S k) + (l.map fun s ↦ F (S s)).sum))
  | [], F, _ => by
      rw [xorSlotsC, Circuit.eval_identity, Submonoid.coe_one, Matrix.one_mulVec]
      simp
  | s :: l, F, h => by
      have hs : S s ≠ S k := h s (by simp)
      rw [xorSlotsC, eval_seq_mulVec, dif_pos hs, ket_CNOT,
        xorSlotsC_ket S k l _ (fun s' hs' ↦ h s' (by simp [hs']))]
      congr 1
      have hm : (l.map fun s' ↦ Function.update F (S k) (F (S k) + F (S s)) (S s')) =
          l.map fun s' ↦ F (S s') :=
        List.map_congr_left fun s' hs' ↦ Function.update_of_ne (h s' (by simp [hs'])) _ _
      rw [hm, Function.update_self, Function.update_idem, List.map_cons, List.sum_cons, add_assoc]

/-! ### Guards -/

theorem guard_of {n : ℕ} (B : ClassBank) (A : Fin B.w → Wire n) (S : ℕ → Wire n)
    (hP : B.Placed A S) (p d r : ℕ) (hd : d < B.w) (hpr : p < r) (hr : r + 2 ≤ B.nSlots) :
    splitGuard A S p r ⟨d, hd⟩ := by
  unfold splitGuard
  refine ⟨(hP.disj _ p (by omega)).symm, fun h ↦ ?_, hP.disj _ r (by omega), fun h ↦ ?_,
    fun h ↦ ?_⟩
  · have := hP.inj _ _ (by omega) (by omega) h; omega
  · have := hP.inj _ _ (by omega) (by omega) h; omega
  · have := hP.inj _ _ (by omega) (by omega) h; omega

/-! ### Split steps -/

theorem and_eq {n : ℕ} (B : ClassBank) (A : Fin B.w → Wire n) (S : ℕ → Wire n)
    (hP : B.Placed A S) (γ : BitAssignment n) (hγ : B.clean S γ) (p d j r : ℕ) (hpr : p < r)
    (hd : d < B.w) (hlp : B.lab.getD p [] = [(d, j)])
    (hlr : B.lab.getD r [] = [(d + 1, 2 * j + 1)]) (hr : r < B.nSlots) :
    Function.update (B.fill A S γ r) (S r)
        (B.fill A S γ r (S r) + B.fill A S γ r (S p) * B.fill A S γ r (A ⟨d, hd⟩)) =
      B.fill A S γ (r + 1) := by
  show _ = Function.update (B.fill A S γ r) (S r) (B.slotVal r (addrNum A γ))
  congr 1
  rw [fill_slot_ge B A S γ hP r hr r le_rfl, hγ r hr, fill_slot_lt B A S γ hP p r hpr hr.le,
    fill_addr B A S γ hP _ r hr.le, zero_add, slotVal_single B r _ _ hlr,
    slotVal_single B p _ _ hlp, ivBit_child_one A γ d j hd]

theorem cnot_eq {n : ℕ} (B : ClassBank) (A : Fin B.w → Wire n) (S : ℕ → Wire n)
    (hP : B.Placed A S) (γ : BitAssignment n) (hγ : B.clean S γ) (p d j r : ℕ) (hpr : p < r)
    (hd : d < B.w) (hlp : B.lab.getD p [] = [(d, j)])
    (hlr : B.lab.getD r [] = [(d + 1, 2 * j + 1)])
    (hlr1 : B.lab.getD (r + 1) [] = [(d + 1, 2 * j)]) (hr : r + 2 ≤ B.nSlots) :
    Function.update (B.fill A S γ (r + 1)) (S (r + 1))
        (B.fill A S γ (r + 1) (S (r + 1)) + B.fill A S γ (r + 1) (S p) +
          B.fill A S γ (r + 1) (S r)) =
      B.fill A S γ (r + 2) := by
  show _ = Function.update (B.fill A S γ (r + 1)) (S (r + 1)) (B.slotVal (r + 1) (addrNum A γ))
  congr 1
  rw [fill_slot_ge B A S γ hP (r + 1) (by omega) (r + 1) le_rfl, hγ (r + 1) (by omega),
    fill_slot_lt B A S γ hP p (r + 1) (by omega) (by omega),
    fill_slot_lt B A S γ hP r (r + 1) (by omega) (by omega), zero_add,
    slotVal_single B (r + 1) _ _ hlr1, slotVal_single B p _ _ hlp, slotVal_single B r _ _ hlr,
    ivBit_child_zero A γ d j hd]

theorem uncnot_eq {n : ℕ} (B : ClassBank) (A : Fin B.w → Wire n) (S : ℕ → Wire n)
    (hP : B.Placed A S) (γ : BitAssignment n) (hγ : B.clean S γ) (p d j r : ℕ) (hpr : p < r)
    (hd : d < B.w) (hlp : B.lab.getD p [] = [(d, j)])
    (hlr : B.lab.getD r [] = [(d + 1, 2 * j + 1)])
    (hlr1 : B.lab.getD (r + 1) [] = [(d + 1, 2 * j)]) (hr : r + 2 ≤ B.nSlots) :
    Function.update (B.fill A S γ (r + 2)) (S (r + 1))
        (B.fill A S γ (r + 2) (S (r + 1)) + B.fill A S γ (r + 2) (S r) +
          B.fill A S γ (r + 2) (S p)) =
      B.fill A S γ (r + 1) := by
  have hv : B.fill A S γ (r + 2) (S (r + 1)) + B.fill A S γ (r + 2) (S r) +
      B.fill A S γ (r + 2) (S p) = 0 := by
    rw [fill_slot_lt B A S γ hP (r + 1) (r + 2) (by omega) hr,
      fill_slot_lt B A S γ hP r (r + 2) (by omega) hr,
      fill_slot_lt B A S γ hP p (r + 2) (by omega) hr,
      slotVal_single B (r + 1) _ _ hlr1, slotVal_single B p _ _ hlp, slotVal_single B r _ _ hlr,
      ivBit_child_zero A γ d j hd, ivBit_child_one A γ d j hd]
    generalize ivBit B.w (addrNum A γ) (d, j) = P
    generalize γ (A ⟨d, hd⟩) = b
    rcases zmod2_cases P with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;> decide
  rw [hv, show r + 2 = r + 1 + 1 from rfl, fill_succ B A S γ (r + 1), Function.update_idem,
    Function.update_eq_self_iff, fill_slot_ge B A S γ hP (r + 1) (by omega) (r + 1) le_rfl,
    hγ (r + 1) (by omega)]

theorem split_ctx {Var : Type} [Fintype Var] [DecidableEq Var] {n : ℕ} (B : ClassBank)
    (A : Fin B.w → Wire n) (S : ℕ → Wire n) (hP : B.Placed A S)
    (Q : BitAssignment n → Prop) (φ : BitAssignment n → ℂ) (g : BitAssignment n → BitAssignment n)
    (hg : ∀ β, Q β → B.clean S (g β)) (p d j r : ℕ) (hpr : p < r) (hd : d < B.w)
    (hlp : B.lab.getD p [] = [(d, j)]) (hlr : B.lab.getD r [] = [(d + 1, 2 * j + 1)])
    (hlr1 : B.lab.getD (r + 1) [] = [(d + 1, 2 * j)]) (hr : r + 2 ≤ B.nSlots) :
    SubspaceStepU (Var := Var) (ctxOp Q φ fun β ↦ B.fill A S (g β) r)
      (ctxOp Q φ fun β ↦ B.fill A S (g β) (r + 2)) (splitDyn A S p d r) := by
  have hgd := guard_of B A S hP p d r hd hpr hr
  rw [splitDyn, dif_pos hd, dif_pos hgd]
  refine Select.Prefix.SubspaceStepU.seq
    (ctx_and Q φ (fun β ↦ B.fill A S (g β) r) (fun β ↦ B.fill A S (g β) (r + 1)) (S p)
      (A ⟨d, hd⟩) (S r) hgd.1 _ _ (fun β hβ ↦ ?_) (fun β hβ ↦ ?_))
    (ctx_circuit Q φ (fun β ↦ B.fill A S (g β) (r + 1)) (fun β ↦ B.fill A S (g β) (r + 2)) _
      fun β hβ ↦ ?_)
  · exact (fill_slot_ge B A S (g β) hP r (by omega) r le_rfl).trans (hg β hβ r (by omega))
  · exact and_eq B A S hP (g β) (hg β hβ) p d j r hpr hd hlp hlr (by omega)
  · rw [cnot2_ket]
    exact congrArg _ (cnot_eq B A S hP (g β) (hg β hβ) p d j r hpr hd hlp hlr hlr1 hr)

theorem unsplit_ctx {Var : Type} [Fintype Var] [DecidableEq Var] {n : ℕ} (v : Var)
    (B : ClassBank) (A : Fin B.w → Wire n) (S : ℕ → Wire n) (hP : B.Placed A S)
    (Q : BitAssignment n → Prop) (φ : BitAssignment n → ℂ) (g : BitAssignment n → BitAssignment n)
    (hg : ∀ β, Q β → B.clean S (g β)) (p d j r : ℕ) (hpr : p < r) (hd : d < B.w)
    (hlp : B.lab.getD p [] = [(d, j)]) (hlr : B.lab.getD r [] = [(d + 1, 2 * j + 1)])
    (hlr1 : B.lab.getD (r + 1) [] = [(d + 1, 2 * j)]) (hr : r + 2 ≤ B.nSlots) :
    SubspaceStepU (Var := Var) (ctxOp Q φ fun β ↦ B.fill A S (g β) (r + 2))
      (ctxOp Q φ fun β ↦ B.fill A S (g β) r) (unsplitDyn v A S p d r) := by
  have hgd := guard_of B A S hP p d r hd hpr hr
  rw [unsplitDyn, dif_pos hd, dif_pos hgd]
  have hf : ∀ (γ : BitAssignment n) (b : ZMod 2),
      (fun γ : BitAssignment n ↦ γ (S p) * γ (A ⟨d, hd⟩)) (Function.update γ (S r) b) =
        (fun γ : BitAssignment n ↦ γ (S p) * γ (A ⟨d, hd⟩)) γ := fun γ b ↦ by
    simp only [Function.update_of_ne hgd.2.1, Function.update_of_ne hgd.2.2.1]
  refine Select.Prefix.SubspaceStepU.seq
    (ctx_circuit Q φ (fun β ↦ B.fill A S (g β) (r + 2)) (fun β ↦ B.fill A S (g β) (r + 1)) _
      fun β hβ ↦ ?_)
    (ctx_unload v Q φ (fun β ↦ B.fill A S (g β) (r + 1)) (fun β ↦ B.fill A S (g β) r) (S r)
      (fun γ : BitAssignment n ↦ γ (S p) * γ (A ⟨d, hd⟩)) hf _
      (czCircuit_eval_eq_phaseFlip _ _ _) (fun β hβ ↦ ?_) (fun β hβ ↦ ?_))
  · beta_reduce
    rw [cnot2_ket]
    exact congrArg _ (uncnot_eq B A S hP (g β) (hg β hβ) p d j r hpr hd hlp hlr hlr1 hr)
  · exact (fill_slot_ge B A S (g β) hP r (by omega) r le_rfl).trans (hg β hβ r (by omega))
  · exact and_eq B A S hP (g β) (hg β hβ) p d j r hpr hd hlp hlr (by omega)

theorem splitsEnc_ctx {Var : Type} [Fintype Var] [DecidableEq Var] {n : ℕ} (B : ClassBank)
    (A : Fin B.w → Wire n) (S : ℕ → Wire n) (hP : B.Placed A S)
    (Q : BitAssignment n → Prop) (φ : BitAssignment n → ℂ) (g : BitAssignment n → BitAssignment n)
    (hg : ∀ β, Q β → B.clean S (g β)) :
    ∀ (l : List (ℕ × ℕ × ℕ)) (r : ℕ), B.splitsOk r l = true → r + 2 * l.length ≤ B.nSlots →
      SubspaceStepU (Var := Var) (ctxOp Q φ fun β ↦ B.fill A S (g β) r)
        (ctxOp Q φ fun β ↦ B.fill A S (g β) (r + 2 * l.length)) (splitsEnc A S r l)
  | [], r, _, _ => Select.Prefix.SubspaceStepU.identity _
  | (p, d, j) :: t, r, hok, hr => by
      simp only [splitsOk, Bool.and_eq_true, decide_eq_true_eq] at hok
      obtain ⟨⟨⟨⟨⟨hpr, hd⟩, hlp⟩, hlr⟩, hlr1⟩, hrest⟩ := hok
      have hlen : r + 2 * ((p, d, j) :: t).length = r + 2 + 2 * t.length := by
        rw [List.length_cons]; omega
      rw [hlen] at hr ⊢
      rw [splitsEnc]
      exact (split_ctx B A S hP Q φ g hg p d j r hpr hd hlp hlr hlr1 (by omega)).seq
        (splitsEnc_ctx B A S hP Q φ g hg t (r + 2) hrest hr)

theorem splitsDec_ctx {Var : Type} [Fintype Var] [DecidableEq Var] {n : ℕ} (v : Var)
    (B : ClassBank) (A : Fin B.w → Wire n) (S : ℕ → Wire n) (hP : B.Placed A S)
    (Q : BitAssignment n → Prop) (φ : BitAssignment n → ℂ) (g : BitAssignment n → BitAssignment n)
    (hg : ∀ β, Q β → B.clean S (g β)) :
    ∀ (l : List (ℕ × ℕ × ℕ)) (r : ℕ), B.splitsOk r l = true → r + 2 * l.length ≤ B.nSlots →
      SubspaceStepU (Var := Var) (ctxOp Q φ fun β ↦ B.fill A S (g β) (r + 2 * l.length))
        (ctxOp Q φ fun β ↦ B.fill A S (g β) r) (splitsDec v A S r l)
  | [], r, _, _ => Select.Prefix.SubspaceStepU.identity _
  | (p, d, j) :: t, r, hok, hr => by
      simp only [splitsOk, Bool.and_eq_true, decide_eq_true_eq] at hok
      obtain ⟨⟨⟨⟨⟨hpr, hd⟩, hlp⟩, hlr⟩, hlr1⟩, hrest⟩ := hok
      have hlen : r + 2 * ((p, d, j) :: t).length = r + 2 + 2 * t.length := by
        rw [List.length_cons]; omega
      rw [hlen] at hr ⊢
      rw [splitsDec]
      exact (splitsDec_ctx v B A S hP Q φ g hg t (r + 2) hrest hr).seq
        (unsplit_ctx v B A S hP Q φ g hg p d j r hpr hd hlp hlr hlr1 (by omega))

/-! ### Aggregates -/

theorem xsEnc_ket {n : ℕ} (B : ClassBank) (A : Fin B.w → Wire n) (S : ℕ → Wire n)
    (hP : B.Placed A S) (γ : BitAssignment n) (hγ : B.clean S γ) :
    ∀ (ls : List (List ℕ)) (k : ℕ), B.xsOk k ls = true → k + ls.length ≤ B.nSlots →
      (xsEncC S k ls).eval.1.mulVec (XMeasCircuit.ket (B.fill A S γ k)) =
        XMeasCircuit.ket (B.fill A S γ (k + ls.length))
  | [], k, _, _ => by
      rw [xsEncC, Circuit.eval_identity, Submonoid.coe_one, Matrix.one_mulVec]; rfl
  | l :: ls, k, hok, hk => by
      simp only [xsOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hok
      obtain ⟨⟨hlt, hlab⟩, hrest⟩ := hok
      rw [List.length_cons] at hk
      have hk' : k < B.nSlots := by omega
      have hne : ∀ s ∈ l, S s ≠ S k := fun s hs h ↦ by
        have := hlt s hs
        have := hP.inj _ _ (by omega) hk' h
        omega
      have e : Function.update (B.fill A S γ k) (S k)
          (B.fill A S γ k (S k) + (l.map fun s ↦ B.fill A S γ k (S s)).sum) =
          B.fill A S γ (k + 1) := by
        show _ = Function.update (B.fill A S γ k) (S k) (B.slotVal k (addrNum A γ))
        congr 1
        rw [fill_slot_ge B A S γ hP k hk' k le_rfl, hγ k hk', zero_add, slotVal_agg B k _ l hlab]
        exact congrArg List.sum
          (List.map_congr_left fun s hs ↦ fill_slot_lt B A S γ hP s k (hlt s hs) hk'.le)
      rw [xsEncC, eval_seq_mulVec, xorSlotsC_ket S k l _ hne, e,
        xsEnc_ket B A S hP γ hγ ls (k + 1) hrest (by omega), List.length_cons,
        show k + 1 + ls.length = k + (ls.length + 1) by omega]

theorem xsDec_ket {n : ℕ} (B : ClassBank) (A : Fin B.w → Wire n) (S : ℕ → Wire n)
    (hP : B.Placed A S) (γ : BitAssignment n) (hγ : B.clean S γ) :
    ∀ (ls : List (List ℕ)) (k : ℕ), B.xsOk k ls = true → k + ls.length ≤ B.nSlots →
      (xsDecC S k ls).eval.1.mulVec (XMeasCircuit.ket (B.fill A S γ (k + ls.length))) =
        XMeasCircuit.ket (B.fill A S γ k)
  | [], k, _, _ => by
      rw [xsDecC, Circuit.eval_identity, Submonoid.coe_one, Matrix.one_mulVec]; rfl
  | l :: ls, k, hok, hk => by
      simp only [xsOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hok
      obtain ⟨⟨hlt, hlab⟩, hrest⟩ := hok
      rw [List.length_cons] at hk ⊢
      have hk' : k < B.nSlots := by omega
      have hne : ∀ s ∈ l, S s ≠ S k := fun s hs h ↦ by
        have := hlt s hs
        have := hP.inj _ _ (by omega) hk' h
        omega
      have hv : B.fill A S γ (k + 1) (S k) + (l.map fun s ↦ B.fill A S γ (k + 1) (S s)).sum =
          0 := by
        rw [fill_slot_lt B A S γ hP k (k + 1) (Nat.lt_succ_self k) (by omega),
          show (l.map fun s ↦ B.fill A S γ (k + 1) (S s)) =
            l.map fun s ↦ B.slotVal s (addrNum A γ) from
            List.map_congr_left fun s hs ↦
              fill_slot_lt B A S γ hP s (k + 1) (by have := hlt s hs; omega) (by omega),
          ← slotVal_agg B k _ l hlab]
        exact zmod2_add_self _
      rw [xsDecC, eval_seq_mulVec, show k + (ls.length + 1) = k + 1 + ls.length by omega,
        xsDec_ket B A S hP γ hγ ls (k + 1) hrest (by omega), xorSlotsC_ket S k l _ hne, hv,
        fill_succ B A S γ k, Function.update_idem]
      congr 1
      rw [Function.update_eq_self_iff, fill_slot_ge B A S γ hP k hk' k le_rfl, hγ k hk']

/-! ### Root halves -/

theorem root_ket {n : ℕ} (B : ClassBank) (A : Fin B.w → Wire n) (S : ℕ → Wire n)
    (hB : B.ok = true) (hP : B.Placed A S) (γ : BitAssignment n) (hγ : B.clean S γ) :
    (bankRootC A S).eval.1.mulVec (XMeasCircuit.ket γ) = XMeasCircuit.ket (B.fill A S γ 2) := by
  have hok := hB
  simp only [ok, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨⟨hw, h0⟩, h1⟩, -⟩, -⟩, -⟩ := hok
  have h2 : 2 ≤ B.nSlots := by unfold nSlots nTree; omega
  have hA1 : A ⟨0, hw⟩ ≠ S 1 := hP.disj _ 1 (by omega)
  have hA0 : A ⟨0, hw⟩ ≠ S 0 := hP.disj _ 0 (by omega)
  have h10 : S 1 ≠ S 0 := fun h ↦ absurd (hP.inj 1 0 (by omega) (by omega) h) (by omega)
  rw [bankRootC, dif_pos hw, dif_pos ⟨hA1, hA0⟩]
  simp only [eval_seq_mulVec, ket_CNOT, XMeasCircuit.ket_X]
  congr 1
  rw [Function.update_self, Function.update_idem, Function.update_of_ne h10.symm,
    Function.update_of_ne hA1, hγ 0 (by omega), hγ 1 (by omega), Function.update_comm h10]
  show _ = Function.update (Function.update γ (S 0) (B.slotVal 0 (addrNum A γ))) (S 1)
    (B.slotVal 1 (addrNum A γ))
  rw [slotVal_single B 0 _ _ h0, slotVal_single B 1 _ _ h1, ivBit_addr A γ 1 0 (by omega),
    ivBit_addr A γ 1 1 (by omega), topVal_one A γ hw, zmod2_ite_val_zero, zmod2_ite_val_one,
    zero_add]

theorem rootUn_ket {n : ℕ} (B : ClassBank) (A : Fin B.w → Wire n) (S : ℕ → Wire n)
    (hB : B.ok = true) (hP : B.Placed A S) (γ : BitAssignment n) (hγ : B.clean S γ) :
    (bankRootUnC A S).eval.1.mulVec (XMeasCircuit.ket (B.fill A S γ 2)) = XMeasCircuit.ket γ := by
  have hok := hB
  simp only [ok, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨⟨hw, h0⟩, h1⟩, -⟩, -⟩, -⟩ := hok
  have h2 : 2 ≤ B.nSlots := by unfold nSlots nTree; omega
  have hA1 : A ⟨0, hw⟩ ≠ S 1 := hP.disj _ 1 (by omega)
  have hA0 : A ⟨0, hw⟩ ≠ S 0 := hP.disj _ 0 (by omega)
  have h10 : S 1 ≠ S 0 := fun h ↦ absurd (hP.inj 1 0 (by omega) (by omega) h) (by omega)
  rw [bankRootUnC, dif_pos hw, dif_pos ⟨hA1, hA0⟩]
  simp only [eval_seq_mulVec, ket_CNOT, XMeasCircuit.ket_X, Function.update_self,
    Function.update_idem, Function.update_of_ne hA0, Function.update_of_ne h10]
  congr 1
  have hv0 : B.fill A S γ 2 (S 0) = γ (A ⟨0, hw⟩) + 1 := by
    rw [fill_slot_lt B A S γ hP 0 2 (by omega) h2, slotVal_single B 0 _ _ h0,
      ivBit_addr A γ 1 0 (by omega), topVal_one A γ hw, zmod2_ite_val_zero]
  have hv1 : B.fill A S γ 2 (S 1) = γ (A ⟨0, hw⟩) := by
    rw [fill_slot_lt B A S γ hP 1 2 (by omega) h2, slotVal_single B 1 _ _ h1,
      ivBit_addr A γ 1 1 (by omega), topVal_one A γ hw, zmod2_ite_val_one]
  have hva : B.fill A S γ 2 (A ⟨0, hw⟩) = γ (A ⟨0, hw⟩) := fill_addr B A S γ hP _ 2 h2
  rw [hv0, hv1, hva, zmod2_add_self,
    show γ (A ⟨0, hw⟩) + 1 + 1 + γ (A ⟨0, hw⟩) = 0 by
      generalize γ (A ⟨0, hw⟩) = a; rcases zmod2_cases a with rfl | rfl <;> decide]
  funext q
  by_cases hq1 : q = S 1
  · rw [hq1, Function.update_self, hγ 1 (by omega)]
  rw [Function.update_of_ne hq1]
  by_cases hq0 : q = S 0
  · rw [hq0, Function.update_self, hγ 0 (by omega)]
  rw [Function.update_of_ne hq0]
  refine fill_off B A S γ q 2 fun k hk h ↦ ?_
  rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
  · exact hq0 h.symm
  · exact hq1 h.symm

/-! ### Counts -/

theorem count_root_T {n w : ℕ} (A : Fin w → Wire n) (S : ℕ → Wire n) :
    (bankRootC A S).count .T = 0 ∧ (bankRootC A S).count .TOFF = 0 := by
  unfold bankRootC; split_ifs <;> simp

theorem count_rootUn_T {n w : ℕ} (A : Fin w → Wire n) (S : ℕ → Wire n) :
    (bankRootUnC A S).count .T = 0 ∧ (bankRootUnC A S).count .TOFF = 0 := by
  unfold bankRootUnC; split_ifs <;> simp

theorem count_xorSlotsC {n : ℕ} (S : ℕ → Wire n) (k : ℕ) :
    ∀ l, (xorSlotsC S k l).count .T = 0 ∧ (xorSlotsC S k l).count .TOFF = 0
  | [] => by simp [xorSlotsC]
  | s :: l => by
      have ih := count_xorSlotsC S k l
      unfold xorSlotsC; split_ifs <;> simp [ih.1, ih.2]

theorem count_xsEncC {n : ℕ} (S : ℕ → Wire n) :
    ∀ k ls, (xsEncC S k ls).count .T = 0 ∧ (xsEncC S k ls).count .TOFF = 0
  | _, [] => by simp [xsEncC]
  | k, l :: ls => by
      have ih := count_xsEncC S (k + 1) ls
      have hx := count_xorSlotsC S k l
      simp [xsEncC, ih.1, ih.2, hx.1, hx.2]

theorem count_xsDecC {n : ℕ} (S : ℕ → Wire n) :
    ∀ k ls, (xsDecC S k ls).count .T = 0 ∧ (xsDecC S k ls).count .TOFF = 0
  | _, [] => by simp [xsDecC]
  | k, l :: ls => by
      have ih := count_xsDecC S (k + 1) ls
      have hx := count_xorSlotsC S k l
      simp [xsDecC, ih.1, ih.2, hx.1, hx.2]

theorem count_splitDyn_toff {Var : Type} {n w : ℕ} (A : Fin w → Wire n) (S : ℕ → Wire n)
    (p d r : ℕ) : (splitDyn (Var := Var) A S p d r).count .TOFF = 0 := by
  unfold splitDyn; split_ifs <;> simp

theorem count_unsplitDyn {Var : Type} {n w : ℕ} (v : Var) (A : Fin w → Wire n)
    (S : ℕ → Wire n) (p d r : ℕ) :
    (unsplitDyn v A S p d r).count .T = 0 ∧ (unsplitDyn v A S p d r).count .TOFF = 0 := by
  unfold unsplitDyn; split_ifs <;> simp

theorem count_splitsEnc_toff {Var : Type} {n w : ℕ} (A : Fin w → Wire n) (S : ℕ → Wire n) :
    ∀ r l, (splitsEnc (Var := Var) A S r l).count .TOFF = 0
  | _, [] => by simp [splitsEnc]
  | r, (p, d, j) :: t => by
      have ih := count_splitsEnc_toff (Var := Var) A S (r + 2) t
      simp [splitsEnc, ih, count_splitDyn_toff]

theorem count_splitsDec {Var : Type} {n w : ℕ} (v : Var) (A : Fin w → Wire n)
    (S : ℕ → Wire n) :
    ∀ r l, (splitsDec v A S r l).count .T = 0 ∧ (splitsDec v A S r l).count .TOFF = 0
  | _, [] => by simp [splitsDec]
  | r, (p, d, j) :: t => by
      have ih := count_splitsDec v A S (r + 2) t
      have hu := count_unsplitDyn v A S p d r
      simp [splitsDec, ih.1, ih.2, hu.1, hu.2]

theorem count_splitsEnc_t {Var : Type} {n : ℕ} (B : ClassBank) (A : Fin B.w → Wire n)
    (S : ℕ → Wire n) (hP : B.Placed A S) :
    ∀ (l : List (ℕ × ℕ × ℕ)) (r : ℕ), B.splitsOk r l = true → r + 2 * l.length ≤ B.nSlots →
      (splitsEnc (Var := Var) A S r l).count .T = 4 * l.length
  | [], r, _, _ => by simp [splitsEnc]
  | (p, d, j) :: t, r, hok, hr => by
      simp only [splitsOk, Bool.and_eq_true, decide_eq_true_eq] at hok
      obtain ⟨⟨⟨⟨⟨hpr, hd⟩, -⟩, -⟩, -⟩, hrest⟩ := hok
      rw [List.length_cons] at hr ⊢
      have ih := count_splitsEnc_t (Var := Var) B A S hP t (r + 2) hrest (by omega)
      have hgd := guard_of B A S hP p d r hd hpr (by omega)
      have hs : (splitDyn (Var := Var) A S p d r).count .T = 4 := by
        rw [splitDyn, dif_pos hd, dif_pos hgd]; simp
      simp only [splitsEnc, DynamicCircuit.count, ih, hs]
      omega

/-! ### Rails -/

theorem sum_range_ite (c : ℕ) (v : ZMod 2) : ∀ N,
    ((List.range N).map fun c' ↦ if c' = c then v else 0).sum = if c < N then v else 0
  | 0 => by simp
  | N + 1 => by
      rw [List.range_succ, List.map_append, List.sum_append, sum_range_ite c v N]
      by_cases h : c < N
      · rw [if_pos h, if_pos (show c < N + 1 by omega)]; simp [show N ≠ c by omega]
      · by_cases h' : c = N
        · subst h'; simp
        · rw [if_neg h, if_neg (show ¬ c < N + 1 by omega)]; simp [show N ≠ c by omega]

theorem chain_sum (w x c : ℕ) (cls : ℕ → ℕ) (hx : x < 2 ^ w) :
    ∀ (L : List (ℕ × ℕ × ℕ)) (a : ℕ), ivChain w a L = true →
      (∀ e ∈ L, ∀ y, y < 2 ^ (w - e.2.1) → cls (e.2.2 * 2 ^ (w - e.2.1) + y) = e.1) →
      (L.map fun e ↦ if e.1 = c then ivBit w x e.2 else 0).sum =
        if a ≤ x ∧ cls x = c then 1 else 0
  | [], a, h, _ => by
      simp only [ivChain, decide_eq_true_eq] at h
      rw [List.map_nil, List.sum_nil, if_neg (show ¬ (a ≤ x ∧ cls x = c) by omega)]
  | (c', d, j) :: t, a, h, hcls => by
      simp only [ivChain, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨hd, hj⟩, ht⟩ := h
      rw [List.map_cons, List.sum_cons,
        chain_sum w x c cls hx t _ ht (fun e he ↦ hcls e (List.mem_cons_of_mem _ he))]
      show (if c' = c then ivBit w x (d, j) else 0) + _ = _
      rw [ivBit_iff, hj]
      have hcx : a ≤ x → x < a + 2 ^ (w - d) → cls x = c' := fun h1 h2 ↦ by
        have := hcls (c', d, j) (by simp) (x - a) (show x - a < 2 ^ (w - d) by omega)
        simp only at this
        rwa [hj, Nat.add_sub_cancel' h1] at this
      generalize 2 ^ (w - d) = K at hcx ⊢
      by_cases h1 : a ≤ x ∧ x < a + K
      · have h2 := hcx h1.1 h1.2
        split_ifs <;> first | decide | (exfalso; omega)
      · split_ifs <;> first | decide | (exfalso; omega)

end ClassBank

/-! ## Generic bank theorems -/

namespace ClassBank

theorem count_encDyn_t {Var : Type} {n : ℕ} (B : ClassBank) (A : Fin B.w → Wire n)
    (S : ℕ → Wire n) (hB : B.ok = true) (hP : B.Placed A S) :
    (B.encDyn (Var := Var) A S).count .T = 4 * B.splits.length := by
  have hok := hB
  simp only [ok, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨⟨-, -⟩, -⟩, hs⟩, -⟩, -⟩ := hok
  have hr := count_root_T A S
  have hx := count_xsEncC S B.nTree B.xs
  have hsp := count_splitsEnc_t (Var := Var) B A S hP B.splits 2 hs
    (by unfold nSlots nTree; omega)
  simp only [encDyn, DynamicCircuit.count, hr.1, hx.1, hsp]
  omega

theorem count_encDyn_toff {Var : Type} {n : ℕ} (B : ClassBank) (A : Fin B.w → Wire n)
    (S : ℕ → Wire n) : (B.encDyn (Var := Var) A S).count .TOFF = 0 := by
  have hr := count_root_T A S
  have hx := count_xsEncC S B.nTree B.xs
  have hsp := count_splitsEnc_toff (Var := Var) A S 2 B.splits
  simp only [encDyn, DynamicCircuit.count, hr.2, hx.2, hsp]

theorem count_decDyn {Var : Type} {n : ℕ} (v : Var) (B : ClassBank) (A : Fin B.w → Wire n)
    (S : ℕ → Wire n) :
    (B.decDyn v A S).count .T = 0 ∧ (B.decDyn v A S).count .TOFF = 0 := by
  have hr := count_rootUn_T A S
  have hx := count_xsDecC S B.nTree B.xs
  have hsp := count_splitsDec v A S 2 B.splits
  simp only [decDyn, DynamicCircuit.count, hr.1, hr.2, hx.1, hx.2, hsp.1, hsp.2]
  constructor <;> trivial

/-- Compute step in context: any predicate `Q`, pre-map `g` with clean bank scratch, phase `φ`. -/
theorem encDyn_ctx {Var : Type} [Fintype Var] [DecidableEq Var] {n : ℕ} (B : ClassBank)
    (A : Fin B.w → Wire n) (S : ℕ → Wire n) (hB : B.ok = true) (hP : B.Placed A S)
    (Q : BitAssignment n → Prop) (g : BitAssignment n → BitAssignment n)
    (φ : BitAssignment n → ℂ) (hg : ∀ β, Q β → B.clean S (g β)) :
    SubspaceStepU (ketMapOp Q (fun β ↦ φ β • XMeasCircuit.ket (g β)))
      (ketMapOp Q (fun β ↦ φ β • XMeasCircuit.ket (B.out A S (g β))))
      (B.encDyn (Var := Var) A S) := by
  have hok := hB
  simp only [ok, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨⟨-, -⟩, -⟩, hs⟩, hx⟩, -⟩ := hok
  have hlen : 2 + 2 * B.splits.length = B.nTree := by unfold nTree; omega
  have hsl := splitsEnc_ctx (Var := Var) B A S hP Q φ g hg B.splits 2 hs
    (by unfold nSlots nTree; omega)
  rw [hlen] at hsl
  show SubspaceStepU (ctxOp Q φ g) (ctxOp Q φ fun β ↦ B.out A S (g β)) _
  exact Select.Prefix.SubspaceStepU.seq
    (ctx_circuit Q φ g (fun β ↦ B.fill A S (g β) 2) _ fun β hβ ↦
      root_ket B A S hB hP (g β) (hg β hβ))
    (Select.Prefix.SubspaceStepU.seq hsl
      (ctx_circuit Q φ (fun β ↦ B.fill A S (g β) B.nTree) (fun β ↦ B.out A S (g β)) _
        fun β hβ ↦ xsEnc_ket B A S hP (g β) (hg β hβ) B.xs B.nTree hx le_rfl))

/-- Measured erase step in context. -/
theorem decDyn_ctx {Var : Type} [Fintype Var] [DecidableEq Var] {n : ℕ} (v : Var) (B : ClassBank)
    (A : Fin B.w → Wire n) (S : ℕ → Wire n) (hB : B.ok = true) (hP : B.Placed A S)
    (Q : BitAssignment n → Prop) (g : BitAssignment n → BitAssignment n)
    (φ : BitAssignment n → ℂ) (hg : ∀ β, Q β → B.clean S (g β)) :
    SubspaceStepU (ketMapOp Q (fun β ↦ φ β • XMeasCircuit.ket (B.out A S (g β))))
      (ketMapOp Q (fun β ↦ φ β • XMeasCircuit.ket (g β)))
      (B.decDyn v A S) := by
  have hok := hB
  simp only [ok, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨⟨-, -⟩, -⟩, hs⟩, hx⟩, -⟩ := hok
  have hlen : 2 + 2 * B.splits.length = B.nTree := by unfold nTree; omega
  have hsl := splitsDec_ctx (Var := Var) v B A S hP Q φ g hg B.splits 2 hs
    (by unfold nSlots nTree; omega)
  rw [hlen] at hsl
  show SubspaceStepU (ctxOp Q φ fun β ↦ B.out A S (g β)) (ctxOp Q φ g) _
  exact Select.Prefix.SubspaceStepU.seq
    (ctx_circuit Q φ (fun β ↦ B.out A S (g β)) (fun β ↦ B.fill A S (g β) B.nTree) _
      fun β hβ ↦ xsDec_ket B A S hP (g β) (hg β hβ) B.xs B.nTree hx le_rfl)
    (Select.Prefix.SubspaceStepU.seq hsl
      (ctx_circuit Q φ (fun β ↦ B.fill A S (g β) 2) g _ fun β hβ ↦
        rootUn_ket B A S hB hP (g β) (hg β hβ)))

/-- Compute on every basis state with clean bank scratch and arbitrary spectators. -/
theorem encDyn_step {Var : Type} [Fintype Var] [DecidableEq Var] {n : ℕ} (B : ClassBank)
    (A : Fin B.w → Wire n) (S : ℕ → Wire n) (hB : B.ok = true) (hP : B.Placed A S) :
    SubspaceStepU (ketPredProj (B.clean S))
      (ketMapOp (B.clean S) (fun β ↦ XMeasCircuit.ket (B.out A S β)))
      (B.encDyn (Var := Var) A S) := by
  have h := encDyn_ctx (Var := Var) B A S hB hP (B.clean S) id (fun _ ↦ 1) fun _ h ↦ h
  refine Select.Prefix.SubspaceStepU.congr ?_ ?_ h
  · rw [← ketMapOp_eq_ketPredProj]
    exact ketMapOp_congr fun β _ ↦ one_smul _ _
  · exact ketMapOp_congr fun β _ ↦ one_smul _ _

/-- Erase returns every bank slot clean. -/
theorem decDyn_step {Var : Type} [Fintype Var] [DecidableEq Var] {n : ℕ} (v : Var) (B : ClassBank)
    (A : Fin B.w → Wire n) (S : ℕ → Wire n) (hB : B.ok = true) (hP : B.Placed A S) :
    SubspaceStepU (ketMapOp (B.clean S) (fun β ↦ XMeasCircuit.ket (B.out A S β)))
      (ketPredProj (B.clean S)) (B.decDyn v A S) := by
  have h := decDyn_ctx (Var := Var) v B A S hB hP (B.clean S) id (fun _ ↦ 1) fun _ h ↦ h
  refine Select.Prefix.SubspaceStepU.congr ?_ ?_ h
  · exact ketMapOp_congr fun β _ ↦ one_smul _ _
  · rw [← ketMapOp_eq_ketPredProj]
    exact ketMapOp_congr fun β _ ↦ one_smul _ _

/-- Linear lift: on a superposition of clean basis states (any spectator values and amplitudes)
the bank map acts termwise. -/
theorem out_lift {n : ℕ} (B : ClassBank) (A : Fin B.w → Wire n) (S : ℕ → Wire n)
    (F : Finset (BitAssignment n)) (a : BitAssignment n → ℂ) (hF : ∀ β ∈ F, B.clean S β) :
    (ketMapOp (B.clean S) (fun β ↦ XMeasCircuit.ket (B.out A S β))).mulVec
        (∑ β ∈ F, a β • XMeasCircuit.ket β) =
      ∑ β ∈ F, a β • XMeasCircuit.ket (B.out A S β) := by
  classical
  rw [Matrix.mulVec_sum]
  refine Finset.sum_congr rfl fun β hβ ↦ ?_
  rw [Matrix.mulVec_smul, ketMapOp_mulVec_ket, if_pos (hF β hβ)]

theorem out_slot {n : ℕ} (B : ClassBank) (A : Fin B.w → Wire n) (S : ℕ → Wire n)
    (hP : B.Placed A S) (β : BitAssignment n) (k : ℕ) (hk : k < B.nSlots) :
    B.out A S β (S k) = B.slotVal k (addrNum A β) := by
  exact fill_slot_lt B A S β hP k B.nSlots hk le_rfl

theorem out_off {n : ℕ} (B : ClassBank) (A : Fin B.w → Wire n) (S : ℕ → Wire n)
    (β : BitAssignment n) (q : Wire n) (hq : ∀ k, k < B.nSlots → S k ≠ q) :
    B.out A S β q = β q := by
  exact fill_off B A S β q B.nSlots hq

/-- Updating a wire off the bank and off the address commutes with the bank output. -/
theorem out_update {n : ℕ} (B : ClassBank) (A : Fin B.w → Wire n) (S : ℕ → Wire n)
    (β : BitAssignment n) (q : Wire n) (b : ZMod 2) (hq : ∀ k, k < B.nSlots → S k ≠ q)
    (hqA : ∀ i, A i ≠ q) :
    B.out A S (Function.update β q b) = Function.update (B.out A S β) q b := by
  exact fill_update B A S β q b hq hqA B.nSlots le_rfl

theorem addrNum_lt {n w : ℕ} (A : Fin w → Wire n) (β : BitAssignment n) : addrNum A β < 2 ^ w := by
  exact topVal_lt A β w

/-- Class rails on address values: rail `c` holds `[cls x = c]`. -/
theorem slotVal_rail (B : ClassBank) (cls : ℕ → ℕ) (hc : B.covers cls = true) (c : ℕ)
    (hcl : c < B.rails.length) (x : ℕ) (hx : x < 2 ^ B.w) :
    B.slotVal (B.rail c) x = if cls x = c then 1 else 0 := by
  simp only [covers, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hc
  obtain ⟨hch, hcls⟩ := hc
  have hs := chain_sum B.w x c cls hx B.railIvs 0 hch fun e he y hy ↦
    hcls e he y (List.mem_range.2 hy)
  simp only [Nat.zero_le, true_and] at hs
  have key : ∀ c', (((B.lab.getD (B.rail c') []).map fun iv ↦ (c', iv.1, iv.2)).map
      fun e : ℕ × ℕ × ℕ ↦ if e.1 = c then ivBit B.w x e.2 else 0).sum =
      if c' = c then B.slotVal (B.rail c) x else 0 := by
    intro c'
    by_cases h : c' = c
    · subst h; simp [slotVal, Function.comp_def]
    · simp [h, Function.comp_def]
  rw [railIvs, sum_map_flatMap] at hs
  simp only [key] at hs
  rw [sum_range_ite, if_pos hcl] at hs
  exact hs

/-- Class rails in the bank output. -/
theorem out_rail {n : ℕ} (B : ClassBank) (A : Fin B.w → Wire n) (S : ℕ → Wire n)
    (hB : B.ok = true) (hP : B.Placed A S) (cls : ℕ → ℕ) (hc : B.covers cls = true)
    (β : BitAssignment n) (c : ℕ) (hcl : c < B.rails.length) :
    B.out A S β (S (B.rail c)) = if cls (addrNum A β) = c then 1 else 0 := by
  have hok := hB
  simp only [ok, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hok
  obtain ⟨-, hrl⟩ := hok
  have hmem : B.rail c ∈ B.rails := by
    rw [rail, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hcl, Option.getD_some]
    exact List.getElem_mem hcl
  rw [out_slot B A S hP β _ (hrl _ hmem)]
  exact slotVal_rail B cls hc c hcl _ (addrNum_lt A β)

end ClassBank

end QC14.RouteA.Prep.Inner
