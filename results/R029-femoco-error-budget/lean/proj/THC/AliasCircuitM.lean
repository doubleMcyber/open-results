module

public import THC.AliasCircuit
public import THC.LookupKraus

/-!
# The alias PREPARE with select-swap load and measured unlookup (QC14, P4.1b)

`aliasPrepC` (`THC/AliasCircuit.lean`) with its two unary lookups (`8 · 2^s` T each) replaced by the
owner's measured lookups through `THC/LookupKraus.lean`:

1. `H` on the `g` garbage wires (`hPre b g g`), as in `aliasPrepC`.
2. Load: `lkMbl2Prog` (select-swap, split `lkSplit s w₁`, junk cleaned by measurement with split
   `s / 2`) over the `s` slot wires, word `w₁ = b + (b + (g − s))` (`Lay.tt1`: `index ⊕= alt x`,
   `D ⊕= ind x ⊕ alt x`, `Kreg ⊕= K x`).
3. to 5. The comparator, the `b` Toffolis `index ⊕= flag · D`, the comparator again, unchanged
   (`Lay.cmpW`, `Lay.tofW`), as a unitary `Circuit`.
6. Unload: `lkMbuProg` (measured unlookup, split `s / 2`) of the word `w₂ = b + (g − s)`
   (`Lay.tt2`: `D`, `Kreg`). Steps 3 to 5 leave `D` and `Kreg` unchanged, so the target holds the
   table value and `lkMbuProg_kraus` applies.

On clean scratch steps 2 to 6 act on basis kets exactly as `Lay.core` (`core_clean`), so the program
has a `LowerKraus` matrix that acts as the embedded `prepU b g (aliasF ind alt K)`
(`aliasPrepM_kraus`). The inverse PREPARE is steps 2 to 6 followed by step 1 (`aliasPrepMinv`): the
core is an involution on clean kets (`selectPauliUnitary` of an XOR table) and `hPre` is self-inverse.

The worker defines `aliasAncM` (scratch: `D`, `Kreg`, comparator wires as in `aliasAnc`, plus the
select-swap and unlookup ancillas `lkMbl2Prog` and `lkMbuProg` need), `aliasPrepM` and
`aliasPrepMinv`; the statements below are fixed.
-/

@[expose] public section

namespace QC14.AliasCircuitM

open QuantumComputation QuantumComputation.Specs Matrix Finset Operator
open QuantumComputation.Specs.ArcsinImpl
open QuantumComputation.Specs.SelectSwapImpl QuantumComputation.Specs.Mbl2Impl
open QC14 (blkA prepU aliasF)
open QC14.AliasCircuit QC14.LookupKraus
open scoped Matrix

variable {n : ℕ}

/-- Select-swap split for a `w`-bit word over `2^m` addresses (`2^k ≈ √(2^m / w)`). -/
def lkSplit (m w : ℕ) : ℕ := (m - Nat.log 2 w) / 2

/-- `T` of the measured alias PREPARE: load, unload, two comparators, `b` Toffolis. -/
def aliasTM (b g s : ℕ) : ℕ :=
  mbl2T s (b + (b + (g - s))) (lkSplit s (b + (b + (g - s)))) (s / 2) + ssT s 1 (s / 2) +
    (32 * (g - s + 1) + 16 * b)

/-- Work register shared by the load and the measured unload. -/
def amWork (s w : ℕ) : ℕ :=
  let k := lkSplit s w
  2 ^ k * w + (s - k) + 1 + (2 ^ (s / 2) * 1 + (s - s / 2) + 1)

theorem amUnloadWork_le (s w₁ : ℕ) :
    2 ^ (s / 2) * 1 + (s - s / 2) + 1 ≤ amWork s w₁ :=
  Nat.le_add_left _ (2 ^ (lkSplit s w₁) * w₁ + (s - lkSplit s w₁) + 1)

abbrev amParams (s w : ℕ) : LookupParams := ⟨2 ^ s, s, w⟩

noncomputable def amTable {s w : ℕ} (tab : Fin (2 ^ s) → BitAssignment w) :
    LookupTable (amParams s w) := fun x ↦ (basisBits w).symm (tab x)

abbrev amWord (b g s : ℕ) := b + (b + (g - s))

/-- Scratch wires of the measured alias PREPARE (worker-defined). -/
def aliasAncM (b g s : ℕ) : ℕ :=
  aliasAnc b g s + amWork s (amWord b g s)

/-- The measured PREPARE needs at least the scratch of `aliasPrepC`. -/
theorem aliasAnc_le_M (b g s : ℕ) : aliasAnc b g s ≤ aliasAncM b g s := by
  exact Nat.le_add_right _ _

abbrev amBase {b g s : ℕ} (a : QRegister (aliasAncM b g s) n) :=
  a.slice 0 (aliasAnc b g s) (by simpa using aliasAnc_le_M b g s)

abbrev amScratch {b g s : ℕ} (a : QRegister (aliasAncM b g s) n) :=
  a.slice (aliasAnc b g s) (amWork s (amWord b g s)) le_rfl

/-- Low target and high address, even when either register is empty. -/
def amReg {s w : ℕ} (W : SelectPauliImpl.Wires s w n) : QRegister (s + w) n where
  wires := ⟨fun i ↦ if h : i.val < w then W.sw ⟨i.val, h⟩ else W.xw ⟨i.val - w, by omega⟩,
    by
      intro i j hij
      by_cases hi : i.val < w <;> by_cases hj : j.val < w <;>
        simp only [hi, hj, ↓reduceDIte] at hij -- CHECK
      · exact Fin.ext (congrArg (fun a : Fin w ↦ a.val) (W.sw_inj hij))
      · exact (W.sx _ _ hij).elim
      · exact (W.sx _ _ hij.symm).elim
      · have h := congrArg Fin.val (W.xw_inj hij)
        dsimp only at h
        apply Fin.ext
        omega⟩

def amMiddle {N b g s : ℕ} (hs : s ≤ g) (pos : ℕ → Wire n)
    (hi : ∀ p q, p < Lay.tot N b g → q < Lay.tot N b g → pos p = pos q → p = q) :
    Circuit n :=
  .seq (Lay.cmpW hs pos hi).cmp
    (.seq ((Lay.tofW hs pos hi).chain b) (Lay.cmpW hs pos hi).cmp)

noncomputable def amLoad {Var : Type} (v : Var) {s w : ℕ} (W : SelectPauliImpl.Wires s w n)
    (tab : Fin (2 ^ s) → BitAssignment w) (a : QRegister (amWork s w) n) : DynamicCircuit Var n :=
  lkMbl2Prog v (amParams s w) (lkSplit s w) (s / 2) (by change lkSplit s w ≤ s; unfold lkSplit; omega)
    (by change s / 2 ≤ s; omega) (amTable tab) (amReg W) a le_rfl

noncomputable def amUnload {Var : Type} (v : Var) {s w w₁ : ℕ} (W : SelectPauliImpl.Wires s w n)
    (tab : Fin (2 ^ s) → BitAssignment w) (a : QRegister (amWork s w₁) n) : DynamicCircuit Var n :=
  lkMbuProg v (amParams s w) (s / 2) (by change s / 2 ≤ s; omega) (amTable tab) (amReg W) a
    (amUnloadWork_le s w₁)

noncomputable def amCore {Var : Type} (v : Var) {N b g s : ℕ} (hs : s ≤ g) (pos : ℕ → Wire n)
    (hi : ∀ p q, p < Lay.tot N b g → q < Lay.tot N b g → pos p = pos q → p = q)
    (ind alt : Fin (2 ^ s) → Fin (2 ^ b)) (K : Fin (2 ^ s) → ℕ)
    (a : QRegister (amWork s (amWord b g s)) n) : DynamicCircuit Var n :=
  .seq (amLoad v (Lay.W1 hs pos hi) (Lay.tt1 (g := g) ind alt K) a)
    (.seq (.circuit (amMiddle hs pos hi))
      (amUnload v (Lay.W2 hs pos hi) (Lay.tt2 (g := g) ind alt K) a))

def amH {N b g : ℕ} (d : QRegister (N + (b + g)) n) : Circuit n :=
  (PrepareImpl.hPre b g g le_rfl).onRegister (d.slice N (b + g) le_rfl)

/-- The measured alias PREPARE (worker-defined; see the module docstring). -/
noncomputable def aliasPrepM {Var : Type} (v : Var) {N b g s : ℕ} (hs : s ≤ g)
    (ind alt : Fin (2 ^ s) → Fin (2 ^ b)) (K : Fin (2 ^ s) → ℕ)
    (rData : QRegister (N + (b + g)) n) (rAnc : QRegister (aliasAncM b g s) n)
    (hd : ∀ i j, rData i ≠ rAnc j) : DynamicCircuit Var n :=
  .seq (.circuit (amH rData)) (amCore v hs (posOf rData (amBase rAnc))
    (posOf_inj rData (amBase rAnc) (fun _ _ ↦ hd _ _)) ind alt K (amScratch rAnc))

/-- The measured inverse alias PREPARE (worker-defined; see the module docstring). -/
noncomputable def aliasPrepMinv {Var : Type} (v : Var) {N b g s : ℕ} (hs : s ≤ g)
    (ind alt : Fin (2 ^ s) → Fin (2 ^ b)) (K : Fin (2 ^ s) → ℕ)
    (rData : QRegister (N + (b + g)) n) (rAnc : QRegister (aliasAncM b g s) n)
    (hd : ∀ i j, rData i ≠ rAnc j) : DynamicCircuit Var n :=
  .seq (amCore v hs (posOf rData (amBase rAnc))
    (posOf_inj rData (amBase rAnc) (fun _ _ ↦ hd _ _)) ind alt K (amScratch rAnc)) (.circuit (amH rData))

section LookupBits

variable {s w : ℕ} (W : SelectPauliImpl.Wires s w n) (tab : Fin (2 ^ s) → BitAssignment w)

theorem amTarget (i : Fin w) :
    TableLookupImpl.targetReg (amParams s w) (amReg W) i = W.sw i := by
  change (if h : 0 + i.val < w then W.sw ⟨0 + i.val, h⟩
    else W.xw ⟨0 + i.val - w, by omega⟩) = W.sw i
  rw [dif_pos (by omega : 0 + i.val < w)] <;>
    exact congrArg W.sw (Fin.ext (Nat.zero_add i.val))

theorem amAddress (i : Fin s) :
    TableLookupImpl.addrReg (amParams s w) (amReg W) i = W.xw i := by
  change (if h : w + i.val < w then W.sw ⟨w + i.val, h⟩
    else W.xw ⟨w + i.val - w, by omega⟩) = W.xw i
  rw [dif_neg (by omega : ¬ w + i.val < w)] <;>
    exact congrArg W.xw (Fin.ext (Nat.add_sub_cancel_left w i.val))

noncomputable def amRow (β : BitAssignment n) := (basisBits s).symm (fun i ↦ β (W.xw i))

theorem amAddrRow (β : BitAssignment n) :
    TableLookupSteps.localIdx (TableLookupImpl.addrReg (amParams s w) (amReg W)) β = amRow W β := by
  unfold TableLookupSteps.localIdx amRow
  exact congrArg (basisBits s).symm (funext (fun i ↦ congrArg β (amAddress W i)))

noncomputable def amFlip (β : BitAssignment n) : BitAssignment n :=
  β + W.sysAdd (xrow (tab (amRow W β)))

theorem amRow_flip (β : BitAssignment n) : amRow W (amFlip W tab β) = amRow W β := by
  unfold amRow
  apply congrArg (basisBits s).symm
  funext i
  change β (W.xw i) + _ = _
  rw [W.sysAdd_sx, add_zero]

theorem amFlip_flip (β : BitAssignment n) : amFlip W tab (amFlip W tab β) = β := by
  change (β + W.sysAdd (xrow (tab (amRow W β)))) +
    W.sysAdd (xrow (tab (amRow W (amFlip W tab β)))) = β
  rw [amRow_flip]
  funext q
  simp only [Pi.add_apply]
  exact (by decide : ∀ a c : ZMod 2, a + c + c = a) _ _

theorem amExtend (x : Fin (2 ^ s)) :
    (amTable tab).extend x = (basisBits w).symm (tab x) := by
  change (if h : x.val < 2 ^ s then (basisBits w).symm (tab ⟨x.val, h⟩) else 0) = _
  rw [dif_pos x.isLt]

theorem amWords (x : Fin (2 ^ s)) :
    TableLookupImpl.lookupWords (amTable tab) x.val = tab x := by
  change (if h : x.val < 2 ^ s then basisBits w ((amTable tab).extend ⟨x.val, h⟩)
    else 0) = tab x
  rw [dif_pos x.isLt]
  exact (congrArg (basisBits w) (amExtend tab x)).trans ((basisBits w).apply_symm_apply (tab x))

/-- The packed lookup and the unary circuit use the same bit update. -/
theorem amWrite (β : BitAssignment n) :
    TableLookupSteps.writeReg β (amReg W) (basisBits (s + w)
      (tableXorPerm (amTable tab).extend (localIdx (amReg W) β))) = amFlip W tab β := by
  -- CHECK conversion from the table library's localIdx to the Arcsin index.
  refine (SelectSwapImpl.target_xor_eq (p := amParams s w) (amTable tab) (amReg W) β).symm.trans ?_
  let r : QRegister w n := TableLookupImpl.targetReg (amParams s w) (amReg W)
  change TableLookupSteps.writeReg β r (fun i ↦ β (r i) + TableLookupImpl.lookupWords (amTable tab)
    (TableLookupSteps.localIdx (TableLookupImpl.addrReg (amParams s w) (amReg W)) β).val i) = amFlip W tab β
  rw [amAddrRow W β, amWords tab (amRow W β)]
  funext q
  by_cases h : q ∈ Set.range r.wires
  · obtain ⟨i, rfl⟩ := h
    rw [TableLookupSteps.writeReg_apply_reg]
    change β (r i) + tab (amRow W β) i =
      β (r i) + W.sysAdd (xrow (tab (amRow W β))) (r i)
    rw [show r i = W.sw i from amTarget W i, lookup_sysAdd_sw]
  · rw [TableLookupSteps.writeReg_apply_of_not_mem _ _ _ _ h]
    change β q = β q + W.sysAdd _ q
    have hneq (i : Fin w) : q ≠ W.sw i := fun e ↦ h ⟨i, (amTarget W i).trans e.symm⟩
    rw [W.sysAdd_other _ _ hneq, add_zero]

theorem amUnary (β : BitAssignment n) (h : ∀ j, β (W.aw j) = 0) :
    (QC14.UnaryLookup.ulookup W tab).eval.1 *ᵥ ket β = ket (amFlip W tab β) := by
  refine ulookup_sys_ket W tab (amRow W β) β h ?_
  intro i
  have hx := basisBits_eq_div_mod s (amRow W β) i
  simpa only [SelectPauliImpl.bitsZ, amRow, Equiv.apply_symm_apply] using hx

/-- Flipping a zero target loads the full table value required by measured unlookup. -/
theorem amValid (γ : BitAssignment n) (hz : ∀ i, γ (W.sw i) = 0) :
    localIdx (amReg W) (amFlip W tab γ) ∈ unlookupValidInputs (amTable tab) := by
  let δ := amFlip W tab γ
  let X : Fin (2 ^ s) := TableLookupSteps.localIdx (TableLookupImpl.addrReg (amParams s w) (amReg W)) δ
  let Y : Fin (2 ^ w) := TableLookupSteps.localIdx (TableLookupImpl.targetReg (amParams s w) (amReg W)) δ
  have hv : (localIdx (amReg W) δ).val = Y.val + 2 ^ w * X.val :=
    TableLookupSteps.localIdx_val_split (amReg W) w s (Nat.add_comm w s) δ
  have hpacked : localIdx (amReg W) δ = (splitBasisEquiv s w).symm (X, Y) :=
    Fin.ext (hv.trans (TableLookupImpl.splitBasisEquiv_symm_val s w X Y).symm)
  constructor
  · exact (splitBasisEquiv s w (localIdx (amReg W) δ)).1.isLt
  · change (splitBasisEquiv s w (localIdx (amReg W) δ)).2 =
      (amTable tab).extend ((splitBasisEquiv s w (localIdx (amReg W) δ)).1)
    rw [hpacked, Equiv.apply_symm_apply] -- CHECK both projections use the same packed index.
    change Y = (amTable tab).extend X
    refine Eq.trans ?_ (amExtend tab X).symm
    have hx : X = amRow W γ := (amAddrRow W δ).trans (amRow_flip W tab γ)
    rw [hx]
    change (basisBits w).symm (fun i ↦ δ (TableLookupImpl.targetReg (amParams s w) (amReg W) i)) =
      (basisBits w).symm (tab (amRow W γ))
    apply congrArg (basisBits w).symm
    funext i
    change δ (TableLookupImpl.targetReg (amParams s w) (amReg W) i) = _
    rw [amTarget]
    change γ (W.sw i) + W.sysAdd _ (W.sw i) = _
    rw [hz, zero_add, lookup_sysAdd_sw]

end LookupBits

theorem amReg_disjoint {s w k : ℕ} (W : SelectPauliImpl.Wires s w n) (a : QRegister k n)
    (ht : ∀ i j, W.sw i ≠ a j) (hx : ∀ i j, W.xw i ≠ a j) : (amReg W).DisjointWires a := by
  apply QRegister.disjoint_iff.2
  intro i j
  change (if h : i.val < w then W.sw ⟨i.val, h⟩ else W.xw ⟨i.val - w, by omega⟩) ≠ a j
  split_ifs <;> first | exact ht _ _ | exact hx _ _

theorem amLoad_kraus {Var : Type} [DecidableEq Var] [NeZero (2 ^ n)] (v : Var) {s w : ℕ}
    (W : SelectPauliImpl.Wires s w n) (tab : Fin (2 ^ s) → BitAssignment w)
    (a : QRegister (amWork s w) n) (hd : (amReg W).DisjointWires a) :
    ∃ R, LowerKraus (amLoad v W tab a).compile R ∧
      ∀ β, localIdx a β = 0 → R *ᵥ ket β = ket (amFlip W tab β) := by
  obtain ⟨R, hR, h⟩ := lkMbl2Prog_kraus v (amParams s w) (lkSplit s w) (s / 2)
    (by change lkSplit s w ≤ s; unfold lkSplit; omega) (by change s / 2 ≤ s; omega)
    (amTable tab) (amReg W) a le_rfl hd
  exact ⟨R, hR, fun β hz ↦ (h β hz).trans (congrArg ket (amWrite W tab β))⟩

theorem amUnload_kraus {Var : Type} [DecidableEq Var] [NeZero (2 ^ n)] (v : Var) {s w w₁ : ℕ}
    (W : SelectPauliImpl.Wires s w n) (tab : Fin (2 ^ s) → BitAssignment w)
    (a : QRegister (amWork s w₁) n) (hd : (amReg W).DisjointWires a) :
    ∃ R, LowerKraus (amUnload v W tab a).compile R ∧
      ∀ γ, localIdx a γ = 0 → (∀ i, γ (W.sw i) = 0) →
        R *ᵥ ket (amFlip W tab γ) = ket γ := by
  obtain ⟨R, hR, h⟩ := lkMbuProg_kraus v (amParams s w) (s / 2) (by change s / 2 ≤ s; omega)
    (amTable tab) (amReg W) a (amUnloadWork_le s w₁) hd
  refine ⟨R, hR, ?_⟩ -- CHECK the previous run stopped before the witness's ket proof.
  intro γ hz ht
  have hc : localIdx a (amFlip W tab γ) = 0 := by
    apply (QC14.localIdx_eq_zero_iff _ _).2
    intro j
    change γ (a j) + W.sysAdd _ (a j) = 0
    have htDisj : (TableLookupImpl.targetReg (amParams s w) (amReg W)).DisjointWires a :=
      hd.compose_left _
    have hneq (i : Fin w) : a j ≠ W.sw i :=
      fun e ↦ htDisj.ne i j ((amTarget W i).trans e.symm)
    rw [W.sysAdd_other _ _ hneq, add_zero]
    exact (QC14.localIdx_eq_zero_iff a γ).1 hz j
  exact (h _ hc (amValid W tab γ ht)).trans
    (congrArg ket ((amWrite W tab _).trans (amFlip_flip W tab γ)))

section Placement

variable {N b g s : ℕ}
variable (d : QRegister (N + (b + g)) n) (a : QRegister (aliasAncM b g s) n)
variable (hd : ∀ i j, d i ≠ a j)

include hd in
theorem amPos_work {p : ℕ} (hp : p < Lay.tot N b g) (j : Fin (amWork s (amWord b g s))) :
    posOf d (amBase a) p ≠ amScratch a j := by
  by_cases h : p < N + (b + g)
  · rw [posOf_data d (amBase a) h]
    exact hd _ _
  · rw [posOf_anc d (amBase a) (by omega) hp]
    exact QRegister.disjoint_iff.1
      (a.slice_disjoint_of_le 0 (aliasAnc b g s) (aliasAnc b g s) (amWork s (amWord b g s))
        (by simpa using aliasAnc_le_M b g s) le_rfl (by omega)) _ j

theorem amPos_clean (β : BitAssignment n) (hz : localIdx a β = 0) {p : ℕ}
    (hp : N + (b + g) ≤ p) (hl : p < Lay.tot N b g) : β (posOf d (amBase a) p) = 0 := by
  rw [posOf_anc d (amBase a) hp hl]
  exact (QC14.localIdx_eq_zero_iff _ _).1 hz _

/-- The old unitary core has a basis output with every wire of the enlarged scratch clean. -/
theorem amEndpoint (hs : s ≤ g) (ind alt : Fin (2 ^ s) → Fin (2 ^ b)) (K : Fin (2 ^ s) → ℕ)
    (hK : ∀ x, K x < 2 ^ (g - s)) (β : BitAssignment n) (h0 : localIdx a β = 0) :
    ∃ γ, (Lay.core hs (posOf d (amBase a)) (posOf_inj d (amBase a) (fun _ _ ↦ hd _ _))
      ind alt K).eval.1 *ᵥ ket β = ket γ ∧ localIdx a γ = 0 := by
  classical
  let pos := posOf d (amBase a)
  let σ := (basisBits g).symm (fun i : Fin g ↦ β (pos (Lay.pSl N b i.val)))
  have hσ (i : ℕ) (hi : i < g) : β (pos (Lay.pSl N b i)) = bitN σ.val i := by
    have e := basisBits_eq_div_mod g σ ⟨i, hi⟩
    simpa only [σ, Equiv.apply_symm_apply, bitN] using e
  have he := Lay.core_ket hs pos (posOf_inj d (amBase a) (fun _ _ ↦ hd _ _))
    ind alt K hK β σ (fun p hp hl ↦ amPos_clean d a β h0 hp hl) hσ
  refine ⟨_, he, (QC14.localIdx_eq_zero_iff _ _).2 ?_⟩
  intro j
  rw [Pi.add_apply, (QC14.localIdx_eq_zero_iff _ _).1 h0 j, zero_add, Finset.sum_apply] -- CHECK
  apply Finset.sum_eq_zero
  intro q _
  have hneq : a j ≠ pos (Lay.pIdx N q.val) := by
    dsimp only [pos]
    rw [posOf_data d (amBase a) (by unfold Lay.pIdx; omega)]
    exact (hd _ _).symm
  rw [Pi.single_apply, if_neg hneq]

end Placement

theorem amCore_kraus {Var : Type} [DecidableEq Var] [NeZero (2 ^ n)] (v : Var) {N b g s : ℕ}
    (hs : s ≤ g) (ind alt : Fin (2 ^ s) → Fin (2 ^ b)) (K : Fin (2 ^ s) → ℕ)
    (hK : ∀ x, K x < 2 ^ (g - s)) (d : QRegister (N + (b + g)) n)
    (a : QRegister (aliasAncM b g s) n) (hd : ∀ i j, d i ≠ a j) :
    ∃ R, LowerKraus (amCore v hs (posOf d (amBase a)) (posOf_inj d (amBase a) (fun _ _ ↦ hd _ _))
      ind alt K (amScratch a)).compile R ∧ ∀ β, localIdx a β = 0 →
      R *ᵥ ket β = ((d.slice N (b + g) le_rfl).embedUnitary
        (selectPauliUnitary g b (2 ^ g) (PrepareImpl.tblOf b g (aliasF ind alt K)))).1 *ᵥ ket β := by
  let pos := posOf d (amBase a)
  have hi := posOf_inj d (amBase a) (fun _ _ ↦ hd _ _)
  let W₁ := Lay.W1 hs pos hi
  let W₂ := Lay.W2 hs pos hi
  let t₁ := Lay.tt1 (g := g) ind alt K
  let t₂ := Lay.tt2 (g := g) ind alt K
  let mid := amMiddle hs pos hi
  have hslot (i : Fin s) (j : Fin (amWork s (amWord b g s))) : pos (Lay.pSl N b i.val) ≠ amScratch a j :=
    amPos_work d a hd (by unfold Lay.pSl Lay.tot; omega) j
  have hd₁ : (amReg W₁).DisjointWires (amScratch a) := amReg_disjoint W₁ _
    (fun i j ↦ amPos_work d a hd (Lay.t1_lt hs i.isLt) j) hslot
  have hd₂ : (amReg W₂).DisjointWires (amScratch a) := amReg_disjoint W₂ _
    (fun i j ↦ amPos_work d a hd (Lay.t2_lt hs i.isLt) j) hslot
  obtain ⟨L, hL, hLk⟩ := amLoad_kraus v W₁ t₁ (amScratch a) hd₁
  obtain ⟨U, hU, hUk⟩ := amUnload_kraus v W₂ t₂ (amScratch a) hd₂
  refine ⟨_, hL.qSeq ((lowerKraus_circuit (Var := Var) mid).qSeq hU), ?_⟩
  intro β hβ
  obtain ⟨γ, hγ, hzγ⟩ := amEndpoint d a hd hs ind alt K hK β hβ
  have scratch (z : BitAssignment n) (hz : localIdx a z = 0) : localIdx (amScratch a) z = 0 :=
    QC14.localIdx_slice_zero a _ _ _ z hz
  have cleanChain (z : BitAssignment n) (hz : localIdx a z = 0) (j : Fin (s + 1)) :
      z (pos (Lay.pCh N b g j.val)) = 0 :=
    amPos_clean d a z hz (by unfold Lay.pCh; omega) (by unfold Lay.pCh Lay.tot; omega)
  have ht₂ (i : Fin (b + (g - s))) : γ (W₂.sw i) = 0 := by
    apply amPos_clean d a γ hzγ (p := Lay.t2 N b g s i.val)
    · unfold Lay.t2; split_ifs <;> simp only [Lay.pD, Lay.pK] <;> omega
    · exact Lay.t2_lt hs i.isLt
  let δ := amFlip W₂ t₂ γ
  have hδ (j : Fin (s + 1)) : δ (W₂.aw j) = 0 := by
    change γ (W₂.aw j) + W₂.sysAdd _ (W₂.aw j) = 0
    rw [W₂.sysAdd_sa, add_zero]
    exact cleanChain γ hzγ j
  have hlast : (QC14.UnaryLookup.ulookup W₂ t₂).eval.1 *ᵥ ket δ = ket γ :=
    (amUnary W₂ t₂ δ hδ).trans (congrArg ket (amFlip_flip W₂ t₂ γ))
  have hfirst := amUnary W₁ t₁ β (cleanChain β hβ)
  let last := QC14.UnaryLookup.ulookup W₂ t₂
  have hseq : last.eval.1 *ᵥ (mid.eval.1 *ᵥ ket (amFlip W₁ t₁ β)) = ket γ := by
    rw [← hfirst]
    simpa only [Lay.core, last, mid, amMiddle, seq_mulVec, W₁, W₂, t₁, t₂, pos] using hγ -- CHECK
  have hmid : mid.eval.1 *ᵥ ket (amFlip W₁ t₁ β) = ket δ := by
    have e := congrArg (fun z : Fin (2 ^ n) → ℂ ↦ last.inverse.eval.1 *ᵥ z) (hseq.trans hlast.symm)
    exact (SelectPauliImpl.inv_mulVec last _).symm.trans (e.trans (SelectPauliImpl.inv_mulVec last _))
  have ecore := core_eq_sel hs ind alt K hK d (amBase a) (fun _ _ ↦ hd _ _) β
    (QC14.localIdx_slice_zero a _ _ _ β hβ)
  rw [← ecore, hγ, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hLk β (scratch β hβ), hmid]
  exact hUk γ (scratch γ hzγ) ht₂

/-- Compose two clean-register matrix identities, including nonunitary Kraus witnesses. -/
theorem amChainKet {k t : ℕ} (r : QRegister t n) (a : QRegister k n) (hd : r.DisjointWires a)
    (X Y : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) (U V : Unitary (2 ^ t))
    (hx : ∀ β, localIdx a β = 0 → X *ᵥ ket β = (r.embedUnitary U).1 *ᵥ ket β)
    (hy : ∀ β, localIdx a β = 0 → Y *ᵥ ket β = (r.embedUnitary V).1 *ᵥ ket β)
    (β : BitAssignment n) (hβ : localIdx a β = 0) :
    (Y * X) *ᵥ ket β = (r.embedUnitary (V * U)).1 *ᵥ ket β := by
  refine QC14.PairProgram.ket_of_clean_mul a _ _ ?_ β hβ
  rw [QRegister.embedUnitary_mul]
  exact QC14.chain_clean (QC14.clean_ext a _ _ hx) (QC14.clean_ext a _ _ hy)
    (CleanSubroutineBridge.embed_comm_proj r a hd U).symm

/-- On every basis ket with clean scratch, a Kraus bound of the measured PREPARE acts as the
embedded `prepU` (compare `aliasPrepC_ket`). -/
theorem aliasPrepM_kraus {Var : Type} [DecidableEq Var] [NeZero (2 ^ n)] (v : Var) {N b g s : ℕ}
    (hs : s ≤ g) (ind alt : Fin (2 ^ s) → Fin (2 ^ b)) (K : Fin (2 ^ s) → ℕ)
    (hK : ∀ x, K x < 2 ^ (g - s)) (rData : QRegister (N + (b + g)) n)
    (rAnc : QRegister (aliasAncM b g s) n) (hd : ∀ i j, rData i ≠ rAnc j) :
    ∃ R : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ,
      LowerKraus (aliasPrepM v hs ind alt K rData rAnc hd).compile R ∧
      ∀ β, localIdx rAnc β = 0 →
        R *ᵥ ket β =
          (rData.embedUnitary ((blkA N b g).embedUnitary (prepU b g (aliasF ind alt K)))).1 *ᵥ
            ket β := by
  let r := rData.slice N (b + g) le_rfl
  let S := selectPauliUnitary g b (2 ^ g) (PrepareImpl.tblOf b g (aliasF ind alt K))
  let H := (PrepareImpl.hPre b g g le_rfl).eval
  obtain ⟨C, hC, hk⟩ := amCore_kraus v hs ind alt K hK rData rAnc hd
  refine ⟨_, (lowerKraus_circuit (Var := Var) (amH rData)).qSeq hC, ?_⟩
  intro β h0
  rw [← QRegister.embedUnitary_compose]
  have he : (amH rData).eval = r.embedUnitary H := Circuit.eval_onRegister _ _
  exact amChainKet r rAnc (QRegister.disjoint_iff.2 (fun _ _ ↦ hd _ _)) _ C H S
    (fun γ _ ↦ congrArg (fun V : Unitary (2 ^ n) ↦ V.1 *ᵥ ket γ) he) hk β h0

/-- Reversing the order of the distinct garbage Hadamards gives the same layer. -/
theorem amHStar (b g : ℕ) : star (PrepareImpl.hPre b g g le_rfl).eval =
    (PrepareImpl.hPre b g g le_rfl).eval := by
  let w (i : Fin g) : Wire (b + g) := ⟨b + i.val, by omega⟩
  unfold PrepareImpl.hPre
  simp only [Circuit.eval_sequence, List.map_ofFn]
  refine (QC14.list_prod_selfAdjoint _ ?_ ?_).star_eq -- CHECK
  · rw [List.pairwise_reverse, List.pairwise_ofFn]
    intro i j hij
    have hne : w j ≠ w i := by
      intro e
      have eqv := congrArg Fin.val e
      change b + j.val = b + i.val at eqv
      exact (ne_of_lt hij) (Fin.ext (by omega))
    apply Subtype.ext
    exact QRegister.embedMatrix_comm_of_disjoint _ _ (QRegister.singleton_disjoint hne) _ _
  · intro x hx
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 (List.mem_reverse.1 hx)
    change star (Circuit.H (w i)).eval = (Circuit.H (w i)).eval
    rw [Unitary.star_eq_inv, ← Circuit.eval_inverse] <;> rfl

/-- The same for the inverse PREPARE and `star` of the embedded `prepU`. -/
theorem aliasPrepMinv_kraus {Var : Type} [DecidableEq Var] [NeZero (2 ^ n)] (v : Var)
    {N b g s : ℕ} (hs : s ≤ g) (ind alt : Fin (2 ^ s) → Fin (2 ^ b)) (K : Fin (2 ^ s) → ℕ)
    (hK : ∀ x, K x < 2 ^ (g - s)) (rData : QRegister (N + (b + g)) n)
    (rAnc : QRegister (aliasAncM b g s) n) (hd : ∀ i j, rData i ≠ rAnc j) :
    ∃ R : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ,
      LowerKraus (aliasPrepMinv v hs ind alt K rData rAnc hd).compile R ∧
      ∀ β, localIdx rAnc β = 0 →
        R *ᵥ ket β =
          (rData.embedUnitary
            (star ((blkA N b g).embedUnitary (prepU b g (aliasF ind alt K))))).1 *ᵥ ket β := by
  let r := rData.slice N (b + g) le_rfl
  let S := selectPauliUnitary g b (2 ^ g) (PrepareImpl.tblOf b g (aliasF ind alt K))
  let H := (PrepareImpl.hPre b g g le_rfl).eval
  obtain ⟨C, hC, hk⟩ := amCore_kraus v hs ind alt K hK rData rAnc hd
  refine ⟨_, hC.qSeq (lowerKraus_circuit (Var := Var) (amH rData)), ?_⟩
  intro β h0
  rw [← QC14.embedUnitary_star', ← QRegister.embedUnitary_compose, prepU, star_mul,
    QC14.star_selectPauliUnitary]
  have he : (amH rData).eval = r.embedUnitary (star H) := by
    change (amH rData).eval = r.embedUnitary (star (PrepareImpl.hPre b g g le_rfl).eval)
    exact (Circuit.eval_onRegister r (PrepareImpl.hPre b g g le_rfl)).trans
      (congrArg r.embedUnitary (amHStar b g).symm)
  exact amChainKet r rAnc (QRegister.disjoint_iff.2 (fun _ _ ↦ hd _ _)) C _ S (star H)
    hk (fun γ _ ↦ congrArg (fun V : Unitary (2 ^ n) ↦ V.1 *ᵥ ket γ) he) β h0

theorem amCore_count {Var : Type} (v : Var) {N b g s : ℕ} (hs : s ≤ g) (pos : ℕ → Wire n)
    (hi : ∀ p q, p < Lay.tot N b g → q < Lay.tot N b g → pos p = pos q → p = q)
    (ind alt : Fin (2 ^ s) → Fin (2 ^ b)) (K : Fin (2 ^ s) → ℕ)
    (a : QRegister (amWork s (amWord b g s)) n) :
    (amCore v hs pos hi ind alt K a).count PrimitiveGate.TOFF = 0 ∧
    (amCore v hs pos hi ind alt K a).count PrimitiveGate.T ≤ aliasTM b g s := by
  let load := amLoad v (Lay.W1 hs pos hi) (Lay.tt1 (g := g) ind alt K) a
  let unload := amUnload v (Lay.W2 hs pos hi) (Lay.tt2 (g := g) ind alt K) a
  obtain ⟨hLoadO, hLoadT⟩ : load.count PrimitiveGate.TOFF = 0 ∧
      load.count PrimitiveGate.T ≤ mbl2T s (amWord b g s) (lkSplit s (amWord b g s)) (s / 2) :=
    lkMbl2Prog_count v (amParams s (amWord b g s)) (lkSplit s (amWord b g s)) (s / 2)
      (by change lkSplit s _ ≤ s; unfold lkSplit; omega) (by change s / 2 ≤ s; omega)
      (amTable (Lay.tt1 (g := g) ind alt K)) (amReg (Lay.W1 hs pos hi)) a le_rfl
  obtain ⟨hUnloadO, hUnloadT⟩ : unload.count PrimitiveGate.TOFF = 0 ∧
      unload.count PrimitiveGate.T ≤ ssT s 1 (s / 2) :=
    lkMbuProg_count v (amParams s (b + (g - s))) (s / 2) (by change s / 2 ≤ s; omega)
      (amTable (Lay.tt2 (g := g) ind alt K)) (amReg (Lay.W2 hs pos hi)) a
      (amUnloadWork_le s (amWord b g s))
  obtain ⟨hCmpO, hCmpT⟩ := CmpW.cmp_count (Lay.cmpW hs pos hi)
  obtain ⟨hTofO, hTofT⟩ := TofW.chain_count (Lay.tofW hs pos hi) b
  have hcount {k : ℕ} (gate : PrimitiveGate k) :
      (amCore v hs pos hi ind alt K a).count gate = load.count gate +
        (((Lay.cmpW hs pos hi).cmp.count gate +
          (((Lay.tofW hs pos hi).chain b).count gate + (Lay.cmpW hs pos hi).cmp.count gate)) +
          unload.count gate) := rfl
  constructor
  · simp only [hcount PrimitiveGate.TOFF, hLoadO, hCmpO, hTofO, hUnloadO, Nat.zero_add]
  · rw [hcount PrimitiveGate.T]
    change _ ≤ mbl2T s (amWord b g s) (lkSplit s (amWord b g s)) (s / 2) + ssT s 1 (s / 2) +
      (32 * (g - s + 1) + 16 * b)
    omega -- CHECK composition with the specialized load and unload bounds.

theorem aliasPrepM_count {Var : Type} (v : Var) {N b g s : ℕ} (hs : s ≤ g)
    (ind alt : Fin (2 ^ s) → Fin (2 ^ b)) (K : Fin (2 ^ s) → ℕ)
    (rData : QRegister (N + (b + g)) n) (rAnc : QRegister (aliasAncM b g s) n)
    (hd : ∀ i j, rData i ≠ rAnc j) :
    (aliasPrepM v hs ind alt K rData rAnc hd).count PrimitiveGate.TOFF = 0 ∧
      (aliasPrepM v hs ind alt K rData rAnc hd).count PrimitiveGate.T ≤ aliasTM b g s := by
  have hc := amCore_count v hs (posOf rData (amBase rAnc))
    (posOf_inj rData (amBase rAnc) (fun _ _ ↦ hd _ _)) ind alt K (amScratch rAnc)
  have hT := PrepareImpl.count_hPre b g g le_rfl PrimitiveGate.T (by simp)
  have hO := PrepareImpl.count_hPre b g g le_rfl PrimitiveGate.TOFF (by simp)
  simp only [aliasPrepM, DynamicCircuit.count, amH, Circuit.count_onRegister, hT, hO,
    Nat.zero_add, Nat.add_zero]
  exact hc

theorem aliasPrepMinv_count {Var : Type} (v : Var) {N b g s : ℕ} (hs : s ≤ g)
    (ind alt : Fin (2 ^ s) → Fin (2 ^ b)) (K : Fin (2 ^ s) → ℕ)
    (rData : QRegister (N + (b + g)) n) (rAnc : QRegister (aliasAncM b g s) n)
    (hd : ∀ i j, rData i ≠ rAnc j) :
    (aliasPrepMinv v hs ind alt K rData rAnc hd).count PrimitiveGate.TOFF = 0 ∧
      (aliasPrepMinv v hs ind alt K rData rAnc hd).count PrimitiveGate.T ≤ aliasTM b g s := by
  have hc := amCore_count v hs (posOf rData (amBase rAnc))
    (posOf_inj rData (amBase rAnc) (fun _ _ ↦ hd _ _)) ind alt K (amScratch rAnc)
  have hT := PrepareImpl.count_hPre b g g le_rfl PrimitiveGate.T (by simp)
  have hO := PrepareImpl.count_hPre b g g le_rfl PrimitiveGate.TOFF (by simp)
  simp only [aliasPrepMinv, DynamicCircuit.count, amH, Circuit.count_onRegister, hT, hO,
    Nat.zero_add, Nat.add_zero]
  exact hc

end QC14.AliasCircuitM
