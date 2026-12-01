module

public import THC.RowProgram
public import QuantumSolutions.Lookup.TableLookup

/-!
# Kraus ket facts for the owner's measured lookups (QC14, P4.1a part 2)

`QuantumSolutions/Lookup/TableLookup.lean` (vendored unmodified, c1c6339) proves its lookups as
`RealizesCleanSubroutineOnEncoding`, a wp-level statement, for programs over its own variable type
`TableLookup.Var` (the measurements write `Var.v 0`). The lane composes programs through `CatKet`
(`THC/GivensPlane.lean`), a `LowerKraus` bound with an explicit action on clean basis kets, over the
spec's variable type. This file

1. restates `Mbl2Impl.mbl2Prog` (select-swap lookup, junk cleaned by measurement) and
   `MbuImpl.mbuProg` (measured unlookup) for any variable type, with the measurement variable `v` in
   place of `Var.v 0` (`lkMbl2Prog`, `lkMbuProg`; for `v = TableLookup.Var.v 0` they are the owner's
   programs, `lkMbl2Prog_eq`, `lkMbuProg_eq`);
2. gives their Kraus ket facts (`lkMbl2Prog_kraus`, `lkMbuProg_kraus`): the `LowerKraus` matrix and
   its action on clean basis kets that the owner's proofs build before they call
   `TableLookupImpl.realizesOnEncoding_of_lowerKraus`;
3. carries the owner's counts over (`lkMbl2Prog_count`, `lkMbuProg_count`);
4. turns a Kraus ket fact into `CatKet` (`lkCatKet_of_kraus`, the `catKet_circuit_ket` argument
   with `R` in place of `c.eval`).

`LowerKraus` below is the lane's `ArcsinImpl.LowerKraus`; TableLookup's
`TableLookupSteps.LowerKraus` has the same body.
-/

@[expose] public section

namespace QC14.LookupKraus

section

open QuantumComputation QuantumComputation.Specs
open Operator Matrix QProg Function
open TableLookupSteps SelectSwapImpl MbuImpl Mbl2Impl
open scoped Matrix ComplexOrder MatrixOrder

variable {n : ℕ}

/-- Measure the listed target wires, passing their outcome mask to the phase leaf. -/
def lkMbuTree {Var : Type} {w : ℕ} (v : Var) (T : Fin w → Wire n)
    (leaf : (Fin w → ZMod 2) → DynamicCircuit Var n) :
    List (Fin w) → (Fin w → ZMod 2) → DynamicCircuit Var n
  | [], r => leaf r
  | i :: is, r =>
    .seq (.circuit (Circuit.H (T i))) (.seq (.measure v (QRegister.singleton (T i)))
      (.qIf (fun σ ↦ σ v = 1)
        (.seq (.circuit (Circuit.X (T i)))
          (lkMbuTree v T leaf is (fun j ↦ r j + if j = i then 1 else 0)))
        (lkMbuTree v T leaf is r)))

theorem lkMbuTree_eq {w : ℕ} (v : TableLookup.Var) (T : Fin w → Wire n)
    (leaf : (Fin w → ZMod 2) → DynamicCircuit TableLookup.Var n)
    (is : List (Fin w)) (r : Fin w → ZMod 2) :
    lkMbuTree v T leaf is r = MbuImpl.mbuTree v T leaf is r := by
  induction is generalizing r with
  | nil => rfl
  | cons i is ih => simp only [lkMbuTree, MbuImpl.mbuTree, ih] -- CHECK

theorem lkMbuTree_kraus {Var : Type} {w : ℕ} [DecidableEq Var] [NeZero (2 ^ n)]
    (v : Var) (T : Fin w → Wire n)
    (leaf : (Fin w → ZMod 2) → DynamicCircuit Var n)
    (dd : Fin w → BitAssignment n → ZMod 2) (Good : BitAssignment n → Prop)
    (hT : Function.Injective T)
    (hGood : ∀ γ i a, Good γ → Good (update γ (T i) a))
    (hdd : ∀ γ i j a, dd j (update γ (T i) a) = dd j γ)
    (hleaf : ∀ r, ∃ L, LowerKraus (leaf r).compile L ∧ ∀ γ, Good γ →
        L.mulVec (ket γ) = bitSign (∑ j, r j * dd j γ) • ket γ) :
    ∀ (is : List (Fin w)), is.Nodup → ∀ r, ∃ R, LowerKraus (lkMbuTree v T leaf is r).compile R ∧
      ∀ β, Good β → R.mulVec (ket β) =
        if (∀ i ∈ is, β (T i) = dd i β) then
          bitSign (∑ j, r j * dd j β) • ket (zeroL T is β) else 0 := by
  intro is
  induction is with
  | nil =>
    intro _ r
    obtain ⟨L, hK, hL⟩ := hleaf r
    refine ⟨L, hK, fun β hβ ↦ ?_⟩
    simp [zeroL, hL β hβ]
  | cons i is ih =>
    intro hnd r
    have hnd' := List.nodup_cons.mp hnd
    obtain ⟨R_G, hKG, hRG⟩ := ih hnd'.2 r
    obtain ⟨R_S, hKS, hRS⟩ := ih hnd'.2 (fun j ↦ r j + if j = i then 1 else 0)
    refine ⟨(sqrtHalf • (R_G * (QRegister.singleton (T i)).basisOutcomeProjector 0 +
        (R_S * (Circuit.X (T i)).eval.1) * (QRegister.singleton (T i)).basisOutcomeProjector 1)) *
        (Circuit.H (T i)).eval.1, ?_, ?_⟩
    · exact (lowerKraus_circuit (Circuit.H (T i))).qSeq
        (lowerKraus_measure_singleton_qIf2 v (T i)
          ((lowerKraus_circuit (Circuit.X (T i))).qSeq hKS) hKG) -- CHECK
    · intro β hβ
      have hne : ∀ j ∈ is, T j ≠ T i := fun j hj h ↦ hnd'.1 (hT h ▸ hj)
      have hβ0 : Good (update β (T i) 0) := hGood _ _ _ hβ
      have hH := ket_H (T i) β
      have hX : (Circuit.X (T i)).eval.1.mulVec (ket (update β (T i) 1)) =
          ket (update β (T i) 0) := by
        rw [ket_X, update_self, update_idem, one_add_one_zmod2]
      have hQ : (∀ j ∈ is, (update β (T i) 0) (T j) = dd j (update β (T i) 0)) ↔
          (∀ j ∈ is, β (T j) = dd j β) := by
        refine forall₂_congr fun j hj ↦ ?_
        rw [update_of_ne (hne j hj), hdd]
      have hsum : ∑ j, (r j + if j = i then 1 else 0) * dd j (update β (T i) 0) =
          ∑ j, r j * dd j β + dd i β := by
        simp only [hdd]
        exact sum_mask_step r i (fun j ↦ dd j β)
      have hsumr : ∑ j, r j * dd j (update β (T i) 0) = ∑ j, r j * dd j β := by
        simp only [hdd]
      have hRG0 := hRG _ hβ0
      have hRS0 := hRS _ hβ0
      rw [hsum] at hRS0
      rw [hsumr] at hRG0
      simp only [← Matrix.mulVec_mulVec, hH, Matrix.mulVec_smul, Matrix.smul_mulVec,
        Matrix.add_mulVec, Matrix.mulVec_add, ket_projector_zero, ket_projector_one, update_self,
        hX, ↓reduceIte, one_ne_zero, zero_ne_one, Matrix.mulVec_zero, add_zero, zero_add]
      by_cases hq : ∀ j ∈ is, β (T j) = dd j β
      · rw [if_pos (hQ.mpr hq)] at hRG0 hRS0
        rw [hRG0, hRS0, bitSign_add, mul_comm (bitSign (∑ j, r j * dd j β)) (bitSign (dd i β)),
          mul_smul]
        rw [Step.unand_scalar]
        simp only [List.mem_cons, forall_eq_or_imp, hq, and_true, zeroL]
        by_cases hb : β (T i) = dd i β <;> simp [hb] <;> (intro x hx h; exact absurd (hq x hx) h)
      · rw [if_neg (fun h ↦ hq (hQ.mp h))] at hRG0 hRS0
        rw [hRG0, hRS0]
        simp only [List.mem_cons, forall_eq_or_imp, hq, and_false, smul_zero, add_zero]
        simp

theorem lkMbuTree_count {Var : Type} {w : ℕ} (v : Var) (T : Fin w → Wire n)
    (leaf : (Fin w → ZMod 2) → DynamicCircuit Var n) {k : ℕ} (g : PrimitiveGate k) (b : ℕ)
    (hH : ∀ q : Wire n, (Circuit.H q).count g = 0) (hX : ∀ q : Wire n, (Circuit.X q).count g = 0)
    (hl : ∀ r, (leaf r).count g ≤ b) :
    ∀ (is : List (Fin w)) r, (lkMbuTree v T leaf is r).count g ≤ b := by
  intro is
  induction is with
  | nil => intro r; exact hl r
  | cons i is ih =>
    intro r
    simp only [lkMbuTree, DynamicCircuit.count, hH, hX, zero_add]
    exact Nat.max_le.mpr ⟨by simpa using ih (fun j ↦ r j + if j = i then 1 else 0), ih r⟩

/-- Compute the parity bit, apply its phase, and erase it. -/
def lkLeafCirc {Var : Type} (v : Var) (m s : ℕ) (f : ℕ → ℕ)
    (rXl : QRegister s n) (rXh rW : QRegister (m - s) n)
    (rD : QRegister (2 ^ s * 1) n) (ci : Wire n) : DynamicCircuit Var n :=
  .seq (compileList v (leafC m s f rXl rXh rW rD ci))
    (.seq (.circuit (Circuit.Z (dataBlock s 1 rD 0 0)))
      (compileList v (leafU m s f rXl rXh rW rD ci)))

theorem lkLeafCirc_kraus {Var : Type} [DecidableEq Var] [NeZero (2 ^ n)]
    (v : Var) (m s : ℕ) (f : ℕ → ℕ)
    (rXl : QRegister s n) (rXh rW : QRegister (m - s) n)
    (rD : QRegister (2 ^ s * 1) n) (ci : Wire n)
    (hDl : rD.DisjointWires rXl) (hDh : rD.DisjointWires rXh) (hDW : rD.DisjointWires rW)
    (hhW : rXh.DisjointWires rW) (hiD : ci ∉ Set.range rD.wires)
    (hiXl : ci ∉ Set.range rXl.wires) :
    ∃ L, LowerKraus (lkLeafCirc v m s f rXl rXh rW rD ci).compile L ∧
      ∀ β : BitAssignment n, (∀ i, β (rD i) = 0) → (∀ i, β (rW i) = 0) → β ci = 0 →
        L.mulVec (ket β) = bitSign (tableBits 1 f
          ((localIdx rXl β : ℕ) + 2 ^ s * (localIdx rXh β : ℕ)) 0) • ket β := by
  obtain ⟨RC, hKC, hRC, -⟩ := exists_lowerKraus_compileList v
    (leafC m s f rXl rXh rW rD ci)
  obtain ⟨RU, hKU, hRU, -⟩ := exists_lowerKraus_compileList v
    (leafU m s f rXl rXh rW rD ci)
  refine ⟨RU * (Circuit.Z (dataBlock s 1 rD 0 0)).eval.1 * RC, ?_, ?_⟩
  · exact hKC.qSeq ((lowerKraus_circuit _).qSeq hKU)
  · intro β hD hW hci
    obtain ⟨β2, h1, h2, h3⟩ := runList_leaf m s f rXl rXh rW rD ci hDl hDh hDW hhW hiD hiXl β
      hD hW hci
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hRC _ _ h1, ket_Z, h2,
      Matrix.mulVec_smul, hRU _ _ h3]

theorem lkLeafCirc_count_T {Var : Type} (v : Var) (m s : ℕ) (hs : s ≤ m) (f : ℕ → ℕ)
    (rXl : QRegister s n) (rXh rW : QRegister (m - s) n)
    (rD : QRegister (2 ^ s * 1) n) (ci : Wire n) :
    (lkLeafCirc v m s f rXl rXh rW rD ci).count PrimitiveGate.T ≤ ssT m 1 s := by
  have hC := count_T_compileList v (leafC m s f rXl rXh rW rD ci)
  have hU := count_T_compileList v (leafU m s f rXl rXh rW rD ci)
  have h1 : ac (lookupSteps (2 ^ s * 1) rD (m - s) none rXh rW (wideTab s 1 f)) ≤
      2 ^ (m - s) - 1 := andCount_lookupSteps _ _ _ _ _ _ _
  have h2 := ac_swapTree ci 1 (dataBlock s 1 rD) s rXl
  have h3 : ac ((swapTree ci 1 (dataBlock s 1 rD) s rXl).reverse.map Step.inv) + 1 =
      2 ^ s * 1 := aci_swapTree ci 1 (dataBlock s 1 rD) s rXl
  have eC : ((leafC m s f rXl rXh rW rD ci).map Step.andCount).sum =
      ac (lookupSteps (2 ^ s * 1) rD (m - s) none rXh rW (wideTab s 1 f)) +
        ac (swapTree ci 1 (dataBlock s 1 rD) s rXl) := ac_append _ _
  have eU : ((leafU m s f rXl rXh rW rD ci).map Step.andCount).sum =
      ac ((swapTree ci 1 (dataBlock s 1 rD) s rXl).reverse.map Step.inv) +
        ac (lookupSteps (2 ^ s * 1) rD (m - s) none rXh rW (wideTab s 1 f)) := ac_append _ _
  have h4 : 8 * (2 ^ s - 1) * 1 + 8 = 8 * (2 ^ s * 1) := by
    obtain ⟨k, hk⟩ : ∃ k, 2 ^ s = k + 1 := ⟨2 ^ s - 1, by have := @Nat.one_le_two_pow s; omega⟩
    rw [hk, Nat.add_sub_cancel]
    ring
  have hz : (Circuit.Z (dataBlock s 1 rD 0 0)).count PrimitiveGate.T = 0 := by simp
  simp only [lkLeafCirc, DynamicCircuit.count, hz] at *
  unfold ssT
  rw [eC] at hC
  rw [eU] at hU
  omega

theorem lkLeafCirc_count_TOFF {Var : Type} (v : Var) (m s : ℕ) (f : ℕ → ℕ)
    (rXl : QRegister s n) (rXh rW : QRegister (m - s) n)
    (rD : QRegister (2 ^ s * 1) n) (ci : Wire n) :
    (lkLeafCirc v m s f rXl rXh rW rD ci).count PrimitiveGate.TOFF = 0 := by
  have hz : (Circuit.Z (dataBlock s 1 rD 0 0)).count PrimitiveGate.TOFF = 0 := by simp
  simp only [lkLeafCirc, DynamicCircuit.count, hz, count_TOFF_compileList]

/-- The phase leaf on the second workspace of the select-swap lookup. -/
def lkMbl2Leaf {Var : Type} (v : Var) (p : LookupParams) (s s2 : ℕ)
    (hs : s ≤ p.m) (hs2 : s2 ≤ p.m)
    (data : LookupTable p) (rData : QRegister (p.m + p.w) n) {N : ℕ} (rAnc : QRegister N n)
    (hN : 2 ^ s * p.w + (p.m - s) + 1 + (2 ^ s2 * 1 + (p.m - s2) + 1) ≤ N)
    (r : Fin (2 ^ s * p.w) → ZMod 2) : DynamicCircuit Var n :=
  lkLeafCirc v p.m s2 (gTab2 p s (fTab data) r)
    ((rData.slice p.w p.m (by omega)).slice 0 s2 (by omega))
    ((rData.slice p.w p.m (by omega)).slice s2 (p.m - s2) (by omega))
    (rAnc.slice (2 ^ s * p.w + (p.m - s) + 1 + 2 ^ s2 * 1) (p.m - s2) (by omega))
    (rAnc.slice (2 ^ s * p.w + (p.m - s) + 1) (2 ^ s2 * 1) (by omega))
    (rAnc ⟨2 ^ s * p.w + (p.m - s) + 1 + 2 ^ s2 * 1 + (p.m - s2), by omega⟩)

end

open QuantumComputation QuantumComputation.Specs Matrix Finset
open QuantumComputation.Specs.ArcsinImpl
open Operator QProg Function
open QC14.Catalytic QC14.GivensPlane QC14.RowProgram
open QuantumComputation.Specs.SelectSwapImpl QuantumComputation.Specs.Mbl2Impl
open scoped Matrix

variable {n : ℕ}

/-- A Kraus ket fact on clean scratch is a `CatKet` (the catalyst is untouched). -/
theorem lkCatKet_of_kraus {Var : Type} [DecidableEq Var] [NeZero (2 ^ n)] {k m b : ℕ}
    (rT : QRegister k n) (rS : QRegister m n) (rCat : QRegister b n)
    (hsc : rS.DisjointWires rCat) {P : QProg Var (2 ^ n)}
    {R : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ} (U : Unitary (2 ^ k))
    (hP : ArcsinImpl.LowerKraus P R)
    (h : ∀ β, localIdx rS β = 0 → R *ᵥ ket β = (rT.embedUnitary U).1 *ᵥ ket β) :
    CatKet rT rS rCat hsc P U := by
  refine ⟨R, hP, fun β hβ ↦ ?_⟩
  have h0 := (localIdx_concat_zero rS rCat hsc β hβ).1
  have hCS := QRegister.disjoint_comm.mp hsc
  unfold catalystKet
  rw [Matrix.mulVec_sum, Matrix.mulVec_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [Matrix.mulVec_smul, Matrix.mulVec_smul,
    h (writeReg β rCat (basisBits b y))
      (by rw [localIdx_writeReg_of_disjoint β rCat rS hCS]; exact h0)]

/-- `Mbl2Impl.mbl2Prog` over any variable type (measurement variable `v`). -/
noncomputable def lkMbl2Prog {Var : Type} (v : Var) (p : LookupParams) (s s2 : ℕ) (hs : s ≤ p.m)
    (hs2 : s2 ≤ p.m) (data : LookupTable p) (rData : QRegister (p.m + p.w) n) {N : ℕ}
    (rAnc : QRegister N n)
    (hN : 2 ^ s * p.w + (p.m - s) + 1 + (2 ^ s2 * 1 + (p.m - s2) + 1) ≤ N) :
    DynamicCircuit Var n :=
  .seq (TableLookupSteps.compileList v (mbl2Stage1 p s hs (fTab data) rData
      (rAnc.slice 0 (2 ^ s * p.w) (by omega)) (rAnc.slice (2 ^ s * p.w) (p.m - s) (by omega))
      (rAnc ⟨2 ^ s * p.w + (p.m - s), by omega⟩)))
    (lkMbuTree v (fun i ↦ rAnc.slice 0 (2 ^ s * p.w) (by omega) i)
      (lkMbl2Leaf v p s s2 hs hs2 data rData rAnc hN) (List.finRange (2 ^ s * p.w)) (fun _ ↦ 0))

theorem lkMbl2Prog_eq (p : LookupParams) (s s2 : ℕ) (hs : s ≤ p.m) (hs2 : s2 ≤ p.m)
    (data : LookupTable p) (rData : QRegister (p.m + p.w) n) {N : ℕ} (rAnc : QRegister N n)
    (hN : 2 ^ s * p.w + (p.m - s) + 1 + (2 ^ s2 * 1 + (p.m - s2) + 1) ≤ N) :
    lkMbl2Prog (TableLookup.Var.v 0) p s s2 hs hs2 data rData rAnc hN =
      mbl2Prog p s s2 hs hs2 data rData rAnc hN := by
  simp only [lkMbl2Prog, mbl2Prog, lkMbl2Leaf, mbl2Leaf, lkLeafCirc, MbuImpl.leafCirc,
    lkMbuTree_eq] <;> rfl

/-- The select-swap lookup XORs `data.extend x` into the target on every clean basis ket. -/
theorem lkMbl2Prog_kraus {Var : Type} [DecidableEq Var] [NeZero (2 ^ n)] (v : Var)
    (p : LookupParams) (s s2 : ℕ) (hs : s ≤ p.m) (hs2 : s2 ≤ p.m) (data : LookupTable p)
    (rData : QRegister (p.m + p.w) n) {N : ℕ} (rAnc : QRegister N n)
    (hN : 2 ^ s * p.w + (p.m - s) + 1 + (2 ^ s2 * 1 + (p.m - s2) + 1) ≤ N)
    (hd : rData.DisjointWires rAnc) :
    ∃ R : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ,
      ArcsinImpl.LowerKraus (lkMbl2Prog v p s s2 hs hs2 data rData rAnc hN).compile R ∧
      ∀ β, localIdx rAnc β = 0 →
        R *ᵥ ket β = ket (writeReg β rData
          (basisBits (p.m + p.w) (tableXorPerm data.extend (localIdx rData β)))) := by
  change ∃ R : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ,
    TableLookupSteps.LowerKraus (lkMbl2Prog v p s s2 hs hs2 data rData rAnc hN).compile R ∧
    ∀ β, TableLookupSteps.localIdx rAnc β = 0 →
      R *ᵥ TableLookupSteps.ket β = TableLookupSteps.ket (TableLookupSteps.writeReg β rData
        (basisBits (p.m + p.w) (tableXorPerm data.extend (TableLookupSteps.localIdx rData β))))
  have hDA : ∀ {a b : ℕ} (r : QRegister a (p.m + p.w)) (r' : QRegister b N),
      (rAnc.compose r').DisjointWires (rData.compose r) := fun _ _ ↦
    QRegister.disjoint_comm.mp ((hd.compose_left _).compose_right _)
  have hXA : ∀ {a b : ℕ} (r : QRegister a p.m) (r' : QRegister b N),
      (rAnc.compose r').DisjointWires ((rData.slice p.w p.m (by omega)).compose r) :=
    fun r r' ↦ QRegister.disjoint_comm.mp
      (((hd.compose_left (QRegister.block p.w p.m (by omega))).compose_left r).compose_right r')
  have hx : ∀ γ : BitAssignment n, (TableLookupSteps.localIdx (TableLookupImpl.addrReg p rData) γ : ℕ) =
      (TableLookupSteps.localIdx (rData.slice p.w s (by omega)) γ : ℕ) +
        2 ^ s * (TableLookupSteps.localIdx (rData.slice (p.w + s) (p.m - s) (by omega)) γ : ℕ) := fun γ ↦ by
    rw [TableLookupSteps.localIdx_val_split (TableLookupImpl.addrReg p rData) s (p.m - s) (by omega)]
    simp only [TableLookupSteps.localIdx_slice_slice, add_zero]
  have hxh : ∀ γ : BitAssignment n,
      (TableLookupSteps.localIdx ((rData.slice p.w p.m (by omega)).slice 0 s2 (by omega)) γ : ℕ) +
        2 ^ s2 * (TableLookupSteps.localIdx ((rData.slice p.w p.m (by omega)).slice s2
          (p.m - s2) (by omega)) γ : ℕ) =
        (TableLookupSteps.localIdx (rData.slice p.w p.m (by omega)) γ : ℕ) := fun γ ↦
    (TableLookupSteps.localIdx_val_split (rData.slice p.w p.m (by omega)) s2 (p.m - s2)
      (by omega) γ).symm
  have hDl : (rAnc.slice 0 (2 ^ s * p.w) (by omega)).DisjointWires
      (rData.slice p.w s (by omega)) := hDA _ _
  have hDh : (rAnc.slice 0 (2 ^ s * p.w) (by omega)).DisjointWires
      (rData.slice (p.w + s) (p.m - s) (by omega)) := hDA _ _
  obtain ⟨R1, hK1, hR1, -⟩ := TableLookupSteps.exists_lowerKraus_compileList v (mbl2Stage1 p s hs (fTab data)
    rData (rAnc.slice 0 (2 ^ s * p.w) (by omega)) (rAnc.slice (2 ^ s * p.w) (p.m - s) (by omega))
    (rAnc ⟨2 ^ s * p.w + (p.m - s), by omega⟩))
  obtain ⟨R2, hK2, hR2⟩ := lkMbuTree_kraus v (fun i ↦ rAnc.slice 0 (2 ^ s * p.w) (by omega) i)
    (lkMbl2Leaf v p s s2 hs hs2 data rData rAnc hN)
    (fun i γ ↦ swTab s p.w (fTab data) (TableLookupSteps.localIdx (rData.slice p.w s (by omega)) γ : ℕ)
      (TableLookupSteps.localIdx (rData.slice (p.w + s) (p.m - s) (by omega)) γ : ℕ) i)
    (fun γ ↦ ∀ k : Fin N, 2 ^ s * p.w + (p.m - s) + 1 ≤ k.val → γ (rAnc k) = 0)
    (fun i j h ↦ (rAnc.slice 0 (2 ^ s * p.w) (by omega)).wires.injective h)
    (fun γ i a h k hk ↦ by
      rw [Function.update_of_ne]
      · exact h k hk
      · intro e
        have := rAnc.wires.injective e
        have h2 : 0 + (i : ℕ) = (k : ℕ) := (congrArg Fin.val this).symm
        have h3 := i.isLt
        omega)
    (fun γ i j a ↦ by
      simp only [TableLookupSteps.localIdx_update_of_not_mem _ γ (TableLookupSteps.not_mem_of_disjoint hDl i) a,
        TableLookupSteps.localIdx_update_of_not_mem _ γ (TableLookupSteps.not_mem_of_disjoint hDh i) a])
    (fun r ↦ by
      obtain ⟨L, hL, hLk⟩ := lkLeafCirc_kraus v p.m s2 (gTab2 p s (fTab data) r)
        ((rData.slice p.w p.m (by omega)).slice 0 s2 (by omega))
        ((rData.slice p.w p.m (by omega)).slice s2 (p.m - s2) (by omega))
        (rAnc.slice (2 ^ s * p.w + (p.m - s) + 1 + 2 ^ s2 * 1) (p.m - s2) (by omega))
        (rAnc.slice (2 ^ s * p.w + (p.m - s) + 1) (2 ^ s2 * 1) (by omega))
        (rAnc ⟨2 ^ s * p.w + (p.m - s) + 1 + 2 ^ s2 * 1 + (p.m - s2), by omega⟩)
        (hXA _ _) (hXA _ _)
        (QRegister.slice_disjoint_of_le rAnc _ _ _ _ (by omega) (by omega) (by omega))
        (QRegister.disjoint_comm.mp (hXA _ _))
        (TableLookupSteps.apply_not_mem_slice rAnc _ (2 ^ s * p.w + (p.m - s) + 1) _ (by omega) (Or.inr (by simp)))
        (fun ⟨i, h⟩ ↦ ((hd.compose_left (QRegister.block p.w p.m (by omega))).compose_left
          (QRegister.block 0 s2 (by omega))).ne i _ h)
      refine ⟨L, hL, fun γ hγ ↦ ?_⟩
      have hD0 : ∀ i : Fin (2 ^ s2 * 1), γ (rAnc.slice (2 ^ s * p.w + (p.m - s) + 1)
          (2 ^ s2 * 1) (by omega) i) = 0 := fun i ↦ by
        have := i.isLt
        exact hγ ⟨2 ^ s * p.w + (p.m - s) + 1 + i, by omega⟩ (Nat.le_add_right _ _)
      have hW0 : ∀ i : Fin (p.m - s2), γ (rAnc.slice (2 ^ s * p.w + (p.m - s) + 1 +
          2 ^ s2 * 1) (p.m - s2) (by omega) i) = 0 := fun i ↦ by
        have := i.isLt
        exact hγ ⟨2 ^ s * p.w + (p.m - s) + 1 + 2 ^ s2 * 1 + i, by omega⟩
          (by change _ ≤ 2 ^ s * p.w + (p.m - s) + 1 + 2 ^ s2 * 1 + (i : ℕ); omega)
      have hc0 : γ (rAnc ⟨2 ^ s * p.w + (p.m - s) + 1 + 2 ^ s2 * 1 + (p.m - s2),
          by omega⟩) = 0 :=
        hγ _ (by change _ ≤ 2 ^ s * p.w + (p.m - s) + 1 + 2 ^ s2 * 1 + (p.m - s2); omega)
      rw [hLk γ hD0 hW0 hc0, hxh γ, gTab2_bit]
      have hx' : (TableLookupSteps.localIdx (rData.slice p.w p.m (by omega)) γ : ℕ) =
          (TableLookupSteps.localIdx (rData.slice p.w s (by omega)) γ : ℕ) +
            2 ^ s * (TableLookupSteps.localIdx (rData.slice (p.w + s) (p.m - s) (by omega)) γ : ℕ) := hx γ
      obtain ⟨hm, hdv⟩ := split_mod_div _ (TableLookupSteps.localIdx (rData.slice (p.w + s) (p.m - s)
        (by omega)) γ : ℕ) s (TableLookupSteps.localIdx (rData.slice p.w s (by omega)) γ).isLt
      rw [hx', hm, hdv])
    (List.finRange (2 ^ s * p.w)) (List.nodup_finRange _) (fun _ ↦ 0)
  refine ⟨R2 * R1, hK1.qSeq hK2, fun β h0 ↦ ?_⟩ -- CHECK
  have hclean := TableLookupSteps.eq_zero_of_localIdx_eq_zero rAnc β h0
  have hD0 : ∀ i, β (rAnc.slice 0 (2 ^ s * p.w) (by omega) i) = 0 := fun _ ↦ hclean _
  have hW0 : ∀ i, β (rAnc.slice (2 ^ s * p.w) (p.m - s) (by omega) i) = 0 := fun _ ↦ hclean _
  have hlYs : (rData.slice p.w s (by omega)).DisjointWires (rData.slice 0 p.w (by omega)) :=
    QRegister.disjoint_comm.mp
      (QRegister.slice_disjoint_of_le rData _ _ _ _ (by omega) (by omega) (by omega))
  have hhYs : (rData.slice (p.w + s) (p.m - s) (by omega)).DisjointWires
      (rData.slice 0 p.w (by omega)) :=
    QRegister.disjoint_comm.mp
      (QRegister.slice_disjoint_of_le rData _ _ _ _ (by omega) (by omega) (by omega))
  obtain ⟨β1, hrun, hfr, hY, hDc⟩ := runList_mbl2Stage1 p s hs (fTab data) rData
    (rAnc.slice 0 (2 ^ s * p.w) (by omega))
    (rAnc.slice (2 ^ s * p.w) (p.m - s) (by omega)) (rAnc ⟨2 ^ s * p.w + (p.m - s), by omega⟩)
    hDl hDh
    (QRegister.slice_disjoint_of_le rAnc _ _ _ _ (by omega) (by omega) (by omega)) (hDA _ _)
    hlYs
    (QRegister.disjoint_comm.mp (hDA _ _))
    (TableLookupSteps.apply_not_mem_slice rAnc _ 0 _ (by omega) (Or.inr (by simp)))
    (fun ⟨_, h⟩ ↦ hd.ne _ _ h)
    β hD0 hW0 (hclean _)
  set rD := rAnc.slice 0 (2 ^ s * p.w) (by omega) with hrD
  set rXl := rData.slice p.w s (by omega) with hrXl
  set rXh := rData.slice (p.w + s) (p.m - s) (by omega) with hrXh
  set rY := rData.slice 0 p.w (by omega) with hrY
  have hDY : rD.DisjointWires rY := hDA _ _
  have hYA : rY.DisjointWires rAnc := hd.compose_left _
  have hG : ∀ k : Fin N, 2 ^ s * p.w + (p.m - s) + 1 ≤ k.val → β1 (rAnc k) = 0 := by
    intro k hk
    rw [hfr _ (TableLookupSteps.apply_not_mem_slice rAnc k 0 _ (by omega) (Or.inr (by omega)))
      (fun ⟨i, h⟩ ↦ hYA.ne i k h)]
    exact hclean k
  have hloc : ∀ {a : ℕ} (r : QRegister a n), (∀ i, r i ∉ Set.range rD.wires) →
      (∀ i, r i ∉ Set.range rY.wires) →
      TableLookupSteps.localIdx r β1 = TableLookupSteps.localIdx r β := fun r h1 h2 ↦ by
    simp only [TableLookupSteps.localIdx]
    congr 1
    funext i
    exact hfr _ (h1 i) (h2 i)
  have hl1 : TableLookupSteps.localIdx rXl β1 = TableLookupSteps.localIdx rXl β :=
    hloc _ (fun i ↦ TableLookupSteps.not_mem_of_disjoint (QRegister.disjoint_comm.mp hDl) i)
      (fun i ↦ TableLookupSteps.not_mem_of_disjoint hlYs i)
  have hl2 : TableLookupSteps.localIdx rXh β1 = TableLookupSteps.localIdx rXh β :=
    hloc _ (fun i ↦ TableLookupSteps.not_mem_of_disjoint (QRegister.disjoint_comm.mp hDh) i)
      (fun i ↦ TableLookupSteps.not_mem_of_disjoint hhYs i)
  have hcond : ∀ i ∈ List.finRange (2 ^ s * p.w),
      β1 (rD i) = swTab s p.w (fTab data) (TableLookupSteps.localIdx rXl β1 : ℕ)
        (TableLookupSteps.localIdx rXh β1 : ℕ) i := by
    intro i _
    rw [hl1, hl2]
    exact hDc i
  rw [← Matrix.mulVec_mulVec, hR1 _ _ hrun, hR2 _ hG, if_pos hcond]
  simp only [zero_mul, Finset.sum_const_zero, TableLookupSteps.bitSign, if_true, one_smul]
  rw [MblImpl.zeroL_finRange', ← target_xor_eq data rData β]
  congr 1
  funext q
  by_cases hvD : q ∈ Set.range rD.wires
  · obtain ⟨i, rfl⟩ := hvD
    rw [TableLookupSteps.writeReg_apply_reg,
      TableLookupSteps.writeReg_apply_of_not_mem _ _ _ _ (TableLookupSteps.not_mem_of_disjoint hDY i), hD0 i]
  · by_cases hvY : q ∈ Set.range rY.wires
    · obtain ⟨i, rfl⟩ := hvY
      rw [TableLookupSteps.writeReg_apply_of_not_mem _ _ _ _
          (TableLookupSteps.not_mem_of_disjoint (QRegister.disjoint_comm.mp hDY) i),
        hY i, TableLookupSteps.writeReg_apply_reg, ← hx β]
      exact congrArg (β (rY i) + ·)
        (congrFun (hbits data _ (TableLookupSteps.localIdx (TableLookupImpl.addrReg p rData) β).isLt) i)
    · rw [TableLookupSteps.writeReg_apply_of_not_mem _ _ _ _ hvD,
        TableLookupSteps.writeReg_apply_of_not_mem _ _ _ _ hvY,
        hfr q hvD hvY]

theorem lkMbl2Prog_count {Var : Type} (v : Var) (p : LookupParams) (s s2 : ℕ) (hs : s ≤ p.m)
    (hs2 : s2 ≤ p.m) (data : LookupTable p) (rData : QRegister (p.m + p.w) n) {N : ℕ}
    (rAnc : QRegister N n)
    (hN : 2 ^ s * p.w + (p.m - s) + 1 + (2 ^ s2 * 1 + (p.m - s2) + 1) ≤ N) :
    (lkMbl2Prog v p s s2 hs hs2 data rData rAnc hN).count PrimitiveGate.TOFF = 0 ∧
      (lkMbl2Prog v p s s2 hs hs2 data rData rAnc hN).count PrimitiveGate.T ≤
        mbl2T p.m p.w s s2 := by
  constructor
  · have h3 := lkMbuTree_count v (fun i ↦ rAnc.slice 0 (2 ^ s * p.w) (by omega) i)
        (lkMbl2Leaf v p s s2 hs hs2 data rData rAnc hN) PrimitiveGate.TOFF 0
        (fun q ↦ by simp) (fun q ↦ by simp)
        (fun r ↦ (lkLeafCirc_count_TOFF v _ _ _ _ _ _ _ _).le) (List.finRange (2 ^ s * p.w))
        (fun _ ↦ 0)
    have h1 := TableLookupSteps.count_TOFF_compileList v (mbl2Stage1 p s hs (fTab data) rData
        (rAnc.slice 0 (2 ^ s * p.w) (by omega)) (rAnc.slice (2 ^ s * p.w) (p.m - s) (by omega))
        (rAnc ⟨2 ^ s * p.w + (p.m - s), by omega⟩))
    unfold lkMbl2Prog
    simp only [DynamicCircuit.count]
    omega
  · unfold mbl2T
    have h1 := TableLookupSteps.count_T_compileList v (mbl2Stage1 p s hs (fTab data) rData
        (rAnc.slice 0 (2 ^ s * p.w) (by omega)) (rAnc.slice (2 ^ s * p.w) (p.m - s) (by omega))
        (rAnc ⟨2 ^ s * p.w + (p.m - s), by omega⟩))
    have h2 := mbl2Stage1_ac p s hs (fTab data) rData
        (rAnc.slice 0 (2 ^ s * p.w) (by omega)) (rAnc.slice (2 ^ s * p.w) (p.m - s) (by omega))
        (rAnc ⟨2 ^ s * p.w + (p.m - s), by omega⟩)
    have h3 : (lkMbuTree v (fun i ↦ rAnc.slice 0 (2 ^ s * p.w) (by omega) i)
        (lkMbl2Leaf v p s s2 hs hs2 data rData rAnc hN) (List.finRange (2 ^ s * p.w))
        (fun _ ↦ 0)).count PrimitiveGate.T ≤ ssT p.m 1 s2 :=
      lkMbuTree_count v _ _ _ _ (fun q ↦ by simp) (fun q ↦ by simp)
        (fun r ↦ lkLeafCirc_count_T v _ _ hs2 _ _ _ _ _ _) _ _
    have e : ((mbl2Stage1 p s hs (fTab data) rData
        (rAnc.slice 0 (2 ^ s * p.w) (by omega)) (rAnc.slice (2 ^ s * p.w) (p.m - s) (by omega))
        (rAnc ⟨2 ^ s * p.w + (p.m - s), by omega⟩)).map TableLookupSteps.Step.andCount).sum =
        ac (mbl2Stage1 p s hs (fTab data) rData
        (rAnc.slice 0 (2 ^ s * p.w) (by omega)) (rAnc.slice (2 ^ s * p.w) (p.m - s) (by omega))
        (rAnc ⟨2 ^ s * p.w + (p.m - s), by omega⟩)) := rfl
    rw [e] at h1
    have h4 : 4 * (2 ^ s - 1) * p.w + 4 * p.w = 4 * (2 ^ s * p.w) := by
      obtain ⟨k, hk⟩ : ∃ k, 2 ^ s = k + 1 := ⟨2 ^ s - 1, by have := @Nat.one_le_two_pow s; omega⟩
      rw [hk, Nat.add_sub_cancel]
      ring
    unfold lkMbl2Prog
    simp only [DynamicCircuit.count]
    omega

/-- `MbuImpl.mbuProg` over any variable type (measurement variable `v`). -/
noncomputable def lkMbuProg {Var : Type} (v : Var) (p : LookupParams) (s : ℕ) (hs : s ≤ p.m)
    (data : LookupTable p) (rData : QRegister (p.m + p.w) n) {N : ℕ} (rAnc : QRegister N n)
    (hN : 2 ^ s * 1 + (p.m - s) + 1 ≤ N) : DynamicCircuit Var n :=
  lkMbuTree v (fun i ↦ TableLookupImpl.targetReg p rData i)
    (fun r ↦ lkLeafCirc v p.m s (MbuImpl.maskTab p data r) (rData.slice p.w s (by omega))
      (rData.slice (p.w + s) (p.m - s) (by omega))
      (rAnc.slice (2 ^ s * 1) (p.m - s) (by omega)) (rAnc.slice 0 (2 ^ s * 1) (by omega))
      (rAnc ⟨2 ^ s * 1 + (p.m - s), by omega⟩))
    (List.finRange p.w) (fun _ ↦ 0)

theorem lkMbuProg_eq (p : LookupParams) (s : ℕ) (hs : s ≤ p.m) (data : LookupTable p)
    (rData : QRegister (p.m + p.w) n) {N : ℕ} (rAnc : QRegister N n)
    (hN : 2 ^ s * 1 + (p.m - s) + 1 ≤ N) :
    lkMbuProg (TableLookup.Var.v 0) p s hs data rData rAnc hN =
      MbuImpl.mbuProg p s hs data rData rAnc hN := by
  simp only [lkMbuProg, MbuImpl.mbuProg, lkLeafCirc, MbuImpl.leafCirc, lkMbuTree_eq] <;> rfl

/-- The measured unlookup clears the target on every clean basis ket whose target holds the table
value (`unlookupValidInputs`). -/
theorem lkMbuProg_kraus {Var : Type} [DecidableEq Var] [NeZero (2 ^ n)] (v : Var)
    (p : LookupParams) (s : ℕ) (hs : s ≤ p.m) (data : LookupTable p)
    (rData : QRegister (p.m + p.w) n) {N : ℕ} (rAnc : QRegister N n)
    (hN : 2 ^ s * 1 + (p.m - s) + 1 ≤ N) (hd : rData.DisjointWires rAnc) :
    ∃ R : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ,
      ArcsinImpl.LowerKraus (lkMbuProg v p s hs data rData rAnc hN).compile R ∧
      ∀ β, localIdx rAnc β = 0 → localIdx rData β ∈ unlookupValidInputs data →
        R *ᵥ ket β = ket (writeReg β rData
          (basisBits (p.m + p.w) (tableXorPerm data.extend (localIdx rData β)))) := by
  change ∃ R : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ,
    TableLookupSteps.LowerKraus (lkMbuProg v p s hs data rData rAnc hN).compile R ∧
    ∀ β, TableLookupSteps.localIdx rAnc β = 0 →
      TableLookupSteps.localIdx rData β ∈ unlookupValidInputs data →
      R *ᵥ TableLookupSteps.ket β = TableLookupSteps.ket (TableLookupSteps.writeReg β rData
        (basisBits (p.m + p.w) (tableXorPerm data.extend (TableLookupSteps.localIdx rData β))))
  have hDA : ∀ {a b : ℕ} (r : QRegister a (p.m + p.w)) (r' : QRegister b N),
      (rAnc.compose r').DisjointWires (rData.compose r) := fun _ _ ↦
    QRegister.disjoint_comm.mp ((hd.compose_left _).compose_right _)
  have hTA : (TableLookupImpl.targetReg p rData).DisjointWires rAnc := hd.compose_left _
  have hYX : (TableLookupImpl.targetReg p rData).DisjointWires (TableLookupImpl.addrReg p rData) :=
    rData.slice_disjoint_of_le 0 p.w p.w p.m _ _ (by omega)
  have hx : ∀ γ : BitAssignment n, (TableLookupSteps.localIdx (TableLookupImpl.addrReg p rData) γ : ℕ) =
      (TableLookupSteps.localIdx (rData.slice p.w s (by omega)) γ : ℕ) +
        2 ^ s * (TableLookupSteps.localIdx (rData.slice (p.w + s) (p.m - s) (by omega)) γ : ℕ) := fun γ ↦ by
    rw [TableLookupSteps.localIdx_val_split (TableLookupImpl.addrReg p rData) s (p.m - s) (by omega)]
    simp only [TableLookupSteps.localIdx_slice_slice, add_zero]
  obtain ⟨R, hK, hR⟩ := lkMbuTree_kraus v (fun i ↦ TableLookupImpl.targetReg p rData i)
    (fun r ↦ lkLeafCirc v p.m s (MbuImpl.maskTab p data r) (rData.slice p.w s (by omega))
      (rData.slice (p.w + s) (p.m - s) (by omega))
      (rAnc.slice (2 ^ s * 1) (p.m - s) (by omega)) (rAnc.slice 0 (2 ^ s * 1) (by omega))
      (rAnc ⟨2 ^ s * 1 + (p.m - s), by omega⟩))
    (fun i γ ↦ TableLookupImpl.lookupWords data (TableLookupSteps.localIdx (TableLookupImpl.addrReg p rData) γ) i)
    (fun γ ↦ TableLookupSteps.localIdx rAnc γ = 0)
    (fun i j h ↦ (TableLookupImpl.targetReg p rData).wires.injective h)
    (fun γ i a h ↦ by
      rw [TableLookupSteps.localIdx_update_of_not_mem rAnc γ (TableLookupSteps.not_mem_of_disjoint hTA i) a]
      exact h)
    (fun γ i j a ↦ by
      simp only [TableLookupSteps.localIdx_update_of_not_mem (TableLookupImpl.addrReg p rData) γ
        (TableLookupSteps.not_mem_of_disjoint hYX i) a])
    (fun r ↦ by
      obtain ⟨L, hL, hLk⟩ := lkLeafCirc_kraus v p.m s (MbuImpl.maskTab p data r)
        (rData.slice p.w s (by omega)) (rData.slice (p.w + s) (p.m - s) (by omega))
        (rAnc.slice (2 ^ s * 1) (p.m - s) (by omega)) (rAnc.slice 0 (2 ^ s * 1) (by omega))
        (rAnc ⟨2 ^ s * 1 + (p.m - s), by omega⟩)
        (hDA _ _) (hDA _ _)
        (QRegister.slice_disjoint_of_le rAnc _ _ _ _ (by omega) (by omega) (by omega))
        (QRegister.disjoint_comm.mp (hDA _ _))
        (TableLookupSteps.apply_not_mem_slice rAnc _ 0 _ (by omega) (Or.inr (by simp)))
        (fun ⟨_, h⟩ ↦ hd.ne _ _ h)
      refine ⟨L, hL, fun γ hγ ↦ ?_⟩
      have hcl := TableLookupSteps.eq_zero_of_localIdx_eq_zero rAnc γ hγ
      rw [hLk γ (fun _ ↦ hcl _) (fun _ ↦ hcl _) (hcl _), ← hx γ, MbuImpl.maskTab_bit])
    (List.finRange p.w) (List.nodup_finRange _) (fun _ ↦ 0)
  refine ⟨R, hK, fun β h0 hmem ↦ ?_⟩ -- CHECK
  rw [hR β h0, if_pos (fun i _ ↦ MbuImpl.target_eq_of_valid data rData β hmem i)]
  simp only [zero_mul, Finset.sum_const_zero, TableLookupSteps.bitSign, if_true, one_smul]
  rw [MbuImpl.zeroL_finRange, ← target_xor_eq data rData β]
  congr 2
  funext i
  rw [MbuImpl.target_eq_of_valid data rData β hmem i, CharTwo.add_self_eq_zero]

theorem lkMbuProg_count {Var : Type} (v : Var) (p : LookupParams) (s : ℕ) (hs : s ≤ p.m)
    (data : LookupTable p) (rData : QRegister (p.m + p.w) n) {N : ℕ} (rAnc : QRegister N n)
    (hN : 2 ^ s * 1 + (p.m - s) + 1 ≤ N) :
    (lkMbuProg v p s hs data rData rAnc hN).count PrimitiveGate.TOFF = 0 ∧
      (lkMbuProg v p s hs data rData rAnc hN).count PrimitiveGate.T ≤ ssT p.m 1 s := by
  constructor
  · have := lkMbuTree_count v (fun i ↦ TableLookupImpl.targetReg p rData i)
      (fun r ↦ lkLeafCirc v p.m s (MbuImpl.maskTab p data r) (rData.slice p.w s (by omega))
        (rData.slice (p.w + s) (p.m - s) (by omega))
        (rAnc.slice (2 ^ s * 1) (p.m - s) (by omega)) (rAnc.slice 0 (2 ^ s * 1) (by omega))
        (rAnc ⟨2 ^ s * 1 + (p.m - s), by omega⟩)) PrimitiveGate.TOFF 0
      (fun q ↦ by simp) (fun q ↦ by simp)
      (fun r ↦ (lkLeafCirc_count_TOFF v _ _ _ _ _ _ _ _).le) (List.finRange p.w) (fun _ ↦ 0)
    exact Nat.le_zero.mp this
  · unfold lkMbuProg
    exact lkMbuTree_count v _ _ _ _ (fun q ↦ by simp) (fun q ↦ by simp)
      (fun r ↦ lkLeafCirc_count_T v _ _ hs _ _ _ _ _ _) _ _

end QC14.LookupKraus
