module

public import THC.SelectQ
public import THC.LookupKraus
public import THC.AliasCircuitM

/-!
# SELECT with a measured lookup and a measured unlookup (QC14, P4.5)

A drop-in replacement for P4.2's `SelectQ.selectQ`: the same operator `selectOpL`
(`selectR_catKet`, the statement of `selectQ_catKet` on a larger scratch), at
`T ≤ 16 (N − 1)(beth − 1) + 16 N + selLkT bI (N · beth + 2)` (`selectR_count`) instead of
`... + 8 · 2^bI`. At Reiher (`bI = 10`) the lookup part is `2044 + 368 + 368 = 2780` instead of
`8192`.

Construction (lead design): `selectQ` with its two `ulookup` QROMs (steps 1 and 10 of
`THC/SelectQ.lean`) replaced by the owner's measured lookups of `THC/LookupKraus.lean`:

1. `lkMbl2Prog v p 0 ((bI − 1) / 2)` with `p.m = bI − 1`, `p.w = N · beth + 2`, table `sqTab`
   (as a `LookupTable p`), data register `rData = rX ++ (index bits 1 .. bI − 1)` (target first,
   address high, as `lkMbl2Prog` expects), ancilla a fresh scratch block `rL`. By
   `lkMbl2Prog_kraus` it XORs `sqTab ℓ` into `rX` for every value of `rX` (any target value),
   so on the enlarged target `rTI ++ rX` it is one unitary (`LookupKraus.lkCatKet_of_kraus`).
2. `SelectQ.sqMid` unchanged on the `selQScr` slice of the scratch (`sqMid_cat` is already a
   `CatKet` on `rTI ++ rX` for any word value).
3. `lkMbuProg v p ((bI − 1) / 2)` on the same `rData`, ancilla `rL`. After step 2 the words hold
   `sqTab ℓ` again (the cascades, `CZ(e)`, `Z(sg)` and the `CSWAP`s keep `rX` and the address
   bits), so the input is in `unlookupValidInputs` and `lkMbuProg_kraus` clears `rX`.

Step 3 is not a `CatKet` on all inputs; the proof of `selectR_catKet` composes the Kraus operators
(`LowerKraus.qSeq`) and evaluates them on `catalystKet rCat β` directly, as `CatKet.seq` does,
using that every basis ket in the expansion after steps 1 and 2 has `rX = sqTab ℓ`.

Scratch `selRScr = selQScr + selLkScr`: the `SelectQ` scratch first (words, flags, kick scratch,
the `bI` wires of which `sqRA 0` is the `CSWAP` work wire), then the lookup ancilla `rL` of
`selLkScr N bI beth = (N · beth + 2) + (bI − 1) + 1 + (2^((bI−1)/2) + (bI − 1 − (bI−1)/2) + 1)`
wires, enough for both `lkMbl2Prog` (`hN` with `s = 0`) and `lkMbuProg`. Only the statements of
`selectR_catKet` and `selectR_count` are fixed; the worker chooses the definition of `selectR`.
-/

@[expose] public section

namespace QC14.SelectR

open QuantumComputation QuantumComputation.Specs Matrix Finset
open QuantumComputation.Specs.ArcsinImpl
open QuantumComputation.Specs.SelectSwapImpl QuantumComputation.Specs.Mbl2Impl
open Operator QProg Function
open QC14.Catalytic QC14.GivensPlane QC14.GivensCascade QC14.SpinBlock QC14.RowProgram
open QC14.SelectRows QC14.SelectL QC14.RegCascade QC14.RegKickS QC14.SelectQ QC14.LookupKraus
open QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution.GivensOps
open QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution.OrbitalBridge
open scoped Matrix

variable {n : ℕ}

/-- `T` of the measured lookup (`s = 0`, `s2 = (bI − 1) / 2`) plus the measured unlookup
(split `(bI − 1) / 2`) of a `w`-bit table on `bI − 1` address bits. -/
def selLkT (bI w : ℕ) : ℕ :=
  mbl2T (bI - 1) w 0 ((bI - 1) / 2) + ssT (bI - 1) 1 ((bI - 1) / 2)

/-- Lookup ancilla: the `s = 0` select-swap copy `w`, the address scratch, the flag, and the
`s2 = (bI − 1) / 2` clean-up scratch. -/
def selLkScr (N bI beth : ℕ) : ℕ :=
  (N * beth + 2) + (bI - 1) + 1 + (2 ^ ((bI - 1) / 2) + (bI - 1 - (bI - 1) / 2) + 1)

/-- Scratch size: `selQScr` then the lookup ancilla. -/
def selRScr (N bI beth : ℕ) : ℕ := selQScr N bI beth + selLkScr N bI beth

/-- Scratch wires of the `SelectQ` part. -/
def srQ {N bI beth : ℕ} (rS : QRegister (selRScr N bI beth) n) : QRegister (selQScr N bI beth) n :=
  rS.slice 0 (selQScr N bI beth) (by unfold selRScr; omega)

/-- The lookup ancilla. -/
def srL {N bI beth : ℕ} (rS : QRegister (selRScr N bI beth) n) : QRegister (selLkScr N bI beth) n :=
  rS.slice (selQScr N bI beth) (selLkScr N bI beth) (by unfold selRScr; exact le_rfl)

theorem srQ_apply {N bI beth : ℕ} (rS : QRegister (selRScr N bI beth) n)
    (i : Fin (selQScr N bI beth)) :
    srQ rS i = rS ⟨i.val, by unfold selRScr; omega⟩ := by
  rw [srQ, QRegister.slice_apply]; congr 1; exact Fin.ext (Nat.zero_add _)

theorem srL_apply {N bI beth : ℕ} (rS : QRegister (selRScr N bI beth) n)
    (i : Fin (selLkScr N bI beth)) :
    srL rS i = rS ⟨selQScr N bI beth + i.val, by unfold selRScr; omega⟩ :=
  QRegister.slice_apply _ _ _ _ _

theorem srHsc {N bI beth : ℕ} {rS : QRegister (selRScr N bI beth) n} {rCat : QRegister beth n}
    (hsc : rS.DisjointWires rCat) : (srQ rS).DisjointWires rCat :=
  QRegister.disjoint_iff.2 fun i j h ↦ QRegister.disjoint_iff.1 hsc _ j ((srQ_apply rS i).symm.trans h)

theorem srRTI_ne {N bI beth : ℕ} {rTI : QRegister (2 * N + bI) n}
    {rS : QRegister (selRScr N bI beth) n} {rCat : QRegister beth n}
    {hsc : rS.DisjointWires rCat} (hdisj : rTI.DisjointWires (rS.concat rCat hsc))
    (i : Fin (2 * N + bI)) (j : Fin (selRScr N bI beth)) : rTI i ≠ rS j := by
  intro h
  have := QRegister.disjoint_iff.1 hdisj i (Fin.castAdd beth j)
  rw [QRegister.concat_apply_left] at this
  exact this h

theorem srHdisj {N bI beth : ℕ} {rTI : QRegister (2 * N + bI) n}
    {rS : QRegister (selRScr N bI beth) n} {rCat : QRegister beth n}
    {hsc : rS.DisjointWires rCat} (hdisj : rTI.DisjointWires (rS.concat rCat hsc)) :
    rTI.DisjointWires ((srQ rS).concat rCat (srHsc hsc)) := by
  apply QRegister.disjoint_iff.2
  intro i j
  induction j using Fin.addCases with
  | left a =>
      rw [QRegister.concat_apply_left, srQ_apply]
      exact srRTI_ne hdisj i _
  | right c =>
      rw [QRegister.concat_apply_right]
      have := QRegister.disjoint_iff.1 hdisj i (Fin.natAdd _ c)
      rwa [QRegister.concat_apply_right] at this

/-- The lookup wires: those of `SelectQ.sqWires` on the `selQScr` slice. -/
abbrev srW {N bI beth : ℕ} (hbI : 1 ≤ bI) (rTI : QRegister (2 * N + bI) n)
    (rS : QRegister (selRScr N bI beth) n) (rCat : QRegister beth n)
    (hsc : rS.DisjointWires rCat) (hdisj : rTI.DisjointWires (rS.concat rCat hsc)) :
    SelectPauliImpl.Wires (bI - 1) (N * beth + 2) n :=
  sqWires hbI rTI (srQ rS) rCat (srHsc hsc) (srHdisj hdisj)

/-- Lookup parameters: `2^(bI−1)` entries, `bI − 1` address bits, `N · beth + 2` bit words. -/
abbrev srP (N bI beth : ℕ) : LookupParams := QC14.AliasCircuitM.amParams (bI - 1) (N * beth + 2)

/-- The table `sqTab` as a `LookupTable`. -/
noncomputable abbrev srTab {N L : ℕ} (beth bI : ℕ) (k : Fin L → Fin N → ℤ) (s : Fin L → Bool) :
    LookupTable (srP N bI beth) :=
  QC14.AliasCircuitM.amTable (sqTab beth bI k s)

theorem srHN1 (N bI beth : ℕ) :
    2 ^ 0 * (srP N bI beth).w + ((srP N bI beth).m - 0) + 1 +
      (2 ^ ((bI - 1) / 2) * 1 + ((srP N bI beth).m - (bI - 1) / 2) + 1) ≤ selLkScr N bI beth := by
  show 2 ^ 0 * (N * beth + 2) + (bI - 1 - 0) + 1 +
      (2 ^ ((bI - 1) / 2) * 1 + (bI - 1 - (bI - 1) / 2) + 1) ≤ selLkScr N bI beth
  unfold selLkScr
  simp only [pow_zero, one_mul, Nat.sub_zero, mul_one, le_refl]

theorem srHN2 (N bI beth : ℕ) :
    2 ^ ((bI - 1) / 2) * 1 + ((srP N bI beth).m - (bI - 1) / 2) + 1 ≤ selLkScr N bI beth := by
  show 2 ^ ((bI - 1) / 2) * 1 + (bI - 1 - (bI - 1) / 2) + 1 ≤ selLkScr N bI beth
  unfold selLkScr
  omega

theorem srD {N bI beth : ℕ} (hbI : 1 ≤ bI) (rTI : QRegister (2 * N + bI) n)
    (rS : QRegister (selRScr N bI beth) n) (rCat : QRegister beth n)
    (hsc : rS.DisjointWires rCat) (hdisj : rTI.DisjointWires (rS.concat rCat hsc)) :
    (QC14.AliasCircuitM.amReg (srW hbI rTI rS rCat hsc hdisj)).DisjointWires (srL rS) := by
  apply QC14.AliasCircuitM.amReg_disjoint
  · intro i j h
    have h' : sqRX (srQ rS) i = srL rS j := h
    rw [sqRX_apply, srQ_apply, srL_apply] at h'
    have h1 : i.val = selQScr N bI beth + j.val := congrArg Fin.val (rS.wires.injective h')
    have := i.isLt
    have := sqLe1 N bI beth
    omega
  · intro i j h
    rw [srL_apply] at h
    exact srRTI_ne hdisj _ _ h

/-- The measured lookup (`s = 0`). -/
noncomputable def srLoad {Var : Type} (v : Var) (beth : ℕ) {N L bI : ℕ} (hbI : 1 ≤ bI)
    (k : Fin L → Fin N → ℤ) (s : Fin L → Bool) (rTI : QRegister (2 * N + bI) n)
    (rS : QRegister (selRScr N bI beth) n) (rCat : QRegister beth n)
    (hsc : rS.DisjointWires rCat) (hdisj : rTI.DisjointWires (rS.concat rCat hsc)) :
    DynamicCircuit Var n :=
  lkMbl2Prog v (srP N bI beth) 0 ((bI - 1) / 2) (Nat.zero_le _) (Nat.div_le_self _ _)
    (srTab beth bI k s) (QC14.AliasCircuitM.amReg (srW hbI rTI rS rCat hsc hdisj)) (srL rS)
    (srHN1 N bI beth)

/-- The measured unlookup. -/
noncomputable def srUnload {Var : Type} (v : Var) (beth : ℕ) {N L bI : ℕ} (hbI : 1 ≤ bI)
    (k : Fin L → Fin N → ℤ) (s : Fin L → Bool) (rTI : QRegister (2 * N + bI) n)
    (rS : QRegister (selRScr N bI beth) n) (rCat : QRegister beth n)
    (hsc : rS.DisjointWires rCat) (hdisj : rTI.DisjointWires (rS.concat rCat hsc)) :
    DynamicCircuit Var n :=
  lkMbuProg v (srP N bI beth) ((bI - 1) / 2) (Nat.div_le_self _ _)
    (srTab beth bI k s) (QC14.AliasCircuitM.amReg (srW hbI rTI rS rCat hsc hdisj)) (srL rS)
    (srHN2 N bI beth)


/-! ## Kraus facts of the load and the unload -/

theorem srLoad_kraus {Var : Type} [DecidableEq Var] [NeZero (2 ^ n)] (v : Var) (beth : ℕ)
    {N L bI : ℕ} (hbI : 1 ≤ bI)
    (k : Fin L → Fin N → ℤ) (s : Fin L → Bool) (rTI : QRegister (2 * N + bI) n)
    (rS : QRegister (selRScr N bI beth) n) (rCat : QRegister beth n)
    (hsc : rS.DisjointWires rCat) (hdisj : rTI.DisjointWires (rS.concat rCat hsc)) :
    ∃ R, LowerKraus (srLoad v beth hbI k s rTI rS rCat hsc hdisj).compile R ∧
      ∀ γ, localIdx (srL rS) γ = 0 →
        R *ᵥ ket γ = ket (QC14.AliasCircuitM.amFlip (srW hbI rTI rS rCat hsc hdisj) (sqTab beth bI k s) γ) := by
  obtain ⟨R, hR, h⟩ := lkMbl2Prog_kraus v (srP N bI beth) 0 ((bI - 1) / 2) (Nat.zero_le _)
    (Nat.div_le_self _ _) (srTab beth bI k s) (QC14.AliasCircuitM.amReg (srW hbI rTI rS rCat hsc hdisj)) (srL rS)
    (srHN1 N bI beth) (srD hbI rTI rS rCat hsc hdisj)
  exact ⟨R, hR, fun β hz ↦ (h β hz).trans
    (congrArg ket (QC14.AliasCircuitM.amWrite _ (sqTab beth bI k s) β))⟩

theorem srUnload_kraus {Var : Type} [DecidableEq Var] [NeZero (2 ^ n)] (v : Var) (beth : ℕ)
    {N L bI : ℕ} (hbI : 1 ≤ bI)
    (k : Fin L → Fin N → ℤ) (s : Fin L → Bool) (rTI : QRegister (2 * N + bI) n)
    (rS : QRegister (selRScr N bI beth) n) (rCat : QRegister beth n)
    (hsc : rS.DisjointWires rCat) (hdisj : rTI.DisjointWires (rS.concat rCat hsc)) :
    ∃ R, LowerKraus (srUnload v beth hbI k s rTI rS rCat hsc hdisj).compile R ∧
      ∀ γ, localIdx (srL rS) γ = 0 → (∀ i, γ ((srW hbI rTI rS rCat hsc hdisj).sw i) = 0) →
        R *ᵥ ket (QC14.AliasCircuitM.amFlip (srW hbI rTI rS rCat hsc hdisj) (sqTab beth bI k s) γ) = ket γ := by
  obtain ⟨R, hR, h⟩ := lkMbuProg_kraus v (srP N bI beth) ((bI - 1) / 2) (Nat.div_le_self _ _)
    (srTab beth bI k s) (QC14.AliasCircuitM.amReg (srW hbI rTI rS rCat hsc hdisj)) (srL rS) (srHN2 N bI beth) (srD hbI rTI rS rCat hsc hdisj)
  refine ⟨R, hR, ?_⟩
  intro γ hz ht
  have hc : localIdx (srL rS) (QC14.AliasCircuitM.amFlip (srW hbI rTI rS rCat hsc hdisj) (sqTab beth bI k s) γ) = 0 := by
    apply (QC14.localIdx_eq_zero_iff _ _).2
    intro j
    change γ (srL rS j) + (srW hbI rTI rS rCat hsc hdisj).sysAdd _ (srL rS j) = 0
    have htDisj : (TableLookupImpl.targetReg (srP N bI beth)
        (QC14.AliasCircuitM.amReg (srW hbI rTI rS rCat hsc hdisj))).DisjointWires (srL rS) := (srD hbI rTI rS rCat hsc hdisj).compose_left _
    have hneq (i : Fin (N * beth + 2)) : srL rS j ≠ (srW hbI rTI rS rCat hsc hdisj).sw i :=
      fun e ↦ htDisj.ne i j ((QC14.AliasCircuitM.amTarget _ i).trans e.symm)
    rw [(srW hbI rTI rS rCat hsc hdisj).sysAdd_other _ _ hneq, add_zero]
    exact (QC14.localIdx_eq_zero_iff _ γ).1 hz j
  exact (h _ hc (QC14.AliasCircuitM.amValid _ _ γ ht)).trans
    (congrArg ket ((QC14.AliasCircuitM.amWrite _ _ _).trans
      (QC14.AliasCircuitM.amFlip_flip _ _ γ)))

theorem srFlip {N L bI beth : ℕ} (hbI : 1 ≤ bI) (k : Fin L → Fin N → ℤ) (s : Fin L → Bool)
    (rTI : QRegister (2 * N + bI) n) (rS : QRegister (selRScr N bI beth) n)
    (rCat : QRegister beth n) (hsc : rS.DisjointWires rCat)
    (hdisj : rTI.DisjointWires (rS.concat rCat hsc)) (γ : BitAssignment n) (j : Fin (2 ^ bI))
    (hj : bdHi (k := 2 * N) (j := bI) (localIdx rTI γ) = j) :
    QC14.AliasCircuitM.amFlip (srW hbI rTI rS rCat hsc hdisj) (sqTab beth bI k s) γ =
      γ + QC14.UnaryLookup.tabAdd (srW hbI rTI rS rCat hsc hdisj) (sqTab beth bI k s ⟨j.val / 2, sqA_lt hbI j⟩) := by
  have hrow : QC14.AliasCircuitM.amRow (srW hbI rTI rS rCat hsc hdisj) γ = ⟨j.val / 2, sqA_lt hbI j⟩ := by
    unfold QC14.AliasCircuitM.amRow
    rw [Equiv.symm_apply_eq]
    funext i
    subst hj
    refine Eq.trans (congrFun ((basisBits (2 * N + bI)).apply_symm_apply (fun i ↦ γ (rTI i)))
      ⟨2 * N + 1 + i.val, by omega⟩).symm ?_
    rw [sqAddr_bits hbI _ i, basisBits_eq_div_mod]
    rfl
  unfold QC14.AliasCircuitM.amFlip
  rw [hrow, QC14.AliasCircuit.tabAdd_eq_sysAdd]

theorem srTabAdd_T {N bI beth : ℕ} (hbI : 1 ≤ bI) (rTI : QRegister (2 * N + bI) n)
    (rS : QRegister (selRScr N bI beth) n) (rCat : QRegister beth n)
    (hsc : rS.DisjointWires rCat) (hdisj : rTI.DisjointWires (rS.concat rCat hsc))
    (a : Fin (N * beth + 2) → ZMod 2) (i : Fin (2 * N + bI)) :
    QC14.UnaryLookup.tabAdd (srW hbI rTI rS rCat hsc hdisj) a (rTI i) = 0 :=
  sqTabAdd_off _ _ _ fun q h ↦ srRTI_ne hdisj i _ (h.trans ((sqRX_apply _ q).trans (srQ_apply rS _)))

theorem srTabAdd_L {N bI beth : ℕ} (hbI : 1 ≤ bI) (rTI : QRegister (2 * N + bI) n)
    (rS : QRegister (selRScr N bI beth) n) (rCat : QRegister beth n)
    (hsc : rS.DisjointWires rCat) (hdisj : rTI.DisjointWires (rS.concat rCat hsc))
    (a : Fin (N * beth + 2) → ZMod 2) (c : Fin (selLkScr N bI beth)) :
    QC14.UnaryLookup.tabAdd (srW hbI rTI rS rCat hsc hdisj) a (srL rS c) = 0 := by
  apply sqTabAdd_off
  intro q h
  have h' : srL rS c = sqRX (srQ rS) q := h
  rw [srL_apply, sqRX_apply, srQ_apply] at h'
  have h1 : selQScr N bI beth + c.val = q.val := congrArg Fin.val (rS.wires.injective h')
  have := q.isLt
  have := sqLe1 N bI beth
  omega

theorem srUnload_ket {Var : Type} [DecidableEq Var] [NeZero (2 ^ n)] (v : Var) (beth : ℕ)
    {N L bI : ℕ} (hbI : 1 ≤ bI)
    (k : Fin L → Fin N → ℤ) (s : Fin L → Bool) (rTI : QRegister (2 * N + bI) n)
    (rS : QRegister (selRScr N bI beth) n) (rCat : QRegister beth n)
    (hsc : rS.DisjointWires rCat) (hdisj : rTI.DisjointWires (rS.concat rCat hsc)) :
    ∃ R, LowerKraus (srUnload v beth hbI k s rTI rS rCat hsc hdisj).compile R ∧
      ∀ γ (j : Fin (2 ^ bI)), bdHi (k := 2 * N) (j := bI) (localIdx rTI γ) = j →
        localIdx (srL rS) γ = 0 →
        (∀ q, γ (sqRX (srQ rS) q) = sqTab beth bI k s ⟨j.val / 2, sqA_lt hbI j⟩ q) →
        R *ᵥ ket γ = ket (γ + QC14.UnaryLookup.tabAdd (srW hbI rTI rS rCat hsc hdisj)
          (sqTab beth bI k s ⟨j.val / 2, sqA_lt hbI j⟩)) := by
  obtain ⟨R, hR, h⟩ := srUnload_kraus v beth hbI k s rTI rS rCat hsc hdisj
  refine ⟨R, hR, fun γ j hj hL hW ↦ ?_⟩
  obtain ⟨D, hD⟩ : ∃ D, D = QC14.UnaryLookup.tabAdd (srW hbI rTI rS rCat hsc hdisj)
      (sqTab beth bI k s ⟨j.val / 2, sqA_lt hbI j⟩) := ⟨_, rfl⟩
  rw [← hD]
  have hDT : ∀ i, D (rTI i) = 0 := fun i ↦ by rw [hD]; exact srTabAdd_T hbI rTI rS rCat hsc hdisj _ i
  have hj0 : bdHi (k := 2 * N) (j := bI) (localIdx rTI (γ + D)) = j := by
    rw [sqLocal_add rTI γ D hDT, hj]
  have hL0 : localIdx (srL rS) (γ + D) = 0 := by
    apply localIdx_eq_zero_of_forall
    intro c
    rw [Pi.add_apply, eq_zero_of_localIdx_eq_zero _ γ hL c, hD, srTabAdd_L hbI rTI rS rCat hsc hdisj, add_zero]
  have hW0 : ∀ i, (γ + D) ((srW hbI rTI rS rCat hsc hdisj).sw i) = 0 := by
    intro i
    rw [Pi.add_apply, hD, sqTabAdd_sw]
    change γ (sqRX (srQ rS) i) + _ = 0
    rw [hW i]
    exact (by decide : ∀ t : ZMod 2, t + t = 0) _
  have key := h (γ + D) hL0 hW0
  rw [srFlip hbI k s rTI rS rCat hsc hdisj _ j hj0, ← hD, add_assoc,
    show D + D = 0 from funext fun w ↦ (by decide : ∀ t : ZMod 2, t + t = 0) (D w), add_zero] at key
  exact key

/-- The SELECT program (worker-defined; see the module docstring for the construction). -/
noncomputable def selectR {Var : Type} (v : Var) (beth : ℕ) {N L bI : ℕ} (hbI : 1 ≤ bI)
    (k : Fin L → Fin N → ℤ) (s : Fin L → Bool) (rTI : QRegister (2 * N + bI) n)
    (rS : QRegister (selRScr N bI beth) n) (rCat : QRegister beth n)
    (hsc : rS.DisjointWires rCat) (hdisj : rTI.DisjointWires (rS.concat rCat hsc)) :
    DynamicCircuit Var n :=
  if hN : 0 < N then
    .seq (srLoad v beth hbI k s rTI rS rCat hsc hdisj)
      (.seq (sqMid v beth hbI rTI (srQ rS) rCat (srHsc hsc) (srHdisj hdisj) hN)
        (srUnload v beth hbI k s rTI rS rCat hsc hdisj))
  else .circuit .identity

set_option maxHeartbeats 800000 in
/-- `selectOpL` exactly, catalyst restored, scratch clean (the statement of `selectQ_catKet`). -/
theorem selectR_catKet {Var : Type} [DecidableEq Var] [NeZero (2 ^ n)] (v : Var) (beth : ℕ)
    (hb : 2 ≤ beth) {N L bI : ℕ} [NeZero N] (hbI : 1 ≤ bI) (k : Fin L → Fin N → ℤ)
    (s : Fin L → Bool) (h2L : 2 * L ≤ 2 ^ bI) (rTI : QRegister (2 * N + bI) n)
    (rS : QRegister (selRScr N bI beth) n) (rCat : QRegister beth n)
    (hsc : rS.DisjointWires rCat) (hdisj : rTI.DisjointWires (rS.concat rCat hsc)) :
    ∃ U : Unitary (2 ^ (2 * N + bI)),
      U.1 = selectOpL N L bI beth k s h2L ∧
      CatKet rTI rS rCat hsc (selectR v beth hbI k s rTI rS rCat hsc hdisj).compile U := by
  have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  refine ⟨⟨selectOpL N L bI beth k s h2L, selectOpL_mem N L bI beth k s h2L⟩, rfl, ?_⟩
  simp only [selectR, dif_pos hN, DynamicCircuit.compile_seq]
  obtain ⟨Rm, hRm, hkm⟩ := sqMid_cat v beth hb hbI hN rTI (srQ rS) rCat (srHsc hsc)
    (srHdisj hdisj)
  obtain ⟨R1, hR1, hk1⟩ := srLoad_kraus v beth hbI k s rTI rS rCat hsc hdisj
  obtain ⟨R3, hR3, hk3⟩ := srUnload_ket v beth hbI k s rTI rS rCat hsc hdisj
  refine ⟨_, hR1.qSeq (hRm.qSeq hR3), fun β hβ ↦ ?_⟩
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  have hz := eq_zero_of_localIdx_eq_zero rS β (localIdx_concat_zero rS rCat hsc β hβ).1
  have hC0 := eq_zero_of_localIdx_eq_zero rCat β (localIdx_concat_zero rS rCat hsc β hβ).2
  have hX0 : ∀ q, β (sqRX (srQ rS) q) = 0 := fun q ↦ by rw [sqRX_apply, srQ_apply]; exact hz _
  have hL0 : ∀ c, β (srL rS c) = 0 := fun c ↦ by rw [srL_apply]; exact hz _
  have hR0 : ∀ c, β (sqRest (srQ rS) c) = 0 := fun c ↦ by
    rw [sqRest_apply, srQ_apply]; exact hz _
  obtain ⟨hTC, hTS⟩ := disjoint_cat rTI rS rCat hsc hdisj
  have hCT := QRegister.disjoint_comm.mp hTC
  have hLnC : ∀ c, srL rS c ∉ Set.range rCat.wires := fun c ⟨i, hi⟩ ↦
    QRegister.disjoint_iff.1 hsc _ i ((srL_apply rS c).symm.trans hi.symm)
  have hLnT : ∀ c, srL rS c ∉ Set.range rTI.wires := fun c ⟨i, hi⟩ ↦
    srRTI_ne hdisj i _ (hi.trans (srL_apply rS c))
  have hXnC : ∀ q, sqRX (srQ rS) q ∉ Set.range rCat.wires := fun q ⟨i, hi⟩ ↦
    QRegister.disjoint_iff.1 hsc _ i (((sqRX_apply _ q).trans (srQ_apply rS _)).symm.trans hi.symm)
  have hXnT : ∀ q, sqRX (srQ rS) q ∉ Set.range rTI.wires := fun q ⟨i, hi⟩ ↦
    srRTI_ne hdisj i _ (hi.trans ((sqRX_apply _ q).trans (srQ_apply rS _)))
  obtain ⟨x, hx⟩ : ∃ x, localIdx rTI β = x := ⟨_, rfl⟩
  obtain ⟨δ, hδdef⟩ : ∃ δ, δ = QC14.UnaryLookup.tabAdd (srW hbI rTI rS rCat hsc hdisj)
      (sqTab beth bI k s ⟨(bdHi x).val / 2, sqA_lt hbI (bdHi x)⟩) := ⟨_, rfl⟩
  have hδT : ∀ i, δ (rTI i) = 0 := fun i ↦ by
    rw [hδdef]; exact srTabAdd_T hbI rTI rS rCat hsc hdisj _ i
  have hδL : ∀ c, δ (srL rS c) = 0 := fun c ↦ by
    rw [hδdef]; exact srTabAdd_L hbI rTI rS rCat hsc hdisj _ c
  have hδC : ∀ i, δ (rCat i) = 0 := by
    intro i
    rw [hδdef]
    exact sqTabAdd_off _ _ _ fun q h ↦
      QRegister.disjoint_iff.1 hsc _ i (((sqRX_apply _ q).trans (srQ_apply rS _)).symm.trans h.symm)
  have hδR : ∀ c, δ (sqRest (srQ rS) c) = 0 := by
    intro c
    rw [hδdef]
    apply sqTabAdd_off
    intro q h
    have h' : sqRest (srQ rS) c = sqRX (srQ rS) q := h
    rw [sqRest_apply, sqRX_apply] at h'
    have h1 : N * beth + 2 + c.val = q.val := congrArg Fin.val (sqRS_inj (srQ rS) _ _ h')
    have := q.isLt
    omega
  have hδX : ∀ q, δ (sqRX (srQ rS) q) =
      sqTab beth bI k s ⟨(bdHi x).val / 2, sqA_lt hbI (bdHi x)⟩ q := by
    intro q
    rw [hδdef]
    exact sqTabAdd_sw _ _ q
  have hstep1 : R1 *ᵥ catalystKet rCat β = catalystKet rCat (β + δ) := by
    apply sqCatMap
    intro z
    have hj : bdHi (k := 2 * N) (j := bI) (localIdx rTI (writeReg β rCat (basisBits beth z))) =
        bdHi x := by
      rw [localIdx_writeReg_of_disjoint β rCat rTI hCT, hx]
    have hL : localIdx (srL rS) (writeReg β rCat (basisBits beth z)) = 0 := by
      apply localIdx_eq_zero_of_forall
      intro c
      rw [writeReg_apply_of_not_mem _ _ _ _ (hLnC c)]
      exact hL0 c
    rw [hk1 _ hL, srFlip hbI k s rTI rS rCat hsc hdisj _ (bdHi x) hj, ← hδdef,
      sqWrite_add β δ rCat _ hδC]
  have hcl : localIdx ((sqRest (srQ rS)).concat rCat (sqHR (srHsc hsc))) (β + δ) = 0 := by
    apply localIdx_eq_zero_of_forall
    intro i
    induction i using Fin.addCases with
    | left c => rw [QRegister.concat_apply_left, Pi.add_apply, hR0 c, hδR c, add_zero]
    | right c => rw [QRegister.concat_apply_right, Pi.add_apply, hC0 c, hδC c, add_zero]
  have hRC : (rTI.concat (sqRX (srQ rS)) (sqTX (srHdisj hdisj))).DisjointWires rCat := by
    have h := (sqMidDisj (srHdisj hdisj)).compose_right
      (QRegister.block (2 * beth + bI) beth le_rfl)
    rwa [sqConcat_hi] at h
  rw [hstep1, hkm (β + δ) hcl, sqBD_cat _ rCat hRC, rcConcat_lo, sqConcat_hi]
  have hy : ∀ q, basisBits (N * beth + 2) (localIdx (sqRX (srQ rS)) (β + δ)) q =
      sqTab beth bI k s ⟨(bdHi x).val / 2, sqA_lt hbI (bdHi x)⟩ q := by
    intro q
    rw [show basisBits (N * beth + 2) (localIdx (sqRX (srQ rS)) (β + δ)) q =
        (β + δ) (sqRX (srQ rS) q) from
      congrFun ((basisBits (N * beth + 2)).apply_symm_apply _) q, Pi.add_apply, hX0 q, hδX q,
      zero_add]
  have hcol : ∀ l, (sqMidW N bI beth hbI hN (localIdx (sqRX (srQ rS)) (β + δ))).1 l x =
      selectOpL N L bI beth k s h2L l x := by
    intro l
    rw [sqMidW_eq, blockDiag_val]
    simp only [blockDiagMat]
    rw [sqMid2_eq bI beth hbI hN k s _ (bdHi x) hy, sqSel_apply]
  rw [embed_catalystKet rTI rCat hTC, embed_catalystKet rTI rCat hTC, Matrix.mulVec_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [Matrix.mulVec_smul, sqLocal_add rTI β δ hδT, hx, hcol l]
  show selectOpL N L bI beth k s h2L l x • _ = selectOpL N L bI beth k s h2L l x • _
  by_cases hH : bdHi l = bdHi x
  · rw [sqCatMap rCat (writeReg (β + δ) rTI (basisBits (2 * N + bI) l))
      (writeReg β rTI (basisBits (2 * N + bI) l)) R3 ?_]
    intro z
    have hj : bdHi (k := 2 * N) (j := bI) (localIdx rTI (writeReg (writeReg (β + δ) rTI
        (basisBits (2 * N + bI) l)) rCat (basisBits beth z))) = bdHi x := by
      rw [localIdx_writeReg_of_disjoint _ rCat rTI hCT, sqLocal_write, hH]
    have hL : localIdx (srL rS) (writeReg (writeReg (β + δ) rTI (basisBits (2 * N + bI) l)) rCat
        (basisBits beth z)) = 0 := by
      apply localIdx_eq_zero_of_forall
      intro c
      rw [writeReg_apply_of_not_mem _ _ _ _ (hLnC c), writeReg_apply_of_not_mem _ _ _ _ (hLnT c),
        Pi.add_apply, hL0 c, hδL c, add_zero]
    have hW : ∀ q, writeReg (writeReg (β + δ) rTI (basisBits (2 * N + bI) l)) rCat
        (basisBits beth z) (sqRX (srQ rS) q) =
          sqTab beth bI k s ⟨(bdHi x).val / 2, sqA_lt hbI (bdHi x)⟩ q := by
      intro q
      rw [writeReg_apply_of_not_mem _ _ _ _ (hXnC q), writeReg_apply_of_not_mem _ _ _ _ (hXnT q),
        Pi.add_apply, hX0 q, hδX q, zero_add]
    rw [hk3 _ (bdHi x) hj hL hW, ← hδdef]
    refine congrArg ket ?_
    rw [← sqWrite_add β δ rTI _ hδT, ← sqWrite_add _ δ rCat _ hδC, add_assoc]
    have h2 : ∀ t : ZMod 2, t + t = 0 := by decide
    rw [show δ + δ = 0 from funext fun w ↦ h2 (δ w), add_zero]
  · rw [sqSel_apply, if_neg hH, zero_smul, zero_smul]

theorem selectR_count {Var : Type} (v : Var) (beth : ℕ) {N L bI : ℕ} [NeZero N] (hbI : 1 ≤ bI)
    (k : Fin L → Fin N → ℤ) (s : Fin L → Bool) (rTI : QRegister (2 * N + bI) n)
    (rS : QRegister (selRScr N bI beth) n) (rCat : QRegister beth n)
    (hsc : rS.DisjointWires rCat) (hdisj : rTI.DisjointWires (rS.concat rCat hsc)) :
    (selectR v beth hbI k s rTI rS rCat hsc hdisj).count PrimitiveGate.TOFF = 0 ∧
      (selectR v beth hbI k s rTI rS rCat hsc hdisj).count PrimitiveGate.T ≤
        16 * (N - 1) * (beth - 1) + 16 * N + selLkT bI (N * beth + 2) := by
  have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  obtain ⟨a1, a2⟩ := lkMbl2Prog_count v (srP N bI beth) 0 ((bI - 1) / 2) (Nat.zero_le _)
    (Nat.div_le_self _ _) (srTab beth bI k s) (QC14.AliasCircuitM.amReg (srW hbI rTI rS rCat hsc hdisj))
    (srL rS) (srHN1 N bI beth)
  obtain ⟨b1, b2⟩ := lkMbuProg_count v (srP N bI beth) ((bI - 1) / 2) (Nat.div_le_self _ _)
    (srTab beth bI k s) (QC14.AliasCircuitM.amReg (srW hbI rTI rS rCat hsc hdisj)) (srL rS)
    (srHN2 N bI beth)
  have a1' : (srLoad v beth hbI k s rTI rS rCat hsc hdisj).count PrimitiveGate.TOFF = 0 := a1
  have a2' : (srLoad v beth hbI k s rTI rS rCat hsc hdisj).count PrimitiveGate.T ≤
      mbl2T (bI - 1) (N * beth + 2) 0 ((bI - 1) / 2) := a2
  have b1' : (srUnload v beth hbI k s rTI rS rCat hsc hdisj).count PrimitiveGate.TOFF = 0 := b1
  have b2' : (srUnload v beth hbI k s rTI rS rCat hsc hdisj).count PrimitiveGate.T ≤
      ssT (bI - 1) 1 ((bI - 1) / 2) := b2
  obtain ⟨w1, w2⟩ := sqCswP_count hbI rTI (srQ rS) rCat (srHsc hsc) (srHdisj hdisj) N le_rfl
  obtain ⟨c1, c2⟩ := regCascadeS_count v beth (rTI.compose (sqSys0 N bI))
    (sqWords (sqRX (srQ rS))) (sqTA rTI (srQ rS) rCat (srHsc hsc) (srHdisj hdisj)) (sqRK (srQ rS))
    rCat (N - 1) (by omega)
  obtain ⟨d1, d2⟩ := regCascadeInvS_count v beth (rTI.compose (sqSys0 N bI))
    (sqWords (sqRX (srQ rS))) (sqTA rTI (srQ rS) rCat (srHsc hsc) (srHdisj hdisj)) (sqRK (srQ rS))
    rCat (N - 1) (by omega)
  obtain ⟨p1, p2, z1, z2, g1, g2⟩ := sqClifford_count hbI rTI (srQ rS)
  simp only [selectR, dif_pos hN, sqMid, DynamicCircuit.count, sqCsw]
  unfold selLkT
  refine ⟨by omega, ?_⟩
  have e : 16 * (N - 1) * (beth - 1) = 8 * (N - 1) * (beth - 1) + 8 * (N - 1) * (beth - 1) := by
    ring
  omega

end QC14.SelectR
