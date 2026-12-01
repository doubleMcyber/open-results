module

public import THC.PairProgramM
public import THC.PairSelR

/-!
# P4.3 pair program with the P4.5 SELECT (QC14, P4.5)

Lead copy of `THC/PairProgramL.lean` (P4.3, proved at 1a06b5c) with `pairSelProgramQ` replaced by
`PairSelR.pairSelProgramR` (SELECT with measured lookup and unlookup, `THC/SelectR.lean`) and every
`L` name suffixed `LR`. The P4.3 docstring follows unchanged apart from the names.

`PairProgramM.pairProgramM` loads the alias word twice and unloads it twice per step: `pairPrepM`
is load, comparator gadgets, measured unload; `pairPrepMinv` is the same again. Lee et al. keep the
loaded word until PREPARE† and unload it once by measurement. This module does the same:

* `pairPrepL` = `H` on the garbage wires (`amH`), select-swap load (`lkMbl2Prog`), the comparator
  gadgets, then the unitary tail (`H_o`, `CSWAP(o; A, B)`). The loaded word stays in scratch.
* `pairSelProgramR` as in `pairProgramM`. It does not touch the slot wires (part of the `g`
  garbage wires of `rData`) or the PREPARE chain.
* `pairPrepLinv` = the tail's inverse, the comparator gadgets, one measured unlookup
  (`lkMbuProg`) of the whole word, then `amH`.

Lead design (fixed in the statements only through `pair_catKetLR` and `pair_countLR`).

1. The measured unlookup needs its target to hold the table value exactly
   (`lkMbuProg_kraus`, `unlookupValidInputs`). In `AliasCircuitM` the first `b` bits of the load
   word (`Lay.tt1`: `index ⊕= alt x`) target the index wires of `rData`, which hold an arbitrary
   input under `CatKet`. So the load word must sit entirely in scratch: a `b`-wire register `Areg`
   gets `alt x`, `D` gets `ind x ⊕ alt x`, `Kreg` gets `K x` (the same `w₁ = b + (b + (g − s))` bits
   as `Lay.tt1`), and `b` CNOTs `index ⊕= Areg` (0 T) follow the load. PREPARE† runs the same
   CNOTs before the unlookup. Then `(Areg, D, Kreg) = tt1 x` holds at the unlookup for every input.
2. The tail's `CSWAP` uses one clean ancilla (`cswReg`, wire 0 of its chain slice). In
   `pairProgramM` that wire is shared with the alias chain. Here it must be disjoint from
   `Areg`, `D`, `Kreg`, which are live while the tail runs. The SELECT scratch must also be
   disjoint from them; `CatKet` for SELECT only asks its own slice to be clean, so the live word
   may hold any value there.
3. Proof route: for a clean basis ket `β` the load and gadgets give the state `X · core β`, where
   `core` is the clean alias PREPARE of `AliasCircuitM` (`aliasPrepM_kraus`) and `X` is the
   permutation that XORs `tt1 x` into `(Areg, D, Kreg)` (controlled on the slot wires `x`).
   `X` acts on wires disjoint from the tail and from SELECT and their scratch, so it commutes with
   them, and the measured unlookup undoes it on valid inputs. The step therefore acts as
   `pairPrepU† · S · pairPrepU` on clean kets, the same operator as `pair_catKetM`.

`T` per step: one load `mbl2T`, one unlookup `ssT s 1 (s/2)`, the comparator gadgets twice per
PREPARE (as in `aliasTM`), the `CSWAP` tail twice, and SELECT: `pairTLR` below, against
`2 · prepTM + selTR` for `pairProgramM`.

The worker defines `scratchLR`, `pairProgramLR` (and any helper definitions and lemmas); the
statements of `scratchLR_ge`, `pair_catKetLR` and `pair_countLR` are fixed.
-/

@[expose] public section

namespace QC14.PairProgramLR

open QuantumComputation QuantumComputation.Specs Matrix Finset
open QuantumComputation.Specs.ArcsinImpl
open QuantumComputation.Specs.SelectSwapImpl QuantumComputation.Specs.Mbl2Impl
open Operator QProg Function
open QC14.Catalytic QC14.GivensPlane QC14.RowProgram QC14.SelectRows QC14.SelectL QC14.BlockLCU QC14.WeightsC
open QC14.PairBlock QC14.PairPrep QC14.PairProgram QC14.AliasProgram QC14.SelectQ
open QC14.PairProgramQ QC14.AliasCircuitM QC14.PairProgramM QC14.SelectR QC14.PairSelR
open QC14 (blkA blkS blkSys prepU sA sA_le_gC)
open scoped Matrix

variable {n : ℕ}

/-- `T` of the live-data alias PREPARE and PREPARE† together: one select-swap load, one measured
unlookup, the comparator gadgets of `aliasTM` twice. -/
def aliasTL (b g s : ℕ) : ℕ :=
  mbl2T s (b + (b + (g - s))) (lkSplit s (b + (b + (g - s)))) (s / 2) + ssT s 1 (s / 2) +
    2 * (32 * (g - s + 1) + 16 * b)

/-- `T` of one walk step of `pairProgramLR`: PREPARE and PREPARE† (`aliasTL`), the `CSWAP` tail
twice, SELECT. -/
abbrev pairTLR (N M aleph beth : ℕ) : ℕ :=
  aliasTL (bP N M) (gP N M aleph) (sA N M) + 2 * (8 * bIC N M) + selTR N M beth

/-- Scratch of the live-data pair program (worker-defined). -/
def scratchLR (N M aleph beth : ℕ) : ℕ :=
  ancPM N M aleph + selRScr N (bIC N M) beth + bP N M

/-- The live-data scratch contains the measured program's scratch (needed by `AssemblyE` for the
`beth < 2` branch). -/
theorem scratchLR_ge (N M aleph beth : ℕ) : scratchM N M aleph beth ≤ scratchLR N M aleph beth := by
  unfold scratchM scratchLR selRScr
  omega

/-! ### Layout

`rS` = PREPARE chain (`ancPM` wires, its first `aliasAncM` wires are the alias scratch) ++ SELECT
scratch (`selRScr`) ++ `Areg` (`bP` wires). `plDA` is `rData` with its index wires replaced by
`Areg`; the alias gadgets of `AliasCircuitM` run on `plDA`, so the load word `tt1` lands in
`(Areg, D, Kreg)` and the `b` Toffolis of `tofW` target `Areg`. After the gadgets `b` CNOTs
`index ⊕= Areg` copy the alias output into the index. -/

section Layout

open QC14.AliasCircuit QC14.LookupKraus

variable {N M aleph beth : ℕ}

theorem plAnc_le (N M aleph beth : ℕ) : 0 + ancPM N M aleph ≤ scratchLR N M aleph beth := by
  unfold scratchLR; omega

theorem plSel_le (N M aleph beth : ℕ) :
    ancPM N M aleph + selRScr N (bIC N M) beth ≤ scratchLR N M aleph beth := by
  unfold scratchLR; omega

theorem plA_le (N M aleph beth : ℕ) :
    ancPM N M aleph + selRScr N (bIC N M) beth + bP N M ≤ scratchLR N M aleph beth := by
  unfold scratchLR; omega

abbrev plAnc (rS : QRegister (scratchLR N M aleph beth) n) : QRegister (ancPM N M aleph) n :=
  rS.slice 0 (ancPM N M aleph) (plAnc_le N M aleph beth)

abbrev plSelS (rS : QRegister (scratchLR N M aleph beth) n) :
    QRegister (selRScr N (bIC N M) beth) n :=
  rS.slice (ancPM N M aleph) (selRScr N (bIC N M) beth) (plSel_le N M aleph beth)

abbrev plA (rS : QRegister (scratchLR N M aleph beth) n) : QRegister (bP N M) n :=
  rS.slice (ancPM N M aleph + selRScr N (bIC N M) beth) (bP N M) (plA_le N M aleph beth)

abbrev plAl (rS : QRegister (scratchLR N M aleph beth) n) :
    QRegister (aliasAncM (bP N M) (gP N M aleph) (sA N M)) n :=
  (plAnc rS).slice 0 _ (pmAlias_le N M aleph)

/-- The index wires of `rData`. -/
abbrev plI (rData : QRegister (2 * N + (bP N M + gP N M aleph)) n) : QRegister (bP N M) n :=
  rData.slice (2 * N) (bP N M) (by omega)

theorem pl_inj {k : ℕ} (r : QRegister k n) {a c : ℕ} {ha : a < k} {hc : c < k}
    (h : r ⟨a, ha⟩ = r ⟨c, hc⟩) : a = c :=
  congrArg Fin.val (r.wires.injective h)

/-- `rData` with the index wires replaced by `Areg`. -/
def plDA (rData : QRegister (2 * N + (bP N M + gP N M aleph)) n)
    (rS : QRegister (scratchLR N M aleph beth) n) (hdR : ∀ i j, rData i ≠ rS j) :
    QRegister (2 * N + (bP N M + gP N M aleph)) n where
  wires := ⟨fun i ↦ if h : 2 * N ≤ i.val ∧ i.val < 2 * N + bP N M then
      rS ⟨ancPM N M aleph + selRScr N (bIC N M) beth + (i.val - 2 * N), by
        have := plA_le N M aleph beth; omega⟩
    else rData i, by
      intro i j hij
      dsimp only at hij
      by_cases hi : 2 * N ≤ i.val ∧ i.val < 2 * N + bP N M <;>
        by_cases hj : 2 * N ≤ j.val ∧ j.val < 2 * N + bP N M
      · rw [dif_pos hi, dif_pos hj] at hij
        have := pl_inj rS hij
        apply Fin.ext; omega
      · rw [dif_pos hi, dif_neg hj] at hij
        exact absurd hij.symm (hdR _ _)
      · rw [dif_neg hi, dif_pos hj] at hij
        exact absurd hij (hdR _ _)
      · rw [dif_neg hi, dif_neg hj] at hij
        exact rData.wires.injective hij⟩

variable (rData : QRegister (2 * N + (bP N M + gP N M aleph)) n)
  (rS : QRegister (scratchLR N M aleph beth) n) (hdR : ∀ i j, rData i ≠ rS j)

theorem plDA_apply (i : Fin (2 * N + (bP N M + gP N M aleph))) :
    plDA rData rS hdR i = if h : 2 * N ≤ i.val ∧ i.val < 2 * N + bP N M then
      rS ⟨ancPM N M aleph + selRScr N (bIC N M) beth + (i.val - 2 * N), by
        have := plA_le N M aleph beth; omega⟩
    else rData i := rfl

theorem plDA_A (q : Fin (bP N M)) :
    plDA rData rS hdR ⟨2 * N + q.val, by have := q.isLt; omega⟩ = plA rS q := by
  rw [plDA_apply, dif_pos (show 2 * N ≤ 2 * N + q.val ∧ 2 * N + q.val < 2 * N + bP N M from
    ⟨by omega, by have := q.isLt; omega⟩), QRegister.slice_apply]
  exact congrArg rS (Fin.ext (by simp))

theorem plDA_R (i : Fin (2 * N + (bP N M + gP N M aleph)))
    (h : ¬ (2 * N ≤ i.val ∧ i.val < 2 * N + bP N M)) : plDA rData rS hdR i = rData i := by
  rw [plDA_apply, dif_neg h]

theorem plHd : ∀ i j, plDA rData rS hdR i ≠ amBase (plAl rS) j := by
  intro i j h
  rw [plDA_apply] at h
  split_ifs at h with hi
  · have h2 := pl_inj rS h
    have h3 := j.isLt
    have h4 := pmAlias_le N M aleph
    have h5 := aliasAnc_le_M (bP N M) (gP N M aleph) (sA N M)
    omega
  · exact hdR _ _ h

theorem plHdM : ∀ i j, plDA rData rS hdR i ≠ plAl rS j := by
  intro i j h
  rw [plDA_apply] at h
  split_ifs at h with hi
  · have h2 := pl_inj rS h
    have h3 := j.isLt
    have h4 := pmAlias_le N M aleph
    omega
  · exact hdR _ _ h

/-- Placement of the alias gadgets: `posOf` on `plDA`. -/
abbrev plPos : ℕ → Wire n := posOf (plDA rData rS hdR) (amBase (plAl rS))

theorem plPos_inj : ∀ p q, p < Lay.tot (2 * N) (bP N M) (gP N M aleph) →
    q < Lay.tot (2 * N) (bP N M) (gP N M aleph) → plPos rData rS hdR p = plPos rData rS hdR q →
      p = q :=
  posOf_inj _ _ (plHd rData rS hdR)

abbrev plW1 := Lay.W1 (sA_le_gP N M aleph) (plPos rData rS hdR) (plPos_inj rData rS hdR)
abbrev plW2 := Lay.W2 (sA_le_gP N M aleph) (plPos rData rS hdR) (plPos_inj rData rS hdR)

/-- The comparator gadgets and the `b` Toffolis (targets `Areg`). -/
abbrev plMid : Circuit n :=
  amMiddle (sA_le_gP N M aleph) (plPos rData rS hdR) (plPos_inj rData rS hdR)

end Layout

/-- `b` CNOTs `I ⊕= A`, wire by wire. -/
def plCx {k : ℕ} (A I : QRegister k n) (h : ∀ i j, A i ≠ I j) : ℕ → Circuit n
  | 0 => .identity
  | m + 1 => .seq (plCx A I h m)
      (if hm : m < k then Circuit.CNOT (A ⟨m, hm⟩) (I ⟨m, hm⟩) (h _ _) else .identity)

theorem plCx_count {k : ℕ} (A I : QRegister k n) (h : ∀ i j, A i ≠ I j) (m : ℕ) :
    (plCx A I h m).count PrimitiveGate.TOFF = 0 ∧ (plCx A I h m).count PrimitiveGate.T = 0 := by
  induction m with
  | zero => exact ⟨rfl, rfl⟩
  | succ m ih =>
    simp only [plCx, Circuit.count_seq, ih.1, ih.2, Nat.zero_add]
    split_ifs <;> simp

section Program

open QC14.AliasCircuit QC14.LookupKraus

variable {N M aleph beth : ℕ}

/-- The live-data PREPARE: `amH`, the load of `tt1` into `(Areg, D, Kreg)`, the gadgets,
`index ⊕= Areg`, the tail. -/
noncomputable def pairPrepL {Var : Type} (v : Var) (thc : THCFactorization N M) (D : CData N M)
    (rData : QRegister (2 * N + (bP N M + gP N M aleph)) n)
    (rS : QRegister (scratchLR N M aleph beth) n) (hdR : ∀ i j, rData i ≠ rS j) :
    DynamicCircuit Var n :=
  .seq (.circuit (amH rData))
    (.seq (amLoad v (plW1 rData rS hdR)
        (Lay.tt1 (g := gP N M aleph) (indP thc D aleph) (altP thc D aleph) (aliasTabs thc D aleph).2.2)
        (amScratch (plAl rS)))
      (.circuit (.seq (plMid rData rS hdR)
        (.seq (plCx (plA rS) (plI rData) (fun _ _ h ↦ hdR _ _ h.symm) (bP N M))
          (pmTail rData (plAnc rS) (fun _ _ ↦ hdR _ _))))))

/-- The live-data PREPARE†: the tail's inverse, `index ⊕= Areg`, the gadgets' inverse, one
measured unlookup of the whole word, `amH`. -/
noncomputable def pairPrepLinv {Var : Type} (v : Var) (thc : THCFactorization N M) (D : CData N M)
    (rData : QRegister (2 * N + (bP N M + gP N M aleph)) n)
    (rS : QRegister (scratchLR N M aleph beth) n) (hdR : ∀ i j, rData i ≠ rS j) :
    DynamicCircuit Var n :=
  .seq (.circuit (.seq (pmTail rData (plAnc rS) (fun _ _ ↦ hdR _ _)).inverse
      (.seq (plCx (plA rS) (plI rData) (fun _ _ h ↦ hdR _ _ h.symm) (bP N M))
        (plMid rData rS hdR).inverse)))
    (.seq (amUnload v (plW1 rData rS hdR)
        (Lay.tt1 (g := gP N M aleph) (indP thc D aleph) (altP thc D aleph) (aliasTabs thc D aleph).2.2)
        (amScratch (plAl rS)))
      (.circuit (amH rData)))

theorem plSel_disj {N M aleph beth : ℕ}
    (rData : QRegister (2 * N + (bP N M + gP N M aleph)) n)
    (rS : QRegister (scratchLR N M aleph beth) n) (rCat : QRegister beth n)
    (hsc : rS.DisjointWires rCat) (hdisj : rData.DisjointWires (rS.concat rCat hsc)) :
    ∃ hsc' : (plSelS rS).DisjointWires rCat,
      (rData.compose (blkS (2 * N) (bP N M) (gP N M aleph))).DisjointWires
        ((plSelS rS).concat rCat hsc') := by
  refine ⟨pqDisj_sub (pqSlice_wires rS _ _ _) hsc, ?_⟩
  apply QRegister.DisjointWires.compose_left
  have hr : ∀ i, ∃ j, plSelS rS i = (rS.concat rCat hsc) j :=
    fun i ↦ ⟨Fin.castAdd beth ⟨ancPM N M aleph + i.val, by unfold scratchLR; omega⟩,
      by rw [QRegister.concat_apply_left]; rfl⟩
  have hs : ∀ i, ∃ j, rCat i = (rS.concat rCat hsc) j :=
    fun i ↦ ⟨Fin.natAdd (scratchLR N M aleph beth) i, by rw [QRegister.concat_apply_right]⟩
  exact QRegister.disjoint_comm.mp
    (pqDisj_sub (pqConcat_wires hr hs) (QRegister.disjoint_comm.mp hdisj))

theorem plDR {N M aleph beth : ℕ}
    (rData : QRegister (2 * N + (bP N M + gP N M aleph)) n)
    (rS : QRegister (scratchLR N M aleph beth) n) (rCat : QRegister beth n)
    (hsc : rS.DisjointWires rCat) (hdisj : rData.DisjointWires (rS.concat rCat hsc)) :
    ∀ i j, rData i ≠ rS j :=
  fun i j ↦ QRegister.disjoint_iff.1 (disjoint_cat rData rS rCat hsc hdisj).2 i j

end Program

/-- `pairPrepL ; pairSelProgramR ; pairPrepLinv` (worker-defined; see the module docstring). -/
noncomputable def pairProgramLR {Var : Type} (v : Var) (beth : ℕ) {N M : ℕ}
    (thc : THCFactorization N M) (D : CData N M) (aleph : ℕ) (hbI : 1 ≤ bIC N M)
    (rData : QRegister (2 * N + (bP N M + gP N M aleph)) n)
    (rS : QRegister (scratchLR N M aleph beth) n) (rCat : QRegister beth n)
    (hsc : rS.DisjointWires rCat) (hdisj : rData.DisjointWires (rS.concat rCat hsc)) :
    DynamicCircuit Var n :=
  .seq (pairPrepL v thc D rData rS (plDR rData rS rCat hsc hdisj))
    (.seq (pairSelProgramR v beth D hbI (rData.compose (blkS (2 * N) (bP N M) (gP N M aleph)))
        (plSelS rS) rCat (plSel_disj rData rS rCat hsc hdisj).1 (plSel_disj rData rS rCat hsc hdisj).2)
      (pairPrepLinv v thc D rData rS (plDR rData rS rCat hsc hdisj)))

section Count

open QC14.AliasCircuit QC14.LookupKraus

variable {N M aleph beth : ℕ}

theorem plMid_count (rData : QRegister (2 * N + (bP N M + gP N M aleph)) n)
    (rS : QRegister (scratchLR N M aleph beth) n) (hdR : ∀ i j, rData i ≠ rS j) :
    (plMid rData rS hdR).count PrimitiveGate.TOFF = 0 ∧
      (plMid rData rS hdR).count PrimitiveGate.T ≤
        32 * (gP N M aleph - sA N M + 1) + 16 * bP N M := by
  obtain ⟨hCmpO, hCmpT⟩ := CmpW.cmp_count (Lay.cmpW (sA_le_gP N M aleph) (plPos rData rS hdR)
    (plPos_inj rData rS hdR))
  obtain ⟨hTofO, hTofT⟩ := TofW.chain_count (Lay.tofW (sA_le_gP N M aleph) (plPos rData rS hdR)
    (plPos_inj rData rS hdR)) (bP N M)
  simp only [plMid, amMiddle, Circuit.count_seq]
  omega

theorem pairPrepL_count {Var : Type} (v : Var) (thc : THCFactorization N M) (D : CData N M)
    (rData : QRegister (2 * N + (bP N M + gP N M aleph)) n)
    (rS : QRegister (scratchLR N M aleph beth) n) (hdR : ∀ i j, rData i ≠ rS j) :
    (pairPrepL v thc D rData rS hdR).count PrimitiveGate.TOFF = 0 ∧
      (pairPrepL v thc D rData rS hdR).count PrimitiveGate.T ≤
        mbl2T (sA N M) (amWord (bP N M) (gP N M aleph) (sA N M))
          (lkSplit (sA N M) (amWord (bP N M) (gP N M aleph) (sA N M))) (sA N M / 2) +
        (32 * (gP N M aleph - sA N M + 1) + 16 * bP N M) + 8 * bIC N M := by
  have hT := PrepareImpl.count_hPre (bP N M) (gP N M aleph) (gP N M aleph) le_rfl
    PrimitiveGate.T (by simp)
  have hO := PrepareImpl.count_hPre (bP N M) (gP N M aleph) (gP N M aleph) le_rfl
    PrimitiveGate.TOFF (by simp)
  obtain ⟨hLO, hLT⟩ : (amLoad v (plW1 rData rS hdR) (Lay.tt1 (g := gP N M aleph) (indP thc D aleph)
      (altP thc D aleph) (aliasTabs thc D aleph).2.2) (amScratch (plAl rS)) : DynamicCircuit Var n).count
        PrimitiveGate.TOFF = 0 ∧
      (amLoad v (plW1 rData rS hdR) (Lay.tt1 (g := gP N M aleph) (indP thc D aleph)
      (altP thc D aleph) (aliasTabs thc D aleph).2.2) (amScratch (plAl rS)) : DynamicCircuit Var n).count
        PrimitiveGate.T ≤ mbl2T (sA N M) (amWord (bP N M) (gP N M aleph) (sA N M))
          (lkSplit (sA N M) (amWord (bP N M) (gP N M aleph) (sA N M))) (sA N M / 2) :=
    lkMbl2Prog_count v (amParams (sA N M) (amWord (bP N M) (gP N M aleph) (sA N M)))
    (lkSplit (sA N M) _) (sA N M / 2)
    (by change lkSplit (sA N M) _ ≤ sA N M; unfold lkSplit; omega) (by change sA N M / 2 ≤ sA N M; omega)
    (amTable (Lay.tt1 (g := gP N M aleph) (indP thc D aleph) (altP thc D aleph)
      (aliasTabs thc D aleph).2.2)) (amReg (plW1 rData rS hdR)) (amScratch (plAl rS)) le_rfl
  obtain ⟨hMO, hMT⟩ := plMid_count rData rS hdR
  obtain ⟨hCO, hCT⟩ := plCx_count (plA rS) (plI rData) (fun _ _ h ↦ hdR _ _ h.symm) (bP N M)
  obtain ⟨hTO, hTT⟩ := pmTail_count rData (plAnc rS) (fun _ _ ↦ hdR _ _)
  simp only [pairPrepL, DynamicCircuit.count, amH, Circuit.count_onRegister, Circuit.count_seq]
  constructor <;> omega

theorem pairPrepLinv_count {Var : Type} (v : Var) (thc : THCFactorization N M) (D : CData N M)
    (rData : QRegister (2 * N + (bP N M + gP N M aleph)) n)
    (rS : QRegister (scratchLR N M aleph beth) n) (hdR : ∀ i j, rData i ≠ rS j) :
    (pairPrepLinv v thc D rData rS hdR).count PrimitiveGate.TOFF = 0 ∧
      (pairPrepLinv v thc D rData rS hdR).count PrimitiveGate.T ≤
        ssT (sA N M) 1 (sA N M / 2) +
        (32 * (gP N M aleph - sA N M + 1) + 16 * bP N M) + 8 * bIC N M := by
  have hT := PrepareImpl.count_hPre (bP N M) (gP N M aleph) (gP N M aleph) le_rfl
    PrimitiveGate.T (by simp)
  have hO := PrepareImpl.count_hPre (bP N M) (gP N M aleph) (gP N M aleph) le_rfl
    PrimitiveGate.TOFF (by simp)
  obtain ⟨hUO, hUT⟩ : (amUnload v (plW1 rData rS hdR) (Lay.tt1 (g := gP N M aleph) (indP thc D aleph)
      (altP thc D aleph) (aliasTabs thc D aleph).2.2) (amScratch (plAl rS)) : DynamicCircuit Var n).count
        PrimitiveGate.TOFF = 0 ∧
      (amUnload v (plW1 rData rS hdR) (Lay.tt1 (g := gP N M aleph) (indP thc D aleph)
      (altP thc D aleph) (aliasTabs thc D aleph).2.2) (amScratch (plAl rS)) : DynamicCircuit Var n).count
        PrimitiveGate.T ≤ ssT (sA N M) 1 (sA N M / 2) :=
    lkMbuProg_count v (amParams (sA N M) (amWord (bP N M) (gP N M aleph) (sA N M)))
    (sA N M / 2) (by change sA N M / 2 ≤ sA N M; omega)
    (amTable (Lay.tt1 (g := gP N M aleph) (indP thc D aleph) (altP thc D aleph)
      (aliasTabs thc D aleph).2.2)) (amReg (plW1 rData rS hdR)) (amScratch (plAl rS))
    (amUnloadWork_le (sA N M) (amWord (bP N M) (gP N M aleph) (sA N M)))
  obtain ⟨hMO, hMT⟩ := plMid_count rData rS hdR
  obtain ⟨hCO, hCT⟩ := plCx_count (plA rS) (plI rData) (fun _ _ h ↦ hdR _ _ h.symm) (bP N M)
  obtain ⟨hTO, hTT⟩ := pmTail_count rData (plAnc rS) (fun _ _ ↦ hdR _ _)
  simp only [pairPrepLinv, DynamicCircuit.count, amH, Circuit.count_onRegister, Circuit.count_seq,
    Circuit.count_inverse_of_ne PrimitiveGate.T (by simp) (by simp),
    Circuit.count_inverse_of_ne PrimitiveGate.TOFF (by simp) (by simp)]
  constructor <;> omega

end Count

/-! ### Basis-ket facts for the CNOT layer -/

theorem pl_update (f : BitAssignment n) (t : Wire n) (c : ZMod 2) :
    Function.update f t (f t + c) = f + Pi.single t c := by
  funext w
  by_cases hw : w = t
  · subst hw; simp
  · simp [Function.update_of_ne hw, Pi.single_apply, hw]

theorem pl_sum_succ {k m : ℕ} (hm : m < k) (F : Fin k → BitAssignment n) :
    (∑ q : Fin k, if q.val < m + 1 then F q else 0) =
      (∑ q : Fin k, if q.val < m then F q else 0) + F ⟨m, hm⟩ := by
  have e : ∀ q : Fin k, (if q.val < m + 1 then F q else 0) =
      (if q.val < m then F q else 0) + (if q = ⟨m, hm⟩ then F q else 0) := by
    intro q
    by_cases h1 : q.val < m
    · rw [if_pos (by omega), if_pos h1, if_neg (fun e ↦ by rw [e] at h1; exact lt_irrefl _ h1),
        add_zero]
    · by_cases h2 : q.val = m
      · rw [if_pos (by omega), if_neg h1, if_pos (Fin.ext h2), zero_add]
      · rw [if_neg (by omega), if_neg h1, if_neg (fun e ↦ h2 (by rw [e])), add_zero]
  rw [Finset.sum_congr rfl (fun q _ ↦ e q), Finset.sum_add_distrib]
  simp

theorem plCx_ket {k : ℕ} (A I : QRegister k n) (h : ∀ i j, A i ≠ I j) (m : ℕ)
    (η : BitAssignment n) :
    (plCx A I h m).eval.1 *ᵥ ket η =
      ket (η + ∑ q : Fin k,
        if q.val < m then (Pi.single (I q) (η (A q)) : BitAssignment n) else 0) := by
  induction m with
  | zero =>
    have e : (∑ q : Fin k, if q.val < 0 then (Pi.single (I q) (η (A q)) : BitAssignment n)
        else 0) = 0 := Finset.sum_eq_zero fun q _ ↦ if_neg (Nat.not_lt_zero _)
    rw [e, add_zero, plCx, Circuit.eval_identity]
    exact Matrix.one_mulVec _
  | succ m ih =>
    rw [plCx, seq_mulVec, ih]
    split_ifs with hm
    · have hA : (η + ∑ q : Fin k, if q.val < m then (Pi.single (I q) (η (A q)) : BitAssignment n)
          else 0) (A ⟨m, hm⟩) = η (A ⟨m, hm⟩) := by
        rw [Pi.add_apply, Finset.sum_apply, Finset.sum_eq_zero, add_zero]
        intro q _
        split_ifs
        · rw [Pi.single_apply, if_neg (h _ _)]
        · rfl
      rw [ket_CNOT, hA, pl_update,
        pl_sum_succ hm (fun q ↦ (Pi.single (I q) (η (A q)) : BitAssignment n)), add_assoc]
    · have e : ∀ q : Fin k,
          (if q.val < m + 1 then (Pi.single (I q) (η (A q)) : BitAssignment n) else 0) =
            if q.val < m then Pi.single (I q) (η (A q)) else 0 := by
        intro q; have := q.isLt; rw [if_pos (by omega), if_pos (by omega)]
      rw [Finset.sum_congr rfl (fun q _ ↦ e q), Circuit.eval_identity]
      exact Matrix.one_mulVec _

/-- A basis permutation as a matrix. -/
noncomputable def plPM (G : BitAssignment n → BitAssignment n) :
    Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  Matrix.of fun i j ↦ if i = (basisBits n).symm (G (basisBits n j)) then 1 else 0

theorem pl_ket_single (β : BitAssignment n) :
    ket β = (Pi.single ((basisBits n).symm β) 1 : Fin (2 ^ n) → ℂ) := by
  rw [single_eq_ket, Equiv.apply_symm_apply]

theorem plPM_ket (G : BitAssignment n → BitAssignment n) (η : BitAssignment n) :
    plPM G *ᵥ ket η = ket (G η) := by
  rw [pl_ket_single, pl_ket_single, Matrix.mulVec_single_one]
  funext i
  simp [plPM, Pi.single_apply]

/-! ### The garbage map

After PREPARE the alias scratch holds `G η = amFlip W2 tt2 (η + Areg ⊕ aliasF σ)`: `Areg` holds the
alias output, `(D, Kreg)` the second-lookup word of the slot. `G η = η + Φ η` with `Φ η`
supported on `Areg ∪ D ∪ Kreg` and depending only on the slot wires. -/

/-! ### Linearity helpers -/

theorem plLinK {k t : ℕ} (rT : QRegister t n) (rA : QRegister k n) (hd : rT.DisjointWires rA)
    (Y Z : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
    (h : ∀ ζ, localIdx rA ζ = 0 → Y *ᵥ ket ζ = Z *ᵥ ket ζ) (U : Unitary (2 ^ t))
    (η : BitAssignment n) (hη : localIdx rA η = 0) :
    Y *ᵥ ((rT.embedUnitary U).1 *ᵥ ket η) = Z *ᵥ ((rT.embedUnitary U).1 *ᵥ ket η) := by
  rw [QRegister.embedUnitary_val, embedMatrix_mulVec_ket, Matrix.mulVec_sum, Matrix.mulVec_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [Matrix.mulVec_smul, Matrix.mulVec_smul,
    h _ (by rw [localIdx_writeReg_of_disjoint η rT rA hd]; exact hη)]

theorem plCat {m b : ℕ} (rS : QRegister m n) (rCat : QRegister b n) (hsc : rS.DisjointWires rCat)
    (A B : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
    (h : ∀ η, localIdx rS η = 0 → A *ᵥ ket η = B *ᵥ ket η) (β : BitAssignment n)
    (hβ : localIdx (rS.concat rCat hsc) β = 0) :
    A *ᵥ catalystKet rCat β = B *ᵥ catalystKet rCat β := by
  have h0 := (localIdx_concat_zero rS rCat hsc β hβ).1
  have hCS := QRegister.disjoint_comm.mp hsc
  unfold catalystKet
  rw [Matrix.mulVec_sum, Matrix.mulVec_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [Matrix.mulVec_smul, Matrix.mulVec_smul,
    h _ (by rw [localIdx_writeReg_of_disjoint β rCat rS hCS]; exact h0)]

theorem plLin {k m b : ℕ} (rT : QRegister k n) (rS : QRegister m n) (rCat : QRegister b n)
    (hsc : rS.DisjointWires rCat) (hdisj : rT.DisjointWires (rS.concat rCat hsc))
    (A B : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
    (h : ∀ γ, localIdx (rS.concat rCat hsc) γ = 0 →
      A *ᵥ catalystKet rCat γ = B *ᵥ catalystKet rCat γ) (U : Unitary (2 ^ k))
    (β : BitAssignment n) (hβ : localIdx (rS.concat rCat hsc) β = 0) :
    A *ᵥ ((rT.embedUnitary U).1 *ᵥ catalystKet rCat β) =
      B *ᵥ ((rT.embedUnitary U).1 *ᵥ catalystKet rCat β) := by
  obtain ⟨hTC, -⟩ := disjoint_cat rT rS rCat hsc hdisj
  rw [embed_catalystKet rT rCat hTC U β, Matrix.mulVec_sum, Matrix.mulVec_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [Matrix.mulVec_smul, Matrix.mulVec_smul,
    h _ (by rw [localIdx_writeReg_of_disjoint β rT _ hdisj]; exact hβ)]

section Garbage

open QC14.AliasCircuit QC14.LookupKraus

noncomputable abbrev plT1 {N M : ℕ} (thc : THCFactorization N M) (D : CData N M) (aleph : ℕ) :=
  Lay.tt1 (g := gP N M aleph) (indP thc D aleph) (altP thc D aleph) (aliasTabs thc D aleph).2.2

noncomputable abbrev plT2 {N M : ℕ} (thc : THCFactorization N M) (D : CData N M) (aleph : ℕ) :=
  Lay.tt2 (g := gP N M aleph) (indP thc D aleph) (altP thc D aleph) (aliasTabs thc D aleph).2.2

variable {N M aleph beth : ℕ} (thc : THCFactorization N M) (D : CData N M)
  (rData : QRegister (2 * N + (bP N M + gP N M aleph)) n)
  (rS : QRegister (scratchLR N M aleph beth) n) (hdR : ∀ i j, rData i ≠ rS j)

theorem plPos_ne {p q : ℕ} (hp : p < Lay.tot (2 * N) (bP N M) (gP N M aleph))
    (hq : q < Lay.tot (2 * N) (bP N M) (gP N M aleph)) (h : p ≠ q) :
    plPos rData rS hdR p ≠ plPos rData rS hdR q :=
  fun e ↦ h (plPos_inj rData rS hdR p q hp hq e)

theorem plPos_pSl (i : ℕ) (hi : i < gP N M aleph) :
    plPos rData rS hdR (Lay.pSl (2 * N) (bP N M) i) = rData ⟨2 * N + (bP N M + i), by omega⟩ := by
  have h1 : Lay.pSl (2 * N) (bP N M) i < 2 * N + (bP N M + gP N M aleph) := by
    unfold Lay.pSl; omega
  refine (posOf_data (plDA rData rS hdR) (amBase (plAl rS)) h1).trans ?_
  rw [plDA_R rData rS hdR _ (by simp only [Lay.pSl]; omega)]
  exact congrArg rData (Fin.ext (by
    show Lay.pSl (2 * N) (bP N M) i = 2 * N + (bP N M + i); unfold Lay.pSl; omega))

theorem plPos_pIdx (q : Fin (bP N M)) :
    plPos rData rS hdR (Lay.pIdx (2 * N) q.val) = plA rS q :=
  (posOf_data (plDA rData rS hdR) (amBase (plAl rS))
    (by unfold Lay.pIdx; have := q.isLt; omega)).trans (plDA_A rData rS hdR q)

theorem plR_pIdx (q : Fin (bP N M)) :
    posOf rData (amBase (plAl rS)) (Lay.pIdx (2 * N) q.val) = plI rData q :=
  posOf_data rData (amBase (plAl rS)) (by unfold Lay.pIdx; have := q.isLt; omega)

theorem plR_pSl (i : ℕ) (hi : i < gP N M aleph) :
    posOf rData (amBase (plAl rS)) (Lay.pSl (2 * N) (bP N M) i) =
      plPos rData rS hdR (Lay.pSl (2 * N) (bP N M) i) := by
  rw [plPos_pSl rData rS hdR i hi]
  refine (posOf_data rData (amBase (plAl rS)) (by unfold Lay.pSl; omega)).trans ?_
  exact congrArg rData (Fin.ext (by
    show Lay.pSl (2 * N) (bP N M) i = 2 * N + (bP N M + i); unfold Lay.pSl; omega))

theorem plT2_ge (i : Fin (bP N M + (gP N M aleph - sA N M))) :
    2 * N + (bP N M + gP N M aleph) ≤ Lay.t2 (2 * N) (bP N M) (gP N M aleph) (sA N M) i.val := by
  unfold Lay.t2 Lay.pD Lay.pK; split_ifs <;> omega

theorem plSw_rS (i : Fin (bP N M + (gP N M aleph - sA N M))) :
    ∃ j, (plW2 rData rS hdR).sw i = rS j :=
  ⟨_, posOf_anc (plDA rData rS hdR) (amBase (plAl rS)) (plT2_ge i)
    (Lay.t2_lt (sA_le_gP N M aleph) i.isLt)⟩

/-- Wires the garbage map neither reads nor writes. -/
def plAv (w : Wire n) : Prop :=
  (∀ i : Fin (gP N M aleph), w ≠ plPos rData rS hdR (Lay.pSl (2 * N) (bP N M) i.val)) ∧
    (∀ q, w ≠ plA rS q) ∧ (∀ i, w ≠ (plW2 rData rS hdR).sw i)

theorem plAv_data (j : Fin (2 * N + (bP N M + gP N M aleph))) (hj : j.val < 2 * N + bP N M) :
    plAv rData rS hdR (rData j) := by
  refine ⟨fun i ↦ ?_, fun q ↦ hdR _ _, fun i ↦ ?_⟩
  · rw [plPos_pSl rData rS hdR i.val i.isLt]
    intro e
    have := pl_inj rData e
    omega
  · obtain ⟨j', e⟩ := plSw_rS rData rS hdR i
    rw [e]; exact hdR _ _

theorem plAv_out (w : Wire n) (h1 : ∀ j, w ≠ rS j) (h2 : ∀ j, w ≠ rData j) :
    plAv rData rS hdR w := by
  refine ⟨fun i ↦ ?_, fun q ↦ h1 _, fun i ↦ ?_⟩
  · rw [plPos_pSl rData rS hdR i.val i.isLt]; exact h2 _
  · obtain ⟨j', e⟩ := plSw_rS rData rS hdR i
    rw [e]; exact h1 _

theorem plAv_pCh (j : ℕ) (hj : j < sA N M + 1) :
    plAv rData rS hdR (plPos rData rS hdR (Lay.pCh (2 * N) (bP N M) (gP N M aleph) j)) := by
  have hs := sA_le_gP N M aleph
  have hc : Lay.pCh (2 * N) (bP N M) (gP N M aleph) j < Lay.tot (2 * N) (bP N M) (gP N M aleph) := by
    unfold Lay.pCh Lay.tot; omega
  refine ⟨fun i ↦ ?_, fun q ↦ ?_, fun i ↦ ?_⟩
  · exact plPos_ne rData rS hdR hc (by have := i.isLt; unfold Lay.pSl Lay.tot; omega)
      (by have := i.isLt; unfold Lay.pSl Lay.pCh; omega)
  · rw [← plPos_pIdx rData rS hdR q]
    exact plPos_ne rData rS hdR hc (by have := q.isLt; unfold Lay.pIdx Lay.tot; omega)
      (by have := q.isLt; unfold Lay.pIdx Lay.pCh; omega)
  · exact plPos_ne rData rS hdR hc (Lay.t2_lt hs i.isLt)
      (by unfold Lay.t2 Lay.pD Lay.pK Lay.pCh; split_ifs <;> omega)

/-- The slot value, read in the `plDA` frame. -/
noncomputable def plSig (η : BitAssignment n) : Fin (2 ^ gP N M aleph) :=
  (basisBits (gP N M aleph)).symm fun i ↦ η (plPos rData rS hdR (Lay.pSl (2 * N) (bP N M) i.val))

theorem plSig_bit (η : BitAssignment n) (i : ℕ) (hi : i < gP N M aleph) :
    η (plPos rData rS hdR (Lay.pSl (2 * N) (bP N M) i)) = bitN (plSig rData rS hdR η).val i := by
  have e := basisBits_eq_div_mod (gP N M aleph) (plSig rData rS hdR η) ⟨i, hi⟩
  simpa only [plSig, Equiv.apply_symm_apply, bitN] using e

/-- Bit `q` of the alias output of the slot. -/
noncomputable def plBit (η : BitAssignment n) (q : Fin (bP N M)) : ZMod 2 :=
  bitN (aliasF (indP thc D aleph) (altP thc D aleph) (aliasTabs thc D aleph).2.2
    (plSig rData rS hdR η)).val q.val

/-- The alias output, on `Areg`. -/
noncomputable def plDel (η : BitAssignment n) : BitAssignment n :=
  ∑ q : Fin (bP N M), Pi.single (plA rS q) (plBit thc D rData rS hdR η q)

/-- The alias output, on the index. -/
noncomputable def plDelR (η : BitAssignment n) : BitAssignment n :=
  ∑ q : Fin (bP N M), Pi.single (plI rData q) (plBit thc D rData rS hdR η q)

/-- The garbage map. -/
noncomputable def plG (η : BitAssignment n) : BitAssignment n :=
  amFlip (plW2 rData rS hdR) (plT2 thc D aleph) (η + plDel thc D rData rS hdR η)

noncomputable def plPhi (η : BitAssignment n) : BitAssignment n :=
  plDel thc D rData rS hdR η +
    (plW2 rData rS hdR).sysAdd (xrow (plT2 thc D aleph (amRow (plW2 rData rS hdR) η)))

theorem plDel_off (η : BitAssignment n) (w : Wire n) (h : ∀ q, w ≠ plA rS q) :
    plDel thc D rData rS hdR η w = 0 := by
  unfold plDel
  rw [Finset.sum_apply]
  exact Finset.sum_eq_zero fun q _ ↦ by rw [Pi.single_apply, if_neg (h q)]

theorem plDelR_off (η : BitAssignment n) (w : Wire n) (h : ∀ q, w ≠ plI rData q) :
    plDelR thc D rData rS hdR η w = 0 := by
  unfold plDelR
  rw [Finset.sum_apply]
  exact Finset.sum_eq_zero fun q _ ↦ by rw [Pi.single_apply, if_neg (h q)]

theorem plPhi_off (η : BitAssignment n) (w : Wire n) (hw : plAv rData rS hdR w) :
    plPhi thc D rData rS hdR η w = 0 := by
  unfold plPhi
  rw [Pi.add_apply, plDel_off thc D rData rS hdR η w hw.2.1,
    (plW2 rData rS hdR).sysAdd_other _ w hw.2.2, add_zero]

theorem plXw_A (i : Fin (sA N M)) (q : Fin (bP N M)) : (plW2 rData rS hdR).xw i ≠ plA rS q := by
  have hs := sA_le_gP N M aleph
  rw [← plPos_pIdx rData rS hdR q]
  exact plPos_ne rData rS hdR (by have := i.isLt; unfold Lay.pSl Lay.tot; omega)
    (by have := q.isLt; unfold Lay.pIdx Lay.tot; omega)
    (by have := q.isLt; unfold Lay.pSl Lay.pIdx; omega)

theorem plG_eq (η : BitAssignment n) :
    plG thc D rData rS hdR η = η + plPhi thc D rData rS hdR η := by
  have e : amRow (plW2 rData rS hdR) (η + plDel thc D rData rS hdR η) =
      amRow (plW2 rData rS hdR) η := by
    unfold amRow
    congr 1
    funext i
    rw [Pi.add_apply, plDel_off thc D rData rS hdR η _ (plXw_A rData rS hdR i), add_zero]
  unfold plG amFlip plPhi
  rw [e, add_assoc]

theorem plPhi_congr (η η' : BitAssignment n)
    (h : ∀ i : Fin (gP N M aleph), η (plPos rData rS hdR (Lay.pSl (2 * N) (bP N M) i.val)) =
      η' (plPos rData rS hdR (Lay.pSl (2 * N) (bP N M) i.val))) :
    plPhi thc D rData rS hdR η = plPhi thc D rData rS hdR η' := by
  have hs := sA_le_gP N M aleph
  have h1 : plSig rData rS hdR η = plSig rData rS hdR η' := by
    unfold plSig; congr 1; funext i; exact h i
  have h2 : amRow (plW2 rData rS hdR) η = amRow (plW2 rData rS hdR) η' := by
    unfold amRow; congr 1; funext i; exact h ⟨i.val, by have := i.isLt; omega⟩
  unfold plPhi plDel plBit
  rw [h1, h2]

theorem plG_add (η δ : BitAssignment n)
    (hδ : ∀ i : Fin (gP N M aleph), δ (plPos rData rS hdR (Lay.pSl (2 * N) (bP N M) i.val)) = 0) :
    plG thc D rData rS hdR (η + δ) = plG thc D rData rS hdR η + δ := by
  rw [plG_eq, plG_eq, plPhi_congr thc D rData rS hdR (η + δ) η
    (fun i ↦ by rw [Pi.add_apply, hδ i, add_zero])]
  exact add_right_comm _ _ _

theorem plG_write {k : ℕ} (r : QRegister k n) (hr : ∀ i, plAv rData rS hdR (r i))
    (x : BitAssignment k) (η : BitAssignment n) :
    plG thc D rData rS hdR (writeReg η r x) = writeReg (plG thc D rData rS hdR η) r x := by
  have hsl : ∀ i : Fin (gP N M aleph),
      writeReg η r x (plPos rData rS hdR (Lay.pSl (2 * N) (bP N M) i.val)) =
        η (plPos rData rS hdR (Lay.pSl (2 * N) (bP N M) i.val)) := fun i ↦
    writeReg_apply_of_not_mem _ _ _ _ (by rintro ⟨j, hj⟩; exact (hr j).1 i hj)
  rw [plG_eq, plG_eq, plPhi_congr thc D rData rS hdR _ η hsl]
  funext w
  by_cases hw : w ∈ Set.range r.wires
  · obtain ⟨j, rfl⟩ := hw
    rw [Pi.add_apply, plPhi_off thc D rData rS hdR η _ (hr j), add_zero]
    exact (writeReg_apply_reg η r x j).trans (writeReg_apply_reg _ r x j).symm
  · rw [Pi.add_apply, writeReg_apply_of_not_mem _ _ _ _ hw, writeReg_apply_of_not_mem _ _ _ _ hw,
      Pi.add_apply]

theorem plG_loc {k : ℕ} (r : QRegister k n) (hr : ∀ i, plAv rData rS hdR (r i))
    (η : BitAssignment n) : localIdx r (plG thc D rData rS hdR η) = localIdx r η := by
  show (basisBits k).symm (fun i ↦ plG thc D rData rS hdR η (r i)) =
    (basisBits k).symm (fun i ↦ η (r i))
  congr 1
  funext i
  rw [plG_eq, Pi.add_apply, plPhi_off thc D rData rS hdR η _ (hr i), add_zero]

/-- The garbage map as a matrix. -/
noncomputable abbrev plX : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  plPM (plG thc D rData rS hdR)

theorem plX_ket (η : BitAssignment n) :
    plX thc D rData rS hdR *ᵥ ket η = ket (plG thc D rData rS hdR η) :=
  plPM_ket _ η

theorem plX_comm {k : ℕ} (r : QRegister k n) (hr : ∀ i, plAv rData rS hdR (r i))
    (U : Unitary (2 ^ k)) :
    (r.embedUnitary U).1 * plX thc D rData rS hdR = plX thc D rData rS hdR * (r.embedUnitary U).1 := by
  apply matrix_ext_ket
  intro β
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, plX_ket, QRegister.embedUnitary_val,
    embedMatrix_mulVec_ket, embedMatrix_mulVec_ket, Matrix.mulVec_sum, plG_loc thc D rData rS hdR r hr]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [Matrix.mulVec_smul, plX_ket, plG_write thc D rData rS hdR r hr]

theorem plX_circ (c : Circuit n) (hc : ∀ w ∈ c.support, plAv rData rS hdR w) :
    c.eval.1 * plX thc D rData rS hdR = plX thc D rData rS hdR * c.eval.1 := by
  induction c with
  | identity => simp
  | gate g r =>
    exact plX_comm thc D rData rS hdR r (fun i ↦ hc _ ((QRegister.mem_image r _).2 ⟨i, rfl⟩)) g.eval
  | seq c₁ c₂ ih₁ ih₂ =>
    have h1 := ih₁ (fun w hw ↦ hc w (Finset.mem_union_left _ hw))
    have h2 := ih₂ (fun w hw ↦ hc w (Finset.mem_union_right _ hw))
    show c₂.eval.1 * c₁.eval.1 * _ = _ * (c₂.eval.1 * c₁.eval.1)
    rw [mul_assoc, h1, ← mul_assoc, h2, mul_assoc]

theorem plX_cat {b : ℕ} (rCat : QRegister b n) (hr : ∀ i, plAv rData rS hdR (rCat i))
    (γ : BitAssignment n) :
    plX thc D rData rS hdR *ᵥ catalystKet rCat γ = catalystKet rCat (plG thc D rData rS hdR γ) := by
  unfold catalystKet
  rw [Matrix.mulVec_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [Matrix.mulVec_smul, plX_ket, plG_write thc D rData rS hdR rCat hr]

/-- `G` on `Areg` for an `Areg`-clean input is the alias output. -/
theorem plG_A (ζ : BitAssignment n) (hζ : ∀ q, ζ (plA rS q) = 0) (q : Fin (bP N M)) :
    plG thc D rData rS hdR ζ (plA rS q) = plBit thc D rData rS hdR ζ q := by
  have hs := sA_le_gP N M aleph
  have hsw : ∀ i, plA rS q ≠ (plW2 rData rS hdR).sw i := by
    intro i
    rw [← plPos_pIdx rData rS hdR q]
    exact plPos_ne rData rS hdR (by have := q.isLt; unfold Lay.pIdx Lay.tot; omega)
      (Lay.t2_lt hs i.isLt) (by have := q.isLt; unfold Lay.t2 Lay.pD Lay.pK Lay.pIdx; split_ifs <;> omega)
  rw [plG_eq]
  unfold plPhi
  rw [Pi.add_apply, Pi.add_apply, hζ, zero_add, (plW2 rData rS hdR).sysAdd_other _ _ hsw, add_zero]
  unfold plDel
  rw [Finset.sum_apply, Finset.sum_eq_single q]
  · simp
  · intro q' _ hq'
    rw [Pi.single_apply, if_neg (fun e ↦ hq' ((plA rS).wires.injective e).symm)]
  · simp

theorem plCx_G (ζ : BitAssignment n) (hζ : ∀ q, ζ (plA rS q) = 0) :
    (plCx (plA rS) (plI rData) (fun _ _ h ↦ hdR _ _ h.symm) (bP N M)).eval.1 *ᵥ
        ket (plG thc D rData rS hdR ζ) =
      ket (plG thc D rData rS hdR ζ + plDelR thc D rData rS hdR ζ) := by
  rw [plCx_ket]
  refine congrArg (fun x ↦ ket (plG thc D rData rS hdR ζ + x)) ?_
  unfold plDelR
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [if_pos q.isLt, plG_A thc D rData rS hdR ζ hζ q]

theorem plCl (ζ : BitAssignment n) (hζ : localIdx (plAl rS) ζ = 0) (p : ℕ)
    (hp : 2 * N + (bP N M + gP N M aleph) ≤ p) (hl : p < Lay.tot (2 * N) (bP N M) (gP N M aleph)) :
    ζ (plPos rData rS hdR p) = 0 :=
  amPos_clean (plDA rData rS hdR) (plAl rS) ζ hζ hp hl

theorem plMid_ket (ζ : BitAssignment n) (hζ : localIdx (plAl rS) ζ = 0) :
    (plMid rData rS hdR).eval.1 *ᵥ ket (amFlip (plW1 rData rS hdR) (plT1 thc D aleph) ζ) =
      ket (plG thc D rData rS hdR ζ) := by
  have hs := sA_le_gP N M aleph
  have he := Lay.core_ket hs (plPos rData rS hdR) (plPos_inj rData rS hdR) (indP thc D aleph)
    (altP thc D aleph) (aliasTabs thc D aleph).2.2 (aliasTabs_K_lt thc D aleph) ζ
    (plSig rData rS hdR ζ) (plCl rData rS hdR ζ hζ) (plSig_bit rData rS hdR ζ)
  have hsum : (∑ q : Fin (bP N M), (Pi.single (plPos rData rS hdR (Lay.pIdx (2 * N) q.val))
      (bitN (aliasF (indP thc D aleph) (altP thc D aleph) (aliasTabs thc D aleph).2.2
        (plSig rData rS hdR ζ)).val q.val) : BitAssignment n)) = plDel thc D rData rS hdR ζ := by
    unfold plDel plBit
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [plPos_pIdx]
  rw [hsum] at he
  have hδ : ∀ j, plG thc D rData rS hdR ζ ((plW2 rData rS hdR).aw j) = 0 := by
    intro j
    have hj := j.isLt
    unfold plG amFlip
    rw [Pi.add_apply, (plW2 rData rS hdR).sysAdd_sa, add_zero, Pi.add_apply,
      plDel_off thc D rData rS hdR ζ ((plW2 rData rS hdR).aw j)
        (plAv_pCh rData rS hdR j.val j.isLt).2.1, add_zero]
    exact plCl rData rS hdR ζ hζ (Lay.pCh (2 * N) (bP N M) (gP N M aleph) j.val)
      (by unfold Lay.pCh; omega) (by unfold Lay.pCh Lay.tot; omega)
  have hlast : (QC14.UnaryLookup.ulookup (plW2 rData rS hdR) (plT2 thc D aleph)).eval.1 *ᵥ
      ket (plG thc D rData rS hdR ζ) = ket (ζ + plDel thc D rData rS hdR ζ) :=
    (amUnary _ _ _ hδ).trans (congrArg ket (amFlip_flip _ _ _))
  have hfirst := amUnary (plW1 rData rS hdR) (plT1 thc D aleph) ζ (fun j ↦ by
    have hj := j.isLt
    exact plCl rData rS hdR ζ hζ (Lay.pCh (2 * N) (bP N M) (gP N M aleph) j.val)
      (by unfold Lay.pCh; omega) (by unfold Lay.pCh Lay.tot; omega))
  let last := QC14.UnaryLookup.ulookup (plW2 rData rS hdR) (plT2 thc D aleph)
  have hseq : last.eval.1 *ᵥ ((plMid rData rS hdR).eval.1 *ᵥ
      ket (amFlip (plW1 rData rS hdR) (plT1 thc D aleph) ζ)) =
        ket (ζ + plDel thc D rData rS hdR ζ) := by
    rw [← hfirst]
    simpa only [Lay.core, last, amMiddle, plMid, seq_mulVec, plW1, plW2, plPos, plT1, plT2] using he
  have e := congrArg (fun z : Fin (2 ^ n) → ℂ ↦ last.inverse.eval.1 *ᵥ z) (hseq.trans hlast.symm)
  exact (SelectPauliImpl.inv_mulVec last _).symm.trans (e.trans (SelectPauliImpl.inv_mulVec last _))

/-- The old core on `rData` (index as target) adds the alias output to the index. -/
theorem plSel_ket (ζ : BitAssignment n) (hζ : localIdx (plAl rS) ζ = 0) :
    ((rData.slice (2 * N) (bP N M + gP N M aleph) le_rfl).embedUnitary
      (selectPauliUnitary (gP N M aleph) (bP N M) (2 ^ gP N M aleph)
        (PrepareImpl.tblOf (bP N M) (gP N M aleph)
          (aliasF (indP thc D aleph) (altP thc D aleph) (aliasTabs thc D aleph).2.2)))).1 *ᵥ ket ζ =
      ket (ζ + plDelR thc D rData rS hdR ζ) := by
  have hs := sA_le_gP N M aleph
  have hd' : ∀ i j, rData i ≠ amBase (plAl rS) j := fun i j ↦ hdR _ _
  rw [← core_eq_sel hs _ _ _ (aliasTabs_K_lt thc D aleph) rData (amBase (plAl rS)) hd' ζ
    (QC14.localIdx_slice_zero (plAl rS) _ _ _ ζ hζ)]
  have hg : ∀ i, i < gP N M aleph → ζ (posOf rData (amBase (plAl rS)) (Lay.pSl (2 * N) (bP N M) i)) =
      bitN (plSig rData rS hdR ζ).val i := fun i hi ↦ by
    rw [plR_pSl rData rS hdR i hi]; exact plSig_bit rData rS hdR ζ i hi
  rw [Lay.core_ket hs _ _ _ _ _ (aliasTabs_K_lt thc D aleph) ζ (plSig rData rS hdR ζ)
    (fun p hp hl ↦ amPos_clean rData (plAl rS) ζ hζ hp hl) hg]
  refine congrArg (fun x ↦ ket (ζ + x)) ?_
  unfold plDelR plBit
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [plR_pIdx]

theorem plHd1 : (amReg (plW1 rData rS hdR)).DisjointWires (amScratch (plAl rS)) := by
  have hs := sA_le_gP N M aleph
  exact amReg_disjoint (plW1 rData rS hdR) _
    (fun i j ↦ amPos_work (plDA rData rS hdR) (plAl rS) (plHdM rData rS hdR) (Lay.t1_lt hs i.isLt) j)
    (fun i j ↦ amPos_work (plDA rData rS hdR) (plAl rS) (plHdM rData rS hdR)
      (by have := i.isLt; unfold Lay.pSl Lay.tot; omega) j)


/-! ### Clean helpers and the tail -/

theorem plA_z (η : BitAssignment n) (hη : localIdx rS η = 0) (q : Fin (bP N M)) :
    η (plA rS q) = 0 :=
  eq_zero_of_localIdx_eq_zero (plA rS) η (QC14.localIdx_slice_zero rS _ _ _ η hη) q

theorem plAl_cl (η : BitAssignment n) (hη : localIdx rS η = 0) : localIdx (plAl rS) η = 0 :=
  QC14.localIdx_slice_zero (plAnc rS) _ _ _ η (QC14.localIdx_slice_zero rS _ _ _ η hη)

theorem plShift_cl (ζ : BitAssignment n) (hζ : localIdx rS ζ = 0) :
    localIdx rS (ζ + plDelR thc D rData rS hdR ζ) = 0 :=
  localIdx_eq_zero_of_forall _ _ fun j ↦ by
    rw [Pi.add_apply, plDelR_off thc D rData rS hdR ζ _ (fun q e ↦ hdR _ _ e.symm), add_zero]
    exact eq_zero_of_localIdx_eq_zero _ ζ hζ j

theorem plDelR_slot (η : BitAssignment n) (i : Fin (gP N M aleph)) :
    plDelR thc D rData rS hdR η (plPos rData rS hdR (Lay.pSl (2 * N) (bP N M) i.val)) = 0 := by
  rw [plPos_pSl rData rS hdR i.val i.isLt]
  exact plDelR_off thc D rData rS hdR η _ (fun q e ↦ by
    have h1 := pl_inj rData e
    have := q.isLt
    omega)

theorem plSw1_cl (γ : BitAssignment n) (hγ : localIdx rS γ = 0)
    (i : Fin (bP N M + (bP N M + (gP N M aleph - sA N M)))) :
    γ ((plW1 rData rS hdR).sw i) = 0 := by
  have hs := sA_le_gP N M aleph
  change γ (plPos rData rS hdR (Lay.t1 (2 * N) (bP N M) (gP N M aleph) (sA N M) i.val)) = 0
  by_cases hi : i.val < bP N M
  · have e : Lay.t1 (2 * N) (bP N M) (gP N M aleph) (sA N M) i.val =
        Lay.pIdx (2 * N) (⟨i.val, hi⟩ : Fin (bP N M)).val := by
      unfold Lay.t1; rw [if_pos hi]
    rw [e, plPos_pIdx]
    exact plA_z rS γ hγ _
  · exact plCl rData rS hdR γ (plAl_cl rS γ hγ) _
      (by unfold Lay.t1 Lay.pD Lay.pK; split_ifs <;> omega) (Lay.t1_lt hs i.isLt)

theorem plAv_rS (j : ℕ) (h : j < scratchLR N M aleph beth)
    (h1 : j < ancPM N M aleph + selRScr N (bIC N M) beth)
    (h2 : j = 0 ∨ aliasAnc (bP N M) (gP N M aleph) (sA N M) ≤ j) :
    plAv rData rS hdR (rS ⟨j, h⟩) := by
  refine ⟨fun i ↦ ?_, fun q ↦ ?_, fun i ↦ ?_⟩
  · rw [plPos_pSl rData rS hdR i.val i.isLt]
    exact fun e ↦ hdR _ _ e.symm
  · intro e
    have h3 := pl_inj rS (e.trans (QRegister.slice_apply _ _ _ _ q))
    have := q.isLt
    omega
  · intro e
    have e' : rS ⟨j, h⟩ = posOf (plDA rData rS hdR) (amBase (plAl rS))
        (Lay.t2 (2 * N) (bP N M) (gP N M aleph) (sA N M) i.val) := e
    rw [posOf_anc (plDA rData rS hdR) (amBase (plAl rS)) (plT2_ge i)
      (Lay.t2_lt (sA_le_gP N M aleph) i.isLt)] at e'
    have h3 : j = 0 + (0 + (0 + (Lay.t2 (2 * N) (bP N M) (gP N M aleph) (sA N M) i.val -
        (2 * N + (bP N M + gP N M aleph))))) := pl_inj rS e'
    have h4 : 2 * N + (bP N M + gP N M aleph) + 1 ≤
        Lay.t2 (2 * N) (bP N M) (gP N M aleph) (sA N M) i.val := by
      unfold Lay.t2 Lay.pD Lay.pK; split_ifs <;> omega
    have h5 : Lay.t2 (2 * N) (bP N M) (gP N M aleph) (sA N M) i.val <
        Lay.tot (2 * N) (bP N M) (gP N M aleph) := Lay.t2_lt (sA_le_gP N M aleph) i.isLt
    unfold Lay.tot at h5
    unfold aliasAnc at h2
    omega

abbrev plTl : Circuit n := pmTail rData (plAnc rS) (fun _ _ ↦ hdR _ _)

abbrev plCxc : Circuit n := plCx (plA rS) (plI rData) (fun _ _ h ↦ hdR _ _ h.symm) (bP N M)

theorem plTail_av : ∀ w ∈ (plTl rData rS hdR).support, plAv rData rS hdR w := by
  intro w hw
  simp only [plTl, pmTail, Circuit.support_seq, Finset.mem_union] at hw
  rcases hw with h | h
  · obtain ⟨i, rfl⟩ := (QRegister.mem_image _ _).1 h
    have hb : bP N M = idxC N M + 1 := rfl
    exact plAv_data rData rS hdR ⟨2 * N + idxC N M, by omega⟩
      (by show 2 * N + idxC N M < 2 * N + bP N M; omega)
  · obtain ⟨i, rfl⟩ := (QRegister.mem_image _ _).1 (Circuit.support_onRegister_subset _ _ h)
    induction i using Fin.addCases with
    | left j =>
      unfold cswReg
      rw [QRegister.concat_apply_left]
      exact plAv_data rData rS hdR _ (by show 2 * N + j.val < 2 * N + bP N M; have := j.isLt; omega)
    | right j =>
      unfold cswReg
      rw [QRegister.concat_apply_right]
      have := j.isLt
      have hA : 1 ≤ ancPM N M aleph := le_trans (Nat.le_add_left 1 _) (le_max_left _ _)
      exact plAv_rS rData rS hdR (0 + (0 + (0 + j.val))) (by unfold scratchLR; omega) (by omega)
        (Or.inl (by omega))

theorem plX_circ_vec (c : Circuit n) (hc : ∀ w ∈ c.support, plAv rData rS hdR w)
    (v : Fin (2 ^ n) → ℂ) :
    c.eval.1 *ᵥ (plX thc D rData rS hdR *ᵥ v) = plX thc D rData rS hdR *ᵥ (c.eval.1 *ᵥ v) := by
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, plX_circ thc D rData rS hdR c hc]

/-! ### PREPARE and PREPARE† on basis kets -/

theorem plF1 {Var : Type} [DecidableEq Var] [NeZero (2 ^ n)] (v : Var) :
    ∃ R, LowerKraus (pairPrepL v thc D rData rS hdR).compile R ∧
      ∀ η, localIdx rS η = 0 → R *ᵥ ket η =
        (plX thc D rData rS hdR * (rData.embedUnitary ((blkA (2 * N) (bP N M) (gP N M aleph)).embedUnitary
          (pairPrepU thc D aleph))).1) *ᵥ ket η := by
  obtain ⟨L, hL, hLk⟩ := amLoad_kraus v (plW1 rData rS hdR) (plT1 thc D aleph)
    (amScratch (plAl rS)) (plHd1 rData rS hdR)
  refine ⟨_, (lowerKraus_circuit (Var := Var) (amH rData)).qSeq (hL.qSeq
    (lowerKraus_circuit (Var := Var) (Circuit.seq (plMid rData rS hdR)
      (.seq (plCxc rData rS hdR) (plTl rData rS hdR))))), ?_⟩
  intro η hη
  let B := blkA (2 * N) (bP N M) (gP N M aleph)
  let r := rData.slice (2 * N) (bP N M + gP N M aleph) le_rfl
  let S := selectPauliUnitary (gP N M aleph) (bP N M) (2 ^ gP N M aleph)
    (PrepareImpl.tblOf (bP N M) (gP N M aleph)
      (aliasF (indP thc D aleph) (altP thc D aleph) (aliasTabs thc D aleph).2.2))
  let H := (PrepareImpl.hPre (bP N M) (gP N M aleph) (gP N M aleph) le_rfl).eval
  let T := pmTailU N M aleph
  have hPU : pairPrepU thc D aleph = T * (S * H) := rfl
  have he : (amH rData).eval = r.embedUnitary H := Circuit.eval_onRegister _ _
  have key : ∀ ζ, localIdx rS ζ = 0 →
      ((Circuit.seq (plMid rData rS hdR) (.seq (plCxc rData rS hdR) (plTl rData rS hdR))).eval.1 * L)
        *ᵥ ket ζ = (plX thc D rData rS hdR * ((rData.embedUnitary (B.embedUnitary T)).1 *
          (r.embedUnitary S).1)) *ᵥ ket ζ := by
    intro ζ hζ
    have hal := plAl_cl rS ζ hζ
    simp only [← Matrix.mulVec_mulVec]
    rw [hLk ζ (QC14.localIdx_slice_zero (plAl rS) _ _ _ ζ hal), seq_mulVec, seq_mulVec,
      plMid_ket thc D rData rS hdR ζ hal, plCx_G thc D rData rS hdR ζ (plA_z rS ζ hζ),
      plSel_ket thc D rData rS hdR ζ hal,
      ← pmTail_ket rData (plAnc rS) (fun _ _ ↦ hdR _ _) _
        (QC14.localIdx_slice_zero rS _ _ _ _ (plShift_cl thc D rData rS hdR ζ hζ)),
      ← plX_circ_vec thc D rData rS hdR _ (plTail_av rData rS hdR), plX_ket,
      plG_add thc D rData rS hdR ζ _ (plDelR_slot thc D rData rS hdR ζ)]
  have hlin := plLinK r rS (QRegister.disjoint_iff.2 (fun _ _ ↦ hdR _ _)) _ _ key H η hη
  have hR : (rData.embedUnitary (B.embedUnitary (pairPrepU thc D aleph))).1 =
      (rData.embedUnitary (B.embedUnitary T)).1 * ((r.embedUnitary S).1 * (r.embedUnitary H).1) := by
    rw [hPU, QRegister.embedUnitary_mul, QRegister.embedUnitary_mul, QRegister.embedUnitary_mul,
      QRegister.embedUnitary_mul, ← QRegister.embedUnitary_compose rData B S,
      ← QRegister.embedUnitary_compose rData B H]
    rfl
  change (_ * L * (amH rData).eval.1) *ᵥ ket η = _
  rw [he, hR]
  simp only [← Matrix.mulVec_mulVec] at hlin ⊢
  exact hlin

theorem plF2 {Var : Type} [DecidableEq Var] [NeZero (2 ^ n)] (v : Var) :
    ∃ R, LowerKraus (pairPrepLinv v thc D rData rS hdR).compile R ∧
      ∀ η, localIdx rS η = 0 → (R * plX thc D rData rS hdR) *ᵥ ket η =
        (rData.embedUnitary (star ((blkA (2 * N) (bP N M) (gP N M aleph)).embedUnitary
          (pairPrepU thc D aleph)))).1 *ᵥ ket η := by
  obtain ⟨U, hU, hUk⟩ := amUnload_kraus v (plW1 rData rS hdR) (plT1 thc D aleph)
    (amScratch (plAl rS)) (plHd1 rData rS hdR)
  refine ⟨_, (lowerKraus_circuit (Var := Var) (Circuit.seq (plTl rData rS hdR).inverse
    (.seq (plCxc rData rS hdR) (plMid rData rS hdR).inverse))).qSeq
      (hU.qSeq (lowerKraus_circuit (Var := Var) (amH rData))), ?_⟩
  intro η hη
  let B := blkA (2 * N) (bP N M) (gP N M aleph)
  let r := rData.slice (2 * N) (bP N M + gP N M aleph) le_rfl
  let S := selectPauliUnitary (gP N M aleph) (bP N M) (2 ^ gP N M aleph)
    (PrepareImpl.tblOf (bP N M) (gP N M aleph)
      (aliasF (indP thc D aleph) (altP thc D aleph) (aliasTabs thc D aleph).2.2))
  let H := (PrepareImpl.hPre (bP N M) (gP N M aleph) (gP N M aleph) le_rfl).eval
  let T := pmTailU N M aleph
  have hPU : pairPrepU thc D aleph = T * (S * H) := rfl
  have he : (amH rData).eval = r.embedUnitary H := Circuit.eval_onRegister _ _
  have key : ∀ ζ, localIdx rS ζ = 0 →
      ((amH rData).eval.1 * U * (Circuit.seq (plCxc rData rS hdR) (plMid rData rS hdR).inverse).eval.1 *
        plX thc D rData rS hdR) *ᵥ ket ζ = ((r.embedUnitary H).1 * (r.embedUnitary S).1) *ᵥ ket ζ := by
    intro ζ hζ
    have hal := plAl_cl rS ζ hζ
    have hζ' := plShift_cl thc D rData rS hdR ζ hζ
    have hal' := plAl_cl rS _ hζ'
    simp only [← Matrix.mulVec_mulVec]
    rw [plX_ket, seq_mulVec, plCx_G thc D rData rS hdR ζ (plA_z rS ζ hζ),
      ← plG_add thc D rData rS hdR ζ _ (plDelR_slot thc D rData rS hdR ζ),
      ← plMid_ket thc D rData rS hdR _ hal', SelectPauliImpl.inv_mulVec,
      hUk _ (QC14.localIdx_slice_zero (plAl rS) _ _ _ _ hal')
        (plSw1_cl rData rS hdR _ hζ'), he, plSel_ket thc D rData rS hdR ζ hal]
  have hlin := plLinK rData rS (QRegister.disjoint_iff.2 hdR) _ _ key (star (B.embedUnitary T)) η hη
  have hSs : star (B.embedUnitary S) = B.embedUnitary S := by
    rw [← QC14.embedUnitary_star', QC14.star_selectPauliUnitary]
  have hHs : star (B.embedUnitary H) = B.embedUnitary H := by
    rw [← QC14.embedUnitary_star', amHStar]
  have hR : (rData.embedUnitary (star (B.embedUnitary (pairPrepU thc D aleph)))).1 =
      (r.embedUnitary H).1 * (r.embedUnitary S).1 * (rData.embedUnitary (star (B.embedUnitary T))).1 := by
    rw [hPU, QRegister.embedUnitary_mul, QRegister.embedUnitary_mul, star_mul, star_mul, hSs, hHs,
      QRegister.embedUnitary_mul, QRegister.embedUnitary_mul,
      ← QRegister.embedUnitary_compose rData B S, ← QRegister.embedUnitary_compose rData B H]
    rfl
  have hTinv : ∀ w ∈ (plTl rData rS hdR).inverse.support, plAv rData rS hdR w := fun w hw ↦
    plTail_av rData rS hdR w (by rwa [Circuit.support_inverse] at hw)
  rw [hR]
  simp only [← Matrix.mulVec_mulVec] at hlin ⊢
  rw [← hlin]
  change (amH rData).eval.1 *ᵥ (U *ᵥ ((Circuit.seq (plTl rData rS hdR).inverse
    (.seq (plCxc rData rS hdR) (plMid rData rS hdR).inverse)).eval.1 *ᵥ
      (plX thc D rData rS hdR *ᵥ ket η))) = _
  rw [seq_mulVec, plX_circ_vec thc D rData rS hdR _ hTinv,
    pmTailInv_ket rData (plAnc rS) (fun _ _ ↦ hdR _ _) η (QC14.localIdx_slice_zero rS _ _ _ η hη)]

/-! ### The SELECT step through the garbage -/

theorem plSelX {Var : Type} [DecidableEq Var] {P : QProg Var (2 ^ n)} (rCat : QRegister beth n)
    (hsc : rS.DisjointWires rCat) (hdisj : rData.DisjointWires (rS.concat rCat hsc))
    (hsc' : (plSelS rS).DisjointWires rCat) (S : Unitary (2 ^ (2 * N + bP N M)))
    (h : CatKet rData (plSelS rS) rCat hsc' P ((blkS (2 * N) (bP N M) (gP N M aleph)).embedUnitary S)) :
    ∃ R, LowerKraus P R ∧ ∀ γ, localIdx (rS.concat rCat hsc) γ = 0 →
      (R * plX thc D rData rS hdR) *ᵥ catalystKet rCat γ =
        (plX thc D rData rS hdR *
          (rData.embedUnitary ((blkS (2 * N) (bP N M) (gP N M aleph)).embedUnitary S)).1) *ᵥ
            catalystKet rCat γ := by
  obtain ⟨R, hR, hk⟩ := h
  refine ⟨R, hR, fun γ hγ ↦ ?_⟩
  obtain ⟨hTC, -⟩ := disjoint_cat rData rS rCat hsc hdisj
  have hcav : ∀ i, plAv rData rS hdR (rCat i) := fun i ↦
    plAv_out rData rS hdR _ (fun j e ↦ QRegister.disjoint_iff.1 hsc j i e.symm)
      (fun j e ↦ QRegister.disjoint_iff.1 hTC j i e.symm)
  have hz := eq_zero_of_localIdx_eq_zero _ γ hγ
  have hzS : ∀ j, γ (rS j) = 0 := fun j ↦ by
    have := hz (Fin.castAdd beth j); rwa [QRegister.concat_apply_left] at this
  have hzC : ∀ j, γ (rCat j) = 0 := fun j ↦ by
    have := hz (Fin.natAdd (scratchLR N M aleph beth) j); rwa [QRegister.concat_apply_right] at this
  have hav : ∀ i, plAv rData rS hdR (((plSelS rS).concat rCat hsc') i) := by
    intro i
    induction i using Fin.addCases with
    | left j =>
      rw [QRegister.concat_apply_left]
      have := j.isLt
      have := aliasAnc_le_M (bP N M) (gP N M aleph) (sA N M)
      have := pmAlias_le N M aleph
      exact plAv_rS rData rS hdR (ancPM N M aleph + j.val) (by unfold scratchLR; omega) (by omega)
        (Or.inr (by omega))
    | right j =>
      rw [QRegister.concat_apply_right]
      exact hcav j
  have hcl : localIdx ((plSelS rS).concat rCat hsc') (plG thc D rData rS hdR γ) = 0 := by
    rw [plG_loc thc D rData rS hdR _ hav]
    refine localIdx_eq_zero_of_forall _ _ fun i ↦ ?_
    induction i using Fin.addCases with
    | left j => rw [QRegister.concat_apply_left]; exact hzS _
    | right j => rw [QRegister.concat_apply_right]; exact hzC j
  have hdav : ∀ i, plAv rData rS hdR ((rData.compose (blkS (2 * N) (bP N M) (gP N M aleph))) i) :=
    fun i ↦ plAv_data rData rS hdR _ (by show 0 + i.val < 2 * N + bP N M; have := i.isLt; omega)
  have hcomm : (rData.embedUnitary ((blkS (2 * N) (bP N M) (gP N M aleph)).embedUnitary S)).1 *
      plX thc D rData rS hdR = plX thc D rData rS hdR *
        (rData.embedUnitary ((blkS (2 * N) (bP N M) (gP N M aleph)).embedUnitary S)).1 := by
    rw [← QRegister.embedUnitary_compose]
    exact plX_comm thc D rData rS hdR _ hdav S
  rw [← hcomm]
  simp only [← Matrix.mulVec_mulVec]
  rw [plX_cat thc D rData rS hdR rCat hcav, hk _ hcl]

end Garbage


theorem pair_catKetLR {Var : Type} [DecidableEq Var] [NeZero (2 ^ n)] (v : Var) (beth : ℕ)
    (hb : 2 ≤ beth) {N M : ℕ} [NeZero N] (thc : THCFactorization N M) (D : CData N M)
    (aleph : ℕ) (hbI : 1 ≤ bIC N M) (rData : QRegister (2 * N + (bP N M + gP N M aleph)) n)
    (rS : QRegister (scratchLR N M aleph beth) n) (rCat : QRegister beth n)
    (hsc : rS.DisjointWires rCat) (hdisj : rData.DisjointWires (rS.concat rCat hsc)) :
    ∃ S : Unitary (2 ^ (2 * N + bP N M)),
      S.1 = pairSelOp D beth ∧
      CatKet rData rS rCat hsc
        (pairProgramLR v beth thc D aleph hbI rData rS rCat hsc hdisj).compile
        (lcuQ N (bP N M) (gP N M aleph) (pairPrepU thc D aleph) S) := by
  have hdR := plDR rData rS rCat hsc hdisj
  obtain ⟨hsc', hdisj'⟩ := plSel_disj rData rS rCat hsc hdisj
  obtain ⟨S, hSval, hSel⟩ := pairSelR_catKet v beth hb D hbI
    (rData.compose (blkS (2 * N) (bP N M) (gP N M aleph))) (plSelS rS) rCat hsc' hdisj'
  obtain ⟨RS, hRS, hkS⟩ := plSelX thc D rData rS hdR rCat hsc hdisj hsc' S (CatKet.compose _ hSel)
  obtain ⟨RP, hRP, hkP⟩ := plF1 thc D rData rS hdR (Var := Var) v
  obtain ⟨RI, hRI, hkI⟩ := plF2 thc D rData rS hdR (Var := Var) v
  refine ⟨S, hSval, ?_⟩
  unfold lcuQ CatKet
  simp only [pairProgramLR, DynamicCircuit.compile_seq]
  refine ⟨_, hRP.qSeq (hRS.qSeq hRI), fun β hβ ↦ ?_⟩
  let A := (blkA (2 * N) (bP N M) (gP N M aleph)).embedUnitary (pairPrepU thc D aleph)
  let Sb := (blkS (2 * N) (bP N M) (gP N M aleph)).embedUnitary S
  have hm : ∀ {d : ℕ} (U V : Unitary d), (U * V).1 = U.1 * V.1 := fun _ _ ↦ rfl
  have hP := plCat rS rCat hsc _ _ hkP β hβ
  have hS := plLin rData rS rCat hsc hdisj _ _ hkS A β hβ
  have hI := plLin rData rS rCat hsc hdisj _ _ (fun γ hγ ↦ plCat rS rCat hsc _ _ hkI γ hγ)
    (Sb * A) β hβ
  simp only [QRegister.embedUnitary_mul, hm, ← Matrix.mulVec_mulVec] at hP hS hI ⊢
  rw [hP, hS, hI]

theorem pair_countLR {Var : Type} (v : Var) (beth : ℕ) {N M : ℕ} [NeZero N]
    (thc : THCFactorization N M) (D : CData N M) (aleph : ℕ) (hbI : 1 ≤ bIC N M)
    (rData : QRegister (2 * N + (bP N M + gP N M aleph)) n)
    (rS : QRegister (scratchLR N M aleph beth) n) (rCat : QRegister beth n)
    (hsc : rS.DisjointWires rCat) (hdisj : rData.DisjointWires (rS.concat rCat hsc)) :
    (pairProgramLR v beth thc D aleph hbI rData rS rCat hsc hdisj).count PrimitiveGate.TOFF = 0 ∧
      (pairProgramLR v beth thc D aleph hbI rData rS rCat hsc hdisj).count PrimitiveGate.T ≤
        pairTLR N M aleph beth := by
  have hdR := plDR rData rS rCat hsc hdisj
  have hp := pairPrepL_count v thc D rData rS hdR
  have hs := pairSelR_count v beth D hbI (rData.compose (blkS (2 * N) (bP N M) (gP N M aleph)))
    (plSelS rS) rCat (plSel_disj rData rS rCat hsc hdisj).1 (plSel_disj rData rS rCat hsc hdisj).2
  have hi := pairPrepLinv_count v thc D rData rS hdR
  have hp2 : (pairPrepL v thc D rData rS hdR).count PrimitiveGate.T ≤
      mbl2T (sA N M) (bP N M + (bP N M + (gP N M aleph - sA N M)))
        (lkSplit (sA N M) (bP N M + (bP N M + (gP N M aleph - sA N M)))) (sA N M / 2) +
      (32 * (gP N M aleph - sA N M + 1) + 16 * bP N M) + 8 * bIC N M := hp.2
  simp only [pairProgramLR, DynamicCircuit.count, pairTLR, aliasTL]
  omega

end QC14.PairProgramLR
