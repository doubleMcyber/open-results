/-
Copyright 2026 QC14 contributors. Licensed under the Apache License, Version 2.0.
-/
module

public import THC.DecodeC

/-! P4.10a. The measured decoder of `DecodeC` split in two halves. The open half
`pre ++ write` runs in PREP and leaves the decoder work register live; its contents
`dcFlip` are a function of the seed and raw words only. The close half `write ++ pre⁻¹`
runs in the inverse leg; `pre⁻¹` is measured and costs no T gates. -/

@[expose] public section

namespace QC14.DecodeCS

open QuantumComputation QuantumComputation.Specs Matrix Finset
open QuantumComputation.Specs.TableLookupSteps
open QuantumComputation.Specs.SelectSwapImpl (ac aci ac_append aci_append)
open QC14.WeightsC QC14.PairPrep QC14.PairBlock QC14.AliasCircuitS QC14.CompactWord QC14.DecodeC
open QC14.AliasCircuit (bitN)

variable {n : ℕ}

section Action
variable {N M a : ℕ} [NeZero N]
variable (idx : QRegister (bP N M) n) (seed : QRegister (gP N M a) n)
  (raw : QRegister (wordBitsC N M a) n) (work : QRegister (decWorkC N M a) n)

def decodeOpenSteps : List (Step n) :=
  dcPre seed raw work ++
    dcCopies idx (dcPlace seed raw work) (dcProgram N M a).1 (List.finRange (bP N M))

def decodeCloseSteps : List (Step n) :=
  dcCopies idx (dcPlace seed raw work) (dcProgram N M a).1 (List.finRange (bP N M)) ++
    (dcPre seed raw work).reverse.map Step.inv

/-- The work-register image after `pre`: an XOR on work wires controlled by seed and raw. -/
noncomputable def dcFlip (β : BitAssignment n) : BitAssignment n :=
  dcState work β (dcVals seed raw β)

theorem dcFlip_off (β : BitAssignment n) (q : Wire n) (hq : ∀ k, q ≠ work k) :
    dcFlip seed raw work β q = β q :=
  dcState_off work β _ q hq

omit [NeZero N] in
theorem dcVals_congr (β β' : BitAssignment n) (hs : ∀ i, β (seed i) = β' (seed i))
    (hr : ∀ i, β (raw i) = β' (raw i)) : dcVals seed raw β = dcVals seed raw β' := by
  have e1 : localIdx seed β = localIdx seed β' := congrArg (basisBits _).symm (funext hs)
  have e2 : localIdx raw β = localIdx raw β' := congrArg (basisBits _).symm (funext hr)
  unfold dcVals
  rw [e1, e2]

theorem dcFlip_add (β δ : BitAssignment n) (hs : ∀ i, δ (seed i) = 0)
    (hr : ∀ i, δ (raw i) = 0) :
    dcFlip seed raw work (β + δ) = dcFlip seed raw work β + δ := by
  unfold dcFlip
  rw [dcVals_congr seed raw (β + δ) β (fun i ↦ by rw [Pi.add_apply, hs, add_zero])
    (fun i ↦ by rw [Pi.add_apply, hr, add_zero])]
  unfold dcState
  abel

theorem dcFlip_write {k : ℕ} (r : QRegister k n)
    (hr : ∀ i, (∀ j, r i ≠ seed j) ∧ (∀ j, r i ≠ raw j) ∧ (∀ j, r i ≠ work j))
    (x : BitAssignment k) (η : BitAssignment n) :
    dcFlip seed raw work (writeReg η r x) = writeReg (dcFlip seed raw work η) r x := by
  have hv : dcVals seed raw (writeReg η r x) = dcVals seed raw η :=
    dcVals_congr seed raw _ _
      (fun j ↦ writeReg_apply_of_not_mem _ _ _ _ (by rintro ⟨i, hi⟩; exact (hr i).1 j hi))
      (fun j ↦ writeReg_apply_of_not_mem _ _ _ _ (by rintro ⟨i, hi⟩; exact (hr i).2.1 j hi))
  funext y
  by_cases hy : y ∈ Set.range r.wires
  · obtain ⟨j, rfl⟩ := hy
    rw [dcFlip_off seed raw work _ _ (hr j).2.2]
    exact (writeReg_apply_reg η r x j).trans (writeReg_apply_reg _ r x j).symm
  · rw [writeReg_apply_of_not_mem _ _ _ _ hy]
    unfold dcFlip
    rw [hv]
    unfold dcState
    simp only [Pi.add_apply]
    rw [writeReg_apply_of_not_mem _ _ _ _ hy]

theorem dcFlip_loc {k : ℕ} (r : QRegister k n) (hr : ∀ i j, r i ≠ work j) (η : BitAssignment n) :
    localIdx r (dcFlip seed raw work η) = localIdx r η :=
  congrArg (basisBits k).symm (funext fun i ↦ dcFlip_off seed raw work η _ (hr i))

variable (hd : dcDisj idx seed raw work)

include hd in
theorem runList_decodeOpen (β : BitAssignment n) (hz : localIdx work β = 0) :
    runList (decodeOpenSteps idx seed raw work) β =
      some (dcFlip seed raw work β + dcDelta idx seed raw β) := by
  unfold decodeOpenSteps
  rw [runList_append, dcPre_run idx seed raw work hd β hz, Option.bind_some]
  exact dcCopies_final idx seed raw work hd β hz

include hd in
theorem runList_decodeClose (β : BitAssignment n) (hz : localIdx work β = 0) :
    runList (decodeCloseSteps idx seed raw work)
      (dcFlip seed raw work β + dcDelta idx seed raw β) = some β := by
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
  have hv : dcVals seed raw (β + δ) = dcVals seed raw β := by
    unfold dcVals
    rw [loc seed hd.iseed, loc raw hd.iraw]
  have same : dcDelta idx seed raw (β + δ) = δ := by
    change (∑ i : Fin (bP N M), Pi.single (idx i)
      (bitN (outNatC N M a (localIdx raw (β + δ)).val (localIdx seed (β + δ)).val) i.val)) = δ
    rw [loc raw hd.iraw, loc seed hd.iseed]
    rfl
  have cancel : ∀ s : BitAssignment n, s + δ + δ = s := fun s ↦ by
    funext q
    simp only [Pi.add_apply, add_assoc, CharTwo.add_self_eq_zero, add_zero]
  have e : dcState work (β + δ) (dcVals seed raw β) = dcState work β (dcVals seed raw β) + δ := by
    unfold dcState
    abel
  have h2 := dcCopies_final idx seed raw work hd (β + δ) hz'
  rw [hv, same, e, cancel] at h2
  have h3 := runList_inv (dcPre_plain seed raw work) (dcPre_run idx seed raw work hd β hz)
  show runList (dcCopies idx (dcPlace seed raw work) (dcProgram N M a).1 (List.finRange (bP N M)) ++
    (dcPre seed raw work).reverse.map Step.inv) (dcState work β (dcVals seed raw β) + δ) = some β
  rw [runList_append, h2, Option.bind_some]
  exact h3

include hd in
theorem dcOpenKraus {Var : Type} [DecidableEq Var] [NeZero (2 ^ n)] (v : Var) :
    ∃ R, LowerKraus (compileList v (decodeOpenSteps idx seed raw work)).compile R ∧
      ∀ β, localIdx work β = 0 →
        R *ᵥ ket β = ket (dcFlip seed raw work β + dcDelta idx seed raw β) := by
  obtain ⟨R, hR, hrun, _⟩ := exists_lowerKraus_compileList v (decodeOpenSteps idx seed raw work)
  exact ⟨R, hR, fun β hz ↦ hrun _ _ (runList_decodeOpen idx seed raw work hd β hz)⟩

include hd in
theorem dcCloseKraus {Var : Type} [DecidableEq Var] [NeZero (2 ^ n)] (v : Var) :
    ∃ R, LowerKraus (compileList v (decodeCloseSteps idx seed raw work)).compile R ∧
      ∀ β, localIdx work β = 0 →
        R *ᵥ ket (dcFlip seed raw work β + dcDelta idx seed raw β) = ket β := by
  obtain ⟨R, hR, hrun, _⟩ := exists_lowerKraus_compileList v (decodeCloseSteps idx seed raw work)
  exact ⟨R, hR, fun β hz ↦ hrun _ _ (runList_decodeClose idx seed raw work hd β hz)⟩

omit [NeZero N] in
theorem dcPre_ac' : ac (dcPre seed raw work) = dcBudget N M a ∧ aci (dcPre seed raw work) = 0 := by
  obtain ⟨hf, hb⟩ := dcRows_cost (dcPlace seed raw work) (dcWork work 2) 0 (dcProgram N M a).2.toList
  refine ⟨?_, ?_⟩
  · rw [dcPre, ac_append]
    change 0 + ac (dcRows (dcPlace seed raw work) (dcWork work 2) 0 _) = _
    simpa only [zero_add, dcBudget] using hf
  · rw [dcPre, aci_append]
    change aci (dcRows (dcPlace seed raw work) (dcWork work 2) 0 _) + 0 = 0
    rw [hb]

theorem decodeOpen_ac : ac (decodeOpenSteps idx seed raw work) = dcBudget N M a := by
  unfold decodeOpenSteps
  rw [ac_append, (dcPre_ac' seed raw work).1, dcCopies_cost, add_zero]

theorem decodeClose_ac : ac (decodeCloseSteps idx seed raw work) = 0 := by
  unfold decodeCloseSteps
  rw [ac_append, dcCopies_cost, zero_add]
  exact (dcPre_ac' seed raw work).2

theorem decodeOpen_count_T {Var : Type} (v : Var) :
    (compileList v (decodeOpenSteps idx seed raw work)).count PrimitiveGate.T ≤ decodeTC N M a := by
  have h := count_T_compileList v (decodeOpenSteps idx seed raw work)
  change _ ≤ 4 * ac (decodeOpenSteps idx seed raw work) at h
  rw [decodeOpen_ac] at h
  exact h

theorem decodeClose_count_T {Var : Type} (v : Var) :
    (compileList v (decodeCloseSteps idx seed raw work)).count PrimitiveGate.T = 0 := by
  have h := count_T_compileList v (decodeCloseSteps idx seed raw work)
  change _ ≤ 4 * ac (decodeCloseSteps idx seed raw work) at h
  rw [decodeClose_ac] at h
  omega

omit [NeZero N] in
theorem decodeOpen_count_TOFF {Var : Type} (v : Var) :
    (compileList v (decodeOpenSteps idx seed raw work)).count PrimitiveGate.TOFF = 0 :=
  count_TOFF_compileList _ _

omit [NeZero N] in
theorem decodeClose_count_TOFF {Var : Type} (v : Var) :
    (compileList v (decodeCloseSteps idx seed raw work)).count PrimitiveGate.TOFF = 0 :=
  count_TOFF_compileList _ _

end Action
end QC14.DecodeCS
