/-
Copyright 2026 QC14 contributors. Licensed under the Apache License, Version 2.0.
-/
module

public import THC.AliasCircuitS
public import QuantumSolutions.Lookup.TableLookup

/-! Measured XOR decoder for the existing spatial alias word. All proof scripts
are drafts for cluster elaboration. The borrow chain stays live across the output. -/
@[expose] public section

namespace QC14.DecodeM

open QuantumComputation QuantumComputation.Specs Matrix Finset Function
open QuantumComputation.Specs.TableLookupSteps
open QuantumComputation.Specs.SelectSwapImpl (ac aci ac_append aci_append)
open QC14.WeightsC QC14.PairPrep QC14.PairBlock QC14.AliasCircuitS
open QC14.AliasCircuit (CmpW borW bitN)

def decodeTM (N M a : ℕ) : ℕ :=
  4 * (a + descBitsS N M + 3 + extraS N M a + 2 * highBitsS N M + 3)

theorem decodeTM_reiher : decodeTM 54 350 10 = 224 := by decide -- CHECK
theorem decodeTM_li : decodeTM 76 450 10 = 240 := by decide -- CHECK

variable {n : ℕ}

/-- Steps in execution order, including the empty-width case. -/
def dmLoop (atBit : ℕ → List (Step n)) : ℕ → List (Step n)
  | 0 => []
  | j+1 => dmLoop atBit j ++ atBit j

def dmBack (ss : List (Step n)) := ss.reverse.map Step.inv

def dmBorrow (r k c t : Wire n) : List (Step n) :=
  [.x r, .cnot c r, .cnot c k, .and4t r k t,
   .cnot c k, .cnot c r, .x r, .cnot c t]

def dmChain {a : ℕ} (C : CmpW n a) :=
  dmLoop (fun j => dmBorrow (C.rf j) (C.Kf j) (C.cf j) (C.cf (j+1))) a

/-- Each nonlinear source row ends in its only product. Execute the row
backwards so that the AND sees zero, then add its affine terms. -/
def dmFill (p : acsPin → Wire n) (t : Wire n) : List acsTerm → List (Step n)
  | [] => []
  | .x :: gs => dmFill p t gs ++ [.x t]
  | .cx u :: gs => dmFill p t gs ++ [.cnot (p u) t]
  | .cc u v :: gs => dmFill p t gs ++ [.and4t (p u) (p v) t]

/-- Output targets can be dirty. The product is measured only after its copy. -/
def dmWrite (p : acsPin → Wire n) (t w : Wire n) : List acsTerm → List (Step n)
  | [] => []
  | .x :: gs => .x t :: dmWrite p t w gs
  | .cx u :: gs => .cnot (p u) t :: dmWrite p t w gs
  | .cc u v :: gs => [.and4t (p u) (p v) w, .cnot w t, .unand (p u) (p v) w] ++
      dmWrite p t w gs

section Layout
variable {N M a : ℕ} [NeZero N]
variable (idx : QRegister (bP N M) n) (seed : QRegister (gP N M a) n)
  (raw : QRegister (wordBitsS N M a) n) (work : QRegister (decWorkS N M a) n)
  (hd : DecDisj idx seed raw work)
local notation "P" => acsPlace idx seed raw work
local notation "C" => acsCmp idx seed raw work hd
local notation "E" => acsEnd N M a

def dmCell (j : ℕ) : List (Step n) :=
  if j = 0 then [.cnot ((C).cf a) (P (.W 0))]
  else dmFill P (P (.W j)) (acsOps (highBitsS N M) (descBitsS N M) (slotBitsS N M) a j)

def dmOutput (j : ℕ) : List (Step n) :=
  dmWrite P (P (.I j)) (P (.W E)) (acsWrites N M a j)

def dmPre : List (Step n) := dmChain C ++ dmLoop (dmCell idx seed raw work hd) E

def decodeSteps : List (Step n) :=
  let pre := dmPre idx seed raw work hd
  pre ++ (dmLoop (dmOutput idx seed raw work) (2*bIC N M+1) ++ dmBack pre)
end Layout

/-! Every forward prefix gate reverses at zero T. The output loop contains
measured erasures and is outside that prefix. -/

def dmPlain (s : Step n) : Prop := s.NoUnxor ∧ s.inv.andCount = 0

-- CHECK: proof script awaits cluster elaboration.
theorem dmPlain_loop (f : ℕ → List (Step n)) (m : ℕ)
    (hf : ∀ j, ∀ s ∈ f j, dmPlain s) : ∀ s ∈ dmLoop f m, dmPlain s := by
  induction m with
  | zero => simp [dmLoop]
  | succ j ih => simpa only [dmLoop, List.forall_mem_append] using And.intro ih (hf j)

-- CHECK: proof script awaits cluster elaboration.
theorem dmPlain_fill (p : acsPin → Wire n) (t : Wire n) (gs : List acsTerm) :
    ∀ s ∈ dmFill p t gs, dmPlain s := by
  induction gs with
  | nil => simp [dmFill]
  | cons g gs ih =>
    intro s hs
    cases g <;> simp only [dmFill, List.mem_append, List.mem_singleton] at hs <;>
      rcases hs with hs | rfl
    all_goals first
      | exact ih s hs
      | simp [dmPlain, Step.NoUnxor, Step.inv, Step.andCount]

-- CHECK: proof script awaits cluster elaboration.
theorem dmAci_zero (ss : List (Step n)) (hs : ∀ s ∈ ss, dmPlain s) : aci ss = 0 := by
  induction ss with
  | nil => rfl
  | cons s ss ih =>
    have h := (hs s (by simp)).2
    have ht := ih (fun z hz => hs z (by simp [hz]))
    change aci ([s] ++ ss) = 0
    rw [aci_append, ht]
    simpa [aci, ac] using h

-- CHECK: proof script awaits cluster elaboration.
theorem dmLoop_count (f : ℕ → List (Step n)) (m : ℕ) (b : ℕ)
    (hf : ∀ j, ac (f j) = b) : ac (dmLoop f m) = m*b := by
  induction m with
  | zero => simp [dmLoop, ac]
  | succ m ih => rw [dmLoop, ac_append, ih, hf, Nat.succ_mul]

section LayoutCount
variable {N M a : ℕ} [NeZero N]
variable (idx : QRegister (bP N M) n) (seed : QRegister (gP N M a) n)
  (raw : QRegister (wordBitsS N M a) n) (work : QRegister (decWorkS N M a) n)
  (hd : DecDisj idx seed raw work)
local notation "P" => acsPlace idx seed raw work
local notation "C" => acsCmp idx seed raw work hd
local notation "E" => acsEnd N M a

-- CHECK: proof script awaits cluster elaboration.
theorem dmPlain_pre : ∀ s ∈ dmPre idx seed raw work hd, dmPlain s := by
  rw [dmPre, List.forall_mem_append]
  constructor
  · apply dmPlain_loop
    intro j
    simp [dmBorrow, dmPlain, Step.NoUnxor, Step.inv, Step.andCount]
  · apply dmPlain_loop
    intro j
    by_cases hj : j = 0
    · simp [dmCell, hj, dmPlain, Step.NoUnxor, Step.inv, Step.andCount]
    · simpa only [dmCell, if_neg hj] using
        dmPlain_fill P (P (.W j)) (acsOps (highBitsS N M) (descBitsS N M) (slotBitsS N M) a j)

-- CHECK: proof script awaits cluster elaboration.
theorem dmCells_count (m : ℕ) :
    ac (dmLoop (dmCell idx seed raw work hd) m) =
      m - 1 - (if descBitsS N M + 1 < m then 1 else 0) := by
  induction m with
  | zero => simp [dmLoop, ac]
  | succ j ih =>
    have hj : ac (dmCell idx seed raw work hd j) =
        (if j = 0 ∨ j = descBitsS N M + 1 then 0 else 1) := by
      unfold dmCell acsOps
      split_ifs <;> simp_all [dmFill, ac, Step.andCount] <;> omega -- CHECK
    rw [dmLoop, ac_append, ih, hj]
    split_ifs at * <;> omega

-- CHECK: proof script awaits cluster elaboration.
theorem dmDecode_ac :
    ac (decodeSteps idx seed raw work hd) =
      a + descBitsS N M + 3 + extraS N M a + 2*highBitsS N M + 3 := by
  have hb : ac (dmChain C) = a := by
    unfold dmChain
    simpa using dmLoop_count (fun j => dmBorrow ((C).rf j) ((C).Kf j) ((C).cf j) ((C).cf (j+1))) a 1
      (fun _ => rfl)
  have ho : ac (dmLoop (dmOutput idx seed raw work) (2*bIC N M+1)) = 2*bIC N M+1 := by
    have h (j : ℕ) : ac (dmOutput idx seed raw work j) = 1 := by
      by_cases hb : acsBaseBit (N + M) (bIC N M) j = true <;>
        simp [dmOutput, acsWrites, hb, dmWrite, ac, Step.andCount]
    simpa using dmLoop_count _ (2*bIC N M+1) 1 h
  have hi := dmAci_zero _ (dmPlain_pre idx seed raw work hd)
  change ac (dmBack (dmPre idx seed raw work hd)) = 0 at hi
  rw [decodeSteps, ac_append, ac_append, hi, ho, dmPre, ac_append, hb, dmCells_count]
  have hk := (acsWidth N M).1
  unfold acsEnd
  split_ifs <;> omega -- CHECK

-- CHECK: proof script awaits cluster elaboration.
theorem decodeSteps_count_T {Var : Type} (v : Var) :
    (compileList v (decodeSteps idx seed raw work hd)).count PrimitiveGate.T ≤ decodeTM N M a := by
  have h := count_T_compileList v (decodeSteps idx seed raw work hd)
  change _ ≤ 4 * ac (decodeSteps idx seed raw work hd) at h
  simpa only [dmDecode_ac, decodeTM] using h

-- CHECK: proof script awaits cluster elaboration.
theorem decodeSteps_count_TOFF {Var : Type} (v : Var) :
    (compileList v (decodeSteps idx seed raw work hd)).count PrimitiveGate.TOFF = 0 :=
  count_TOFF_compileList _ _
end LayoutCount

/-! Classical step semantics. -/

-- CHECK: proof script awaits cluster elaboration.
theorem dmLoop_run (f : ℕ → List (Step n)) (p : ℕ → Wire n) (v : ℕ → ZMod 2)
    (β : BitAssignment n) (m : ℕ)
    (hs : ∀ j, j < m → let γ := β + acsSum p v j
      runList (f j) γ = some (update γ (p j) (γ (p j) + v j))) :
    runList (dmLoop f m) β = some (β + acsSum p v m) := by
  induction m with
  | zero => simp [dmLoop, acsSum]
  | succ j ih =>
    rw [dmLoop, runList_append, ih (fun i hi => hs i (by omega)), Option.bind_some,
      hs j (by omega), AliasCircuit.upd_add]
    simp only [acsSum, Finset.sum_range_succ, add_assoc]

-- CHECK: proof script awaits cluster elaboration.
theorem dmBorrow_run (r k c t : Wire n) (hrk : r ≠ k) (hrc : r ≠ c) (hrt : r ≠ t)
    (hkc : k ≠ c) (hkt : k ≠ t) (hct : c ≠ t) (β : BitAssignment n) (hz : β t = 0) :
    runList (dmBorrow r k c t) β = some (AliasCircuit.CmpW.stepFn r k c t β) := by
  simp only [dmBorrow, runList_cons, runList_nil, Step.run, if_pos hrc.symm, if_pos hkc.symm,
    if_pos hct, if_pos (And.intro hrk (And.intro hrt hkt)), update_of_ne hkt.symm,
    update_of_ne hrt.symm, hz, if_pos rfl, Option.bind_some, update_self, update_of_ne hrk,
    update_of_ne hrc.symm, update_of_ne hkc.symm, update_of_ne hct, update_of_ne hrk.symm,
    update_of_ne hrt, update_of_ne hkt, update_of_ne hkc, update_of_ne hrc, ↓reduceIte]
  congr 1
  funext q
  rcases TableLookupSteps.bit_cases (β r) with br | br <;>
    rcases TableLookupSteps.bit_cases (β k) with bk | bk <;>
    rcases TableLookupSteps.bit_cases (β c) with bc | bc <;>
    by_cases qt : q = t <;> by_cases qr : q = r <;> by_cases qk : q = k <;>
    simp_all [AliasCircuit.CmpW.stepFn, AliasCircuit.maj, update_apply,
      TableLookupSteps.one_add_one_zmod2] <;> decide

-- CHECK: proof script awaits cluster elaboration.
theorem dmChain_run {a : ℕ} (C : CmpW n a) (β : BitAssignment n)
    (hz : ∀ i, i ≤ a → β (C.cf i) = 0) : runList (dmChain C) β = some (C.chainFn a β) := by
  suffices ∀ m, m ≤ a → runList
      (dmLoop (fun j => dmBorrow (C.rf j) (C.Kf j) (C.cf j) (C.cf (j+1))) m) β =
      some (C.chainFn m β) by exact this a le_rfl
  intro m
  induction m with
  | zero => intro _; rfl
  | succ j ih =>
    intro hj
    have hj' : j < a := by omega
    rw [dmLoop, runList_append, ih (by omega), Option.bind_some, AliasCircuit.CmpW.chainFn, if_pos hj']
    exact dmBorrow_run _ _ _ _ (C.rK j j hj' hj') (C.rc j j hj' (by omega))
      (C.rc j (j+1) hj' hj) (C.Kc j j hj' (by omega)) (C.Kc j (j+1) hj' hj)
      (C.cc j (j+1) (by omega) hj (by omega)) _ (by
        rw [C.chainFn_val β hz j (by omega) (j+1) hj, if_neg (by omega)])

def dmOrdered : List acsTerm → Prop
  | [] => True
  | .cc _ _ :: gs => gs = []
  | _ :: gs => dmOrdered gs

/-- The order restriction grants a clean target precisely when the product fires. -/
-- CHECK: proof script awaits cluster elaboration.
theorem dmFill_run (p : acsPin → Wire n) (t : Wire n) (f : acsPin → ZMod 2)
    (gs : List acsTerm) (β : BitAssignment n) (hz : β t = 0) (ho : dmOrdered gs)
    (hr : ∀ g ∈ gs, acsReady p t t β f g) :
    runList (dmFill p t gs) β = some (update β t (β t + (gs.map (acsTermVal f)).sum)) := by
  induction gs with
  | nil => simp [dmFill]
  | cons g gs ih =>
    have h := hr g (by simp)
    have rest : ∀ g ∈ gs, acsReady p t t β f g := fun z hz' => hr z (by simp [hz'])
    cases g with
    | x =>
      rw [dmFill, runList_append, ih ho rest, Option.bind_some]
      simp [runList, Step.run, acsTermVal, add_comm, add_left_comm, add_assoc]
    | cx u =>
      obtain ⟨hct, hv⟩ := h
      rw [dmFill, runList_append, ih ho rest, Option.bind_some]
      simp [runList, Step.run, hct, update_of_ne hct, hv, acsTermVal,
        add_comm, add_left_comm, add_assoc]
    | cc u v =>
      have hnil : gs = [] := ho
      subst gs
      obtain ⟨⟨hut,hu⟩,⟨hvt,hv⟩,huv,_,_⟩ := h
      simp [dmFill, runList, Step.run, huv, hut, hvt, hz, hu, hv, acsTermVal]

-- CHECK: proof script awaits cluster elaboration.
theorem dmWrite_run (p : acsPin → Wire n) (t w : Wire n) (f : acsPin → ZMod 2)
    (gs : List acsTerm) (β : BitAssignment n) (hw : β w = 0) (htw : t ≠ w)
    (hr : ∀ g ∈ gs, acsReady p t w β f g) :
    runList (dmWrite p t w gs) β = some (update β t (β t + (gs.map (acsTermVal f)).sum)) := by
  induction gs generalizing β with
  | nil => simp [dmWrite]
  | cons g gs ih =>
    let x := acsTermVal f g
    let γ := update β t (β t + x)
    have h := hr g (by simp)
    have hw' : γ w = 0 := by simpa [γ, update_of_ne htw.symm] using hw
    have rest (z : acsTerm) (hz : z ∈ gs) : acsReady p t w γ f z := by
      have h' := hr z (by simp [hz])
      cases z with
      | x => trivial
      | cx u => exact ⟨h'.1, (update_of_ne h'.1 _ _).trans h'.2⟩
      | cc u v =>
        exact ⟨⟨h'.1.1,(update_of_ne h'.1.1 _ _).trans h'.1.2⟩,
          ⟨h'.2.1.1,(update_of_ne h'.2.1.1 _ _).trans h'.2.1.2⟩,h'.2.2⟩
    have hstep : runList (dmWrite p t w [g]) β = some γ := by
      cases g with
      | x => rfl
      | cx u => simp [dmWrite, runList, Step.run, h.1, h.2, γ, x, acsTermVal]
      | cc u v =>
        obtain ⟨⟨hut,hu⟩,⟨hvt,hv⟩,huv,huw,hvw⟩ := h
        simp only [dmWrite, List.append_nil, runList_cons, runList_nil, Step.run,
          if_pos (And.intro huv (And.intro huw hvw)), if_pos hw, if_pos htw.symm,
          Option.bind_some, update_self, update_of_ne htw, update_of_ne htw.symm,
          update_of_ne huw, update_of_ne hvw, update_of_ne hut, update_of_ne hvt,
          ↓reduceIte]
        congr 1
        funext q
        by_cases qw : q = w
        · subst qw
          simp [γ, update_apply, htw.symm, hw]
        · by_cases qt : q = t
          · subst qt
            simp [γ, x, acsTermVal, update_apply, qw, hu, hv]
          · simp [γ, update_apply, qw, qt]
    have eqn : dmWrite p t w (g :: gs) = dmWrite p t w [g] ++ dmWrite p t w gs := by
      cases g <;> rfl
    rw [eqn, runList_append, hstep, Option.bind_some, ih γ hw' rest]
    simp [γ, x, add_assoc]

-- CHECK: proof script awaits cluster elaboration.
theorem dmChain_frame {a : ℕ} (C : CmpW n a) (β δ : BitAssignment n)
    (hr : ∀ j, j < a → δ (C.rf j) = 0) (hk : ∀ j, j < a → δ (C.Kf j) = 0)
    (hc : ∀ j, j ≤ a → δ (C.cf j) = 0) (m : ℕ) :
    C.chainFn m (β + δ) = C.chainFn m β + δ := by
  induction m with
  | zero => rfl
  | succ j ih =>
    by_cases hj : j < a
    · simp only [AliasCircuit.CmpW.chainFn, if_pos hj, ih]
      funext q
      by_cases hq : q = C.cf (j+1)
      · subst q
        simp [AliasCircuit.CmpW.stepFn, Pi.add_apply, hr j hj, hk j hj, hc j (by omega), hc (j+1) hj]
      · simp [AliasCircuit.CmpW.stepFn, update_of_ne hq]
    · simpa only [AliasCircuit.CmpW.chainFn, if_neg hj] using ih

section Action
variable {N M a : ℕ} [NeZero N]
variable (idx : QRegister (bP N M) n) (seed : QRegister (gP N M a) n)
  (raw : QRegister (wordBitsS N M a) n) (work : QRegister (decWorkS N M a) n)
  (hd : DecDisj idx seed raw work)
local notation "P" => acsPlace idx seed raw work
local notation "C" => acsCmp idx seed raw work hd
local notation "E" => acsEnd N M a
local notation "L" => descBitsS N M
local notation "Hh" => highBitsS N M
local notation "Mm" => slotBitsS N M

def dmMid (w σ j : ℕ) :=
  acsSum (fun i => P (.W i)) (fun i => acsRef N M a w σ (.W i)) j

local notation "mid" => dmMid idx seed raw work

-- CHECK: proof script awaits cluster elaboration.
theorem dmCarry_ref (w σ : ℕ) (β : BitAssignment n)
    (read : ∀ u, acsReadAt N M a 0 u → β (P u) = acsRef N M a w σ u)
    (clean : ∀ j, j < decWorkS N M a → β (P (.W j)) = 0) :
    (C).chainFn a β ((C).cf a) = acsRef N M a w σ (.W 0) := by
  have hz (i : ℕ) (hi : i ≤ a) : β ((C).cf i) = 0 :=
    clean (E+1+i) (by unfold acsEnd decWorkS; omega)
  rw [(C).chainFn_val β hz a le_rfl a le_rfl, if_pos le_rfl]
  have hs := acsSeedWidth N M a
  let r := σ / 2^(2+Mm)
  let k := w / (2^L)^2
  -- CHECK C1: compare the low ticket with the top field of the raw word.
  have hv : AliasCircuit.borW (fun i ↦ β ((C).rf i)) (fun i ↦ β ((C).Kf i)) a =
      AliasCircuit.borW (AliasCircuit.bitN r) (AliasCircuit.bitN k) a := by
    apply AliasCircuit.borW_cong
    · intro i hi
      change β (P (.S (2+Mm+i))) = _
      rw [read (.S (2+Mm+i)) (show 2+Mm+i < gP N M a by omega), acsBit]
      simp only [acsRef, r, Nat.testBit_div_two_pow, Nat.add_comm i (2+Mm)]
    · intro i hi
      change β (P (.R (2*L+i))) = _
      rw [read (.R (2*L+i)) (show 2*L+i < wordBitsS N M a by unfold wordBitsS; omega), acsBit]
      have hp : (2^L)^2 = 2^(2*L) := by rw [two_mul, pow_two, pow_add]
      simp only [acsRef, k, hp, Nat.testBit_div_two_pow, Nat.add_comm i (2*L)]
  rw [hv, AliasCircuit.borW_bitN] <;>
    simp only [acsRef, acsWorkBit, if_pos rfl, ↓reduceIte, acsFlag, acsB, decide_eq_true_eq, r, k]

include hd in
-- CHECK: proof script awaits cluster elaboration.
theorem dmPrefix_off (w σ j : ℕ) (hj : j ≤ E) (u : acsPin) (vu : acsValid N M a u)
    (hne : ∀ k, k < j → u ≠ .W k) : mid w σ j (P u) = 0 :=
  acsSumOff _ _ j (P u) (fun k hk => acsApart idx seed raw work hd (u := u) (v := .W k)
    vu (show k < decWorkS N M a by
      have he : E < decWorkS N M a := by unfold acsEnd decWorkS; omega
      omega) (hne k hk))

include hd in
-- CHECK: proof script awaits cluster elaboration.
theorem dmPrefix_read (w σ j : ℕ) (hj : j ≤ E) (β : BitAssignment n)
    (read : ∀ u, acsReadAt N M a 0 u → β (P u) = acsRef N M a w σ u)
    (clean : ∀ i, i < j → β (P (.W i)) = 0) :
    ∀ u, acsReadAt N M a j u → (β + mid w σ j) (P u) = acsRef N M a w σ u := by
  intro u hu
  have vu := acsReadValid hj hu
  rw [Pi.add_apply]
  cases u with
  | I i => exact hu.elim
  | W i =>
    change i < j at hu
    rw [clean i hu, zero_add]
    change acsSum (fun t => P (.W t)) (fun t => acsRef N M a w σ (.W t)) j (P (.W i)) = _
    apply acsSumOn _ _ hu
    intro k hk hki
    exact acsApart idx seed raw work hd (u := .W i) (v := .W k) vu
      (show k < decWorkS N M a by
        have he : E < decWorkS N M a := by unfold acsEnd decWorkS; omega
        omega)
      (fun e => hki (acsPin.W.inj e).symm)
  | S i =>
    rw [dmPrefix_off idx seed raw work hd w σ j hj _ vu (by simp), add_zero]
    exact read _ hu
  | R i =>
    rw [dmPrefix_off idx seed raw work hd w σ j hj _ vu (by simp), add_zero]
    exact read _ hu

-- CHECK: proof script awaits cluster elaboration.
theorem dmCells_run (w σ : ℕ) (β : BitAssignment n)
    (read : ∀ u, acsReadAt N M a 0 u → β (P u) = acsRef N M a w σ u)
    (clean : ∀ j, j ≤ E → β (P (.W j)) = 0)
    (flag : β ((C).cf a) = acsRef N M a w σ (.W 0)) :
    runList (dmLoop (dmCell idx seed raw work hd) E) β = some (β + mid w σ E) := by
  let f := acsRef N M a w σ
  have he : E < decWorkS N M a := by unfold acsEnd decWorkS; omega
  have sep := @acsApart n N M a _ idx seed raw work hd
  change runList _ β = some (β + acsSum (fun i => P (.W i)) (fun i => f (.W i)) E)
  apply dmLoop_run
  intro j hj
  by_cases j0 : j = 0
  · subst j
    have hne : (C).cf a ≠ P (.W 0) := ((C).fc a le_rfl).symm
    simp [dmCell, acsSum, runList, Step.run, hne, flag]
    rfl
  let γ := β + mid w σ j
  have hjv : acsValid N M a (.W j) := show j < decWorkS N M a by omega
  have read' := dmPrefix_read idx seed raw work hd w σ j hj.le β read
    (fun i hi => clean i (by omega))
  have avoid (u : acsPin) (hu : acsReadAt N M a j u) : P u ≠ P (.W j) := by
    apply sep (u := u) (v := .W j) (acsReadValid hj.le hu) hjv
    cases u with
    | W i => exact fun e => (Nat.ne_of_lt (show i < j from hu)) (acsPin.W.inj e)
    | I i | S i | R i => simp
  have hz : γ (P (.W j)) = 0 := by
    change β (P (.W j)) + mid w σ j (P (.W j)) = 0
    rw [clean j hj.le, dmPrefix_off idx seed raw work hd w σ j hj.le _ hjv
      (fun k hk e => (Nat.ne_of_lt hk) (acsPin.W.inj e).symm), add_zero]
  let ops := acsOps Hh L Mm a j
  have horder : dmOrdered ops := by unfold ops acsOps; split_ifs <;> simp [dmOrdered]
  have hr := dmFill_run P (P (.W j)) f ops γ hz horder
    (fun g hg => acsReadyOf P f γ (acsReadAt N M a j) _ _ read' avoid avoid
      (fun _ _ hu hv hn => sep (acsReadValid hj.le hu) (acsReadValid hj.le hv) hn)
      g (acsOpsLegal N M a j (by omega) hj g hg))
  change runList (dmCell idx seed raw work hd j) γ = _
  rw [dmCell, if_neg j0]
  simp only [ops, f, acsCell N M a w σ j (by omega)] at hr
  exact hr

/-- Scratch positions through E are disjoint from every borrow position E+1+i. -/
-- CHECK: proof script awaits cluster elaboration.
theorem dmPre_spec (w σ : ℕ) (β : BitAssignment n)
    (read : ∀ u, acsReadAt N M a 0 u → β (P u) = acsRef N M a w σ u)
    (clean : ∀ j, j < decWorkS N M a → β (P (.W j)) = 0) :
    let γ := (C).chainFn a β + mid w σ E
    runList (dmPre idx seed raw work hd) β = some γ ∧
      (∀ u, acsReadAt N M a E u → γ (P u) = acsRef N M a w σ u) ∧ γ (P (.W E)) = 0 := by
  let η := (C).chainFn a β
  have he : E < decWorkS N M a := by unfold acsEnd decWorkS; omega
  have clear (i : ℕ) (hi : i ≤ a) : β ((C).cf i) = 0 :=
    clean (E+1+i) (by unfold acsEnd decWorkS; omega)
  have off (u : acsPin) (hu : acsValid N M a u) (hn : ∀ i, i ≤ a → u ≠ .W (E+1+i)) :
      η (P u) = β (P u) :=
    (C).chainFn_other a β _ (fun i hi => acsApart idx seed raw work hd (u := u) (v := .W (E+1+i))
      hu (show E+1+i < decWorkS N M a by unfold acsEnd decWorkS; omega) (hn i hi))
  have read' (u : acsPin) (hu : acsReadAt N M a 0 u) : η (P u) = acsRef N M a w σ u := by
    rw [off u (acsReadValid (Nat.zero_le E) hu) (by cases u <;> simp [acsReadAt] at *)]
    exact read u hu
  have clean' (j : ℕ) (hj : j ≤ E) : η (P (.W j)) = 0 :=
    (off (.W j) (show j < decWorkS N M a by omega)
      (fun i _ e => (Nat.ne_of_lt (show j < E+1+i by omega)) (acsPin.W.inj e))).trans
      (clean j (by omega))
  refine ⟨?_, dmPrefix_read idx seed raw work hd w σ E le_rfl η read'
    (fun i hi => clean' i hi.le), ?_⟩
  · rw [dmPre, runList_append, dmChain_run C β clear, Option.bind_some]
    exact dmCells_run idx seed raw work hd w σ η read' clean'
      (dmCarry_ref idx seed raw work hd w σ β read clean)
  · change η (P (.W E)) + mid w σ E (P (.W E)) = 0
    rw [clean' E le_rfl, dmPrefix_off idx seed raw work hd w σ E le_rfl (.W E)
      (show acsValid N M a (.W E) from he) (fun k hk e => (Nat.ne_of_lt hk) (acsPin.W.inj e).symm), add_zero]

include hd in
-- CHECK: proof script awaits cluster elaboration.
theorem dmOutput_run (w σ : ℕ) (hσ : σ < 2^gP N M a) (β : BitAssignment n)
    (read : ∀ u, acsReadAt N M a E u → β (P u) = acsRef N M a w σ u)
    (clean : β (P (.W E)) = 0) :
    runList (dmLoop (dmOutput idx seed raw work) (2*bIC N M+1)) β =
      some (β + acsSum (fun i => P (.I i)) (AliasCircuit.bitN (outNatS N M a w σ)) (2*bIC N M+1)) := by
  let f := acsRef N M a w σ
  have he : E < decWorkS N M a := by unfold acsEnd decWorkS; omega
  have sep := @acsApart n N M a _ idx seed raw work hd
  apply dmLoop_run
  intro j hj
  have vj : j < bP N M := by unfold bP idxC; omega
  let γ := β + acsSum (fun i => P (.I i)) (AliasCircuit.bitN (outNatS N M a w σ)) j
  have notI (u : acsPin) (hu : acsReadAt N M a E u) (i : ℕ) : u ≠ .I i := by
    cases u <;> simp [acsReadAt] at *
  have read' (u : acsPin) (hu : acsReadAt N M a E u) : γ (P u) = f u := by
    dsimp only [γ, Pi.add_apply]
    rw [acsTargetOff idx seed raw work hd w σ j vj.le u (acsReadValid le_rfl hu) (notI u hu),
      add_zero, read u hu]
  have hw : γ (P (.W E)) = 0 := by
    dsimp only [γ, Pi.add_apply]
    rw [acsTargetOff idx seed raw work hd w σ j vj.le (.W E) he (by simp), clean, add_zero]
  have hc := dmWrite_run P (P (.I j)) (P (.W E)) f (acsWrites N M a j) γ hw
    (sep (u := .I j) (v := .W E) vj he (by simp))
    (fun g hg => acsReadyOf P f γ (acsReadAt N M a E) _ _ read'
      (fun u hu => sep (u := u) (v := .I j) (acsReadValid le_rfl hu) vj (notI u hu j))
      (fun u hu => sep (u := u) (v := .W E) (acsReadValid le_rfl hu) he (by
        cases u with
        | W i => exact fun e => (Nat.ne_of_lt (show i < E from hu)) (acsPin.W.inj e)
        | I i | S i | R i => simp))
      (fun _ _ hu hv hn => sep (acsReadValid le_rfl hu) (acsReadValid le_rfl hv) hn)
      g (acsWritesLegal N M a j hj g hg))
  simpa only [dmOutput, f, acsWriteVal N M a w σ j hσ hj] using hc

/-- The output XOR from `decodeS_ket`, including its zero orientation bit. -/
noncomputable def dmDelta (β : BitAssignment n) : BitAssignment n :=
  ∑ i : Fin (bP N M), Pi.single (idx i)
    (bitN (outNatS N M a (localIdx raw β).val (localIdx seed β).val) i.val)

-- CHECK: proof script awaits cluster elaboration.
theorem runList_decodeSteps (β : BitAssignment n) (hz : localIdx work β = 0) :
    runList (decodeSteps idx seed raw work hd) β = some (β + dmDelta idx seed raw β) := by
  let w := (localIdx raw β).val
  let σ := (localIdx seed β).val
  let f := acsRef N M a w σ
  let out := bitN (outNatS N M a w σ)
  let m := 2*bIC N M+1
  let δ := acsSum (fun i => P (.I i)) out m
  have hm : m+1 = bP N M := rfl
  have read (u : acsPin) (hu : acsReadAt N M a 0 u) : β (P u) = f u := by
    cases u with
    | I i => exact hu.elim
    | W i => exact (Nat.not_lt_zero _ hu).elim
    | S i => exact acsLocalRead seed i (Nat.zero_lt_of_lt (show i < gP N M a from hu)) hu β
    | R i => exact acsLocalRead raw i (Nat.zero_lt_of_lt (show i < wordBitsS N M a from hu)) hu β
  have clean (j : ℕ) (_ : j < decWorkS N M a) : β (P (.W j)) = 0 :=
    (QC14.localIdx_eq_zero_iff _ _).1 hz _
  obtain ⟨hf, hread, htmp⟩ := dmPre_spec idx seed raw work hd w σ β read clean
  have ho := dmOutput_run idx seed raw work hd w σ (localIdx seed β).isLt _ hread htmp
  have off (u : acsPin) (hu : acsValid N M a u) (hn : ∀ i, u ≠ .I i) : δ (P u) = 0 :=
    acsTargetOff idx seed raw work hd w σ m (by omega) u hu hn
  have readBack (u : acsPin) (hu : acsReadAt N M a 0 u) : (β+δ) (P u) = f u := by
    have hn : ∀ i, u ≠ .I i := by cases u <;> simp [acsReadAt] at *
    rw [Pi.add_apply, off u (acsReadValid (Nat.zero_le E) hu) hn, add_zero, read u hu]
  have cleanBack (j : ℕ) (hj : j < decWorkS N M a) : (β+δ) (P (.W j)) = 0 := by
    rw [Pi.add_apply, off (.W j) hj (by simp), add_zero, clean j hj]
  have hs := acsSeedWidth N M a
  have frame := dmChain_frame C β δ
    (fun j hj => off (.S (2+Mm+j)) (show 2+Mm+j < gP N M a by omega) (by simp))
    (fun j hj => off (.R (2*L+j)) (show 2*L+j < wordBitsS N M a by unfold wordBitsS; omega) (by simp))
    (fun j hj => off (.W (E+1+j)) (show E+1+j < decWorkS N M a by unfold acsEnd decWorkS; omega)
      (by simp)) a
  have replay := (dmPre_spec idx seed raw work hd w σ (β+δ) readBack cleanBack).1
  rw [frame, add_right_comm ((C).chainFn a β) δ (mid w σ E)] at replay
  have hb := runList_inv (fun s h => (dmPlain_pre idx seed raw work hd s h).1) replay
  have hout : δ = dmDelta idx seed raw β := by
    have hlast : out m = 0 := acsOrientation N M a w σ
    calc
      δ = ∑ i ∈ range (m+1), Pi.single (P (.I i)) (out i) := by
        rw [Finset.sum_range_succ, hlast]; simp [δ, acsSum]
      _ = ∑ i : Fin (bP N M), Pi.single (idx i) (out i.val) := by
        rw [hm, Finset.sum_range]
        apply Finset.sum_congr rfl
        intro i _
        simp only [acsPlace, acsAt, Nat.mod_eq_of_lt i.isLt, Fin.eta]
  rw [decodeSteps, runList_append, hf, Option.bind_some, runList_append, ho, Option.bind_some]
  exact (show runList _ _ = some (β + δ) from hb).trans (congrArg (fun x => some (β + x)) hout)

/-- Applying the same compiled schedule again undoes its output on the clean-work subspace. -/
-- CHECK: proof script awaits cluster elaboration.
theorem runList_decodeSteps_inverse (β : BitAssignment n) (hz : localIdx work β = 0) :
    runList (decodeSteps idx seed raw work hd) (β + dmDelta idx seed raw β) = some β := by
  let δ := dmDelta idx seed raw β
  have off (q : Wire n) (hq : ∀ i, q ≠ idx i) : δ q = 0 := by
    unfold δ dmDelta
    rw [Finset.sum_apply]
    exact Finset.sum_eq_zero (fun i _ => by rw [Pi.single_apply, if_neg (hq i)])
  have loc {k : ℕ} (r : QRegister k n) (hr : idx.DisjointWires r) :
      localIdx r (β + δ) = localIdx r β := by
    apply congrArg (basisBits k).symm
    funext i
    exact (show β (r i) + δ (r i) = β (r i) by rw [off _ (fun j => (hr.ne j i).symm), add_zero])
  have same : dmDelta idx seed raw (β + δ) = δ := by
    change (∑ i : Fin (bP N M), Pi.single (idx i)
      (bitN (outNatS N M a (localIdx raw (β+δ)).val (localIdx seed (β+δ)).val) i.val)) = δ
    rw [loc raw hd.iraw, loc seed hd.iseed]
    rfl
  have h := runList_decodeSteps idx seed raw work hd (β+δ) ((loc work hd.iwork).trans hz)
  have cancel : β + δ + δ = β := by
    funext q
    simp only [Pi.add_apply, add_assoc, CharTwo.add_self_eq_zero, add_zero]
  rw [same, cancel] at h
  exact h

/-- One witness works for every clean-work input, including an arbitrary dirty index. -/
-- CHECK: proof script awaits cluster elaboration.
theorem dmKraus {Var : Type} [DecidableEq Var] [NeZero (2^n)] (v : Var) :
    ∃ R, LowerKraus (compileList v (decodeSteps idx seed raw work hd)).compile R ∧
      ∀ β, localIdx work β = 0 → R.mulVec (ket β) = ket (β + dmDelta idx seed raw β) := by
  obtain ⟨R, hR, hrun, _⟩ := exists_lowerKraus_compileList v (decodeSteps idx seed raw work hd)
  exact ⟨R, hR, fun β hz => hrun _ _ (runList_decodeSteps idx seed raw work hd β hz)⟩

/-- `dmDelta` is exactly the XOR that the unitary decoder `decodeS` applies to `idx`. -/
theorem dmDelta_eq_decodeS (β : BitAssignment n) (hz : localIdx work β = 0) :
    (decodeS idx seed raw work hd).eval.1 *ᵥ ket β = ket (β + dmDelta idx seed raw β) :=
  decodeS_ket idx seed raw work hd β hz
end Action

end QC14.DecodeM
