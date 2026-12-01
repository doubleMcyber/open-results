/-
Copyright 2026 QC14 contributors. Licensed under the Apache License, Version 2.0.
-/
module

public import THC.AliasCircuitM
public import THC.Codex.SpatialAlias
public import Mathlib.Order.Interval.Finset.Fin
public import Mathlib.Tactic.DefEqTransformations

/-! P4.4 spatial alias decoder (QC14, lead skeleton 2026-11-25 from Codex design `workers_codex/cx_p44/DESIGN.md`).

FROZEN (statement or definition text before `:=` kept exactly): the cost definitions `slotBitsS`,
`highBitsS`, `descBitsS`, `wordBitsS`, `extraS`, `decWorkS`, `computeTS`, `decodeTS`, `aliasTS`; the
signatures of `tableS`, `slotS`, `DecDisj`, `decodeS`; the statements of `rowWordS_spec`, `decodeS_ket`,
`decodeS_count`. Worker-defined: the body of `decodeS`; `descS`, `rowWordS`, `outNatS` may be corrected
only if `rowWordS_spec` is false as written (report the counterexample). -/

@[expose] public section

namespace QC14.AliasCircuitS

open QuantumComputation QuantumComputation.Specs Matrix Finset Operator
open QuantumComputation.Specs.ArcsinImpl
open QuantumComputation.Specs.SelectSwapImpl QuantumComputation.Specs.Mbl2Impl
open QC14.WeightsC QC14.PairBlock QC14.PairPrep QC14.SpatialAlias QC14.AliasCircuitM

def slotBitsS (N M : ℕ) := Nat.clog 2 (dC N M)
def highBitsS (N M : ℕ) := bIC N M - 1
def descBitsS (N M : ℕ) := 2 * highBitsS N M + 4
def wordBitsS (N M a : ℕ) := 2 * descBitsS N M + a
def extraS (N M a : ℕ) := halfWidth N M a - slotBitsS N M - a
def decWorkS (N M a : ℕ) := descBitsS N M + a + extraS N M a + 12

/-- One pass computing the flags and selected descriptor on clean scratch. -/
def computeTS (N M a : ℕ) : ℕ :=
  16 * a + 8 * (descBitsS N M + 3 + extraS N M a)

/-- V, controlled output XORs, V inverse. -/
def decodeTS (N M a : ℕ) : ℕ :=
  2 * computeTS N M a + 8 * (2 * highBitsS N M + 3)

/-- One load, one measured unlookup, and two decoder calls per walk. -/
def aliasTS (N M a : ℕ) : ℕ :=
  let m := slotBitsS N M
  let w := wordBitsS N M a
  mbl2T m w (lkSplit m w) (m / 2) + ssT m 1 (m / 2) + 2 * decodeTS N M a

def bnS (b : Bool) : ℕ := if b then 1 else 0

/-- The absent label is encoded by the all-zero descriptor. -/
noncomputable def descS {N M : ℕ} (thc : THCFactorization N M) (D : CData N M) :
    Option (Label N M) → ℕ := by
  classical
  let base := N + M
  let H := 2 ^ highBitsS N M
  let encode := fun (A B : ℕ) (z spinA off diag : Bool) =>
    Nat.xor A base + H * Nat.xor B base +
      H ^ 2 * (bnS z + 2 * bnS spinA + 4 * bnS off + 8 * bnS diag)
  exact fun
    | none => 0
    | some (.inl i) => encode i.val base (decide (0 ≤ D.t i)) true false false
    | some (.inr p) =>
      let i := p.val.1
      let j := p.val.2
      encode (N + i.val) (N + j.val) (decide (thc.zeta i j < 0))
        (decide (i ≠ j)) (decide (i ≠ j)) (decide (i = j))

open Classical in
noncomputable def rowWordS {N M : ℕ} (thc : THCFactorization N M) (D : CData N M) (a : ℕ)
    (x : Fin (2 ^ slotBitsS N M)) : ℕ :=
  if 0 < lamRepC thc D.t ∧ x.val < dC N M then
    let entry := AliasPort.aliasTable (2 ^ a) (dC N M) (tableMass D) x.val
    let p := descS thc D (labelAt N M x.val)
    let alt := if entry.1 < 2 ^ a then descS thc D (labelAt N M entry.2) else p
    let k := if entry.1 < 2 ^ a then entry.1 else 0
    let scale := 2 ^ descBitsS N M
    alt + scale * Nat.xor p alt + scale ^ 2 * k
  else 0

noncomputable def tableS {N M : ℕ} (thc : THCFactorization N M) (D : CData N M) (a : ℕ)
    (x : Fin (2 ^ slotBitsS N M)) : BitAssignment (wordBitsS N M a) :=
  fun j ↦ AliasCircuit.bitN (rowWordS thc D a x) j.val

def slotS (N M σ : ℕ) : Fin (2 ^ slotBitsS N M) :=
  ⟨σ / 4 % 2 ^ slotBitsS N M, Nat.mod_lt _ (Nat.two_pow_pos _)⟩

/-- Logical action on a valid-width word. seed = t + 2*s + 4*(slot + 2^m*ticket). -/
def outNatS (N M a word seed : ℕ) : ℕ :=
  let h := highBitsS N M
  let scale := 2 ^ descBitsS N M
  let ticket := seed / 2 ^ (2 + slotBitsS N M)
  let alt := word % scale
  let delta := word / scale % scale
  let k := word / scale ^ 2 % 2 ^ a
  let c := if ticket % 2 ^ a < k then Nat.xor alt delta else alt
  let s := seed.testBit 1
  let t := seed.testBit 0
  let diag := c.testBit (2 * h + 3)
  let enable := ticket < 2 ^ a ∧ ¬ (diag = true ∧ s = t)
  let base := N + M
  let A := if enable then 2 * Nat.xor base (c % 2 ^ h) + bnS (s && c.testBit (2*h+1)) else 2 * base
  let B := if enable then 2 * Nat.xor base (c / 2 ^ h % 2 ^ h) +
      Nat.xor (bnS (t && c.testBit (2*h+2))) (bnS diag) else 2 * base
  let z := if enable then bnS (c.testBit (2*h)) else 0
  A + 2 ^ bIC N M * B + 2 ^ (2 * bIC N M) * z

-- CHECK A0: All new declarations await the lead's cluster elaboration.
/-- The two row halves have one low spin wire apiece. -/
theorem acsWidth (N M : ℕ) [NeZero N] :
    bIC N M = highBitsS N M + 1 ∧ N + M < 2 ^ highBitsS N M := by
  have hr := rows_le_bIC N M
  have hn := NeZero.pos N
  have hk : bIC N M ≠ 0 := by
    intro e
    rw [e, pow_zero] at hr
    omega
  have he : bIC N M = highBitsS N M + 1 := by unfold highBitsS; omega
  rw [he, pow_succ] at hr
  exact ⟨he, by omega⟩

theorem acsSeedWidth (N M a : ℕ) [NeZero N] :
    gP N M a = 2 + slotBitsS N M + a + extraS N M a := by
  have hn := NeZero.pos N
  have hd : 0 < dC N M := by unfold dC; omega
  have hg : idxC N M + 1 ≤ gC N M a := le_max_left _ _
  have he : halfWidth N M a + 2 = gC N M a := by
    unfold idxC at hg
    unfold halfWidth
    omega
  have hrect : dC N M * 2 ^ a ≤ 2 ^ halfWidth N M a := by
    refine Nat.le_of_mul_le_mul_left ?_ (by decide : 0 < 4)
    calc
      4 * (dC N M * 2 ^ a) = 4 * dC N M * 2 ^ a := by ring
      _ ≤ 2 ^ gC N M a := four_d_le_pow_gC _ _ _
      _ = 4 * 2 ^ halfWidth N M a := by rw [← he, pow_add]; ring
  have ha' : 2 ^ a ≤ 2 ^ halfWidth N M a :=
    (show 2 ^ a ≤ dC N M * 2 ^ a by simpa using Nat.mul_le_mul_right (2^a) hd).trans hrect
  have ha := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).1 ha'
  have hp : 2 ^ halfWidth N M a = 2 ^ (halfWidth N M a - a) * 2 ^ a := by
    rw [← pow_add, Nat.sub_add_cancel ha]
  rw [hp] at hrect
  have hs : slotBitsS N M ≤ halfWidth N M a - a :=
    (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).2
      (Nat.le_of_mul_le_mul_right hrect (Nat.two_pow_pos a))
  rw [gP_eq]
  unfold extraS
  omega

/-- Split the packed seed through the same equivalence as spatialF. -/
theorem acsSeed {N M a : ℕ} (σ : Fin (2 ^ gP N M a)) :
    let p := (seedEquiv N M a).symm σ
    p.1.val = σ.val / 4 ∧ p.2.1.val = σ.val / 2 % 2 ∧ p.2.2.val = σ.val % 2 := by
  -- CHECK S1: finCongr preserves the forward mixed-radix value definitionally.
  obtain ⟨⟨r,s,t⟩, rfl⟩ := (seedEquiv N M a).surjective σ
  simp only [Equiv.symm_apply_apply]
  change r.val = (t.val + 2*s.val + 4*r.val)/4 ∧
    s.val = (t.val + 2*s.val + 4*r.val)/2%2 ∧ t.val = (t.val + 2*s.val + 4*r.val)%2
  have := s.isLt
  have := t.isLt
  omega

def acsPack3 (h x y k : ℕ) := x + 2^h * y + (2^h)^2 * k

theorem acsFields {h x y k : ℕ} (hx : x < 2^h) (hy : y < 2^h) :
    acsPack3 h x y k % 2^h = x ∧ acsPack3 h x y k / 2^h % 2^h = y ∧
    acsPack3 h x y k / (2^h)^2 = k := by
  have hp := Nat.two_pow_pos h
  have e : acsPack3 h x y k = x + 2^h * (y + 2^h * k) := by unfold acsPack3; ring
  -- CHECK F1: reduce the three fields using the positive-field division rules.
  rw [e]
  simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy,
    pow_two, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ hp,
    Nat.div_eq_of_lt hx, Nat.div_eq_of_lt hy, zero_add, and_self]

theorem acsPackLt {h x y k b : ℕ} (hx : x < 2^h) (hy : y < 2^h) (hk : k < 2^b) :
    acsPack3 h x y k < 2^(2*h+b) := by
  have top := (acsFields (k := k) hx hy).2.2
  rw [← top, Nat.div_lt_iff_lt_mul (by positivity : 0 < (2^h)^2)] at hk
  simpa [two_mul, pow_add, pow_two, Nat.mul_comm, Nat.mul_assoc, Nat.mul_left_comm] using hk

theorem acsXorCancel (a b : ℕ) : Nat.xor a (Nat.xor b a) = b := by
  change a ^^^ (b ^^^ a) = b
  rw [Nat.xor_comm b a, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]

def acsFlags (z sa off d : Bool) := bnS z + 2*bnS sa + 4*bnS off + 8*bnS d

theorem acsFlagBits (z sa off d : Bool) :
    let f := acsFlags z sa off d
    f < 2^4 ∧ f.testBit 0 = z ∧ f.testBit 1 = sa ∧ f.testBit 2 = off ∧ f.testBit 3 = d := by
  cases z <;> cases sa <;> cases off <;> cases d <;> decide

def acsEncode (h J A B : ℕ) (z sa off d : Bool) :=
  acsPack3 h (Nat.xor A J) (Nat.xor B J) (acsFlags z sa off d)

def acsChosen (L a w ticket : ℕ) :=
  if ticket % 2^a < w / (2^L)^2 % 2^a then Nat.xor (w % 2^L) (w / 2^L % 2^L)
  else w % 2^L

def acsEmit (N M c : ℕ) (s t ok : Bool) :=
  let h := highBitsS N M
  let d := c.testBit (2*h+3)
  let en := ok = true ∧ ¬ (d = true ∧ s = t)
  let J := N+M
  let A := if en then 2 * Nat.xor J (c % 2^h) + bnS (s && c.testBit (2*h+1)) else 2*J
  let B := if en then 2 * Nat.xor J (c / 2^h % 2^h) +
    Nat.xor (bnS (t && c.testBit (2*h+2))) (bnS d) else 2*J
  A + 2^(bIC N M)*B + 2^(2*bIC N M)*(if en then bnS (c.testBit (2*h)) else 0)

theorem acsOut (N M a w σ : ℕ) :
    let tkt := σ / 2^(2+slotBitsS N M)
    outNatS N M a w σ = acsEmit N M (acsChosen (descBitsS N M) a w tkt)
      (σ.testBit 1) (σ.testBit 0) (decide (tkt < 2^a)) := by
  simp only [outNatS, acsChosen, acsEmit, decide_eq_true_eq]

theorem acsEncodeLt {h J A B : ℕ} (hJ : J < 2^h) (hA : A < 2^h) (hB : B < 2^h)
    (z sa off d : Bool) : acsEncode h J A B z sa off d < 2^(2*h+4) :=
  acsPackLt (Nat.xor_lt_two_pow hA hJ) (Nat.xor_lt_two_pow hB hJ) (acsFlagBits z sa off d).1

theorem acsDescLt {N M : ℕ} [NeZero N] (thc : THCFactorization N M) (D : CData N M)
    (l : Option (Label N M)) : descS thc D l < 2 ^ descBitsS N M := by
  have hJ := (acsWidth N M).2
  rcases l with _ | (i | ⟨⟨i,j⟩, hij⟩)
  · exact Nat.two_pow_pos _
  · exact acsEncodeLt hJ (by have := i.isLt; omega) hJ _ _ _ _
  · exact acsEncodeLt hJ (by have := i.isLt; omega) (by have := j.isLt; omega) _ _ _ _

theorem acsEmitEncode {N M A B : ℕ} [NeZero N]
    (hA : A < 2^highBitsS N M) (hB : B < 2^highBitsS N M) (z sa off d s t ok : Bool) :
    let en := ok = true ∧ ¬ (d = true ∧ s = t)
    acsEmit N M (acsEncode (highBitsS N M) (N+M) A B z sa off d) s t ok =
      (if en then 2*A+bnS (s && sa) else rowI N M) +
      2^(bIC N M)*(if en then 2*B+Nat.xor (bnS (t && off)) (bnS d) else rowI N M) +
      2^(2*bIC N M)*(if en then bnS z else 0) := by
  let h := highBitsS N M
  let c := acsEncode h (N+M) A B z sa off d
  obtain ⟨lo,mid,top⟩ := acsFields (k := acsFlags z sa off d)
    (Nat.xor_lt_two_pow hA (acsWidth N M).2) (Nat.xor_lt_two_pow hB (acsWidth N M).2)
  change c % 2^h = _ at lo
  change c / 2^h % 2^h = _ at mid
  change c / (2^h)^2 = _ at top
  have hp : (2^h)^2 = 2^(2*h) := by rw [two_mul, pow_add, pow_two]
  rw [hp] at top
  have bit (i : ℕ) : c.testBit (2*h+i) = (acsFlags z sa off d).testBit i := by
    rw [Nat.add_comm (2*h), ← Nat.testBit_div_two_pow, top]
  obtain ⟨_,z0,s1,o2,d3⟩ := acsFlagBits z sa off d
  change acsEmit N M c s t ok = _
  unfold acsEmit
  refold_let h
  have b0 : c.testBit (2*h) = z := by simpa only [Nat.add_zero, z0] using bit 0
  have xa : Nat.xor (N+M) (A ^^^ (N+M)) = A := acsXorCancel _ _
  have xb : Nat.xor (N+M) (B ^^^ (N+M)) = B := acsXorCancel _ _
  simp only [lo, mid, xa, xb, b0, bit 1, bit 2, bit 3, s1, o2, d3, rowI]

theorem acsPackVal {N M A B : ℕ} (hA : A < 2^bIC N M) (hB : B < 2^bIC N M) (z : Bool) :
    (encP (pack N M A B z) false).val =
    A + 2^(bIC N M)*B + 2^(2*bIC N M)*bnS z := by
  simp [encP, pack, encC, hA, hB, Nat.mod_eq_of_lt, bnS]

theorem acsEmitRows {N M : ℕ} [NeZero N] (thc : THCFactorization N M) (D : CData N M)
    (l : Option (Label N M)) (s t : Fin 2) (ok : Bool) :
    acsEmit N M (descS thc D l) (decide (s.val = 1)) (decide (t.val = 1)) ok =
    (encP (readRows thc D (pack N M) (if ok then l else none) s t) false).val := by
  classical
  have hJ := (acsWidth N M).2
  have hr := rows_le_bIC N M
  have hI : rowI N M < 2^bIC N M := by unfold rowI; omega
  have hnull : descS thc D none = acsEncode (highBitsS N M) (N+M) (N+M) (N+M)
      false false false false := by simp [descS, acsEncode, acsPack3, acsFlags, bnS, Nat.xor_self]
  rcases l with _ | (i | ⟨⟨i,j⟩, hij⟩)
  · rw [hnull, acsEmitEncode hJ hJ]
    cases ok <;> simp [readRows, acsPackVal hI hI, bnS, rowI]
  · have hi := i.isLt
    have ed : descS thc D (some (.inl i)) =
        acsEncode (highBitsS N M) (N+M) i.val (N+M) (decide (0 ≤ D.t i)) true false false := rfl
    rw [ed, acsEmitEncode (N := N) (M := M) (A := i.val) (by omega) hJ]
    fin_cases s <;> cases ok <;>
      simp (disch := omega) [readRows, acsPackVal, bnS, rowI]
  · have hi := i.isLt
    have hj := j.isLt
    have ed : descS thc D (some (.inr ⟨(i,j),hij⟩)) =
        acsEncode (highBitsS N M) (N+M) (N+i.val) (N+j.val) (decide (thc.zeta i j < 0))
          (decide (i≠j)) (decide (i≠j)) (decide (i=j)) := rfl
    rw [ed, acsEmitEncode (N := N) (M := M) (A := N+i.val) (B := N+j.val) (by omega) (by omega)]
    -- CHECK E2: normalize the twoValue row addresses before reducing pack.
    by_cases hij' : i = j <;> fin_cases s <;> fin_cases t <;> cases ok <;>
      simp (disch := omega) [readRows, twoValue, hij', acsPackVal, rowI, bnS,
        Nat.mul_add, Nat.add_assoc] <;> omega

theorem acsChosenPack {L a p b k ticket : ℕ} (hp : p < 2^L) (hb : b < 2^L) (hk : k < 2^a) :
    acsChosen L a (acsPack3 L b (Nat.xor p b) k) ticket =
      if ticket % 2^a < k then p else b := by
  obtain ⟨h0,h1,h2⟩ := acsFields (y := Nat.xor p b) (k := k) hb (Nat.xor_lt_two_pow hp hb)
  simp only [acsChosen, h0,h1,h2,Nat.mod_eq_of_lt hk,acsXorCancel]

-- CHECK: column-wise identification holds for arbitrary D by rowWordS normalization.
theorem rowWordS_spec {N M : ℕ} [NeZero N] (thc : THCFactorization N M)
    (D : CData N M) (a : ℕ) (σ : Fin (2 ^ gP N M a)) :
    rowWordS thc D a (slotS N M σ.val) < 2 ^ wordBitsS N M a ∧
    outNatS N M a (rowWordS thc D a (slotS N M σ.val)) σ.val = (spatialF thc D a σ).val := by
  classical
  let p := (seedEquiv N M a).symm σ
  let x := slotS N M σ.val
  let u := σ.val / 2^(2+slotBitsS N M)
  let L := descBitsS N M
  let w := rowWordS thc D a x
  let tab := AliasPort.aliasTable (2^a) (dC N M) (tableMass D) x.val
  let pri := labelAt N M x.val
  let alt := labelAt N M tab.2
  obtain ⟨hr,hs,ht⟩ := acsSeed σ
  have hx : p.1.val % slots N M = x.val := by rw [hr] <;> rfl
  have hu : p.1.val / slots N M = u := by
    rw [hr, Nat.div_div_eq_div_mul]
    simp only [u, pow_add, slotBitsS, slots] <;> rfl
  have hsb : σ.val.testBit 1 = decide (p.2.1.val = 1) := by rw [hs, Nat.testBit_eq_decide_div_mod_eq] <;> rfl
  have htb : σ.val.testBit 0 = decide (p.2.2.val = 1) := by rw [ht, Nat.testBit_zero]
  let ok := decide (u < 2^a)
  have eval (l : Option (Label N M)) :
      acsEmit N M (descS thc D l) (σ.val.testBit 1) (σ.val.testBit 0) ok =
      (encP (readRows thc D (pack N M) (if ok then l else none) p.2.1 p.2.2) false).val := by
    rw [hsb, htb]; exact acsEmitRows thc D l _ _ _
  by_cases valid : 0 < lamRepC thc D.t ∧ x.val < dC N M
  · let normAlt := if tab.1 < 2^a then alt else pri
    let k := if tab.1 < 2^a then tab.1 else 0
    have hk : k < 2^a := by dsimp [k]; split <;> first | assumption | exact Nat.two_pow_pos _
    have hw : w = acsPack3 L (descS thc D normAlt)
        (Nat.xor (descS thc D pri) (descS thc D normAlt)) k := by
      simp only [w, rowWordS, if_pos valid]
      refold_let tab pri alt
      by_cases e : tab.1 < 2^a <;> simp [e, acsPack3, normAlt, k, L]
    have hpri := acsDescLt thc D pri
    have halt := acsDescLt thc D normAlt
    change w < 2^(2*L+a) ∧ outNatS N M a w σ.val = _
    constructor
    · rw [hw]; exact acsPackLt halt (Nat.xor_lt_two_pow hpri halt) hk
    · rw [acsOut, hw, acsChosenPack hpri halt hk]
      change acsEmit N M (if u % 2^a < k then descS thc D pri else descS thc D normAlt)
        _ _ ok = _
      -- CHECK R1: identify the threshold-normalized choice with the actual alias tag.
      rw [← apply_ite (descS thc D), eval]
      change (encP (readRows _ _ _ _ _ _) false).val =
        (encP (readRows _ _ _ (tag thc D a p.1) _ _) false).val
      have e : (if ok then (if u % 2^a < k then pri else normAlt) else none) = tag thc D a p.1 := by
        unfold tag
        rw [hx, hu]
        by_cases hu' : u < 2^a
        · by_cases hth : tab.1 < 2^a
          · have hout : AliasPort.aliasOut (2^a) (dC N M) (tableMass D) x.val u =
                (if u < tab.1 then x.val else tab.2) := rfl
            have hvalid : 0 < lamRepC thc D.t ∧ x.val < dC N M ∧ u < 2^a :=
              ⟨valid.1, valid.2, hu'⟩
            simp only [ok, decide_eq_true_eq, if_pos hu', if_pos hvalid, Nat.mod_eq_of_lt hu',
              k, normAlt, if_pos hth, hout]
            by_cases keep : u < tab.1
            · simp only [if_pos keep, pri]
            · simp only [if_neg keep, alt]
          · have hlt : u < tab.1 := by omega
            simp [ok, hu', k, normAlt, hth, valid.1, valid.2, AliasPort.aliasOut, pri, tab,
              show u < (AliasPort.aliasTable (2^a) (dC N M) (tableMass D) x.val).1 from hlt]
        · simp [ok, hu']
      rw [e]
  · have hw : w = 0 := by simp [w, rowWordS, valid]
    have hn : tag thc D a p.1 = none := by
      unfold tag; rw [hx, hu]; exact if_neg (fun h ↦ valid ⟨h.1,h.2.1⟩)
    constructor
    · change w < _; rw [hw]; exact Nat.two_pow_pos _
    · change outNatS N M a w σ.val = (encP (readRows _ _ _ (tag thc D a p.1) _ _) false).val
      rw [hw, hn, acsOut]
      simpa [acsChosen, descS, ok, u] using eval none

section Decoder
variable {n N M a : ℕ} [NeZero N]
variable (idx : QRegister (bP N M) n) (seed : QRegister (gP N M a) n)
  (raw : QRegister (wordBitsS N M a) n) (work : QRegister (decWorkS N M a) n)

/-- CHECK: all four slices are distinct, including the shared clean toffW wire. -/
structure DecDisj : Prop where
  iseed : idx.DisjointWires seed
  iraw : idx.DisjointWires raw
  iwork : idx.DisjointWires work
  sr : seed.DisjointWires raw
  sw : seed.DisjointWires work
  rwires : raw.DisjointWires work

inductive acsPin where
  | I (j : ℕ) | S (j : ℕ) | R (j : ℕ) | W (j : ℕ)
  deriving DecidableEq

def acsValid (N M a : ℕ) : acsPin → Prop
  | .I j => j < bP N M
  | .S j => j < gP N M a
  | .R j => j < wordBitsS N M a
  | .W j => j < decWorkS N M a

def acsAt {k n : ℕ} (r : QRegister k n) (j : ℕ) (hk : 0 < k) :=
  r ⟨j % k, Nat.mod_lt _ hk⟩

def acsPlace : acsPin → Wire n
  | .I j => acsAt idx j (by unfold bP; omega)
  | .S j => acsAt seed j (by rw [acsSeedWidth]; omega)
  | .R j => acsAt raw j (by unfold wordBitsS descBitsS; omega)
  | .W j => acsAt work j (by unfold decWorkS; omega)

theorem acsApart (hd : DecDisj idx seed raw work) {u v : acsPin}
    (hu : acsValid N M a u) (hv : acsValid N M a v) (hne : u ≠ v) :
    acsPlace idx seed raw work u ≠ acsPlace idx seed raw work v := by
  -- CHECK P1: reduce register coercions and use the six disjointness fields.
  cases u <;> cases v <;> simp only [acsValid] at hu hv <;> unfold acsPlace acsAt <;>
    first
    | exact hd.iseed.ne _ _
    | exact (hd.iseed.ne _ _).symm
    | exact hd.iraw.ne _ _
    | exact (hd.iraw.ne _ _).symm
    | exact hd.iwork.ne _ _
    | exact (hd.iwork.ne _ _).symm
    | exact hd.sr.ne _ _
    | exact (hd.sr.ne _ _).symm
    | exact hd.sw.ne _ _
    | exact (hd.sw.ne _ _).symm
    | exact hd.rwires.ne _ _
    | exact (hd.rwires.ne _ _).symm
    | intro e
      apply hne
      congr 1
      first
      | simpa [Nat.mod_eq_of_lt hu, Nat.mod_eq_of_lt hv] using congrArg Fin.val (idx.wires.injective e)
      | simpa [Nat.mod_eq_of_lt hu, Nat.mod_eq_of_lt hv] using congrArg Fin.val (seed.wires.injective e)
      | simpa [Nat.mod_eq_of_lt hu, Nat.mod_eq_of_lt hv] using congrArg Fin.val (raw.wires.injective e)
      | simpa [Nat.mod_eq_of_lt hu, Nat.mod_eq_of_lt hv] using congrArg Fin.val (work.wires.injective e)

/-- Active scratch cells end just before the clean Toffoli helper. Carries follow it. -/
def acsEnd (N M a : ℕ) := descBitsS N M + 5 + extraS N M a

def acsCmp (hd : DecDisj idx seed raw work) : AliasCircuit.CmpW n a := by
  let p := acsPlace idx seed raw work
  let m := slotBitsS N M
  let L := descBitsS N M
  let E := acsEnd N M a
  have hs := acsSeedWidth N M a
  refine {
    rf := fun i => p (.S (2+m+i))
    Kf := fun i => p (.R (2*L+i))
    cf := fun i => p (.W (E+1+i))
    fl := p (.W 0)
    wk := p (.W E)
    rK := fun i j hi hj => ?_, rc := fun i j hi hj => ?_, Kc := fun i j hi hj => ?_
    cc := fun i j hi hj hn => ?_, rwk := fun i hi => ?_, Kwk := fun i hi => ?_
    cwk := fun j hj => ?_, fr := fun i hi => ?_, fK := fun i hi => ?_
    fc := fun j hj => ?_, fw := ?_ }
  all_goals
    apply acsApart idx seed raw work hd <;>
      simp [acsValid, m, L, E, acsEnd, wordBitsS, decWorkS] at * <;> omega

inductive acsTerm where
  | x | cx (u : acsPin) | cc (u v : acsPin)

def acsTermVal (f : acsPin → ZMod 2) : acsTerm → ZMod 2
  | .x => 1
  | .cx u => f u
  | .cc u v => f u * f v

def acsTermCost : acsTerm → ℕ
  | .cc _ _ => 8
  | _ => 0

def acsTermGate (p : acsPin → Wire n) (t w : Wire n) : acsTerm → Circuit n
  | .x => Circuit.X t
  | .cx u => if h : p u ≠ t then Circuit.CNOT (p u) t h else .identity
  | .cc u v =>
    if h : p u ≠ p v ∧ p u ≠ w ∧ p v ≠ w ∧ t ≠ w then
      PairProgram.toffW (p u) (p v) t w h.1 h.2.1 h.2.2.1 h.2.2.2
    else .identity

def acsLine (p : acsPin → Wire n) (t w : Wire n) : List acsTerm → Circuit n
  | [] => .identity
  | g :: gs => .seq (acsTermGate p t w g) (acsLine p t w gs)

/-- Every control has its reference value on the physical wire and is distinct from the target. -/
def acsReady (p : acsPin → Wire n) (t w : Wire n) (β : BitAssignment n) (f : acsPin → ZMod 2) :
    acsTerm → Prop
  | .x => True
  | .cx u => p u ≠ t ∧ β (p u) = f u
  | .cc u v => (p u ≠ t ∧ β (p u) = f u) ∧ (p v ≠ t ∧ β (p v) = f v) ∧
      p u ≠ p v ∧ p u ≠ w ∧ p v ≠ w

theorem acsLineKet (p : acsPin → Wire n) (t w : Wire n) (f : acsPin → ZMod 2)
    (gs : List acsTerm) (β : BitAssignment n) (hw : β w = 0) (htw : t ≠ w)
    (hr : ∀ g ∈ gs, acsReady p t w β f g) :
    (acsLine p t w gs).eval.1 *ᵥ ket β =
      ket (Function.update β t (β t + (gs.map (acsTermVal f)).sum)) := by
  induction gs generalizing β with
  | nil =>
    simp only [acsLine, Circuit.eval_identity, Submonoid.coe_one, Matrix.one_mulVec,
      List.map_nil, List.sum_nil, add_zero, Function.update_eq_self]
  | cons g gs ih =>
    have hg := hr g (by simp)
    let β' := Function.update β t (β t + acsTermVal f g)
    have hfirst : (acsTermGate p t w g).eval.1 *ᵥ ket β = ket β' := by
      cases g with
      | x => simpa [acsTermGate, β', acsTermVal, add_comm] using ket_X t β
      | cx u => simpa [acsTermGate, hg.1, β', acsTermVal, hg.2, add_comm] using ket_CNOT (p u) t hg.1 β
      | cc u v =>
        obtain ⟨⟨hut,hu⟩,⟨hvt,hv⟩,huv,huw,hvw⟩ := hg
        simpa [acsTermGate, huv, huw, hvw, htw, β', acsTermVal, hu, hv] using
          AliasCircuit.toffW_ket (p u) (p v) t w huv huw hvw htw hut hvt β hw
    have hrest : ∀ q ∈ gs, acsReady p t w β' f q := by
      intro q hq
      have h := hr q (List.mem_cons_of_mem _ hq)
      cases q with
      | x => trivial
      | cx u => exact ⟨h.1, by simpa [β', Function.update_of_ne h.1] using h.2⟩
      | cc u v =>
        obtain ⟨⟨hut,hu⟩,⟨hvt,hv⟩,rest⟩ := h
        exact ⟨⟨hut, by simpa [β', Function.update_of_ne hut] using hu⟩,
          ⟨hvt, by simpa [β', Function.update_of_ne hvt] using hv⟩, rest⟩
    rw [acsLine, seq_mulVec, hfirst, ih β' (by simpa [β', Function.update_of_ne htw.symm] using hw) hrest]
    simp [β', Function.update_idem, add_assoc]

theorem acsLineCount (p : acsPin → Wire n) (t w : Wire n) (gs : List acsTerm) :
    (acsLine p t w gs).count PrimitiveGate.TOFF = 0 ∧
    (acsLine p t w gs).count PrimitiveGate.T ≤ (gs.map acsTermCost).sum := by
  induction gs with
  | nil => simp [acsLine]
  | cons g gs ih =>
    obtain ⟨hO,hT⟩ := ih
    suffices h : (acsTermGate p t w g).count PrimitiveGate.TOFF = 0 ∧
        (acsTermGate p t w g).count PrimitiveGate.T ≤ acsTermCost g by
      constructor
      · simp only [acsLine, Circuit.count_seq, h.1, hO, zero_add]
      · simp only [acsLine, Circuit.count_seq, List.map_cons, List.sum_cons]
        exact Nat.add_le_add h.2 hT
    cases g with
    | x => simp [acsTermGate, acsTermCost]
    | cx u =>
      by_cases h : p u ≠ t
      · simp only [acsTermGate, dif_pos h, acsTermCost] <;> simp
      · simp only [acsTermGate, dif_neg h, acsTermCost] <;> simp
    | cc u v =>
      by_cases h : p u ≠ p v ∧ p u ≠ w ∧ p v ≠ w ∧ t ≠ w
      · simp only [acsTermGate, dif_pos h, acsTermCost]
        obtain ⟨ho,ht⟩ := AliasCircuit.toffW_count (p u) (p v) t w h.1 h.2.1 h.2.2.1 h.2.2.2
        exact ⟨ho, ht.le⟩
      · simp only [acsTermGate, dif_neg h, acsTermCost] <;> simp

/-- Cell zero holds the comparator result. Cells 1..L hold the chosen descriptor.
The next cells are spin equality, spin A, spin B, and the successive enable flags. -/
def acsOps (h L m a j : ℕ) : List acsTerm :=
  if j ≤ L then [.cx (.R (j-1)), .cc (.W 0) (.R (L+(j-1)))]
  else if j = L+1 then [.x, .cx (.S 0), .cx (.S 1)]
  else if j = L+2 then [.cc (.S 1) (.W (1+(2*h+1)))]
  else if j = L+3 then [.cx (.W (1+(2*h+3))), .cc (.S 0) (.W (1+(2*h+2)))]
  else if j = L+4 then [.x, .cc (.W (1+(2*h+3))) (.W (L+1))]
  else [.cx (.W (j-1)), .cc (.W (j-1)) (.S (2+m+a+(j-(L+5))))]

def acsOutSrc (h L k j : ℕ) : ℕ :=
  if j = 0 then L+2 else if j < k then 1+(j-1)
  else if j = k then L+3 else if j < 2*k then 1+(h+(j-k-1)) else 1+2*h

def acsBaseBit (J k j : ℕ) : Bool :=
  if j < k then (2*J).testBit j else if j < 2*k then (2*J).testBit (j-k) else false

def acsWrites (N M a j : ℕ) : List acsTerm :=
  let h := highBitsS N M
  let k := bIC N M
  let l := descBitsS N M
  let g := acsTerm.cc (.W (l+4+extraS N M a)) (.W (acsOutSrc h l k j))
  if acsBaseBit (N+M) k j then [.x,g] else [g]

def acsLoop (step : ℕ → Circuit n) : ℕ → Circuit n
  | 0 => .identity
  | j+1 => .seq (acsLoop step j) (step j)

def acsStep (hd : DecDisj idx seed raw work) (j : ℕ) : Circuit n :=
  let p := acsPlace idx seed raw work
  if j = 0 then (acsCmp idx seed raw work hd).cmp else
    acsLine p (p (.W j)) (p (.W (acsEnd N M a)))
      (acsOps (highBitsS N M) (descBitsS N M) (slotBitsS N M) a j)

def acsWrite (j : ℕ) : Circuit n :=
  let p := acsPlace idx seed raw work
  acsLine p (p (.I j)) (p (.W (acsEnd N M a))) (acsWrites N M a j)

def decodeS {n N M a : ℕ} [NeZero N] (idx : QRegister (bP N M) n)
    (seed : QRegister (gP N M a) n) (raw : QRegister (wordBitsS N M a) n)
    (work : QRegister (decWorkS N M a) n) (hd : DecDisj idx seed raw work) : Circuit n := by
  let V := acsLoop (acsStep idx seed raw work hd) (acsEnd N M a)
  let O := acsLoop (acsWrite idx seed raw work) (2*bIC N M+1)
  exact .seq V (.seq O V.inverse)

variable (hd : DecDisj idx seed raw work)

def acsB (b : Bool) : ZMod 2 := if b then 1 else 0

theorem acsBit (x j : ℕ) : AliasCircuit.bitN x j = acsB (x.testBit j) := by
  unfold AliasCircuit.bitN
  rw [← Nat.toNat_testBit]
  cases x.testBit j <;> rfl

theorem acsBoolAnd (u v : Bool) : acsB (u && v) = acsB u * acsB v := by
  cases u <;> cases v <;> decide

theorem acsBoolXor (u v : Bool) : acsB (u ^^ v) = acsB u + acsB v := by
  cases u <;> cases v <;> decide

theorem acsBoolEq (s t : Bool) : acsB (s == t) = 1 + (acsB t + acsB s) := by
  cases s <;> cases t <;> decide

theorem acsBoolNot (b : Bool) : acsB (!b) = 1 + acsB b := by cases b <;> decide

theorem acsBoolKeep (b v : Bool) : acsB (b && !v) = acsB b + acsB b * acsB v := by
  cases b <;> cases v <;> decide

def acsFlag (L m a w σ : ℕ) :=
  decide (σ / 2^(2+m) % 2^a < w / (2^L)^2 % 2^a)

def acsC (L m a w σ : ℕ) := acsChosen L a w (σ / 2^(2+m))

theorem acsCBit {L m a w σ j : ℕ} (hj : j < L) :
    acsB ((acsC L m a w σ).testBit j) = acsB (w.testBit j) +
      acsB (acsFlag L m a w σ) * acsB (w.testBit (L+j)) := by
  unfold acsC acsChosen acsFlag
  split <;> rename_i h
  · simp [h, Nat.testBit_mod_two_pow, hj, Nat.testBit_div_two_pow, Nat.add_comm j L,
      acsBoolXor, show acsB true = 1 from rfl]
  · simp [h, Nat.testBit_mod_two_pow, hj, show acsB false = 0 from rfl]

def acsClear (x i : ℕ) := decide (x % 2^i = 0)

theorem acsClearSucc (x i : ℕ) : acsClear x (i+1) = (acsClear x i && !x.testBit i) := by
  have hp := Nat.two_pow_pos i
  have hb := Nat.mod_two_eq_zero_or_one (x / 2^i)
  simp only [acsClear, Nat.mod_pow_succ, Nat.testBit_eq_decide_div_mod_eq,
    Nat.add_eq_zero_iff, Nat.mul_eq_zero, Nat.ne_of_gt hp, false_or]
  rcases hb with h | h <;> simp [h]

def acsLive (h c : ℕ) (s t : Bool) := !(c.testBit (2*h+3) && (s == t))

def acsWorkBit (h L m a w σ j : ℕ) : Bool :=
  let c := acsC L m a w σ
  let s := σ.testBit 1
  let t := σ.testBit 0
  if j = 0 then acsFlag L m a w σ else if j ≤ L then c.testBit (j-1)
  else if j = L+1 then s == t
  else if j = L+2 then s && c.testBit (2*h+1)
  else if j = L+3 then (t && c.testBit (2*h+2)) ^^ c.testBit (2*h+3)
  else acsLive h c s t && acsClear (σ / 2^(2+m+a)) (j-(L+4))

def acsRef (N M a w σ : ℕ) : acsPin → ZMod 2
  | .W j => acsB (acsWorkBit (highBitsS N M) (descBitsS N M) (slotBitsS N M) a w σ j)
  | .S j => acsB (σ.testBit j)
  | .R j => acsB (w.testBit j)
  | .I _ => 0

theorem acsCell (N M a w σ j : ℕ) (hj : 0 < j) :
    ((acsOps (highBitsS N M) (descBitsS N M) (slotBitsS N M) a j).map
      (acsTermVal (acsRef N M a w σ))).sum = acsRef N M a w σ (.W j) := by
  let h := highBitsS N M
  let L := descBitsS N M
  let m := slotBitsS N M
  let c := acsC L m a w σ
  let f := acsRef N M a w σ
  -- CHECK W1: the instruction list reads only earlier scratch cells.
  have hL : L = 2*h+4 := rfl
  have f0 : f (.W 0) = acsB (acsFlag L m a w σ) := by simp [f, acsRef, acsWorkBit, L, m]
  have fs (i : ℕ) : f (.S i) = acsB (σ.testBit i) := rfl
  have fd (i : ℕ) (hi : i < L) : f (.W (1+i)) = acsB (c.testBit i) := by
    change acsB (acsWorkBit h L m a w σ (1+i)) = _
    simp only [acsWorkBit, if_neg (by omega : 1+i ≠ 0), if_pos (by omega : 1+i ≤ L),
      show 1+i-1=i by omega, c]
  have fe : f (.W (L+1)) = acsB ((σ.testBit 1) == (σ.testBit 0)) := by
    change acsB (acsWorkBit h L m a w σ (L+1)) = _
    simp (disch := omega) [acsWorkBit]
  have fa : f (.W (L+2)) = acsB ((σ.testBit 1) && c.testBit (2*h+1)) := by
    change acsB (acsWorkBit h L m a w σ (L+2)) = _
    simp (disch := omega) [acsWorkBit, c]
  have fb : f (.W (L+3)) =
      acsB (((σ.testBit 0) && c.testBit (2*h+2)) ^^ c.testBit (2*h+3)) := by
    change acsB (acsWorkBit h L m a w σ (L+3)) = _
    simp (disch := omega) [acsWorkBit, c]
  have fg : f (.W (L+4)) = acsB (acsLive h c (σ.testBit 1) (σ.testBit 0)) := by
    change acsB (acsWorkBit h L m a w σ (L+4)) = _
    simp (disch := omega) [acsWorkBit, acsClear, Nat.mod_one, c]
  change ((acsOps h L m a j).map (acsTermVal f)).sum = f (.W j)
  by_cases h1 : j ≤ L
  · have hd : j = 1+(j-1) := by omega
    have hv := fd (j-1) (by omega)
    rw [← hd] at hv
    simp only [acsOps, if_pos h1, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      add_zero, acsTermVal, f0, hv]
    exact (acsCBit (L := L) (m := m) (a := a) (w := w) (σ := σ) (by omega : j-1 < L)).symm
  · by_cases h2 : j = L+1
    · subst j
      simp (disch := omega) [acsOps, fe, fs, acsTermVal, acsBoolEq]
    by_cases h3 : j = L+2
    · subst j
      simp (disch := omega) [acsOps, acsTermVal, fd, fa, fs, acsBoolAnd]
    by_cases h4 : j = L+3
    · subst j
      simp only [acsOps, if_neg h1, if_neg h2, if_neg h3, if_pos rfl, ↓reduceIte, List.map_cons,
        List.map_nil, List.sum_cons, List.sum_nil, add_zero, acsTermVal, fb, fs,
        fd (2*h+3) (by omega), fd (2*h+2) (by omega), acsBoolXor, acsBoolAnd]
      exact add_comm _ _
    by_cases h5 : j = L+4
    · subst j
      simp only [acsOps, if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_pos rfl, ↓reduceIte,
        List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, acsTermVal,
        fd (2*h+3) (by omega), fe, fg, acsLive, acsBoolNot, acsBoolAnd]
    · let d := j-(L+5)
      let x := σ / 2^(2+m+a)
      let live := acsLive h c (σ.testBit 1) (σ.testBit 0)
      have hv (q : ℕ) (hq : L+4 ≤ q) :
          f (.W q) = acsB (live && acsClear x (q-(L+4))) := by
        simp only [f, acsRef, acsWorkBit]
        refold_let L
        simp only [if_neg (by omega : q ≠ 0), if_neg (by omega : ¬ q ≤ L),
          if_neg (by omega : q ≠ L+1), if_neg (by omega : q ≠ L+2), if_neg (by omega : q ≠ L+3)]
        rfl
      have ex : σ.testBit (2+m+a+d) = x.testBit d := by
        rw [Nat.add_comm (2+m+a), ← Nat.testBit_div_two_pow]
      have q1 : j-1-(L+4) = d := by dsimp [d]; omega
      have q2 : j-(L+4) = d+1 := by dsimp [d]; omega
      simp only [acsOps, if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5,
        List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, acsTermVal,
        hv _ (by omega : L+4 ≤ j-1), hv _ (by omega : L+4 ≤ j), q1, q2, acsClearSucc]
      change acsB (live && acsClear x d) + acsB (live && acsClear x d) *
        acsB (σ.testBit (2+m+a+d)) = _
      rw [ex, ← acsBoolKeep, Bool.and_assoc]

/-- Every control is an input or an already computed scratch bit. -/
def acsReadAt (N M a j : ℕ) : acsPin → Prop
  | .S i => i < gP N M a
  | .R i => i < wordBitsS N M a
  | .W i => i < j
  | .I _ => False

def acsLegal (P : acsPin → Prop) : acsTerm → Prop
  | .x => True
  | .cx u => P u
  | .cc u v => P u ∧ P v ∧ u ≠ v

theorem acsOpsLegal (N M a j : ℕ) [NeZero N] (hj : 0 < j) (he : j < acsEnd N M a) :
    ∀ g ∈ acsOps (highBitsS N M) (descBitsS N M) (slotBitsS N M) a j,
      acsLegal (acsReadAt N M a j) g := by
  have hs := acsSeedWidth N M a
  unfold acsOps
  split_ifs <;> simp [acsLegal, acsReadAt, acsEnd, wordBitsS, descBitsS] at * <;> omega

theorem acsWritesLegal (N M a j : ℕ) [NeZero N] (hj : j < 2*bIC N M+1) :
    ∀ g ∈ acsWrites N M a j, acsLegal (acsReadAt N M a (acsEnd N M a)) g := by
  have hk := (acsWidth N M).1
  let L := descBitsS N M
  let src := acsOutSrc (highBitsS N M) L (bIC N M) j
  have hs : src ≤ L+3 := by
    dsimp only [src, acsOutSrc]
    have hL : L = 2 * highBitsS N M + 4 := rfl
    split_ifs <;> omega
  let flag := L+4+extraS N M a
  have hflag : flag < acsEnd N M a := by
    change L+4+extraS N M a < L+5+extraS N M a
    omega
  have hlt : src < flag := by dsimp only [flag]; omega
  have hg : acsLegal (acsReadAt N M a (acsEnd N M a)) (.cc (.W flag) (.W src)) :=
    ⟨hflag, hlt.trans hflag, fun e => (Nat.ne_of_lt hlt) (acsPin.W.inj e).symm⟩
  have hx : acsLegal (acsReadAt N M a (acsEnd N M a)) .x := trivial
  intro g hm
  cases hb : acsBaseBit (N+M) (bIC N M) j with
  | false =>
    have e : g = .cc (.W flag) (.W src) := by simpa [acsWrites, hb, flag, src, L] using hm
    exact e.symm ▸ hg
  | true =>
    have e : g = .x ∨ g = .cc (.W flag) (.W src) := by
      simpa [acsWrites, hb, flag, src, L] using hm
    rcases e with rfl | rfl
    · exact hx
    · exact hg

theorem acsNatXor (s t : Bool) : Nat.xor (bnS s) (bnS t) = bnS (s ^^ t) := by
  cases s <;> cases t <;> decide

theorem acsNatBit (s : Bool) (j : ℕ) : (bnS s).testBit j = (s && decide (j=0)) := by
  cases s <;> cases j <;> simp [bnS, Nat.testBit_succ]

theorem acsPackedBit {k A B : ℕ} (hA : A < 2^k) (hB : B < 2^k) (z : Bool) (j : ℕ) :
    (A+2^k*B+2^(2*k)*bnS z).testBit j =
      if j < k then A.testBit j else if j < 2*k then B.testBit (j-k)
      else z && decide (j=2*k) := by
  have e : A+2^k*B+2^(2*k)*bnS z = 2^k*(2^k*bnS z+B)+A := by rw [two_mul, pow_add]; ring
  rw [e, Nat.testBit_two_pow_mul_add _ hA]
  by_cases h : j < k
  · simp [h]
  · rw [if_neg h, if_neg h, Nat.testBit_two_pow_mul_add _ hB]
    have h' : j-k < k ↔ j < 2*k := by omega
    by_cases h2 : j < 2*k
    · simp [h', h2]
    · have h3 : j-k-k = 0 ↔ j=2*k := by omega
      simp [h', h2, acsNatBit, h3]

theorem acsRowBit (J x j : ℕ) (en lo : Bool) :
    (if en then 2*Nat.xor J x+bnS lo else 2*J).testBit j =
      ((2*J).testBit j ^^ (en && (if j=0 then lo else x.testBit (j-1)))) := by
  cases en with
  | false => simp
  | true =>
    have hb : bnS lo < 2^1 := by cases lo <;> decide
    have h0 : (0:ℕ) < 2^1 := by decide
    have a := Nat.testBit_two_pow_mul_add (Nat.xor J x) hb j
    have b := Nat.testBit_two_pow_mul_add J h0 j
    simp only [Nat.reducePow, Nat.add_zero] at a b
    simp only [if_true, Bool.true_and, a, b]
    by_cases e : j=0
    · subst j; cases lo <;> simp [bnS]
    · simp [show ¬ j < 1 by omega, e, Nat.testBit_xor]

def acsMask (h k c j : ℕ) (s t : Bool) :=
  if j=0 then s && c.testBit (2*h+1) else if j<k then c.testBit (j-1)
  else if j=k then (t && c.testBit (2*h+2)) ^^ c.testBit (2*h+3)
  else if j<2*k then c.testBit (h+(j-k-1)) else c.testBit (2*h)

theorem acsRowBound {h J : ℕ} (hJ : J < 2^h) (x : ℕ) (l : Bool) :
    2 * Nat.xor J (x % 2^h) + bnS l < 2^(h+1) := by
  have hx : Nat.xor J (x % 2^h) < 2^h :=
    Nat.xor_lt_two_pow hJ (Nat.mod_lt x (Nat.two_pow_pos h))
  have hl : bnS l ≤ 1 := by cases l <;> decide
  rw [pow_succ]
  omega

theorem acsEmitBit {N M : ℕ} [NeZero N] (c j : ℕ) (s t ok : Bool) (hj : j < 2*bIC N M+1) :
    let h := highBitsS N M
    let k := bIC N M
    (acsEmit N M c s t ok).testBit j = (acsBaseBit (N+M) k j ^^
      ((ok && acsLive h c s t) && acsMask h k c j s t)) := by
  let h := highBitsS N M
  let k := bIC N M
  let J := N+M
  let d := c.testBit (2*h+3)
  let en := ok && acsLive h c s t
  let alo := s && c.testBit (2*h+1)
  let blo := (t && c.testBit (2*h+2)) ^^ d
  let A := if en then 2*Nat.xor J (c % 2^h)+bnS alo else 2*J
  let B := if en then 2*Nat.xor J (c / 2^h % 2^h)+bnS blo else 2*J
  have hk : k = h+1 := (acsWidth N M).1
  have hJ : J < 2^h := (acsWidth N M).2
  have hr (x : ℕ) (l : Bool) : (if en then 2*Nat.xor J (x%2^h)+bnS l else 2*J) < 2^k := by
    rw [hk]
    split
    · exact acsRowBound hJ x l
    · rw [pow_succ]; omega
  -- CHECK O2: both row fields fit k bits before their sign bit is extracted.
  have hen : (ok = true ∧ ¬ (d=true ∧ s=t)) ↔ en = true := by
    dsimp [en, acsLive]; refold_let d
    cases ok <;> cases d <;> cases s <;> cases t <;> decide
  have he : acsEmit N M c s t ok = A+2^k*B+2^(2*k)*bnS (en && c.testBit (2*h)) := by
    have hcond : (ok = true ∧ ¬ (c.testBit (2 * highBitsS N M + 3) = true ∧ s = t)) =
        (en = true) := propext hen
    simp only [acsEmit, hcond, acsNatXor]
    change A + 2^k*B + 2^(2*k)*(if en then bnS (c.testBit (2*h)) else 0) = _
    have hz (u v : Bool) : (if u then bnS v else 0) = bnS (u && v) := by
      cases u <;> rfl
    rw [hz]
  rw [he, acsPackedBit (hr c alo) (hr (c/2^h) blo)]
  change (if j<k then A.testBit j else if j<2*k then B.testBit (j-k) else
    (en && c.testBit (2*h)) && decide (j=2*k)) = (acsBaseBit J k j ^^ (en && acsMask h k c j s t))
  by_cases ja : j < k
  · by_cases j0 : j=0
    · simp only [acsBaseBit, acsMask, if_pos ja, A, acsRowBit, if_pos j0, alo]
    · have hm : (c % 2^h).testBit (j-1) = c.testBit (j-1) := by
        simp [Nat.testBit_mod_two_pow, show j-1<h by omega]
      simp only [acsBaseBit, acsMask, if_pos ja, A, acsRowBit, if_neg j0, hm]
  · by_cases jb : j < 2*k
    · have j0 : j ≠ 0 := by omega
      by_cases jk : j=k
      · have jlo : j-k=0 := by omega
        simp only [acsBaseBit, acsMask, if_neg j0, if_neg ja, if_pos jb, if_pos jk,
          B, acsRowBit, if_pos jlo, blo, d]
      · have jhi : j-k≠0 := by omega
        have hm : (c / 2^h % 2^h).testBit (j-k-1) = c.testBit (h+(j-k-1)) := by
          simp only [Nat.testBit_mod_two_pow, decide_eq_true (by omega : j-k-1<h),
            Bool.true_and, Nat.testBit_div_two_pow, Nat.add_comm (j-k-1) h]
        simp only [acsBaseBit, acsMask, if_neg j0, if_neg ja, if_pos jb, if_neg jk,
          B, acsRowBit, if_neg jhi, hm]
    · have je : j=2*k := by change j < 2*k+1 at hj; omega
      have j0 : j≠0 := by omega
      have jk : j≠k := by omega
      simp only [acsBaseBit, acsMask, if_neg ja, if_neg jb, if_neg j0, if_neg jk,
        decide_eq_true je, Bool.and_true, Bool.false_xor]

theorem acsLast (N M a w σ : ℕ) [NeZero N] (hσ : σ < 2^gP N M a) :
    acsWorkBit (highBitsS N M) (descBitsS N M) (slotBitsS N M) a w σ
        (descBitsS N M+4+extraS N M a) =
      (decide (σ / 2^(2+slotBitsS N M) < 2^a) &&
        acsLive (highBitsS N M) (acsC (descBitsS N M) (slotBitsS N M) a w σ)
          (σ.testBit 1) (σ.testBit 0)) := by
  let m := slotBitsS N M
  let e := extraS N M a
  let L := descBitsS N M
  let x := σ / 2^(2+m+a)
  have hx : x < 2^e := by
    apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).2
    rw [Nat.mul_comm, ← pow_add]; simpa only [acsSeedWidth N M a] using hσ
  have hx0 : x = 0 ↔ σ / 2^(2+m) < 2^a := by
    dsimp [x]
    rw [pow_add, ← Nat.div_div_eq_div_mul]
    exact Nat.div_eq_zero_iff_lt (Nat.two_pow_pos _)
  have s0 : L+4+e ≠ 0 := by omega
  have s1 : ¬ L+4+e ≤ L := by omega
  have s2 : L+4+e ≠ L+1 := by omega
  have s3 : L+4+e ≠ L+2 := by omega
  have s4 : L+4+e ≠ L+3 := by omega
  simp only [acsWorkBit]; refold_let L e m x
  simp only [if_neg s0, if_neg s1, if_neg s2, if_neg s3, if_neg s4,
    show L+4+e-(L+4)=e by omega, acsClear, Nat.mod_eq_of_lt hx, hx0, Bool.and_comm]

theorem acsMaskSrc (N M a w σ j : ℕ) [NeZero N] (hj : j < 2*bIC N M+1) :
    let h := highBitsS N M
    let L := descBitsS N M
    let k := bIC N M
    acsRef N M a w σ (.W (acsOutSrc h L k j)) =
      acsB (acsMask h k (acsC L (slotBitsS N M) a w σ) j (σ.testBit 1) (σ.testBit 0)) := by
  let h := highBitsS N M
  let L := descBitsS N M
  let k := bIC N M
  have hk : k = h+1 := (acsWidth N M).1
  have hl : L = 2*h+4 := rfl
  let c := acsC L (slotBitsS N M) a w σ
  have hd (i : ℕ) (hi : i < L) : acsRef N M a w σ (.W (1+i)) = acsB (c.testBit i) := by
    change acsB (acsWorkBit h L _ a w σ (1+i)) = _
    simp only [acsWorkBit, if_neg (by omega : 1+i≠0), if_pos (by omega : 1+i≤L),
      show 1+i-1=i by omega, c]
  change acsRef _ _ _ _ _ (.W (acsOutSrc h L k j)) = acsB (acsMask h k c j _ _)
  unfold acsOutSrc acsMask
  split_ifs <;>
    first
    | exact hd _ (by omega)
    | simp (disch := omega) [acsRef, acsWorkBit, c, L, h]

theorem acsWriteVal (N M a w σ j : ℕ) [NeZero N] (hσ : σ < 2^gP N M a)
    (hj : j < 2*bIC N M+1) :
    ((acsWrites N M a j).map (acsTermVal (acsRef N M a w σ))).sum =
      AliasCircuit.bitN (outNatS N M a w σ) j := by
  let c := acsC (descBitsS N M) (slotBitsS N M) a w σ
  let ok := decide (σ / 2^(2+slotBitsS N M) < 2^a)
  let en := ok && acsLive (highBitsS N M) c (σ.testBit 1) (σ.testBit 0)
  let mask := acsMask (highBitsS N M) (bIC N M) c j (σ.testBit 1) (σ.testBit 0)
  let base := acsBaseBit (N+M) (bIC N M) j
  let u := acsPin.W (descBitsS N M+4+extraS N M a)
  let v := acsPin.W (acsOutSrc (highBitsS N M) (descBitsS N M) (bIC N M) j)
  let f := acsRef N M a w σ
  have hout : AliasCircuit.bitN (outNatS N M a w σ) j = acsB (base ^^ (en && mask)) := by
    rw [acsBit, acsOut]
    exact congrArg acsB (acsEmitBit (N := N) (M := M) c j (σ.testBit 1) (σ.testBit 0) ok hj)
  have hu : f u = acsB en := congrArg acsB (acsLast N M a w σ hσ)
  have hv : f v = acsB mask := acsMaskSrc N M a w σ j hj
  rw [hout, acsBoolXor base (en && mask), acsBoolAnd en mask]
  change ((if base then [acsTerm.x, .cc u v] else [.cc u v]).map (acsTermVal f)).sum = _
  cases base <;> simp [acsTermVal, hu, hv, show acsB true = 1 from rfl,
    show acsB false = 0 from rfl]

theorem acsOrientation (N M a w σ : ℕ) [NeZero N] :
    AliasCircuit.bitN (outNatS N M a w σ) (2*bIC N M+1) = 0 := by
  let c := acsC (descBitsS N M) (slotBitsS N M) a w σ
  let h := highBitsS N M
  let k := bIC N M
  have hJ : N+M < 2^h := (acsWidth N M).2
  have hk : k = h+1 := (acsWidth N M).1
  have hr (x : ℕ) (l : Bool) : 2*Nat.xor (N+M) (x%2^h)+bnS l < 2^k := by
    rw [hk]
    exact acsRowBound hJ x l
  have hI : 2*(N+M) < 2^k := rows_le_bIC N M
  rw [acsBit, acsOut]
  change acsB ((acsEmit N M c _ _ _).testBit (2*k+1)) = 0
  simp only [acsEmit]
  refold_let h k
  rw [acsNatXor]
  split_ifs <;>
    first
    | rw [acsPackedBit (hr _ _) (hr _ _)]
      simp [acsB, show ¬ 2*k+1 < k by omega]
    | change acsB ((2*(N+M)+2^k*(2*(N+M))+2^(2*k)*bnS false).testBit (2*k+1)) = 0
      rw [acsPackedBit hI hI]
      simp [acsB, show ¬ 2*k+1 < k by omega]

/-- The accumulated XOR after writing the first j cells of one register. -/
def acsSum (place : ℕ → Wire n) (v : ℕ → ZMod 2) (j : ℕ) : BitAssignment n :=
  ∑ i ∈ range j, Pi.single (place i) (v i)

theorem acsSumOff (place : ℕ → Wire n) (v : ℕ → ZMod 2) (j : ℕ) (q : Wire n)
    (ho : ∀ i, i < j → q ≠ place i) : acsSum place v j q = 0 := by
  unfold acsSum
  rw [Finset.sum_apply]
  apply Finset.sum_eq_zero
  intro i hi
  rw [Pi.single_apply, if_neg (ho i (mem_range.mp hi))]

theorem acsSumOn (place : ℕ → Wire n) (v : ℕ → ZMod 2) {i j : ℕ} (hi : i < j)
    (hdist : ∀ k, k < j → k ≠ i → place i ≠ place k) :
    acsSum place v j (place i) = v i := by
  unfold acsSum
  rw [Finset.sum_apply, Finset.sum_eq_single i]
  · simp
  · intro k hk hki
    rw [Pi.single_apply, if_neg (hdist k (mem_range.mp hk) hki)]
  · intro hi'; exact (hi' (mem_range.mpr hi)).elim

theorem acsLoopKet (step : ℕ → Circuit n) (place : ℕ → Wire n) (v : ℕ → ZMod 2)
    (β : BitAssignment n) (m : ℕ)
    (hs : ∀ j, j < m →
      let γ := β + acsSum place v j
      (step j).eval.1 *ᵥ ket γ = ket (Function.update γ (place j) (γ (place j)+v j))) :
    (acsLoop step m).eval.1 *ᵥ ket β = ket (β + acsSum place v m) := by
  induction m with
  | zero =>
    simp only [acsLoop, Circuit.eval_identity, Submonoid.coe_one, Matrix.one_mulVec, acsSum,
      Finset.range_zero, Finset.sum_empty, add_zero]
  | succ m ih =>
    rw [acsLoop, seq_mulVec, ih (fun j hj => hs j (by omega)), hs m (by omega),
      AliasCircuit.upd_add]
    simp only [acsSum, Finset.sum_range_succ, add_assoc]

theorem acsReadyOf (p : acsPin → Wire n) (f : acsPin → ZMod 2) (γ : BitAssignment n)
    (P : acsPin → Prop) (t w : Wire n)
    (read : ∀ u, P u → γ (p u) = f u)
    (ht : ∀ u, P u → p u ≠ t) (hw : ∀ u, P u → p u ≠ w)
    (hi : ∀ u v, P u → P v → u ≠ v → p u ≠ p v) (g : acsTerm) (hg : acsLegal P g) :
    acsReady p t w γ f g := by
  cases g with
  | x => trivial
  | cx u => exact ⟨ht u hg, read u hg⟩
  | cc u v =>
    obtain ⟨hu,hv,hne⟩ := hg
    exact ⟨⟨ht u hu,read u hu⟩,⟨ht v hv,read v hv⟩,hi u v hu hv hne,hw u hu,hw v hv⟩

theorem acsReadValid {N M a j : ℕ} {u : acsPin} (hj : j ≤ acsEnd N M a)
    (hu : acsReadAt N M a j u) : acsValid N M a u := by
  cases u <;> simp [acsReadAt, acsValid, acsEnd, decWorkS] at * <;> omega

section Action
local notation "P" => acsPlace idx seed raw work
local notation "E" => acsEnd N M a
local notation "L" => descBitsS N M
local notation "Hh" => highBitsS N M
local notation "Mm" => slotBitsS N M

theorem acsLocalRead {k : ℕ} (r : QRegister k n) (i : ℕ) (hk : 0 < k) (hi : i < k)
    (β : BitAssignment n) : β (acsAt r i hk) = acsB ((localIdx r β).val.testBit i) := by
  have h := basisBits_eq_testBit k ((basisBits k).symm (fun j ↦ β (r j))) ⟨i,hi⟩
  rw [Equiv.apply_symm_apply] at h
  have hat : acsAt r i hk = r ⟨i,hi⟩ := by
    unfold acsAt
    apply congrArg r.wires
    exact Fin.ext (Nat.mod_eq_of_lt hi)
  rw [hat]
  change β (r ⟨i,hi⟩) = (if ((basisBits k).symm (fun j ↦ β (r j))).val.testBit i then 1 else 0)
  exact h

theorem acsCmpAction (w σ : ℕ) (β : BitAssignment n)
    (read : ∀ u, acsReadAt N M a 0 u → β (P u) = acsRef N M a w σ u)
    (clean : ∀ j, j < decWorkS N M a → β (P (.W j)) = 0) :
    ((acsCmp idx seed raw work hd).cmp).eval.1 *ᵥ ket β =
      ket (Function.update β (P (.W 0)) (β (P (.W 0))+acsRef N M a w σ (.W 0))) := by
  let C := acsCmp idx seed raw work hd
  have hs := acsSeedWidth N M a
  let r := σ / 2^(2+Mm)
  let k := w / (2^L)^2
  -- CHECK C1: compare the low ticket with the top field of the raw word.
  have hv : AliasCircuit.borW (fun i ↦ β (C.rf i)) (fun i ↦ β (C.Kf i)) a =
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
  have hc := C.cmp_ket β (clean E (by unfold acsEnd decWorkS; omega))
    (fun i hi => clean (E+1+i) (by unfold acsEnd decWorkS; omega))
  have hfl : C.fl = P (.W 0) := rfl
  have hflag : acsRef N M a w σ (.W 0) = (if r % 2^a < k % 2^a then 1 else 0) := by
    simp only [acsRef, acsWorkBit, if_pos rfl, ↓reduceIte, acsFlag, acsB, decide_eq_true_eq, r, k]
  rw [hv, AliasCircuit.borW_bitN, hfl] at hc
  rw [hflag]
  exact hc

theorem acsComputeKet (w σ : ℕ) (β : BitAssignment n)
    (read : ∀ u, acsReadAt N M a 0 u → β (P u) = acsRef N M a w σ u)
    (clean : ∀ j, j < decWorkS N M a → β (P (.W j)) = 0) :
    (acsLoop (acsStep idx seed raw work hd) E).eval.1 *ᵥ ket β =
      ket (β + acsSum (fun i => P (.W i)) (fun i => acsRef N M a w σ (.W i)) E) := by
  let f := acsRef N M a w σ
  have he : E < decWorkS N M a := by unfold acsEnd decWorkS; omega
  have sep := @acsApart n N M a _ idx seed raw work hd
  apply acsLoopKet
  intro j hj
  by_cases j0 : j=0
  · subst j
    simpa [acsStep, acsSum] using acsCmpAction idx seed raw work hd w σ β read clean
  let γ := β + acsSum (fun i => P (.W i)) (fun i => f (.W i)) j
  have off (u : acsPin) (vu : acsValid N M a u) (hne : ∀ k, k < j → u ≠ .W k) :
      γ (P u) = β (P u) := by
    have hzero : acsSum (fun i => P (.W i)) (fun i => f (.W i)) j (P u) = 0 :=
      acsSumOff _ _ j (P u) (fun k hk => sep (u := u) (v := .W k)
        vu (show k < decWorkS N M a by omega) (hne k hk))
    change β (P u) + acsSum (fun i => P (.W i)) (fun i => f (.W i)) j (P u) = _
    rw [hzero, add_zero]
  -- CHECK K1: the prefix sum agrees with each previously initialized cell.
  have read' (u : acsPin) (hu : acsReadAt N M a j u) : γ (P u) = f u := by
    have vu := acsReadValid (Nat.le_of_lt hj) hu
    cases u with
    | I i => exact hu.elim
    | W i =>
      change i < j at hu
      rw [show γ (P (.W i)) = β (P (.W i)) + _ from rfl, clean i (by omega), zero_add]
      apply acsSumOn _ _ hu
      intro k hk hki
      exact sep (u := .W i) (v := .W k) vu (show k < decWorkS N M a by omega)
        (fun e => hki (acsPin.W.inj e).symm)
    | S i =>
      rw [off (.S i) vu (by simp)]
      exact read (.S i) hu
    | R i =>
      rw [off (.R i) vu (by simp)]
      exact read (.R i) hu
  have avoid (q : ℕ) (hq : j ≤ q) (vq : q < decWorkS N M a) (u : acsPin)
      (hu : acsReadAt N M a j u) : P u ≠ P (.W q) := by
    apply sep (u := u) (v := .W q) (acsReadValid hj.le hu) vq
    cases u with
    | W i =>
      change i < j at hu
      exact fun e => (Nat.ne_of_lt (Nat.lt_of_lt_of_le hu hq)) (acsPin.W.inj e)
    | I i | S i | R i => simp
  have hw : γ (P (.W E)) = 0 := by
    have hn (k : ℕ) (hk : k < j) : acsPin.W E ≠ .W k :=
      fun e => (Nat.ne_of_lt (hk.trans hj)) (acsPin.W.inj e).symm
    exact (off (.W E) he hn).trans (clean E he)
  let ops := acsOps Hh L Mm a j
  have hr := acsLineKet P (P (.W j)) (P (.W E)) f ops γ hw
    (sep (u := .W j) (v := .W E) (show j < decWorkS N M a by omega) he
      (fun e => (Nat.ne_of_lt hj) (acsPin.W.inj e)))
    (fun g hg => acsReadyOf P f γ (acsReadAt N M a j) _ _ read' (avoid j le_rfl (by omega))
      (avoid E (by omega) he) (fun _ _ hu hv hn => sep (acsReadValid hj.le hu)
        (acsReadValid hj.le hv) hn) g (acsOpsLegal N M a j (by omega) hj g hg))
  change (acsStep idx seed raw work hd j).eval.1 *ᵥ ket γ = _
  rw [acsStep, if_neg j0]
  simpa only [ops, f, acsCell N M a w σ j (by omega)] using hr

include hd in
theorem acsTargetOff (w σ j : ℕ) (hj : j ≤ bP N M)
    (u : acsPin) (hu : acsValid N M a u) (hni : ∀ q, u ≠ .I q) :
    acsSum (fun i => P (.I i)) (AliasCircuit.bitN (outNatS N M a w σ)) j (P u) = 0 := by
  exact acsSumOff _ _ j (P u) (fun i hi => acsApart idx seed raw work hd (u := u) (v := .I i) hu
    (show i < bP N M by omega) (hni i))

include hd in
theorem acsOutputKet (w σ : ℕ) (hσ : σ < 2^gP N M a) (β : BitAssignment n)
    (read : ∀ u, acsReadAt N M a E u → β (P u) = acsRef N M a w σ u)
    (clean : β (P (.W E)) = 0) :
    (acsLoop (acsWrite idx seed raw work) (2*bIC N M+1)).eval.1 *ᵥ ket β =
      ket (β + acsSum (fun i => P (.I i)) (AliasCircuit.bitN (outNatS N M a w σ)) (2*bIC N M+1)) := by
  let f := acsRef N M a w σ
  have he : E < decWorkS N M a := by unfold acsEnd decWorkS; omega
  have sep := @acsApart n N M a _ idx seed raw work hd
  apply acsLoopKet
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
  have hc := acsLineKet P (P (.I j)) (P (.W E)) f (acsWrites N M a j) γ hw
    (sep (u := .I j) (v := .W E) vj he (by simp))
    (fun g hg => acsReadyOf P f γ (acsReadAt N M a E) _ _ read'
      (fun u hu => sep (u := u) (v := .I j) (acsReadValid le_rfl hu) vj (notI u hu j))
      (fun u hu => sep (u := u) (v := .W E) (acsReadValid le_rfl hu) he (by
        cases u with
        | W i => exact fun e => (Nat.ne_of_lt (show i < E from hu)) (acsPin.W.inj e)
        | I i | S i | R i => simp))
      (fun _ _ hu hv hn => sep (acsReadValid le_rfl hu) (acsReadValid le_rfl hv) hn)
      g (acsWritesLegal N M a j hj g hg))
  simpa only [acsWrite, f, acsWriteVal N M a w σ j hσ hj] using hc

-- CHECK: quantified over every target and raw word. Work returns to zero.
theorem decodeS_ket (β : BitAssignment n) (hz : localIdx work β = 0) :
    (decodeS idx seed raw work hd).eval.1 *ᵥ ket β =
      ket (β + ∑ i : Fin (bP N M), Pi.single (idx i)
        (AliasCircuit.bitN (outNatS N M a (localIdx raw β).val (localIdx seed β).val) i.val)) := by
  let w := (localIdx raw β).val
  let σ := (localIdx seed β).val
  let f := acsRef N M a w σ
  let mid := acsSum (fun i => P (.W i)) (fun i => f (.W i)) E
  let out := AliasCircuit.bitN (outNatS N M a w σ)
  let dm := 2*bIC N M+1
  let delta := acsSum (fun i => P (.I i)) out dm
  let V := acsLoop (acsStep idx seed raw work hd) E
  let O := acsLoop (acsWrite idx seed raw work) dm
  have hdm : dm+1 = bP N M := rfl
  have he : E < decWorkS N M a := by unfold acsEnd decWorkS; omega
  have sep := @acsApart n N M a _ idx seed raw work hd
  have read (u : acsPin) (hu : acsReadAt N M a 0 u) : β (P u) = f u := by
    cases u with
    | I i => exact hu.elim
    | W i => exact (Nat.not_lt_zero _ hu).elim
    | S i => exact acsLocalRead seed i (Nat.zero_lt_of_lt (show i < gP N M a from hu)) hu β
    | R i => exact acsLocalRead raw i (Nat.zero_lt_of_lt (show i < wordBitsS N M a from hu)) hu β
  have clean (j : ℕ) (_ : j < decWorkS N M a) : β (P (.W j)) = 0 :=
    (QC14.localIdx_eq_zero_iff _ _).1 hz _
  have forward : V.eval.1 *ᵥ ket β = ket (β+mid) :=
    acsComputeKet idx seed raw work hd w σ β read clean
  have midOff (u : acsPin) (hu : acsValid N M a u) (hn : ∀ i, i < E → u ≠ .W i) :
      mid (P u) = 0 := by
    exact acsSumOff _ _ E (P u) (fun i hi => sep (u := u) (v := .W i) hu
      (show i<decWorkS N M a by omega) (hn i hi))
  have readMid (u : acsPin) (hu : acsReadAt N M a E u) : (β+mid) (P u) = f u := by
    have vu := acsReadValid le_rfl hu
    rw [Pi.add_apply]
    cases u with
    | I i => exact hu.elim
    | R i => rw [midOff _ vu (by simp), add_zero]; exact read _ hu
    | S i => rw [midOff _ vu (by simp), add_zero]; exact read _ hu
    | W i =>
      change i<E at hu
      rw [clean i (by omega), zero_add]
      exact acsSumOn _ _ hu (fun k hk hki => sep (u := .W i) (v := .W k) vu
        (show k<decWorkS N M a by omega) (fun e => hki (acsPin.W.inj e).symm))
  have hw : (β+mid) (P (.W E)) = 0 := by
    have hn (i : ℕ) (hi : i < E) : acsPin.W E ≠ .W i :=
      fun e => (Nat.ne_of_lt hi) (acsPin.W.inj e).symm
    rw [Pi.add_apply, midOff (.W E) he hn, clean E he, add_zero]
  have output : O.eval.1 *ᵥ ket (β+mid) = ket ((β+mid)+delta) :=
    acsOutputKet idx seed raw work hd w σ (localIdx seed β).isLt _ readMid hw
  have doff (u : acsPin) (hu : acsValid N M a u) (hn : ∀ i, u ≠ .I i) : delta (P u) = 0 :=
    acsTargetOff idx seed raw work hd w σ dm (by omega) u hu hn
  have readBack (u : acsPin) (hu : acsReadAt N M a 0 u) : (β+delta) (P u) = f u := by
    have vu := acsReadValid (Nat.zero_le E) hu
    have hn : ∀ i, u ≠ .I i := by cases u <;> simp [acsReadAt] at *
    rw [Pi.add_apply, doff u vu hn, add_zero, read u hu]
  have cleanBack (j : ℕ) (hj : j<decWorkS N M a) : (β+delta) (P (.W j)) = 0 := by
    rw [Pi.add_apply, doff (.W j) hj (by simp), clean j hj, add_zero]
  -- CHECK K2: the forward computation on the updated index supplies the inverse input.
  have replay : V.eval.1 *ᵥ ket (β+delta) = ket ((β+mid)+delta) := by
    simpa only [add_right_comm β delta mid] using
      (show V.eval.1 *ᵥ ket (β+delta) = ket ((β+delta)+mid) from
        acsComputeKet idx seed raw work hd w σ _ readBack cleanBack)
  change (Circuit.seq V (.seq O V.inverse)).eval.1 *ᵥ ket β = _
  rw [seq_mulVec, forward, seq_mulVec, output, AliasCircuit.inv_ket _ _ _ replay]
  refine congrArg ket (congrArg (fun v : BitAssignment n => β+v) ?_)
  have hlast : out dm = 0 := acsOrientation N M a w σ
  calc
    delta = ∑ i ∈ range (dm+1), Pi.single (P (.I i)) (out i) := by
      rw [Finset.sum_range_succ, hlast]; simp [delta, acsSum]
    _ = ∑ i : Fin (bP N M), Pi.single (idx i) (out i.val) := by
      rw [hdm, Finset.sum_range]
      apply Finset.sum_congr rfl
      intro i _
      simp only [acsPlace, acsAt, Nat.mod_eq_of_lt i.isLt, Fin.eta]
end Action

/-- The comparator at j=0 costs 16a, the spin equality cell costs zero, and each
other cell contains at most one Clifford+T implementation of a Toffoli. -/
def acsBudget (L a j : ℕ) :=
  (if j=0 then 0 else 16*a) + 8*(j-1-(if L+1 < j then 1 else 0))

theorem acsComputeCount (m : ℕ) :
    (acsLoop (acsStep idx seed raw work hd) m).count PrimitiveGate.TOFF = 0 ∧
    (acsLoop (acsStep idx seed raw work hd) m).count PrimitiveGate.T ≤ acsBudget (descBitsS N M) a m := by
  induction m with
  | zero => simp [acsLoop, acsBudget]
  | succ j ih =>
    obtain ⟨hO,hT⟩ := ih
    simp only [acsLoop, Circuit.count_seq, hO, zero_add]
    by_cases j0 : j=0
    · subst j
      obtain ⟨ho,ht⟩ := (acsCmp idx seed raw work hd).cmp_count
      simp only [acsStep, if_pos rfl]
      exact ⟨ho, by simp [acsBudget] at hT ⊢ <;> omega⟩
    · let ops := acsOps (highBitsS N M) (descBitsS N M) (slotBitsS N M) a j
      let p := acsPlace idx seed raw work
      obtain ⟨ho,ht⟩ := acsLineCount p (p (.W j)) (p (.W (acsEnd N M a))) ops
      rw [acsStep, if_neg j0]
      refine ⟨ho, ?_⟩
      -- CHECK T1: equality uses only Clifford gates, including at the prefix boundary.
      have hc : (ops.map acsTermCost).sum ≤ (if j=descBitsS N M+1 then 0 else 8) := by
        dsimp [ops, acsOps]
        split_ifs <;> simp [acsTermCost] <;> omega
      have stepT := ht.trans hc
      change _ + (acsLine p (p (.W j)) (p (.W (acsEnd N M a))) ops).count PrimitiveGate.T ≤ _
      unfold acsBudget at hT ⊢
      split_ifs at * <;> omega

theorem acsOutputCount (m : ℕ) :
    (acsLoop (acsWrite idx seed raw work) m).count PrimitiveGate.TOFF = 0 ∧
    (acsLoop (acsWrite idx seed raw work) m).count PrimitiveGate.T ≤ 8*m := by
  induction m with
  | zero => simp [acsLoop]
  | succ j ih =>
    obtain ⟨hO,hT⟩ := ih
    let p := acsPlace idx seed raw work
    obtain ⟨ho,ht⟩ := acsLineCount p (p (.I j)) (p (.W (acsEnd N M a))) (acsWrites N M a j)
    have hc : ((acsWrites N M a j).map acsTermCost).sum = 8 := by
      cases hb : acsBaseBit (N+M) (bIC N M) j <;> simp [acsWrites, hb, acsTermCost]
    rw [hc] at ht
    change (acsWrite idx seed raw work j).count PrimitiveGate.T ≤ 8 at ht
    simp only [acsLoop, Circuit.count_seq, hO, zero_add]
    exact ⟨ho, by omega⟩

theorem decodeS_count :
    (decodeS idx seed raw work hd).count PrimitiveGate.TOFF = 0 ∧
    (decodeS idx seed raw work hd).count PrimitiveGate.T ≤ decodeTS N M a := by
  let E := acsEnd N M a
  let L := descBitsS N M
  have h := acsComputeCount idx seed raw work hd E
  have h' := acsOutputCount idx seed raw work (2*bIC N M+1)
  have hb : acsBudget L a E = computeTS N M a := by
    have h1 : E ≠ 0 := by dsimp [E, acsEnd]; omega
    have h2 : L+1<E := by dsimp [L, E, acsEnd]; omega
    simp only [acsBudget, if_neg h1, if_pos h2]
    dsimp [computeTS, L, E, acsEnd]; omega
  have ht := h.2
  change _ ≤ acsBudget L a E at ht
  rw [hb] at ht
  have hk := (acsWidth N M).1
  obtain ⟨hwo,hwt⟩ := h'
  change (acsLoop (acsStep idx seed raw work hd) (acsEnd N M a)).count PrimitiveGate.T ≤ _ at ht
  have hco := h.1
  dsimp only [E] at hco
  simp only [decodeS, Circuit.count_seq,
    Circuit.count_inverse_of_ne PrimitiveGate.T (by simp) (by simp),
    Circuit.count_inverse_of_ne PrimitiveGate.TOFF (by simp) (by simp), hco, hwo, zero_add,
    true_and, decodeTS]
  omega
end Decoder

end QC14.AliasCircuitS
