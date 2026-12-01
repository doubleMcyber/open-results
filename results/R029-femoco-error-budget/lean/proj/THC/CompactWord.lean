/-
Copyright 2026 QC14 contributors. Licensed under the Apache License, Version 2.0.
-/
module

public import THC.AliasCircuitS
public import Mathlib.Order.Preorder.Finite

/-! P4.9a skeleton (lead, from Codex cx_p48f CompactWord.lean with every proof replaced by sorry).
FROZEN on lead approval: every `def` body and the statements of `dcTable_zero`, `dcZeroOut`,
`rowWordC_spec`. Other theorem statements are draft helpers the worker may change.
Original draft note: compact spatial record.
The specification uses the existing sorted equivalence. The circuit can therefore
prove the triangular arithmetic independently of real-valued coefficient signs. -/
@[expose] public section

namespace QC14.CompactWord

open QuantumComputation QuantumComputation.Specs QC14.WeightsC QC14.PairBlock
open QC14.PairPrep QC14.SpatialAlias QC14.AliasCircuitS

def dcTri (j : ℕ) := j*(j+1)/2

theorem dcTri_succ (j : ℕ) : dcTri (j+1) = dcTri j + (j+1) := by
  unfold dcTri
  rw [show (j+1)*(j+1+1) = j*(j+1) + (j+1)*2 by ring, Nat.add_mul_div_right _ _ (by decide)]

theorem dcTri_mono : StrictMono dcTri := strictMono_nat_of_lt_succ fun j ↦ by
  rw [dcTri_succ]
  omega

def dcRank {N M : ℕ} : Label N M → ℕ
  | .inl i => i.val
  | .inr p => N + dcTri p.val.2.val + p.val.1.val

theorem dcRank_lt {N M : ℕ} (l : Label N M) : dcRank l < dC N M := by
  rcases l with i | ⟨⟨i,j⟩, hij⟩
  · change i.val < N + dcTri M
    have := i.isLt
    omega
  · change N + dcTri j.val + i.val < N + dcTri M
    change i.val ≤ j.val at hij
    have h := dcTri_mono.monotone (show j.val+1 ≤ M from j.isLt)
    rw [dcTri_succ] at h
    omega

/-- Proof by uniqueness of the increasing self-map of Fin d. -/
theorem dcAddress {N M : ℕ} (l : Label N M) : ((address N M) l).val = dcRank l := by
  let pk : {p : Fin M × Fin M // p.1 ≤ p.2} ↪ Fin (M*M) :=
    (Function.Embedding.subtype _).trans
      ((Equiv.prodComm (Fin M) (Fin M)).trans finProdFinEquiv).toEmbedding
  let key : Label N M ↪ Fin (N+M*M) :=
    ((Function.Embedding.refl (Fin N)).sumMap pk).trans finSumFinEquiv.toEmbedding
  let inst : LinearOrder (Label N M) := LinearOrder.lift' key key.injective
  let e := @Fintype.orderIsoFinOfCardEq (Label N M) inst _ _ (card_label N M)
  have haddr : address N M l = e.toEquiv.symm l := rfl
  have hk1 : ∀ i : Fin N, (key (.inl i)).val = i.val := fun _ ↦ rfl
  have hk2 : ∀ (i j : Fin M) (h : i ≤ j), (key (.inr ⟨(i,j), h⟩)).val = N + (i.val + M*j.val) :=
    fun _ _ _ ↦ rfl
  let r (x : Label N M) : Fin (dC N M) := ⟨dcRank x, dcRank_lt x⟩
  have hm : ∀ x y : Label N M, (key x).val < (key y).val → r x < r y := by
    rintro (i | ⟨⟨i,j⟩, hij⟩) (u | ⟨⟨u,v⟩, huv⟩) hab
    · rw [hk1, hk1] at hab
      exact hab
    · rw [hk1, hk2] at hab
      change i.val < N + dcTri v.val + u.val
      have := i.isLt
      omega
    · rw [hk2, hk1] at hab
      have := u.isLt
      omega
    · rw [hk2, hk2] at hab
      change N + dcTri j.val + i.val < N + dcTri v.val + u.val
      change i.val ≤ j.val at hij
      change u.val ≤ v.val at huv
      by_cases small : j.val < v.val
      · have h := dcTri_mono.monotone (show j.val+1 ≤ v.val from small)
        rw [dcTri_succ] at h
        omega
      · by_cases eqcol : j.val = v.val
        · rw [eqcol] at hab ⊢
          omega
        · have ht := Nat.mul_le_mul_left M (show v.val+1 ≤ j.val by omega)
          rw [Nat.mul_succ] at ht
          have := u.isLt
          omega
  have hcomp : StrictMono (fun i ↦ r (e.toEquiv i)) := by
    intro i j hij
    apply hm
    have h1 : (key (e.toEquiv i)).val ≤ (key (e.toEquiv j)).val := e.map_rel_iff'.mpr hij.le
    have h2 : e.toEquiv i ≠ e.toEquiv j := fun h ↦ hij.ne (e.toEquiv.injective h)
    have h3 : (key (e.toEquiv i)).val ≠ (key (e.toEquiv j)).val :=
      fun h ↦ h2 (key.injective (Fin.ext h))
    omega
  have hid : r (e.toEquiv (e.toEquiv.symm l)) = e.toEquiv.symm l := hcomp.apply_eq
  rw [Equiv.apply_symm_apply] at hid
  rw [haddr]
  exact (congrArg Fin.val hid).symm

def dcSlotWidth (N M : ℕ) := Nat.clog 2 (dC N M + 1)
def wordBitsC (N M a : ℕ) := dcSlotWidth N M + 2 + a

open Classical in
noncomputable def dcSign {N M : ℕ} (thc : THCFactorization N M) (D : CData N M) :
    Option (Label N M) → Bool
  | none => false
  | some (.inl i) => decide (0 ≤ D.t i)
  | some (.inr p) => decide (thc.zeta p.val.1 p.val.2 < 0)

/-- Old-format descriptor with an external sign. An absent row ignores the sign. -/
def dcDesc {N M : ℕ} (z : Bool) : Option (Label N M) → ℕ
  | none => 0
  | some (.inl i) =>
      acsEncode (highBitsS N M) (N+M) i.val (N+M) z true false false
  | some (.inr p) =>
      let i := p.val.1
      let j := p.val.2
      acsEncode (highBitsS N M) (N+M) (N+i.val) (N+j.val) z
        (decide (i ≠ j)) (decide (i ≠ j)) (decide (i = j))

theorem dcDesc_sign {N M : ℕ} (thc : THCFactorization N M) (D : CData N M)
    (l : Option (Label N M)) : dcDesc (dcSign thc D l) l = descS thc D l := by
  rcases l with _ | (i | p) <;> rfl

theorem dcDesc_lt {N M : ℕ} [NeZero N] (z : Bool) (l : Option (Label N M)) :
    dcDesc z l < 2^descBitsS N M := by
  have hJ := (acsWidth N M).2
  rcases l with _ | (i | q)
  · exact Nat.two_pow_pos _
  · exact acsEncodeLt hJ (by have := i.isLt; omega) hJ _ _ _ _
  · have hi := q.val.1.isLt
    have hj := q.val.2.isLt
    exact acsEncodeLt hJ (by omega) (by omega) _ _ _ _

def dcPack (t d alt : ℕ) (priSign altSign : Bool) (k : ℕ) : ℕ :=
  Nat.xor d alt + 2^t * (bnS altSign + 2*bnS (xor priSign altSign) + 4*k)

open Classical in
noncomputable def rowWordC {N M : ℕ} (thc : THCFactorization N M) (D : CData N M)
    (a : ℕ) (x : Fin (2 ^ slotBitsS N M)) : ℕ :=
  let d := dC N M
  if 0 < lamRepC thc D.t ∧ x.val < d then
    let e := AliasPort.aliasTable (2^a) d (tableMass D) x.val
    let alt := if e.1 < 2^a then min e.2 d else x.val
    let k := if e.1 < 2^a then e.1 else 0
    dcPack (dcSlotWidth N M) d alt (dcSign thc D (labelAt N M x.val))
      (dcSign thc D (labelAt N M alt)) k
  else 0

noncomputable def tableC {N M : ℕ} (thc : THCFactorization N M) (D : CData N M)
    (a : ℕ) (x : Fin (2 ^ slotBitsS N M)) : BitAssignment (wordBitsC N M a) :=
  fun j ↦ AliasCircuit.bitN (rowWordC thc D a x) j.val

theorem dcTable_zero {N M : ℕ} (thc : THCFactorization N M) (D : CData N M) (a : ℕ)
    (x : Fin (2 ^ slotBitsS N M)) (hx : dC N M ≤ x.val) : tableC thc D a x = 0 := by
  have hn : ¬ (0 < lamRepC thc D.t ∧ x.val < dC N M) := fun h ↦ (not_lt.mpr hx) h.2
  funext j
  simp [tableC, rowWordC, hn, AliasCircuit.bitN]

def dcAlt (t d w : ℕ) := Nat.xor d (w % 2^t)
def dcAltSign (t w : ℕ) := decide (w / 2^t % 2 = 1)
def dcPriSign (t w : ℕ) := xor (dcAltSign t w) (decide (w / 2^t / 2 % 2 = 1))
def dcKeep (t a w : ℕ) := w / 2^t / 4 % 2^a

/-- Canonical comparison word. It depends on the primary address from the seed. -/
def dcExpand (N M a w σ : ℕ) : ℕ :=
  let t := dcSlotWidth N M
  let x := (slotS N M σ).val
  let p := dcDesc (dcPriSign t w) (labelAt N M x)
  let b := dcDesc (dcAltSign t w) (labelAt N M (dcAlt t (dC N M) w))
  acsPack3 (descBitsS N M) b (Nat.xor p b) (dcKeep t a w)

def outNatC (N M a w σ : ℕ) := outNatS N M a (dcExpand N M a w σ) σ

/-- On arbitrary compact words, expand only the chosen descriptor before emitting. -/
theorem dcOut_emit (N M a w σ : ℕ) [NeZero N] :
    let t := dcSlotWidth N M
    let u := σ / 2^(2+slotBitsS N M)
    let b := dcAlt t (dC N M) w
    let c := u % 2^a < dcKeep t a w
    let slot := if c then (slotS N M σ).val else b
    let sign := if c then dcPriSign t w else dcAltSign t w
    outNatC N M a w σ = acsEmit N M (dcDesc sign (labelAt N M slot))
      (σ.testBit 1) (σ.testBit 0) (decide (u < 2^a)) := by
  dsimp only
  have hp := dcDesc_lt (dcPriSign (dcSlotWidth N M) w) (labelAt N M (slotS N M σ).val)
  have hb := dcDesc_lt (dcAltSign (dcSlotWidth N M) w)
    (labelAt N M (dcAlt (dcSlotWidth N M) (dC N M) w))
  have hk : dcKeep (dcSlotWidth N M) a w < 2^a := Nat.mod_lt _ (Nat.two_pow_pos _)
  rw [outNatC, acsOut, dcExpand, acsChosenPack hp hb hk]
  by_cases hc : σ / 2^(2+slotBitsS N M) % 2^a < dcKeep (dcSlotWidth N M) a w
  · simp only [hc, if_true]
  · simp only [hc, if_false]

theorem dcClamp (N M u : ℕ) : labelAt N M (min u (dC N M)) = labelAt N M u := by
  by_cases hu : u < dC N M
  · rw [min_eq_left hu.le]
  · simp [min_eq_right (Nat.le_of_not_lt hu), labelAt, hu]

theorem dcSlotFits (N M : ℕ) : dC N M < 2^dcSlotWidth N M :=
  Nat.lt_of_succ_le (Nat.le_pow_clog (by decide : 1 < 2) _)

theorem dcUnpack {t d b a k : ℕ} (hd : d < 2^t) (hb : b < 2^t) (hk : k < 2^a)
    (p z : Bool) :
    let w := dcPack t d b p z k
    w < 2^(t+2+a) ∧ dcAlt t d w = b ∧ dcPriSign t w = p ∧
      dcAltSign t w = z ∧ dcKeep t a w = k := by
  have hlo := Nat.xor_lt_two_pow hd hb
  let hi := bnS z + 2*bnS (xor p z) + 4*k
  let w := dcPack t d b p z k
  have hp := Nat.two_pow_pos t
  have hw : w = (d ^^^ b) + 2^t * hi := rfl
  have hmod : w % 2^t = (d ^^^ b) := by rw [hw, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlo]
  have hdiv : w / 2^t = hi := by
    rw [hw, Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt hlo, zero_add]
  have hhi : hi < 4*2^a := by cases p <;> cases z <;> simp [hi, bnS] <;> omega
  have hbound : w < 2^(t+2+a) := by
    have hh := (Nat.div_lt_iff_lt_mul hp).mp (hdiv.trans_lt hhi)
    convert hh using 1 <;> simp only [pow_add] <;> ring
  have b0 : decide (hi % 2 = 1) = z := by
    cases p <;> cases z <;> simp [hi, bnS] <;> omega
  have b1 : decide (hi / 2 % 2 = 1) = xor p z := by
    cases p <;> cases z <;> simp [hi, bnS] <;> omega
  refine ⟨hbound, ?_, ?_, ?_, ?_⟩
  · change d ^^^ (w % 2^t) = b
    rw [hmod, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
  · change xor (decide (w / 2^t % 2 = 1)) (decide (w / 2^t / 2 % 2 = 1)) = p
    rw [hdiv, b0, b1]
    cases p <;> cases z <;> rfl
  · change decide (w / 2^t % 2 = 1) = z
    simpa only [hdiv] using b0
  · change w / 2^t / 4 % 2^a = k
    rw [hdiv]
    have e : hi / 4 = k := by cases p <;> cases z <;> simp [hi, bnS] <;> omega
    rw [e, Nat.mod_eq_of_lt hk]

theorem dcZeroOut (N M a σ : ℕ) [NeZero N] :
    outNatC N M a 0 σ = outNatS N M a 0 σ := by
  rw [dcOut_emit, acsOut]
  simp [dcKeep, dcAlt, dcDesc, labelAt, acsChosen]

theorem rowWordC_spec {N M : ℕ} [NeZero N] (thc : THCFactorization N M)
    (D : CData N M) (a : ℕ) (σ : Fin (2 ^ gP N M a)) :
    rowWordC thc D a (slotS N M σ.val) < 2 ^ wordBitsC N M a ∧
    outNatC N M a (rowWordC thc D a (slotS N M σ.val)) σ.val = (spatialF thc D a σ).val := by
  classical
  let x := slotS N M σ.val
  let d := dC N M
  let t := dcSlotWidth N M
  let e := AliasPort.aliasTable (2^a) d (tableMass D) x.val
  let l := labelAt N M x.val
  have old := (rowWordS_spec thc D a σ).2
  by_cases live : 0 < lamRepC thc D.t ∧ x.val < d
  · let b := if e.1 < 2^a then min e.2 d else x.val
    let k := if e.1 < 2^a then e.1 else 0
    let w := dcPack t d b (dcSign thc D l) (dcSign thc D (labelAt N M b)) k
    have hrow : rowWordC thc D a x = w := if_pos live
    have hb : b ≤ d := by dsimp [b]; split <;> first | exact min_le_right _ _ | exact live.2.le
    have hk : k < 2^a := by dsimp [k]; split <;> first | assumption | exact Nat.two_pow_pos _
    obtain ⟨bound, ha, hp, hz, hkeep⟩ :=
      dcUnpack (dcSlotFits N M) (hb.trans_lt (dcSlotFits N M)) hk
        (dcSign thc D l) (dcSign thc D (labelAt N M b))
    change rowWordC thc D a x < _ ∧ outNatC N M a (rowWordC thc D a x) σ.val = _
    rw [hrow]
    refine ⟨bound, Eq.trans ?_ old⟩
    apply congrArg (fun v ↦ outNatS N M a v σ.val)
    change acsPack3 _ (dcDesc (dcAltSign t w) (labelAt N M (dcAlt t d w)))
      (Nat.xor (dcDesc (dcPriSign t w) l) (dcDesc (dcAltSign t w) (labelAt N M (dcAlt t d w))))
      (dcKeep t a w) = rowWordS thc D a x
    rw [ha, hp, hz, hkeep, dcDesc_sign, dcDesc_sign]
    change _ = (if 0 < lamRepC thc D.t ∧ x.val < d then _ else 0)
    rw [if_pos live]
    change _ = (if e.1 < 2^a then descS thc D (labelAt N M e.2) else descS thc D l) +
      2^descBitsS N M * Nat.xor (descS thc D l)
        (if e.1 < 2^a then descS thc D (labelAt N M e.2) else descS thc D l) +
      (2^descBitsS N M)^2 * (if e.1 < 2^a then e.1 else 0)
    by_cases he : e.1 < 2^a <;> simp [acsPack3, b, k, he, d, dcClamp, l]
  · have hc : rowWordC thc D a x = 0 := if_neg live
    have hs : rowWordS thc D a x = 0 := if_neg live
    change rowWordC thc D a x < _ ∧ outNatC N M a (rowWordC thc D a x) σ.val = _
    rw [hc]
    change outNatS N M a (rowWordS thc D a x) σ.val = _ at old
    rw [hs] at old
    exact ⟨Nat.two_pow_pos _, (dcZeroOut N M a σ.val).trans old⟩

end QC14.CompactWord
