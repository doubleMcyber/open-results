/-
Copyright 2026 QC14 contributors. Licensed under the Apache License, Version 2.0.
-/
module

public import QuantumSolutions.BlockEncoding.PreparePauliLCU
public import QuantumSolutions.Arithmetic.ControlledAddConstant

/-!
# Unitary unary-iteration lookup (QC14, E1.2)

A drop-in replacement for the SelectPauli lookup `W.full (fun j ↦ (false, xrow (tab j)))` used twice in
`THC/AliasCircuit.lean` (`notes/PHASE3.md`, section 4, row E1.2). Same wires (`SelectPauliImpl.Wires s N' n`:
address wires `xw`, `s + 1` clean ancilla wires `aw`, target wires `sw`), same action on a basis ket with
clean ancillas, but `8·2^s` T instead of `8·s·2^s`.

Construction (Babbush et al. 2018, unary iteration; the owner's `TableLookup.lean` `lookupSteps` is the
classical-step version with measured uncomputation, not usable here because the lane's circuits are
unitary). Recursion on the number of address bits `m`, with an optional control wire `c`:

- `m = 0`: XOR the table word into the targets (`CNOT c → sw q` for every set bit, or `X` without control);
- `m + 1`: on work wire `w = aw _`, compute `w ⊕= c ∧ ¬x₀` (`X x₀; AND4T c x₀ w; X x₀`, or `X x₀; CNOT x₀ w; X x₀`
  without control), recurse on the remaining address bits with control `w` over the even entries, flip
  `w ⊕= c` (`CNOT c w`, or `X w`), recurse over the odd entries, then uncompute `w ⊕= c ∧ x₀`
  (`AND4T⁻¹`, or `CNOT x₀ w`).

Every `AND4T` acts on a clean target, and every `AND4T⁻¹` on a target equal to the AND of its controls, so
both act as their classical maps on basis kets without phase (`ket_AND4T_eq_smul`, `cleanAndPhase`). The
top level is uncontrolled, so the count is `8·(2^s − 2) ≤ 8·2^s` T for `s ≥ 1`, and `0` for `s = 0`.

`xw i` carries bit `i` of the address (`bitsZ s x.val i`, bit 0 least significant), as in `lookup_ket` of
`THC/AliasCircuit.lean`. The worker defines `ulookup`; the statements below are fixed.
-/

@[expose] public section

namespace QC14.UnaryLookup
open QuantumComputation QuantumComputation.Specs Matrix
open QuantumComputation.Specs.ArcsinImpl
open QuantumComputation.Specs.SelectPauliImpl (Wires bitsZ)

variable {n : ℕ}

/-- The table word `a` placed on the target wires of `W`. -/
noncomputable def tabAdd {s N' : ℕ} (W : Wires s N' n) (a : Fin N' → ZMod 2) : BitAssignment n :=
  ∑ q : Fin N', Pi.single (W.sw q) (a q)

/-- The table word `a` placed on the target wires `sw`. -/
noncomputable def ulTab {N' : ℕ} (sw : Fin N' → Wire n) (a : Fin N' → ZMod 2) : BitAssignment n :=
  ∑ q : Fin N', Pi.single (sw q) (a q)

theorem ulTab_apply_of_ne {N' : ℕ} (sw : Fin N' → Wire n) (a : Fin N' → ZMod 2) (y : Wire n)
    (h : ∀ q, y ≠ sw q) : ulTab sw a y = 0 := by
  unfold ulTab
  rw [Finset.sum_apply]
  exact Finset.sum_eq_zero fun q _ ↦ by simp [Pi.single_apply, h q]

theorem ulTab_eq_list {N' : ℕ} (sw : Fin N' → Wire n) (a : Fin N' → ZMod 2) :
    ulTab sw a = ((List.finRange N').map fun q ↦ Pi.single (sw q) (a q)).sum := by
  unfold ulTab
  exact Fin.sum_univ_def _

/-- Support of a bit-assignment delta inside the target wires. -/
def UlSupp {N' : ℕ} (sw : Fin N' → Wire n) (δ : BitAssignment n) : Prop :=
  ∀ y, (∀ q, y ≠ sw q) → δ y = 0

theorem UlSupp.smul {N' : ℕ} {sw : Fin N' → Wire n} {δ : BitAssignment n} (a : ZMod 2)
    (h : UlSupp sw δ) : UlSupp sw (a • δ) := fun y hy ↦ by simp [h y hy]

theorem UlSupp.add {N' : ℕ} {sw : Fin N' → Wire n} {δ₁ δ₂ : BitAssignment n}
    (h₁ : UlSupp sw δ₁) (h₂ : UlSupp sw δ₂) : UlSupp sw (δ₁ + δ₂) :=
  fun y hy ↦ by simp [h₁ y hy, h₂ y hy]

theorem ulSupp_tab {N' : ℕ} (sw : Fin N' → Wire n) (a : Fin N' → ZMod 2) :
    UlSupp sw (ulTab sw a) := fun y hy ↦ ulTab_apply_of_ne sw a y hy

/-- Value of the optional control (`1` when absent). -/
def ulCv : Option (Wire n) → BitAssignment n → ZMod 2
  | none, _ => 1
  | some c, β => β c

theorem ulCv_add (c : Option (Wire n)) (β δ : BitAssignment n)
    (h : ∀ c', c = some c' → δ c' = 0) : ulCv c (β + δ) = ulCv c β := by
  cases c with
  | none => rfl
  | some c' => simp [ulCv, h c' rfl]

theorem ulCv_update (c : Option (Wire n)) (β : BitAssignment n) (t : Wire n) (v : ZMod 2)
    (h : ∀ c', c = some c' → c' ≠ t) : ulCv c (Function.update β t v) = ulCv c β := by
  cases c with
  | none => rfl
  | some c' => simp [ulCv, Function.update_of_ne (h c' rfl)]

theorem ulUpd_add (β δ : BitAssignment n) (t : Wire n) (v : ZMod 2) (h : δ t = 0) :
    Function.update (β + δ) t v = Function.update β t v + δ := by
  ext y
  by_cases hy : y = t
  · subst hy; simp [h]
  · simp [Function.update_of_ne hy]

theorem ulUpd_single (β : BitAssignment n) (t : Wire n) (k : ZMod 2) :
    Function.update β t (β t + k) = β + Pi.single t k := by
  ext y
  by_cases hy : y = t
  · subst hy; simp
  · simp [Function.update_of_ne hy, Pi.single_apply, hy]

theorem ul_smul_single (v a : ZMod 2) (t : Wire n) :
    v • (Pi.single t a : BitAssignment n) = Pi.single t (v * a) := by
  ext y
  by_cases hy : y = t
  · subst hy; simp
  · simp [Pi.single_apply, hy]

theorem ul_add_one_one (b : ZMod 2) : b + 1 + 1 = b := by revert b; decide

theorem ulId_ket (β : BitAssignment n) :
    (Circuit.identity : Circuit n).eval.1 *ᵥ ket β = ket β := by
  rw [Circuit.eval_identity]; exact Matrix.one_mulVec _

theorem ul_inv_ket (c : Circuit n) (β β' : BitAssignment n)
    (h : c.eval.1 *ᵥ ket β = ket β') : c.inverse.eval.1 *ᵥ ket β' = ket β := by
  have hinv : c.inverse.eval.1 * c.eval.1 = 1 := by
    rw [Circuit.eval_inverse]
    exact congrArg Subtype.val (inv_mul_cancel c.eval)
  rw [← h, Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec]

theorem ulAnd_inv_ket {k : ℕ} (c₁ c₂ t : Wire k) (h₁₂ : c₁ ≠ c₂) (h₁t : c₁ ≠ t)
    (h₂t : c₂ ≠ t) (β : BitAssignment k) (ht : β t = β c₁ * β c₂) :
    (AND4T c₁ c₂ t h₁₂ h₁t h₂t).inverse.eval.1 *ᵥ ket β = ket (Function.update β t 0) := by
  have h := ket_AND4T_eq_smul c₁ c₂ t h₁₂ h₁t h₂t (Function.update β t 0)
  rw [Function.update_of_ne h₁t, Function.update_of_ne h₂t, Function.update_self,
    Function.update_idem, zero_add, ← ht, Function.update_eq_self] at h
  have h1 : cleanAndPhase (β c₁) (β c₂) 0 = 1 := by simp [cleanAndPhase]
  rw [h1, one_smul] at h
  exact ul_inv_ket _ _ _ h

theorem ulE_cond (c : Option (Wire n)) (β δ : BitAssignment n) (x₀ w : Wire n) (hxw : x₀ ≠ w)
    (hδw : δ w = 0) (hδx : δ x₀ = 0) (hδc : ∀ c', c = some c' → δ c' = 0)
    (hcw : ∀ c', c = some c' → c' ≠ w) :
    (Function.update β w (ulCv c β * β x₀) + δ) w =
      ulCv c (Function.update β w (ulCv c β * β x₀) + δ) *
        (Function.update β w (ulCv c β * β x₀) + δ) x₀ := by
  rw [ulCv_add c _ _ hδc, ulCv_update c β _ _ hcw, Pi.add_apply, Pi.add_apply,
    Function.update_self, hδw, Function.update_of_ne hxw, hδx]
  simp

/-! ### Leaf: XOR the table word into the targets -/

/-- `sw q ⊕= c ∧ a` (as a gate: nothing for `a = 0`, `X` without control, `CNOT` with). -/
def ulXor {N' : ℕ} (c : Option (Wire n)) (sw : Fin N' → Wire n) (q : Fin N') (a : ZMod 2) :
    Circuit n :=
  if a = 0 then Circuit.identity else
  match c with
  | none => Circuit.X (sw q)
  | some c => if h : c ≠ sw q then Circuit.CNOT c (sw q) h else Circuit.identity

theorem ulXor_ket {N' : ℕ} (c : Option (Wire n)) (sw : Fin N' → Wire n) (q : Fin N') (a : ZMod 2)
    (hc : ∀ c', c = some c' → c' ≠ sw q) (β : BitAssignment n) :
    (ulXor c sw q a).eval.1 *ᵥ ket β = ket (β + ulCv c β • Pi.single (sw q) a) := by
  by_cases ha : a = 0
  · subst ha
    have e : ulXor c sw q 0 = Circuit.identity := by simp [ulXor]
    rw [e, ulId_ket]; simp
  · have ha1 : a = 1 := (bit_cases a).resolve_left ha
    subst ha1
    cases c with
    | none =>
      rw [ulXor, if_neg ha]
      rw [ket_X, ulUpd_single]
      simp [ulCv]
    | some c' =>
      have h := hc c' rfl
      rw [ulXor, if_neg ha]
      rw [dif_pos h, ket_CNOT, ulUpd_single, ul_smul_single]
      simp [ulCv]

def ulLeaf {N' : ℕ} (c : Option (Wire n)) (sw : Fin N' → Wire n) (T : Fin N' → ZMod 2) :
    List (Fin N') → Circuit n
  | [] => Circuit.identity
  | q :: l => (ulXor c sw q (T q)).seq (ulLeaf c sw T l)

theorem ulLeaf_ket {N' : ℕ} (c : Option (Wire n)) (sw : Fin N' → Wire n) (T : Fin N' → ZMod 2)
    (hc : ∀ q c', c = some c' → c' ≠ sw q) (l : List (Fin N')) (β : BitAssignment n) :
    (ulLeaf c sw T l).eval.1 *ᵥ ket β =
      ket (β + ulCv c β • (l.map fun q ↦ (Pi.single (sw q) (T q) : BitAssignment n)).sum) := by
  induction l generalizing β with
  | nil => rw [ulLeaf, ulId_ket]; simp
  | cons q l ih =>
    have hv := ulCv_add c β (ulCv c β • Pi.single (sw q) (T q)) (fun c' h ↦ by
      simp [Pi.single_apply, hc q c' h])
    rw [ulLeaf, eval_seq_mulVec, ulXor_ket c sw q _ (hc q) β, ih, hv]
    simp [smul_add, add_assoc]

theorem ulLeaf_count {N' : ℕ} (c : Option (Wire n)) (sw : Fin N' → Wire n) (T : Fin N' → ZMod 2)
    (l : List (Fin N')) :
    (ulLeaf c sw T l).count PrimitiveGate.TOFF = 0 ∧ (ulLeaf c sw T l).count PrimitiveGate.T = 0 := by
  induction l with
  | nil => simp [ulLeaf, Circuit.count_identity]
  | cons q l ih =>
    have h : (ulXor c sw q (T q)).count PrimitiveGate.TOFF = 0 ∧
        (ulXor c sw q (T q)).count PrimitiveGate.T = 0 := by
      unfold ulXor
      split_ifs with h1
      · simp [Circuit.count_identity]
      · cases c with
        | none => exact ⟨rfl, rfl⟩
        | some c' =>
          dsimp only
          split_ifs
          · exact ⟨rfl, rfl⟩
          · simp [Circuit.count_identity]
    simp only [ulLeaf, Circuit.count_seq]
    exact ⟨by omega, by omega⟩

/-! ### The three gate blocks of one level -/

/-- `w ⊕= c ∧ ¬x₀`, with `x₀` restored. -/
def ulCompute (c : Option (Wire n)) (x₀ w : Wire n) : Circuit n :=
  match c with
  | none =>
    if h : x₀ ≠ w then (Circuit.X x₀).seq ((Circuit.CNOT x₀ w h).seq (Circuit.X x₀))
    else Circuit.identity
  | some c =>
    if h : c ≠ x₀ ∧ c ≠ w ∧ x₀ ≠ w then
      (Circuit.X x₀).seq ((AND4T c x₀ w h.1 h.2.1 h.2.2).seq (Circuit.X x₀))
    else Circuit.identity

theorem ulCompute_ket (c : Option (Wire n)) (x₀ w : Wire n) (hxw : x₀ ≠ w)
    (hc : ∀ c', c = some c' → c' ≠ x₀ ∧ c' ≠ w) (β : BitAssignment n) (hw : β w = 0) :
    (ulCompute c x₀ w).eval.1 *ᵥ ket β =
      ket (Function.update β w (ulCv c β * (β x₀ + 1))) := by
  cases c with
  | none =>
    rw [ulCompute]
    rw [dif_pos hxw, eval_seq_mulVec, eval_seq_mulVec, ket_X, ket_CNOT, ket_X]
    congr 1
    ext y
    by_cases h1 : y = x₀
    · subst h1
      simp [Function.update_apply, hxw, hxw.symm, hw, ulCv, ul_add_one_one]
    · by_cases h2 : y = w
      · subst h2
        simp [Function.update_apply, h1, hxw, hxw.symm, hw, ulCv]
      · simp [Function.update_apply, h1, h2]
  | some c' =>
    obtain ⟨h1, h2⟩ := hc c' rfl
    rw [ulCompute]
    rw [dif_pos ⟨h1, h2, hxw⟩, eval_seq_mulVec, eval_seq_mulVec, ket_X, ket_AND4T_eq_smul]
    have hw' : (Function.update β x₀ (β x₀ + 1)) w = 0 := by
      rw [Function.update_of_ne hxw.symm]; exact hw
    have hph : ∀ a b : ZMod 2, cleanAndPhase a b 0 = 1 := fun a b ↦ by simp [cleanAndPhase]
    rw [hw', hph, one_smul, ket_X]
    congr 1
    ext y
    by_cases h3 : y = x₀
    · subst h3
      simp [Function.update_apply, hxw, hxw.symm, h1, ul_add_one_one, ulCv]
    · by_cases h4 : y = w
      · subst h4
        simp [Function.update_apply, h3, hxw, hxw.symm, h1, h2, ulCv]
      · simp [Function.update_apply, h3, h4]

theorem ulCompute_count (c : Option (Wire n)) (x₀ w : Wire n) :
    (ulCompute c x₀ w).count PrimitiveGate.TOFF = 0 ∧ (ulCompute c x₀ w).count PrimitiveGate.T ≤ 4 := by
  cases c with
  | none =>
    unfold ulCompute
    dsimp only
    split_ifs
    · exact ⟨rfl, by refine le_trans (le_of_eq ?_) (Nat.zero_le 4); rfl⟩
    · simp [Circuit.count_identity]
  | some c' =>
    unfold ulCompute
    dsimp only
    split_ifs with h
    · simp only [Circuit.count_seq]
      exact ⟨by simp [count_TOFF_AND4T], by simp [count_T_AND4T]⟩
    · simp [Circuit.count_identity]

/-- `w ⊕= c`. -/
def ulFlip (c : Option (Wire n)) (w : Wire n) : Circuit n :=
  match c with
  | none => Circuit.X w
  | some c => if h : c ≠ w then Circuit.CNOT c w h else Circuit.identity

theorem ulFlip_ket (c : Option (Wire n)) (w : Wire n) (hc : ∀ c', c = some c' → c' ≠ w)
    (β : BitAssignment n) :
    (ulFlip c w).eval.1 *ᵥ ket β = ket (Function.update β w (β w + ulCv c β)) := by
  cases c with
  | none => rw [ulFlip]; rw [ket_X]; simp [ulCv]
  | some c' =>
    rw [ulFlip]; rw [dif_pos (hc c' rfl), ket_CNOT]; simp [ulCv]

theorem ulFlip_count (c : Option (Wire n)) (w : Wire n) :
    (ulFlip c w).count PrimitiveGate.TOFF = 0 ∧ (ulFlip c w).count PrimitiveGate.T = 0 := by
  cases c with
  | none => exact ⟨rfl, rfl⟩
  | some c' =>
    unfold ulFlip
    dsimp only
    split_ifs
    · exact ⟨rfl, rfl⟩
    · simp [Circuit.count_identity]

/-- `w ⊕= c ∧ x₀`, valid when `w = c ∧ x₀` already (uncompute). -/
def ulUncompute (c : Option (Wire n)) (x₀ w : Wire n) : Circuit n :=
  match c with
  | none => if h : x₀ ≠ w then Circuit.CNOT x₀ w h else Circuit.identity
  | some c =>
    if h : c ≠ x₀ ∧ c ≠ w ∧ x₀ ≠ w then (AND4T c x₀ w h.1 h.2.1 h.2.2).inverse
    else Circuit.identity

theorem ulUncompute_ket (c : Option (Wire n)) (x₀ w : Wire n) (hxw : x₀ ≠ w)
    (hc : ∀ c', c = some c' → c' ≠ x₀ ∧ c' ≠ w) (β : BitAssignment n)
    (h : β w = ulCv c β * β x₀) :
    (ulUncompute c x₀ w).eval.1 *ᵥ ket β = ket (Function.update β w 0) := by
  cases c with
  | none =>
    rw [ulUncompute]
    rw [dif_pos hxw, ket_CNOT]
    have hh : ∀ b : ZMod 2, b + b = 0 := by decide
    have : β w + β x₀ = 0 := by rw [h]; simp only [ulCv, one_mul]; exact hh _
    rw [this]
  | some c' =>
    obtain ⟨h1, h2⟩ := hc c' rfl
    rw [ulUncompute]
    rw [dif_pos ⟨h1, h2, hxw⟩]
    exact ulAnd_inv_ket c' x₀ w h1 h2 hxw β h

theorem ulUncompute_count (c : Option (Wire n)) (x₀ w : Wire n) :
    (ulUncompute c x₀ w).count PrimitiveGate.TOFF = 0 ∧
      (ulUncompute c x₀ w).count PrimitiveGate.T ≤ 4 := by
  cases c with
  | none =>
    unfold ulUncompute
    dsimp only
    split_ifs
    · exact ⟨rfl, by refine le_trans (le_of_eq ?_) (Nat.zero_le 4); rfl⟩
    · simp [Circuit.count_identity]
  | some c' =>
    unfold ulUncompute
    dsimp only
    split_ifs with h
    · have hT : (AND4T c' x₀ w h.1 h.2.1 h.2.2).inverse.count PrimitiveGate.T = 4 := by
        rw [Circuit.count_inverse_of_ne _ (by simp) (by simp)]
        exact count_T_AND4T _ _ _ _ _ _
      have hO : (AND4T c' x₀ w h.1 h.2.1 h.2.2).inverse.count PrimitiveGate.TOFF = 0 := by
        rw [Circuit.count_inverse_of_ne _ (by simp) (by simp)]
        exact count_TOFF_AND4T _ _ _ _ _ _
      exact ⟨hO, hT.le⟩
    · simp [Circuit.count_identity]

/-! ### The recursion -/

/-- Unary iteration over the `m` address wires `xs` (least significant first) with work wires `ws`,
optional control `c`, targets `sw`, and table `T : ℕ → Fin N' → ZMod 2`. -/
def ulk {N' : ℕ} (sw : Fin N' → Wire n) :
    (m : ℕ) → Option (Wire n) → (Fin m → Wire n) → (Fin m → Wire n) →
      (ℕ → Fin N' → ZMod 2) → Circuit n
  | 0, c, _, _, T => ulLeaf c sw (T 0) (List.finRange N')
  | m + 1, c, xs, ws, T =>
      (ulCompute c (xs 0) (ws 0)).seq
        ((ulk sw m (some (ws 0)) (fun i ↦ xs i.succ) (fun i ↦ ws i.succ) (fun j ↦ T (2 * j))).seq
          ((ulFlip c (ws 0)).seq
            ((ulk sw m (some (ws 0)) (fun i ↦ xs i.succ) (fun i ↦ ws i.succ)
                (fun j ↦ T (2 * j + 1))).seq
              (ulUncompute c (xs 0) (ws 0)))))

/-- Wire-distinctness hypotheses of `ulk`. -/
structure UlOK {N' m : ℕ} (sw : Fin N' → Wire n) (c : Option (Wire n)) (xs ws : Fin m → Wire n) :
    Prop where
  xw : ∀ i j, xs i ≠ ws j
  ww : ∀ i j, i ≠ j → ws i ≠ ws j
  sx : ∀ q i, sw q ≠ xs i
  sw' : ∀ q i, sw q ≠ ws i
  cx : ∀ c', c = some c' → ∀ i, c' ≠ xs i
  cw : ∀ c', c = some c' → ∀ i, c' ≠ ws i
  cs : ∀ c', c = some c' → ∀ q, c' ≠ sw q

theorem UlOK.tail {N' m : ℕ} {sw : Fin N' → Wire n} {c : Option (Wire n)} {xs ws : Fin (m + 1) → Wire n}
    (h : UlOK sw c xs ws) :
    UlOK sw (some (ws 0)) (fun i : Fin m ↦ xs i.succ) (fun i : Fin m ↦ ws i.succ) where
  xw i j := h.xw i.succ j.succ
  ww i j hij := h.ww i.succ j.succ (fun e ↦ hij (Fin.succ_injective _ e))
  sx q i := h.sx q i.succ
  sw' q i := h.sw' q i.succ
  cx c' hc' i := by
    obtain rfl := Option.some.inj hc'
    exact (h.xw i.succ 0).symm
  cw c' hc' i := by
    obtain rfl := Option.some.inj hc'
    exact h.ww 0 i.succ (Fin.succ_ne_zero i).symm
  cs c' hc' q := by
    obtain rfl := Option.some.inj hc'
    exact (h.sw' q 0).symm

theorem ulk_ket {N' : ℕ} (sw : Fin N' → Wire n) :
    ∀ (m : ℕ) (c : Option (Wire n)) (xs ws : Fin m → Wire n) (T : ℕ → Fin N' → ZMod 2)
      (_ : UlOK sw c xs ws) (x : ℕ) (_ : x < 2 ^ m) (β : BitAssignment n)
      (_ : ∀ i, β (ws i) = 0) (_ : ∀ i, β (xs i) = bitsZ m x i),
      (ulk sw m c xs ws T).eval.1 *ᵥ ket β = ket (β + ulCv c β • ulTab sw (T x))
  | 0, c, xs, ws, T, hok, x, hx, β, _, _ => by
    have hx1 : x < 1 := by simpa using hx
    have hx0 : x = 0 := by omega
    subst hx0
    rw [ulk, ulLeaf_ket c sw (T 0) (fun q c' h ↦ hok.cs c' h q) (List.finRange N') β,
      ulTab_eq_list]
  | m + 1, c, xs, ws, T, hok, x, hx, β, hw0, hxb => by
    have hxw : xs 0 ≠ ws 0 := hok.xw 0 0
    have hx2 : x / 2 < 2 ^ m := by rw [pow_succ] at hx; omega
    have hb0 : β (xs 0) = ((x % 2 : ℕ) : ZMod 2) := by rw [hxb 0]; simp [bitsZ]
    have hbs : ∀ i : Fin m, bitsZ (m + 1) x i.succ = bitsZ m (x / 2) i := by
      intro i; unfold bitsZ; rw [Fin.val_succ, pow_succ', ← Nat.div_div_eq_div_mul]
    have hxn : ∀ i : Fin m, xs i.succ ≠ ws 0 := fun i ↦ hok.xw i.succ 0
    have hwn : ∀ i : Fin m, ws i.succ ≠ ws 0 := fun i ↦ hok.ww i.succ 0 (Fin.succ_ne_zero i)
    have hcw : ∀ c', c = some c' → c' ≠ ws 0 := fun c' h ↦ hok.cw c' h 0
    -- step A: compute
    rw [ulk, eval_seq_mulVec,
      ulCompute_ket c (xs 0) (ws 0) hxw (fun c' h ↦ ⟨hok.cx c' h 0, hok.cw c' h 0⟩) β (hw0 0),
      eval_seq_mulVec]
    -- step B: even half
    have hB := ulk_ket sw m (some (ws 0)) (fun i ↦ xs i.succ) (fun i ↦ ws i.succ)
      (fun j ↦ T (2 * j)) hok.tail (x / 2) hx2
      (Function.update β (ws 0) (ulCv c β * (β (xs 0) + 1)))
      (fun i ↦ by rw [Function.update_of_ne (hwn i)]; exact hw0 _)
      (fun i ↦ by rw [Function.update_of_ne (hxn i), hxb i.succ, hbs i])
    rw [hB, eval_seq_mulVec]
    -- state after B
    have hd0 : UlSupp sw ((ulCv c β * (β (xs 0) + 1)) • ulTab sw (T (2 * (x / 2)))) :=
      (ulSupp_tab sw _).smul _
    have hd0w : ((ulCv c β * (β (xs 0) + 1)) • ulTab sw (T (2 * (x / 2)))) (ws 0) = 0 :=
      hd0 _ (fun q ↦ (hok.sw' q 0).symm)
    have e0 : ulCv (some (ws 0)) (Function.update β (ws 0) (ulCv c β * (β (xs 0) + 1))) =
        ulCv c β * (β (xs 0) + 1) := by simp [ulCv]
    rw [e0]
    -- step C: flip
    have hc2 : ∀ c', c = some c' →
        ((ulCv c β * (β (xs 0) + 1)) • ulTab sw (T (2 * (x / 2)))) c' = 0 :=
      fun c' h ↦ hd0 _ (fun q ↦ hok.cs c' h q)
    rw [ulFlip_ket c (ws 0) hcw, ulCv_add c _ _ hc2, ulCv_update c β _ _ hcw,
      Pi.add_apply, Function.update_self, hd0w, add_zero,
      ulUpd_add _ _ _ _ hd0w, Function.update_idem]
    have ar : ∀ v b : ZMod 2, v * (b + 1) + v = v * b := by decide
    rw [ar, eval_seq_mulVec]
    -- step D: odd half
    have hB' := ulk_ket sw m (some (ws 0)) (fun i ↦ xs i.succ) (fun i ↦ ws i.succ)
      (fun j ↦ T (2 * j + 1)) hok.tail (x / 2) hx2
      (Function.update β (ws 0) (ulCv c β * β (xs 0)) +
        (ulCv c β * (β (xs 0) + 1)) • ulTab sw (T (2 * (x / 2))))
      (fun i ↦ by
        rw [Pi.add_apply, Function.update_of_ne (hwn i), hw0,
          hd0 _ (fun q ↦ (hok.sw' q i.succ).symm), add_zero])
      (fun i ↦ by
        rw [Pi.add_apply, Function.update_of_ne (hxn i), hxb i.succ, hbs i,
          hd0 _ (fun q ↦ (hok.sx q i.succ).symm), add_zero])
    rw [hB']
    -- state after D
    have hd1 : UlSupp sw ((ulCv c β * (β (xs 0) + 1)) • ulTab sw (T (2 * (x / 2))) +
        (ulCv c β * β (xs 0)) • ulTab sw (T (2 * (x / 2) + 1))) :=
      hd0.add ((ulSupp_tab sw _).smul _)
    have hd1w : ((ulCv c β * (β (xs 0) + 1)) • ulTab sw (T (2 * (x / 2))) +
        (ulCv c β * β (xs 0)) • ulTab sw (T (2 * (x / 2) + 1))) (ws 0) = 0 :=
      hd1 _ (fun q ↦ (hok.sw' q 0).symm)
    have hd1x : ((ulCv c β * (β (xs 0) + 1)) • ulTab sw (T (2 * (x / 2))) +
        (ulCv c β * β (xs 0)) • ulTab sw (T (2 * (x / 2) + 1))) (xs 0) = 0 :=
      hd1 _ (fun q ↦ (hok.sx q 0).symm)
    have hd1c : ∀ c', c = some c' →
        ((ulCv c β * (β (xs 0) + 1)) • ulTab sw (T (2 * (x / 2))) +
        (ulCv c β * β (xs 0)) • ulTab sw (T (2 * (x / 2) + 1))) c' = 0 :=
      fun c' h ↦ hd1 _ (fun q ↦ hok.cs c' h q)
    have e1 : ulCv (some (ws 0)) (Function.update β (ws 0) (ulCv c β * β (xs 0)) +
        (ulCv c β * (β (xs 0) + 1)) • ulTab sw (T (2 * (x / 2)))) = ulCv c β * β (xs 0) := by
      change (Function.update β (ws 0) (ulCv c β * β (xs 0)) +
        (ulCv c β * (β (xs 0) + 1)) • ulTab sw (T (2 * (x / 2)))) (ws 0) = _
      rw [Pi.add_apply, Function.update_self, hd0w, add_zero]
    rw [e1, add_assoc]
    -- step E: uncompute
    have hβ0 : Function.update β (ws 0) 0 = β := by
      have := Function.update_eq_self (ws 0) β
      rwa [hw0 0] at this
    have hcond := ulE_cond c β _ (xs 0) (ws 0) hxw hd1w hd1x hd1c hcw
    rw [ulUncompute_ket c (xs 0) (ws 0) hxw (fun c' h ↦ ⟨hok.cx c' h 0, hok.cw c' h 0⟩) _ hcond,
      ulUpd_add _ _ _ _ hd1w, Function.update_idem, hβ0]
    refine congrArg ket ?_
    have h2 : (1 : ZMod 2) + 1 = 0 := rfl
    rcases Nat.mod_two_eq_zero_or_one x with h | h
    · have hT : T x = T (2 * (x / 2)) := by congr 1; omega
      rw [hb0, h, hT]
      simp
    · have hT : T x = T (2 * (x / 2) + 1) := by congr 1; omega
      rw [hb0, h, hT]
      simp only [Nat.cast_one, h2, mul_zero, zero_smul, zero_add, mul_one]

theorem ulk_count {N' : ℕ} (sw : Fin N' → Wire n) :
    ∀ (m : ℕ) (c : Option (Wire n)) (xs ws : Fin m → Wire n) (T : ℕ → Fin N' → ZMod 2),
      (ulk sw m c xs ws T).count PrimitiveGate.TOFF = 0 ∧
        (ulk sw m c xs ws T).count PrimitiveGate.T + 8 ≤ 8 * 2 ^ m
  | 0, c, xs, ws, T => by
    have h := ulLeaf_count c sw (T 0) (List.finRange N')
    rw [ulk]
    exact ⟨h.1, by rw [h.2]; simp⟩
  | m + 1, c, xs, ws, T => by
    have h1 := ulk_count sw m (some (ws 0)) (fun i ↦ xs i.succ) (fun i ↦ ws i.succ)
      (fun j ↦ T (2 * j))
    have h2 := ulk_count sw m (some (ws 0)) (fun i ↦ xs i.succ) (fun i ↦ ws i.succ)
      (fun j ↦ T (2 * j + 1))
    have hc := ulCompute_count c (xs 0) (ws 0)
    have hf := ulFlip_count c (ws 0)
    have hu := ulUncompute_count c (xs 0) (ws 0)
    rw [ulk]
    simp only [Circuit.count_seq]
    rw [pow_succ]
    generalize 2 ^ m = P at h1 h2 ⊢
    exact ⟨by omega, by omega⟩

/-- Unary-iteration lookup of `tab` addressed by `W.xw`, work wires among `W.aw`, targets `W.sw`. -/
def ulookup {s N' : ℕ} (W : Wires s N' n) (tab : Fin (2 ^ s) → Fin N' → ZMod 2) : Circuit n :=
  ulk W.sw s none W.xw (fun i ↦ W.aw i.succ) (fun j ↦ if h : j < 2 ^ s then tab ⟨j, h⟩ else 0)

theorem ulookup_ok {s N' : ℕ} (W : Wires s N' n) :
    UlOK W.sw none W.xw (fun i : Fin s ↦ W.aw i.succ) where
  xw i j := W.xa i j.succ
  ww i j hij e := hij (Fin.succ_injective _ (W.aw_inj e))
  sx q i := W.sx q i
  sw' q i := W.sa q i.succ
  cx c' h := by simp at h
  cw c' h := by simp at h
  cs c' h := by simp at h

theorem ulookup_ket {s N' : ℕ} (W : Wires s N' n) (tab : Fin (2 ^ s) → Fin N' → ZMod 2)
    (x : Fin (2 ^ s)) (β : BitAssignment n) (hc : ∀ k, β (W.aw k) = 0)
    (hx : ∀ i, β (W.xw i) = bitsZ s x.val i) :
    (ulookup W tab).eval.1 *ᵥ ket β = ket (β + tabAdd W (tab x)) := by
  have h := ulk_ket W.sw s none W.xw (fun i ↦ W.aw i.succ)
    (fun j ↦ if h : j < 2 ^ s then tab ⟨j, h⟩ else 0) (ulookup_ok W) x.val x.2 β
    (fun i ↦ hc _) hx
  have hT : (if h : x.val < 2 ^ s then tab ⟨x.val, h⟩ else (0 : Fin N' → ZMod 2)) = tab x := by
    rw [dif_pos x.2]
  rw [ulookup, h]
  simp only [ulCv, one_smul]
  rw [hT]
  rfl

theorem ulookup_count {s N' : ℕ} (W : Wires s N' n) (tab : Fin (2 ^ s) → Fin N' → ZMod 2) :
    (ulookup W tab).count PrimitiveGate.TOFF = 0 ∧
      (ulookup W tab).count PrimitiveGate.T ≤ 8 * 2 ^ s := by
  have h := ulk_count W.sw s none W.xw (fun i ↦ W.aw i.succ)
    (fun j ↦ if h : j < 2 ^ s then tab ⟨j, h⟩ else 0)
  exact ⟨h.1, by unfold ulookup; omega⟩

end QC14.UnaryLookup
