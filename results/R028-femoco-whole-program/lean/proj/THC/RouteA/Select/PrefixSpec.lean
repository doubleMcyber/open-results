/-
Copyright 2026 Google LLC

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.

Modified 2026 (QC14 route A): new Li prefix decoder modelled on DeepMind lean-discoveries a88de8f, Balanced160Core145.lean.
`ketPredProj`, `ketMapOp` and `SubspaceStepU` are copied verbatim from that file (lines 243, 827, 872).
-/
module

public import THC.RouteA.Engine.XMeasCircuit
public import THC.RouteA.Engine.SelectSwapQROM
public import QuantumComputation.Circuits.Toffoli

/-!
# Generic binary prefix decoder: statements (U7 phase C)

A complete `w`-bit binary prefix tree on address wires `L.addr 0, ..., L.addr (w-1)` (MSB first).
Node `L.node d j` (`d : Fin w`) sits at depth `d + 1` and holds `1` iff the top `d + 1` address
bits read as a number equal `j`. The root split copies `addr 0` and its complement (Clifford); each
deeper split computes `R = P ∧ u` with one temporary AND (4 T) and `P ⊕ R` with CNOTs. The decoder
undoes the CNOTs and erases each AND target by X measurement with a CZ fixup (0 T).
-/

@[expose] public section

namespace QC14.RouteA.Select.Prefix
open QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution
open Operator Matrix QProg
open scoped Matrix ComplexOrder MatrixOrder Circuit.Notation

/-! ## DeepMind subspace-step framework (verbatim copies) -/

/-- Computational-basis diagonal projector onto bit assignments satisfying `S`. -/
noncomputable def ketPredProj {n : ℕ} (S : BitAssignment n → Prop) : Operator (2 ^ n) :=
  open Classical in
  Matrix.diagonal fun g => if S (basisBits n g) then 1 else 0

/-- Operator acting on `ket β` as `f β` when `S β` holds and `0` otherwise. -/
noncomputable def ketMapOp {n : ℕ} (S : BitAssignment n → Prop)
    (f : BitAssignment n → (Fin (2 ^ n) → ℂ)) : Operator (2 ^ n) :=
  open Classical in
  Matrix.of fun i j ↦ if S (basisBits n j) then f (basisBits n j) i else 0

/-- Backward-predicate QHL simulation relation `R₀ᴴ * M' * R₀ = R₁ᴴ * M * R₁`. -/
def SubspaceStepU {Var : Type} [Fintype Var] [DecidableEq Var] {n : ℕ}
    (R₀ R₁ : Operator (2 ^ n)) (d : DynamicCircuit Var n) : Prop :=
  ∀ M : Observable (Fin (2 ^ n)), ∃ M' : Observable (Fin (2 ^ n)),
    wp d.compile (fun _ ↦ M) = (fun _ ↦ M') ∧
    R₀ᴴ * M'.1.1 * R₀ = R₁ᴴ * M.1.1 * R₁

/-! ## Layout, target assignment, valid subspace -/

/-- Wire layout of a complete `w`-bit prefix tree on `n` system wires. `addr i` is address bit `i`
(MSB first, the root splits on `addr 0`); `node d j` is the tree node at depth `d.val + 1` with
prefix value `j`. All `w + 2 ^ (w + 1) - 2` wires are pairwise distinct. -/
structure PrefixLayout (n w : ℕ) where
  addr : Fin w → Wire n
  node : (d : Fin w) → Fin (2 ^ (d.val + 1)) → Wire n
  addr_inj : Function.Injective addr
  node_inj : ∀ (d₁ : Fin w) (j₁ : Fin (2 ^ (d₁.val + 1))) (d₂ : Fin w) (j₂ : Fin (2 ^ (d₂.val + 1))),
    node d₁ j₁ = node d₂ j₂ → d₁ = d₂ ∧ j₁.val = j₂.val
  addr_ne_node : ∀ (i : Fin w) (d : Fin w) (j : Fin (2 ^ (d.val + 1))), addr i ≠ node d j

/-- Node accessor with natural-number indices. -/
abbrev PrefixLayout.nd {n w : ℕ} (L : PrefixLayout n w) (d : ℕ) (hd : d < w) (j : ℕ)
    (hj : j < 2 ^ (d + 1)) : Wire n :=
  L.node ⟨d, hd⟩ ⟨j, hj⟩

/-- Address wires of the layout. -/
def PrefixLayout.addrSet {n w : ℕ} (L : PrefixLayout n w) : Finset (Wire n) :=
  Finset.univ.image L.addr

/-- Tree node wires of the layout. -/
def PrefixLayout.nodeSet {n w : ℕ} (L : PrefixLayout n w) : Finset (Wire n) :=
  Finset.univ.biUnion fun d : Fin w ↦ Finset.univ.image (L.node d)

/-- All wires the prefix encoder and decoder may touch. -/
def PrefixLayout.wires {n w : ℕ} (L : PrefixLayout n w) : Finset (Wire n) :=
  L.addrSet ∪ L.nodeSet

/-- Value of the top `d` address bits of `β` (MSB first); bits past `w` read as `0`. -/
def prefixVal {n w : ℕ} (L : PrefixLayout n w) (β : BitAssignment n) : ℕ → ℕ
  | 0 => 0
  | d + 1 => 2 * prefixVal L β d + (if h : d < w then (β (L.addr ⟨d, h⟩)).val else 0)

/-- Full `w`-bit address value of `β`. -/
def addrVal {n w : ℕ} (L : PrefixLayout n w) (β : BitAssignment n) : ℕ := prefixVal L β w

/-- Target assignment of the prefix encoder: node `(d, j)` is `1` iff the top `d + 1` address bits of
`β` equal `j`, every other node is `0`, and every non-node wire keeps its value. -/
def prefixAssign {n w : ℕ} (L : PrefixLayout n w) (β : BitAssignment n) : BitAssignment n :=
  fun q ↦
    if ∃ d : Fin w, ∃ j : Fin (2 ^ (d.val + 1)), L.node d j = q ∧ prefixVal L β (d.val + 1) = j.val
    then 1
    else if ∃ d : Fin w, ∃ j : Fin (2 ^ (d.val + 1)), L.node d j = q then 0
    else β q

/-- Valid clean input subspace: every tree node wire is `0`. -/
def prefixValid {n w : ℕ} (L : PrefixLayout n w) (β : BitAssignment n) : Prop :=
  ∀ (d : Fin w) (j : Fin (2 ^ (d.val + 1))), β (L.node d j) = 0

/-! ## Circuits -/

/-- Root split (depth 1): `node 0 1 ← addr 0`, `node 0 0 ← ¬ addr 0`. Clifford only. -/
def rootCirc {n w : ℕ} (L : PrefixLayout n w) (hw : 0 < w) : Circuit n :=
  Circuit.CNOT (L.addr ⟨0, hw⟩) (L.nd 0 hw 1 (by norm_num)) (L.addr_ne_node _ _ _) ;;ᶜ
  Circuit.CNOT (L.addr ⟨0, hw⟩) (L.nd 0 hw 0 (by norm_num)) (L.addr_ne_node _ _ _) ;;ᶜ
  Circuit.X (L.nd 0 hw 0 (by norm_num))

/-- Inverse of `rootCirc`. -/
def rootUncirc {n w : ℕ} (L : PrefixLayout n w) (hw : 0 < w) : Circuit n :=
  Circuit.X (L.nd 0 hw 0 (by norm_num)) ;;ᶜ
  Circuit.CNOT (L.addr ⟨0, hw⟩) (L.nd 0 hw 0 (by norm_num)) (L.addr_ne_node _ _ _) ;;ᶜ
  Circuit.CNOT (L.addr ⟨0, hw⟩) (L.nd 0 hw 1 (by norm_num)) (L.addr_ne_node _ _ _)

theorem nd_ne_nd {n w : ℕ} (L : PrefixLayout n w) {d₁ d₂ : ℕ} (h₁ : d₁ < w) (h₂ : d₂ < w)
    {j₁ j₂ : ℕ} (hj₁ : j₁ < 2 ^ (d₁ + 1)) (hj₂ : j₂ < 2 ^ (d₂ + 1)) (h : d₁ ≠ d₂ ∨ j₁ ≠ j₂) :
    L.nd d₁ h₁ j₁ hj₁ ≠ L.nd d₂ h₂ j₂ hj₂ := by
  intro he
  have := L.node_inj _ _ _ _ he
  simp only [Fin.mk.injEq] at this
  omega

theorem child_lt {d j : ℕ} (hj : j < 2 ^ (d + 1)) (b : ℕ) (hb : b < 2) :
    2 * j + b < 2 ^ (d + 1 + 1) := by
  rw [pow_succ]; omega

/-- Split of node `(d, j)` (depth `d + 1`) on `addr (d + 1)`: `R = node (d+1) (2j+1) ← P ∧ u` by one
temporary AND, then `node (d+1) (2j) ← P ⊕ R` by two CNOTs. -/
def splitNode {Var : Type} {n w : ℕ} (L : PrefixLayout n w) (d : ℕ) (hd : d + 1 < w) (j : ℕ)
    (hj : j < 2 ^ (d + 1)) : DynamicCircuit Var n :=
  .seq (.circuit (Circuit.andCompute (L.nd d (by omega) j hj) (L.addr ⟨d + 1, hd⟩)
      (L.nd (d + 1) hd (2 * j + 1) (child_lt hj 1 (by norm_num)))
      (nd_ne_nd L _ _ _ _ (Or.inl (by omega))) (L.addr_ne_node _ _ _)))
    (.circuit
      (Circuit.CNOT (L.nd d (by omega) j hj) (L.nd (d + 1) hd (2 * j) (child_lt hj 0 (by norm_num)))
          (nd_ne_nd L _ _ _ _ (Or.inl (by omega))) ;;ᶜ
        Circuit.CNOT (L.nd (d + 1) hd (2 * j + 1) (child_lt hj 1 (by norm_num)))
          (L.nd (d + 1) hd (2 * j) (child_lt hj 0 (by norm_num)))
          (nd_ne_nd L _ _ _ _ (Or.inr (by omega)))))

/-- Splits of nodes `(d, 0), ..., (d, m - 1)`. -/
def splitLevel {Var : Type} {n w : ℕ} (L : PrefixLayout n w) (d : ℕ) (hd : d + 1 < w) :
    (m : ℕ) → m ≤ 2 ^ (d + 1) → DynamicCircuit Var n
  | 0, _ => .identity
  | m + 1, hm => .seq (splitLevel L d hd m (by omega)) (splitNode L d hd m (by omega))

/-- Encoder for depths `1, ..., R + 1`. -/
def encLevels {Var : Type} {n w : ℕ} (L : PrefixLayout n w) :
    (R : ℕ) → R + 1 ≤ w → DynamicCircuit Var n
  | 0, h => .circuit (rootCirc L (by omega))
  | R + 1, h => .seq (encLevels L R (by omega)) (splitLevel L R h (2 ^ (R + 1)) le_rfl)

/-- Coherent prefix encoder (`4 * (2 ^ w - 2)` T, `0` TOFF). -/
def prefixEncDyn {Var : Type} {n w : ℕ} (_v : Var) (L : PrefixLayout n w) : DynamicCircuit Var n :=
  match w, L with
  | 0, _ => .identity
  | R + 1, L => encLevels L R le_rfl

/-- Erase of node split `(d, j)`: undo `P ⊕ R`, then X-measure `R` with fixup `CZ(P, u)`. -/
def unsplitNode {Var : Type} {n w : ℕ} (v : Var) (L : PrefixLayout n w) (d : ℕ) (hd : d + 1 < w)
    (j : ℕ) (hj : j < 2 ^ (d + 1)) : DynamicCircuit Var n :=
  .seq (.circuit
      (Circuit.CNOT (L.nd (d + 1) hd (2 * j + 1) (child_lt hj 1 (by norm_num)))
          (L.nd (d + 1) hd (2 * j) (child_lt hj 0 (by norm_num)))
          (nd_ne_nd L _ _ _ _ (Or.inr (by omega))) ;;ᶜ
        Circuit.CNOT (L.nd d (by omega) j hj) (L.nd (d + 1) hd (2 * j) (child_lt hj 0 (by norm_num)))
          (nd_ne_nd L _ _ _ _ (Or.inl (by omega)))))
    (XMeasCircuit.xMeasUnloadWireDyn v (L.nd (d + 1) hd (2 * j + 1) (child_lt hj 1 (by norm_num)))
      (.circuit (SelectSwapQROM.czCircuit (L.nd d (by omega) j hj) (L.addr ⟨d + 1, hd⟩)
        (L.addr_ne_node _ _ _).symm)))

/-- Erases of node splits `(d, m - 1), ..., (d, 0)`. -/
def unsplitLevel {Var : Type} {n w : ℕ} (v : Var) (L : PrefixLayout n w) (d : ℕ) (hd : d + 1 < w) :
    (m : ℕ) → m ≤ 2 ^ (d + 1) → DynamicCircuit Var n
  | 0, _ => .identity
  | m + 1, hm => .seq (unsplitNode v L d hd m (by omega)) (unsplitLevel v L d hd m (by omega))

/-- Decoder for depths `R + 1, ..., 1`. -/
def decLevels {Var : Type} {n w : ℕ} (v : Var) (L : PrefixLayout n w) :
    (R : ℕ) → R + 1 ≤ w → DynamicCircuit Var n
  | 0, h => .circuit (rootUncirc L (by omega))
  | R + 1, h => .seq (unsplitLevel v L R h (2 ^ (R + 1)) le_rfl) (decLevels v L R (by omega))

/-- Measurement-based prefix decoder (`0` T, `0` TOFF). -/
def prefixDecDyn {Var : Type} {n w : ℕ} (v : Var) (L : PrefixLayout n w) : DynamicCircuit Var n :=
  match w, L with
  | 0, _ => .identity
  | R + 1, L => decLevels v L R le_rfl

/-! The frozen theorems are proved in `PrefixKet`, `PrefixCirc`, `PrefixCost` and `PrefixErase`
with their statement text unchanged (checked by `stmt_diff.py`). -/

/-! ## Concrete `w = 2` non-vacuity example (8 wires: address 0,1; depth 1 on 2,3; leaves on 4..7) -/

/-- Example layout. -/
def exLayout : PrefixLayout 8 2 where
  addr i := ⟨i.val, by omega⟩
  node d j := ⟨2 ^ (d.val + 1) + j.val, by
    have := j.isLt; have := d.isLt
    interval_cases (d.val) <;> simp_all <;> omega⟩
  addr_inj := by decide
  node_inj := by decide
  addr_ne_node := by decide

/-- Address `a₀ a₁ = 1 0` (value 2), all tree wires clean. -/
def exBeta : BitAssignment 8 := ![1, 0, 0, 0, 0, 0, 0, 0]

theorem exBeta_valid : prefixValid exLayout exBeta := by unfold prefixValid; decide

theorem exBeta_addrVal : addrVal exLayout exBeta = 2 := by decide

/-- `prefixAssign` sets depth-1 node 1 (wire 3) and leaf 2 (wire 6) and nothing else. -/
theorem exBeta_assign : prefixAssign exLayout exBeta = ![1, 0, 0, 1, 0, 0, 1, 0] := by decide

/-- Negative control: leaf 1 (wire 5) is not set. -/
theorem exBeta_assign_ne : prefixAssign exLayout exBeta ≠ ![1, 0, 0, 1, 0, 1, 0, 0] := by decide

end QC14.RouteA.Select.Prefix
