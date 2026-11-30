/-
Copyright 2026 QC14 route A contributors.

Li SELECT router for QC14 route A (unit U7 phase D). Builds on the DeepMind lean-discoveries
framework (a88de8f) through the accepted `THC.RouteA.Engine` and `THC.RouteA.Select` modules.
-/
module

public import THC.RouteA.Select.RouterLayout
public import THC.RouteA.Select.RouterTruthDefs
public import THC.RouteA.Select.RouterCross

/-!
# Li SELECT router: the cross and flag circuit

`19`-term row XORs, `435` cross ANDs, `38` one-body dyad XORs, the base row, six further ANDs and
the Clifford combination, between the two prefix trees, with the reverse-order measured erase.
-/

@[expose] public section

namespace QC14.RouteA.Select.Router
open QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution
open Operator Matrix QProg
open scoped Matrix ComplexOrder MatrixOrder Circuit.Notation
open QC14.RouteA.Select.Prefix

/-! ## The router gate list (after the two prefix encoders) -/

/-- The `19`-term XORs into the `15` row flags. -/
def liRowGates : List (RGate liRouterWidth) :=
  (List.finRange 15).flatMap fun r ↦ (List.finRange 19).map fun c ↦
    .cnot (liXLeaf ⟨19 * r.val + c.val, by omega⟩) (liRowW r)
      (Fin.ne_of_val_ne (by simp only [liXLeaf, liRowW]; omega))

/-- The `435` cross ANDs `row r ∧ [b / 2 = p]`. -/
def liCrossGates : List (RGate liRouterWidth) :=
  (List.finRange 15).flatMap fun r ↦ (List.finRange 29).map fun p ↦
    .tand (liRowW r) (liBLeaf ⟨p.val, by omega⟩) (liGroupW ⟨29 * r.val + p.val + 1, by omega⟩)
      (Fin.ne_of_val_ne (by simp only [liRowW, liBLeaf]; omega))
      (Fin.ne_of_val_ne (by simp only [liRowW, liGroupW]; omega))
      (Fin.ne_of_val_ne (by simp only [liBLeaf, liGroupW]; omega))

/-- The `38` one-body dyad XORs (two CNOTs each). -/
def liDyadGates : List (RGate liRouterWidth) :=
  (List.finRange 38).flatMap fun q ↦
    [.cnot (liXLeaf ⟨285 + 2 * q.val, by omega⟩) (liGroupW ⟨436 + q.val, by omega⟩)
        (Fin.ne_of_val_ne (by simp only [liXLeaf, liGroupW]; omega)),
      .cnot (liXLeaf ⟨286 + 2 * q.val, by omega⟩) (liGroupW ⟨436 + q.val, by omega⟩)
        (Fin.ne_of_val_ne (by simp only [liXLeaf, liGroupW]; omega))]

/-- Base row wire: `1 ⊕ ⊕ (the 473 dyads)`. -/
def liBaseGates : List (RGate liRouterWidth) :=
  .x (liGroupW 0) :: (List.finRange 473).map fun d ↦
    .cnot (liGroupW ⟨d.val + 1, by omega⟩) (liGroupW 0)
      (Fin.ne_of_val_ne (by simp [liGroupW]))

/-- `fragment = ⊕ rows`, `one = ⊕ one-body leaves`. -/
def liClassGates : List (RGate liRouterWidth) :=
  ((List.finRange 15).map fun r ↦
      .cnot (liRowW r) liFragW (Fin.ne_of_val_ne (by
        show 1101 + r.val ≠ 1601; omega))) ++
    (List.finRange 76).map fun k ↦
      .cnot (liXLeaf ⟨285 + k.val, by omega⟩) liOneW (Fin.ne_of_val_ne (by
        show 527 + (285 + k.val) ≠ 1602; omega))

/-- AND (a) and the half bit `sub = (fragment ∧ b₀) ⊕ ⊕ (odd one-body leaves)`. -/
def liSubGates : List (RGate liRouterWidth) :=
  [.tand liFragW (liBW 0) liTSubW (by decide) (by decide) (by decide),
    .cnot liTSubW liSubW (by decide)] ++
    ((List.finRange 76).filter fun k ↦ decide (k.val % 2 = 1)).map fun k ↦
      .cnot (liXLeaf ⟨285 + k.val, by omega⟩) liSubW (Fin.ne_of_val_ne (by
        show 527 + (285 + k.val) ≠ 1596; omega))

/-- AND (b): the conditional spin mux `spin = σin ⊕ (one ∧ (σin ⊕ σout))`. -/
def liSpinGates : List (RGate liRouterWidth) :=
  [.cnot liSigInW liDiffW (by decide), .cnot liSigOutW liDiffW (by decide),
    .tand liOneW liDiffW liTSpinW (by decide) (by decide) (by decide),
    .cnot liSigInW liSpinW (by decide), .cnot liTSpinW liSpinW (by decide)]

/-- AND (c): `validB = [b / 2 < 28] ⊕ ([b / 2 = 28] ∧ ¬ b₀)`. -/
def liValidGates : List (RGate liRouterWidth) :=
  ((List.finRange 28).map fun p ↦
      .cnot (liBLeaf ⟨p.val, by omega⟩) liValidW (Fin.ne_of_val_ne (by
        show 1069 + p.val ≠ 1605; omega))) ++
    [.cnot (liBW 0) liNb0W (by decide), .x liNb0W,
      .tand (liBLeaf 28) liNb0W liTValidW (by decide) (by decide) (by decide),
      .cnot liTValidW liValidW (by decide)]

/-- AND (d): the two-body active bit. -/
def liTbGates : List (RGate liRouterWidth) :=
  [.tand liFragW liValidW liTTbW (by decide) (by decide) (by decide)]

/-- Everything before the compile-time pass mask. -/
def liGatesPre : List (RGate liRouterWidth) :=
  liRowGates ++ liCrossGates ++ liDyadGates ++ liBaseGates ++ liClassGates ++ liSubGates ++
    liSpinGates ++ liValidGates ++ liTbGates

/-- The compile-time pass choice: XOR the one-body leaves of parity `pass` into `passOne`. -/
def liPassMask (pass : Bool) : List (RGate liRouterWidth) :=
  ((List.finRange 76).filter fun k ↦ decide (k.val % 2 = 1) == pass).map fun k ↦
    .cnot (liXLeaf ⟨285 + k.val, by omega⟩) liPassOneW (Fin.ne_of_val_ne (by
      show 527 + (285 + k.val) ≠ 1607; omega))

/-- AND (e): the one-body active bit `passOne ∧ ¬ σin`. -/
def liObGates : List (RGate liRouterWidth) :=
  [.cnot liSigInW liNsiW (by decide), .x liNsiW,
    .tand liPassOneW liNsiW liTObW (by decide) (by decide) (by decide)]

/-- AND (f): the high-angle mask selected by `sub`, for arbitrary table bits `hi`. -/
def liHighGates (hi : Fin 474 → Bool → Bool) : List (RGate liRouterWidth) :=
  (((List.finRange 474).filter fun g ↦ hi g false).map fun g ↦
      .cnot (liGroupW g) liHighW (Fin.ne_of_val_ne (by
        show 1116 + g.val ≠ 1599; omega))) ++
    (((List.finRange 474).filter fun g ↦ hi g false != hi g true).map fun g ↦
      .cnot (liGroupW g) liDeltaW (Fin.ne_of_val_ne (by
        show 1116 + g.val ≠ 1608; omega))) ++
    [.tand liSubW liDeltaW liTHighW (by decide) (by decide) (by decide),
      .cnot liTHighW liHighW (by decide)]

/-- Nonnegative-weight flag for arbitrary sign bits `nn`. -/
def liNonnegGates (nn : Fin 76 → Bool) : List (RGate liRouterWidth) :=
  ((List.finRange 76).filter fun k ↦ nn k).map fun k ↦
    .cnot (liXLeaf ⟨285 + k.val, by omega⟩) liNonnegW (Fin.ne_of_val_ne (by
      show 527 + (285 + k.val) ≠ 1600; omega))

/-- `active = tbAct ⊕ obAct`. -/
def liActiveGates : List (RGate liRouterWidth) :=
  [.cnot liTTbW liActiveW (by decide), .cnot liTObW liActiveW (by decide)]

/-- Everything after the compile-time pass mask. -/
def liGatesSuf : List (RGate liRouterWidth) :=
  liObGates ++ liHighGates liHiTab ++ liNonnegGates liNonnegTab ++ liActiveGates

/-- Router gates on the local wires. -/
def liLocalGates (pass : Bool) : List (RGate liRouterWidth) :=
  liGatesPre ++ liPassMask pass ++ liGatesSuf

/-- Router gates placed by the register `R`. -/
def liRouterGates {W : ℕ} (R : QRegister liRouterWidth W) (pass : Bool) : List (RGate W) :=
  (liLocalGates pass).map (RGate.map R.wires)

/-! ## Circuits -/

/-- Router compute: outer tree, column tree, then the cross, flag and Clifford layers. -/
def liRouterComputeDyn {Var : Type} {W : ℕ} (v : Var) (R : QRegister liRouterWidth W)
    (pass : Bool) : DynamicCircuit Var W :=
  .seq (prefixEncDyn v (liXLayout R))
    (.seq (prefixEncDyn v (liBLayout R)) (rComputeDyn (liRouterGates R pass)))

/-- Matching reverse-order measured erase. -/
def liRouterEraseDyn {Var : Type} {W : ℕ} (v : Var) (R : QRegister liRouterWidth W)
    (pass : Bool) : DynamicCircuit Var W :=
  .seq (rEraseDyn v (liRouterGates R pass))
    (.seq (prefixDecDyn v (liBLayout R)) (prefixDecDyn v (liXLayout R)))

/-- Forward pass (even one-body `k`). -/
def liRouterFwdDyn {Var : Type} {W : ℕ} (v : Var) (R : QRegister liRouterWidth W) :
    DynamicCircuit Var W := liRouterComputeDyn v R false

/-- Backward pass (odd one-body `k`). -/
def liRouterBwdDyn {Var : Type} {W : ℕ} (v : Var) (R : QRegister liRouterWidth W) :
    DynamicCircuit Var W := liRouterComputeDyn v R true

/-- Basis assignment after the compute circuit. -/
def liRouterAssign {W : ℕ} (R : QRegister liRouterWidth W) (pass : Bool) (β : BitAssignment W) :
    BitAssignment W :=
  rRun (liRouterGates R pass) (prefixAssign (liBLayout R) (prefixAssign (liXLayout R) β))

end QC14.RouteA.Select.Router
