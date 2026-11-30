/-
Copyright 2026 doubleMcyber. Licensed under the Apache License, Version 2.0.
-/
module

public import THC.RouteA.Select.IdealBlock
public import THC.RouteA.Engine.FermionPerm

/-!
# `liHBlocked` outside `Top/Pending` (QC14 route A, unit U8a)

`Top/Pending.lean` contains `sorry` and may not be imported by proof modules, so the spin-blocked
Li Hamiltonian is restated here with the identical body (`Top/Pending.lean:61`, commit d675b77).
`Top/Pending.lean` imports this module instead of keeping its own copy.
-/

@[expose] public section

namespace QC14.RouteA.Top

open QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution
open QuantumComputation.Specs QC14.E8.LiSpec
open Operator Matrix

/-- Spin-blocked Li Hamiltonian: `thcHamiltonian liDfthc` conjugated by the fermionic
uninterleave permutation (DeepMind's `p450HBlocked` pattern at `N = 76`). -/
noncomputable def liHBlocked : Operator (2 ^ (2 * 76)) :=
  (fswapUninterleave 76).eval.1 * thcHamiltonian liDfthc * (fswapUninterleave 76).eval.1ᴴ

end QC14.RouteA.Top
