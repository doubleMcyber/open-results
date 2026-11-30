/-
QC14 route A, unit U6 phase 4: inner sign objects of the Li PREP.
-/
module

public import THC.RouteA.Prep.Inner.Layout
public import THC.RouteA.Engine.SelectSwapQROM

/-!
# Li inner PREP, phase 4: inner sign objects

The inner sign table on the flat index `idx = b + 64 x`, its diagonal phase on 15 qubits, and its
embedding on the `b ++ x` address `liBXo15UB` of the block encoding. Definitions only.
-/

@[expose] public section

namespace QC14.RouteA.Prep.Inner
open QuantumComputationSpecs QuantumComputationSpecs.Algorithms
  QuantumComputationSpecs.Algorithms.P450GroundEnergy
  QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution
open QC14.RouteA.Select (mMidUB nUB)
open Operator Matrix QProg

local instance (priority := 1000000) instNeZeroTwoPowP12U6DSign (k : ℕ) : NeZero (2 ^ k) :=
  ⟨(Nat.two_pow_pos k).ne'⟩

def liInnerPhaseTable (dBit : Fin (2 ^ 9) → Fin (2 ^ 6) → Bool) (idx : ℕ) : Bool :=
  dBit ⟨(idx / 64) % 512, by omega⟩ ⟨idx % 64, by omega⟩

noncomputable def liInnerPhaseUnit (dBit : Fin (2 ^ 9) → Fin (2 ^ 6) → Bool) : Unitary (2 ^ 15) :=
  SelectSwapQROM.diagPhaseUnitary 15 32768 (liInnerPhaseTable dBit)

noncomputable def dNegUB (wOuter wInner2 : ℕ) (dBit : Fin (2 ^ 9) → Fin (2 ^ 6) → Bool) :
    Unitary (2 ^ nUB wOuter wInner2) := (liBXo15UB wOuter wInner2).embedUnitary (liInnerPhaseUnit dBit)

/-- Non-vacuity: the table at `idx = 0` reads entry `(0, 0)`. -/
theorem liInnerPhaseTable_zero (dBit : Fin (2 ^ 9) → Fin (2 ^ 6) → Bool) :
    liInnerPhaseTable dBit 0 = dBit 0 0 := rfl

end QC14.RouteA.Prep.Inner
