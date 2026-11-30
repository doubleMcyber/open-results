/-
QC14 route A, unit U5 phase B. Copyright 2026 QC14 project.
-/
module

public import THC.RouteA.Prep.Uniform.WordArithmetic

/-!
# The 16-T Li rotation word and its certificate

`liWord16` is a 39-gate Clifford+T word with 16 T gates; `liCheckWord_word16` certifies by exact
`ℤ[√2]` arithmetic (kernel evaluation) that its Grover L1 defect is at most `8 / 10¹⁰`.
-/

@[expose] public section

namespace QC14.RouteA.Prep

open QuantumComputationSpecs QuantumComputationSpecs.Algorithms
  QuantumComputationSpecs.Algorithms.P450GroundEnergy
  QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution
open QuantumComputation.Specs QuantumComputation.Specs.P450
open QC14.RouteA.Prep.OuterWeights.GroverUniform
open QC14.RouteA.Qpe.OuterWeights.GroverUniform QC14.RouteA.Qpe.OuterWeights.SineWindowPrep
open Operator Matrix
open scoped Matrix ComplexOrder MatrixOrder

def liWord16 : List OuterWeights.GroverUniform.Gate1 :=
  [.H, .T, .H, .T, .H, .T, .H, .T, .S, .H, .T, .H, .T, .H, .T, .H, .T, .H, .T,
   .H, .T, .H, .T, .S, .H, .T, .H, .T, .H, .T, .S, .H, .T, .S, .H, .T, .S, .H, .X]

theorem liWord16_count : OuterWeights.GroverUniform.wordCountT liWord16 = 16 := rfl

theorem liCheckWord_word16 : liCheckWord 16 8 (10 ^ 10) liWord16 = true := by decide +kernel

end QC14.RouteA.Prep
