/-
Copyright 2026 QC14 contributors. Licensed under the Apache License, Version 2.0.
-/
module

public import QuantumSolutions.BlockEncoding.PreparePauliLCU
public import QuantumComputationSpecs.Primitives.THCFactorization

/-!
# Zero-width catalyst

With `thcCatalystQubits = 0` the phase-gradient state is the scalar `1`, so the preparation `V`
is the `1 × 1` identity and `RealizesCatalyticSubroutine` follows from an exact action of the
circuit on clean scratch (the `CE` form used by QC5's walk proof:
`C * Q₀ = embed U * Q₀`, with `Q₀` the projector on scratch zero).
-/

@[expose] public section

namespace QC14
open QuantumComputation QuantumComputation.Specs Matrix Operator Circuit

theorem disj_of_concat_left {n k m b : ℕ} {rT : QRegister k n} {rS : QRegister m n}
    {rC : QRegister b n} {hsc : rS.DisjointWires rC}
    (hdisj : rT.DisjointWires (rS.concat rC hsc)) : rT.DisjointWires rS := by
  unfold QRegister.DisjointWires at hdisj ⊢
  rw [Set.disjoint_left] at hdisj ⊢
  rintro w hw ⟨i, rfl⟩
  exact hdisj hw ⟨Fin.castAdd b i, QRegister.concat_apply_left rS rC hsc i⟩

theorem catalytic_zero_of_CE {Var : Type} [DecidableEq Var] {n k m : ℕ}
    (rT : QRegister k n) (rS : QRegister m n) (rC : QRegister 0 n)
    (hsc : rS.DisjointWires rC) (hdisj : rT.DisjointWires (rS.concat rC hsc))
    (U : Unitary (2 ^ k)) (c : Circuit n)
    (hCE : c.eval.1 * rS.basisOutcomeProjector 0 =
      (rT.embedUnitary U).1 * rS.basisOutcomeProjector 0) :
    RealizesCatalyticSubroutine rT rS rC hsc hdisj U
      (DynamicCircuit.circuit (Var := Var) c).compile := by
  intro V hV
  have hfin : ∀ i j : Fin (2 ^ 0), i = j := fun i j ↦
    Fin.ext (by have := i.2; have := j.2; simp at *)
  have hV1 : V = 1 := by
    apply Subtype.ext
    ext i j
    rw [hfin i 0, hfin j 0, hV 0]
    simp [phaseGradientState]
  subst hV1
  have : NeZero (2 ^ n) := ⟨by positivity⟩
  simp only [inv_one, QRegister.embedUnitary_one]
  refine CleanSubroutineBridge.realizesCleanSubroutine_of_lowerKraus_ket (R := _) rT
    (rS.concat rC hsc) hdisj U
    ((SelectPauliSteps.lowerKraus_qAssign (Var := Var) 1).qSeq
      ((SelectPauliSteps.lowerKraus_circuit (Var := Var) c).qSeq
        (SelectPauliSteps.lowerKraus_qAssign (Var := Var) 1))) ?_
  intro β hβ
  have hS : SelectPauliSteps.localIdx rS β = 0 := by
    have h0 : (fun i ↦ β (rS i)) = 0 := funext fun i ↦ by
      have := SelectPauliBridge.bits_zero_of_localIdx_eq_zero (rS.concat rC hsc) β hβ
        (Fin.castAdd 0 i)
      rwa [QRegister.concat_apply_left] at this
    simp only [SelectPauliSteps.localIdx]
    rw [h0]
    exact basisBits_symm_zero m
  have h1 : (c.eval.1 * rS.basisOutcomeProjector 0) *ᵥ SelectPauliSteps.ket β =
      ((rT.embedUnitary U).1 * rS.basisOutcomeProjector 0) *ᵥ SelectPauliSteps.ket β := by
    rw [hCE]
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    SelectPauliSteps.basisOutcomeProjector_mulVec_ket, if_pos hS] at h1
  simpa using h1

end QC14
