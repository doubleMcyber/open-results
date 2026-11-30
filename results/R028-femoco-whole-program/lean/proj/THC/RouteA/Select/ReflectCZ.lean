/-
QC14 route A, U7 phase F: the Clifford `CZ` gates of the Li signed core.
New statements (not copies of DeepMind declarations).  Generated from `tpl` (not published) by
gen_mods.py; statements checked against `Spec_frozen.lean` by stmt_diff.py.
-/

module

public import THC.RouteA.Select.PlaneCounts
public import THC.RouteA.Select.Angle.RowBridge
public import THC.RouteA.Select.IdealBranch

/-!
# `ReflectCZ`: the middle `CZ` and the `h`-controlled `CZ` pair

Both are Clifford circuits with no `T` and no Toffoli gates; on a basis ket they apply the phase
`(-1)^(β act * β z0)` and `(-1)^(β hw * (β w74 + β w75))` respectively.
-/

@[expose] public section

namespace QC14.RouteA.Select.Reflect
open QuantumComputation.Specs QuantumComputation.Specs.P450
open QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution
open QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution.CircuitModular
open QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution.GivensOps
open QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution.CleanDyn
open QC14.RouteA.Select.CircuitModular
open QC14.RouteA.Select.CompactStepFast176Select
open QC14.RouteA.Select.PhaseB154Pi145Select
open QC14.RouteA.Select.Plane QC14.RouteA.Select.Angle QC14.E8.LiSpec
open Operator QProg Matrix HermitianMat Real
open scoped Matrix ComplexOrder MatrixOrder BigOperators Matrix.Norms.L2Operator Circuit.Notation

open QC14.RouteA.Select.CompactStepFast176Select.UnsignedGivens (affinePlaneEffK extendHot0)
-- `ket` of the frozen CZ statements is the `UnsignedGivens` basis ket (the spec open block
-- does not open that namespace; the statement text is unchanged).
open QC14.RouteA.Select.CircuitModular.UnsignedGivens (ket)

def czMid {n : ℕ} (act z0 : Wire n) (h : act ≠ z0) : Circuit n :=
  UnsignedGivens.czCircuit act z0 h

def czHigh {n : ℕ} (hw w74 w75 : Wire n) (h74 : hw ≠ w74) (h75 : hw ≠ w75) : Circuit n :=
  UnsignedGivens.czCircuit hw w74 h74 ;;ᶜ UnsignedGivens.czCircuit hw w75 h75

theorem count_czMid_t {n : ℕ} (act z0 : Wire n) (h : act ≠ z0) :
    (czMid act z0 h).count .T = 0 := by
  simp [czMid]

theorem count_czMid_toff {n : ℕ} (act z0 : Wire n) (h : act ≠ z0) :
    (czMid act z0 h).count .TOFF = 0 := by
  simp [czMid]

theorem count_czHigh_t {n : ℕ} (hw w74 w75 : Wire n) (h74 : hw ≠ w74) (h75 : hw ≠ w75) :
    (czHigh hw w74 w75 h74 h75).count .T = 0 := by
  simp [czHigh]

theorem count_czHigh_toff {n : ℕ} (hw w74 w75 : Wire n) (h74 : hw ≠ w74) (h75 : hw ≠ w75) :
    (czHigh hw w74 w75 h74 h75).count .TOFF = 0 := by
  simp [czHigh]

theorem evolve_czMid_ket {n : ℕ} (act z0 : Wire n) (h : act ≠ z0) (β : BitAssignment n) :
    (czMid act z0 h).eval.1.mulVec (ket β) = ((-1 : ℂ) ^ (β act * β z0).val) • ket β := by
  rw [czMid]
  exact UnsignedGivens.evolve_czCircuit_ket act z0 h β

theorem evolve_czHigh_ket {n : ℕ} (hw w74 w75 : Wire n) (h74 : hw ≠ w74) (h75 : hw ≠ w75)
    (β : BitAssignment n) :
    (czHigh hw w74 w75 h74 h75).eval.1.mulVec (ket β) =
      ((-1 : ℂ) ^ (β hw * (β w74 + β w75)).val) • ket β := by
  rw [czHigh, QC14.RouteA.Select.CircuitModular.UnsignedGivens.eval_seq_mulVec,
    UnsignedGivens.evolve_czCircuit_ket, Matrix.mulVec_smul,
    UnsignedGivens.evolve_czCircuit_ket, smul_smul]
  congr 1
  have key : ∀ a b c : ZMod 2, ((a * c).val + (a * b).val) % 2 = (a * (b + c)).val % 2 := by
    decide
  rw [← pow_add, neg_one_pow_eq_pow_mod_two, key, ← neg_one_pow_eq_pow_mod_two,
    add_comm (β w75) (β w74)]

end QC14.RouteA.Select.Reflect

end
