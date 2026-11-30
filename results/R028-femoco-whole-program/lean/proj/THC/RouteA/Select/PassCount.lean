/-
QC14 route A, U7 phase H: gate counts of the Li physical SELECT pass.
New statements (not copies of DeepMind declarations).  Generated from `tpl` (not published) by
gen.py; statements checked against `Spec_frozen.lean` by stmt_diff.py.
-/

module

public import THC.RouteA.Select.PassCircuit

/-!
# `PassCount`: one physical pass costs `19832` T gates and no Toffoli gates

`3924` (router compute) `+ 304` (Bell exit) `+ 0` (Bell entry) `+ 15300` (signed core)
`+ 0` (`Z`, `CZ`) `+ 304 + 0` (second `CSWAP_76`) `+ 0` (router erase).
-/

@[expose] public section

namespace QC14.RouteA.Select.Pass

open QuantumComputationSpecs QuantumComputationSpecs.Algorithms
  QuantumComputationSpecs.Algorithms.P450GroundEnergy
  QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution
open QuantumComputation.Specs QuantumComputation.Specs.P450
open QC14.RouteA.Select.Router
open Operator Matrix Circuit QProg
open scoped Matrix ComplexOrder MatrixOrder Circuit.Notation

theorem liPass_hSysDst : liPassSys.DisjointWires (QRegister.singleton liPassBellDst) := by
  rw [QRegister.disjoint_iff]
  intro i j h
  have h1 := congrArg Fin.val h
  rw [liPassSys_val, QRegister.singleton_apply, liPassBellDst_val] at h1
  have := i.isLt
  omega

theorem liPass_hSysTmp : liPassSys.DisjointWires (QRegister.singleton liPassBellTmp) := by
  rw [QRegister.disjoint_iff]
  intro i j h
  have h1 := congrArg Fin.val h
  rw [liPassSys_val, QRegister.singleton_apply, liPassBellTmp_val] at h1
  have := i.isLt
  omega

theorem liPass_hDstTmp : liPassBellDst ≠ liPassBellTmp := by
  intro h
  have h1 := congrArg Fin.val h
  rw [liPassBellDst_val, liPassBellTmp_val] at h1
  omega

theorem liPass_hSigDst : liPassRouter liSpinW ≠ liPassBellDst := by
  intro h
  have h1 := congrArg Fin.val h
  rw [liPassRouter_val, liPassBellDst_val] at h1
  revert h1
  decide

/-- `DynamicCircuit.count` of a `seq`, stated generically so the kernel never unfolds a concrete
circuit (a `simp only [DynamicCircuit.count]` proof times out in the kernel here). -/
theorem dcount_seq {Var : Type} {n a : ℕ} (g : PrimitiveGate a) (p q : DynamicCircuit Var n) :
    (DynamicCircuit.seq p q).count g = p.count g + q.count g := rfl

theorem dcount_circuit {Var : Type} {n a : ℕ} (g : PrimitiveGate a) (c : Circuit n) :
    (DynamicCircuit.circuit (Var := Var) c).count g = c.count g := rfl

theorem dcount_identity {Var : Type} {n a : ℕ} (g : PrimitiveGate a) :
    (DynamicCircuit.identity : DynamicCircuit Var n).count g = 0 := rfl

theorem count_Z_t {n : ℕ} (q : Wire n) : (Circuit.Z q).count .T = 0 := by
  simp [Circuit.Z, Circuit.single]

theorem count_Z_toff {n : ℕ} (q : Wire n) : (Circuit.Z q).count .TOFF = 0 := by
  simp [Circuit.Z, Circuit.single]

theorem liPassBellExit_count_t : (dBellExit76Dyn () (liPassRouter liSpinW) liPassSys liPassBellDst
    liPassBellTmp).count .T = 304 :=
  dBellExit76Dyn_count_t () _ _ _ _ liPass_hSysDst liPass_hSysTmp liPass_hDstTmp liPass_hSigDst

theorem liPassCswap_count_t : liPassCswap.count .T = 304 := by
  rw [liPassCswap, dcount_seq, dcount_seq, liPassBellExit_count_t, dcount_identity,
    dBellEntry76Dyn_count_t]

theorem liPassCswap_count_toff : liPassCswap.count .TOFF = 0 := by
  rw [liPassCswap, dcount_seq, dcount_seq, dBellExit76Dyn_count_toff, dcount_identity,
    dBellEntry76Dyn_count_toff]

theorem liPassCore_count_t : liPassCore.count .T = 15300 := by
  rw [liPassCore]
  exact Reflect.count_coreDyn_t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

theorem liPassCore_count_toff : liPassCore.count .TOFF = 0 := by
  rw [liPassCore]
  exact Reflect.count_coreDyn_toff _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

@[simp] theorem count_liCanonicalSelectPass_toff (oddPass : Bool) :
    (liCanonicalSelectPass oddPass).count .TOFF = 0 := by
  rw [liCanonicalSelectPass, dcount_seq, dcount_seq, dcount_seq, dcount_seq, dcount_seq,
    dcount_seq, dcount_circuit, dcount_circuit, count_liRouterComputeDyn_toff,
    liPassCswap_count_toff, liPassCore_count_toff, count_Z_toff,
    QC14.RouteA.Select.CircuitModular.UnsignedGivens.count_czCircuit_toff,
    count_liRouterEraseDyn_toff]

@[simp] theorem count_liCanonicalSelectPass_t (oddPass : Bool) :
    (liCanonicalSelectPass oddPass).count .T = 19832 := by
  rw [liCanonicalSelectPass, dcount_seq, dcount_seq, dcount_seq, dcount_seq, dcount_seq,
    dcount_seq, dcount_circuit, dcount_circuit, count_liRouterComputeDyn_t,
    liPassCswap_count_t, liPassCore_count_t, count_Z_t,
    QC14.RouteA.Select.CircuitModular.UnsignedGivens.count_czCircuit_t,
    count_liRouterEraseDyn_t]

end QC14.RouteA.Select.Pass
