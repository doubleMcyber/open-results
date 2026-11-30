/-
QC14 route A, U7 phase F: the Li signed core on one spin block.
New statements (not copies of DeepMind declarations).  Generated from `tpl` (not published) by
gen_mods.py; statements checked against `Spec_frozen.lean` by stmt_diff.py.
-/

module

public import THC.RouteA.Select.ReflectSign

/-!
# `ReflectCore`: the signed core is the U1 row reflection

`liCoreOp g s true = hz h * U† Z₀ U * hz h` with `U` the forward ladder at the low words; by
`ReflectSign` this is the reflection on the leaf of the full selected angle words, which is the
U1 vector of `referenceRow g s` (`selectedVector_eq_u1`).  The inactive branch is `1`, the `15`
filler groups give the zero-word leaf, and the `b = 57` scalar slot uses the inactive branch.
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

noncomputable def coreOp (act h : Bool) (a0 a1 : Fin 75 → ℝ) : Operator (2 ^ 76) :=
  hz h * (negLadder a0 a1).1 * zMid act * (posLadder a0 a1).1 * hz h

noncomputable def liCoreOp (g : Fin 473) (s act : Bool) : Operator (2 ^ 76) :=
  coreOp act (highMask s g.succ) (fun _ ↦ 0) (fun j ↦ liAngle (lowWord g s j))

noncomputable def spinEmbed (σ : Fin 2) (A : Operator (2 ^ 76)) : Operator (2 ^ (2 * 76)) :=
  if σ = 0 then rSpin0.embedMatrix A else rSpin1.embedMatrix A

def rowIdx : RowId → Fin 931
  | .leaf i => ⟨76 + i.val, by omega⟩
  | .one k => ⟨k.val, by omega⟩

theorem mul5_assoc (a b c d e : Operator (2 ^ 76)) : a * b * c * d * e = a * (b * c * d) * e := by
  simp only [mul_assoc]

theorem liRowVector_rowIdx (id : RowId) : liRowVector (rowIdx id) = u1Vector (some id) := by
  cases id with
  | leaf i =>
    show (if h : 76 + i.val < 76 then oneBodyVec ⟨76 + i.val, h⟩
      else leafVec ⟨76 + i.val - 76, by omega⟩) = leafVec i
    rw [dif_neg (by omega)]
    congr 1
    ext
    simp
  | one k =>
    show (if h : k.val < 76 then oneBodyVec ⟨k.val, h⟩ else leafVec ⟨k.val - 76, by omega⟩) =
      oneBodyVec k
    rw [dif_pos k.isLt]

theorem reflectCore_u1 (g : Fin 473) (s : Bool) :
    liCoreOp g s true = singleSpinReflection (u1Vector (referenceRow g s)) := by
  rw [liCoreOp, coreOp, mul5_assoc, reflectLadder true (lowWord g s), if_pos rfl,
    singleSpinReflection, mul_sub, sub_mul, mul_one, hz_mul_self, mul_smul_comm, smul_mul_assoc,
    hz_conj_lowLeaf, selectedVector_eq_u1]
  rfl

theorem reflectCore_inactive (g : Fin 473) (s : Bool) : liCoreOp g s false = 1 := by
  rw [liCoreOp, coreOp, mul5_assoc, reflectLadder false (lowWord g s), if_neg (by simp), mul_one,
    hz_mul_self]

theorem reflectCore_row (g : Fin 473) (s : Bool) (σ : Fin 2) (id : RowId)
    (hid : referenceRow g s = some id) :
    spinEmbed σ (liCoreOp g s true) = (liBlockedRowReflection (rowIdx id) σ).1 := by
  rw [reflectCore_u1, hid, ← liRowVector_rowIdx]
  rfl

theorem reflectCore_inactive_embed (g : Fin 473) (s : Bool) (σ : Fin 2) :
    spinEmbed σ (liCoreOp g s false) = 1 := by
  rw [reflectCore_inactive, spinEmbed]
  split_ifs <;> simp

theorem reflectCore_filler (r : Fin 15) (act : Bool) :
    referenceRow (fillerGroup r) true = none ∧ highMask true (fillerGroup r).succ = false ∧
      liCoreOp (fillerGroup r) true act =
        if act then singleSpinReflection (liGivensLeaf (fun _ ↦ 0)) else 1 := by
  refine ⟨filler_row r, ?_, ?_⟩
  · have h := high_mask_nat (fillerGroup r) true
    rw [(filler_words r 74).2.2] at h
    revert h
    cases highMask true (fillerGroup r).succ <;> simp
  · cases act
    · rw [reflectCore_inactive, if_neg (by simp)]
    · rw [reflectCore_u1, filler_row, if_pos rfl]
      rfl

theorem reflectCore_scalar_b57 (r : Fin 15) (σ : Fin 2) :
    2 * ((fillerGroup r).val % 29) + half true = 57 ∧
      spinEmbed σ (liCoreOp (fillerGroup r) true false) = 1 := by
  refine ⟨?_, reflectCore_inactive_embed _ _ σ⟩
  show 2 * ((29 * r.val + 28) % 29) + 1 = 57
  omega

end QC14.RouteA.Select.Reflect

end
