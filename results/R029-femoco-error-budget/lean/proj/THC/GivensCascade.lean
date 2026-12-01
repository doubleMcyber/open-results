/-
Copyright 2026 QC14 contributors. Licensed under the Apache License, Version 2.0.
-/
module

public import THC.GivensPlane

/-!
# The Givens cascade and the orbital reflection through the catalyst (QC14 milestone A3)

`cascadeProgram` runs the Givens planes `p = m - 1, …, 0` on adjacent wire pairs of the target, so
its unitary is Google's `givensCascadePrefix N φ m = G_0(φ 0) ⋯ G_{m-1}(φ (m-1))` at the `givensLeaf`
angles. `cascadeInvProgram` runs the inverse planes in the opposite order. With a Pauli `Z` on wire 0
between them, the program realizes `1 - 2 n_u` with `u = givensLeaf b k`, by Google's
`givensCascadeUnitary_conj_pauliZ0` (copied in `THC/Reuse/SpinSegregationGivens.lean`). Every
statement is a `CatKet`, so the catalyst is returned intact and the spec's
`RealizesCatalyticSubroutine` follows by `CatKet.catalytic`.
-/

@[expose] public section

namespace QC14.GivensCascade

open QuantumComputation QuantumComputation.Specs Matrix
open QuantumComputation.Specs.ArcsinImpl
open QC14.Catalytic QC14.GivensPlane
open QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution.GivensOps
open Operator QProg Function
open scoped Matrix ComplexOrder MatrixOrder

variable {n : ℕ}

/-- The integer angle index of plane `q` (zero past the end). -/
def leafK {N : ℕ} (k : Fin N → ℤ) (q : ℕ) : ℤ :=
  if h : q < N then k ⟨q, h⟩ else 0

/-- Planes `m - 1` down to `0`: unitary `G_0 ⋯ G_{m-1}`. -/
noncomputable def cascadeProgram {Var : Type} (v : Var) (b : ℕ) {N : ℕ} (k : Fin N → ℤ)
    (rT : QRegister N n) (rS : QRegister (2 * b) n) (rCat : QRegister b n)
    (hcT : rCat.DisjointWires rT) : (m : ℕ) → m < N → DynamicCircuit Var n
  | 0, _ => .circuit .identity
  | m + 1, hm =>
      .seq (planeProgram v b (leafK k m) (rT.compose (pairAdj N m hm)) rS rCat
          (hcT.compose_right _))
        (cascadeProgram v b k rT rS rCat hcT m (by omega))

/-- Inverse planes `0` up to `m - 1`: unitary `(G_0 ⋯ G_{m-1})⁻¹`. -/
noncomputable def cascadeInvProgram {Var : Type} (v : Var) (b : ℕ) {N : ℕ} (k : Fin N → ℤ)
    (rT : QRegister N n) (rS : QRegister (2 * b) n) (rCat : QRegister b n)
    (hcT : rCat.DisjointWires rT) : (m : ℕ) → m < N → DynamicCircuit Var n
  | 0, _ => .circuit .identity
  | m + 1, hm =>
      .seq (cascadeInvProgram v b k rT rS rCat hcT m (by omega))
        (planeProgram v b (-(leafK k m)) (rT.compose (pairAdj N m hm)) rS rCat
          (hcT.compose_right _))

theorem givensPlaneUnitary_neg (φ : ℝ) :
    givensPlaneUnitary (-φ) = (givensPlaneUnitary φ)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  apply Subtype.ext
  have hc : (starRingEnd ℂ) (Complex.cos (φ : ℂ)) = Complex.cos (φ : ℂ) := by
    rw [← Complex.ofReal_cos]; exact Complex.conj_ofReal _
  have hs : (starRingEnd ℂ) (Complex.sin (φ : ℂ)) = Complex.sin (φ : ℂ) := by
    rw [← Complex.ofReal_sin]; exact Complex.conj_ofReal _
  have hT : givensPlaneMatrix (-φ) = (givensPlaneMatrix φ)ᴴ := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [givensPlaneMatrix, Real.cos_neg, Real.sin_neg, hc, hs]
  change givensPlaneMatrix (-φ) * givensPlaneMatrix φ = 1
  rw [hT]
  exact givensPlaneMatrix_conjTranspose_mul_self φ

theorem cascadeProgram_catKet {Var : Type} [DecidableEq Var] [NeZero (2 ^ n)] (v : Var) (b : ℕ)
    {N : ℕ} (k : Fin N → ℤ) (rT : QRegister N n) (rS : QRegister (2 * b) n)
    (rCat : QRegister b n) (hcT : rCat.DisjointWires rT) (hsc : rS.DisjointWires rCat)
    (hdisj : rT.DisjointWires (rS.concat rCat hsc)) (m : ℕ) (hm : m < N) :
    CatKet rT rS rCat hsc (cascadeProgram v b k rT rS rCat hcT m hm).compile
      (givensCascadePrefix N (givensLeafAngle N b k) m hm) := by
  induction m with
  | zero =>
      have h := CatKet.circuit (Var := Var) rT rS rCat hsc Circuit.identity
      simp only [cascadeProgram, DynamicCircuit.compile_circuit]
      exact h
  | succ m ih =>
      have hang : givensLeafAngle N b k m =
          2 * (2 * Real.pi * ((leafK k m : ℤ) : ℝ) / 2 ^ b) := by
        unfold givensLeafAngle leafK
        rw [dite_eq_left_of_eq_true (eq_true (by omega)), dite_eq_left_of_eq_true (eq_true (by omega))]
      have hp := CatKet.compose (outer := rT) (pairAdj N m hm)
        (planeProgram_catKet v b (leafK k m) (rT.compose (pairAdj N m hm)) rS rCat
          (hcT.compose_right _) hsc (hdisj.compose_left _))
      have h := CatKet.seq hdisj hp (ih (by omega))
      simp only [cascadeProgram, DynamicCircuit.compile_seq, givensCascadePrefix,
        givensAdjUnitary, hang]
      exact h

theorem cascadeInvProgram_catKet {Var : Type} [DecidableEq Var] [NeZero (2 ^ n)] (v : Var)
    (b : ℕ) {N : ℕ} (k : Fin N → ℤ) (rT : QRegister N n) (rS : QRegister (2 * b) n)
    (rCat : QRegister b n) (hcT : rCat.DisjointWires rT) (hsc : rS.DisjointWires rCat)
    (hdisj : rT.DisjointWires (rS.concat rCat hsc)) (m : ℕ) (hm : m < N) :
    CatKet rT rS rCat hsc (cascadeInvProgram v b k rT rS rCat hcT m hm).compile
      (givensCascadePrefix N (givensLeafAngle N b k) m hm)⁻¹ := by
  induction m with
  | zero =>
      have h := CatKet.circuit (Var := Var) rT rS rCat hsc Circuit.identity
      simp only [cascadeInvProgram, DynamicCircuit.compile_circuit]
      have h1 : (givensCascadePrefix N (givensLeafAngle N b k) 0 hm)⁻¹ = 1 := by
        simp [givensCascadePrefix]
      rw [h1]
      exact h
  | succ m ih =>
      have hang : givensLeafAngle N b k m =
          2 * (2 * Real.pi * ((leafK k m : ℤ) : ℝ) / 2 ^ b) := by
        unfold givensLeafAngle leafK
        rw [dite_eq_left_of_eq_true (eq_true (by omega)), dite_eq_left_of_eq_true (eq_true (by omega))]
      have hneg : 2 * (2 * Real.pi * ((-(leafK k m) : ℤ) : ℝ) / 2 ^ b) =
          -(2 * (2 * Real.pi * ((leafK k m : ℤ) : ℝ) / 2 ^ b)) := by
        push_cast; ring
      have hp := CatKet.compose (outer := rT) (pairAdj N m hm)
        (planeProgram_catKet v b (-(leafK k m)) (rT.compose (pairAdj N m hm)) rS rCat
          (hcT.compose_right _) hsc (hdisj.compose_left _))
      rw [hneg, givensPlaneUnitary_neg, QRegister.embedUnitary_inv] at hp
      have h := CatKet.seq hdisj (ih (by omega)) hp
      simp only [cascadeInvProgram, DynamicCircuit.compile_seq, givensCascadePrefix,
        givensAdjUnitary, hang, _root_.mul_inv_rev]
      exact h

theorem cascadeProgram_count {Var : Type} (v : Var) (b : ℕ) {N : ℕ} (k : Fin N → ℤ)
    (rT : QRegister N n) (rS : QRegister (2 * b) n) (rCat : QRegister b n)
    (hcT : rCat.DisjointWires rT) (m : ℕ) (hm : m < N) :
    (cascadeProgram v b k rT rS rCat hcT m hm).count PrimitiveGate.TOFF = 0 ∧
      (cascadeProgram v b k rT rS rCat hcT m hm).count PrimitiveGate.T ≤ 8 * m * (b - 1) := by
  induction m with
  | zero => simp [cascadeProgram]
  | succ m ih =>
      obtain ⟨a, c⟩ := planeProgram_count v b (leafK k m) (rT.compose (pairAdj N m hm)) rS rCat
        (hcT.compose_right _)
      obtain ⟨a', c'⟩ := ih (by omega)
      simp only [cascadeProgram, DynamicCircuit.count]
      have e : 8 * (m + 1) * (b - 1) = 8 * m * (b - 1) + 8 * (b - 1) := by ring
      rw [e]
      exact ⟨by omega, by omega⟩

theorem cascadeInvProgram_count {Var : Type} (v : Var) (b : ℕ) {N : ℕ} (k : Fin N → ℤ)
    (rT : QRegister N n) (rS : QRegister (2 * b) n) (rCat : QRegister b n)
    (hcT : rCat.DisjointWires rT) (m : ℕ) (hm : m < N) :
    (cascadeInvProgram v b k rT rS rCat hcT m hm).count PrimitiveGate.TOFF = 0 ∧
      (cascadeInvProgram v b k rT rS rCat hcT m hm).count PrimitiveGate.T ≤ 8 * m * (b - 1) := by
  induction m with
  | zero => simp [cascadeInvProgram]
  | succ m ih =>
      obtain ⟨a, c⟩ := planeProgram_count v b (-(leafK k m)) (rT.compose (pairAdj N m hm)) rS rCat
        (hcT.compose_right _)
      obtain ⟨a', c'⟩ := ih (by omega)
      simp only [cascadeInvProgram, DynamicCircuit.count]
      have e : 8 * (m + 1) * (b - 1) = 8 * m * (b - 1) + 8 * (b - 1) := by ring
      rw [e]
      exact ⟨by omega, by omega⟩

/-- `G ; Z₀ ; G⁻¹` on the `N`-wire target, with `G = givensCascadeUnitary N b k`. -/
noncomputable def leafReflectProgram {Var : Type} (v : Var) (b : ℕ) {N : ℕ} [NeZero N]
    (k : Fin N → ℤ) (rT : QRegister N n) (rS : QRegister (2 * b) n) (rCat : QRegister b n)
    (hcT : rCat.DisjointWires rT) : DynamicCircuit Var n :=
  .seq (cascadeProgram v b k rT rS rCat hcT (N - 1)
      (Nat.sub_lt (Nat.pos_of_ne_zero (NeZero.ne N)) Nat.zero_lt_one))
    (.seq (.circuit ((Circuit.Z ⟨0, Nat.pos_of_ne_zero (NeZero.ne N)⟩).onRegister rT))
      (cascadeInvProgram v b k rT rS rCat hcT (N - 1)
        (Nat.sub_lt (Nat.pos_of_ne_zero (NeZero.ne N)) Nat.zero_lt_one)))

/-- The orbital reflection `1 - 2 n_u`, `u = givensLeaf b k`, exactly, catalyst restored. -/
theorem leafReflect_catKet {Var : Type} [DecidableEq Var] [NeZero (2 ^ n)] (v : Var) (b : ℕ)
    {N : ℕ} [NeZero N] (k : Fin N → ℤ) (rT : QRegister N n) (rS : QRegister (2 * b) n)
    (rCat : QRegister b n) (hcT : rCat.DisjointWires rT) (hsc : rS.DisjointWires rCat)
    (hdisj : rT.DisjointWires (rS.concat rCat hsc)) :
    ∃ U : Unitary (2 ^ N),
      U.1 = 1 - (2 : ℂ) • singleSpinOrbitalNumberOp N (givensLeaf b k) ∧
      CatKet rT rS rCat hsc (leafReflectProgram v b k rT rS rCat hcT).compile U := by
  have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have hN1 : N - 1 < N := Nat.sub_lt hN Nat.zero_lt_one
  let z0 : Wire N := ⟨0, hN⟩
  refine ⟨(givensCascadeUnitary N b k)⁻¹ * (Circuit.Z z0).eval * givensCascadeUnitary N b k,
    ?_, ?_⟩
  · have h := givensCascadeUnitary_conj_pauliZ0 N b k
    simp only at h
    rw [← h]
    change star (givensCascadeUnitary N b k).1 *
        (QRegister.singleton z0).embedMatrix Qubit.Z.1 * (givensCascadeUnitary N b k).1 = _
    rw [Matrix.star_eq_conjTranspose]
  · have hc := CatKet.circuit (Var := Var) rT rS rCat hsc (Circuit.Z z0)
    have h := CatKet.seq hdisj (cascadeProgram_catKet v b k rT rS rCat hcT hsc hdisj (N - 1) hN1)
      (CatKet.seq hdisj hc
        (cascadeInvProgram_catKet v b k rT rS rCat hcT hsc hdisj (N - 1) hN1))
    simp only [leafReflectProgram, DynamicCircuit.compile_seq, DynamicCircuit.compile_circuit]
    exact h

theorem leafReflect_count {Var : Type} (v : Var) (b : ℕ) {N : ℕ} [NeZero N] (k : Fin N → ℤ)
    (rT : QRegister N n) (rS : QRegister (2 * b) n) (rCat : QRegister b n)
    (hcT : rCat.DisjointWires rT) :
    (leafReflectProgram v b k rT rS rCat hcT).count PrimitiveGate.TOFF = 0 ∧
      (leafReflectProgram v b k rT rS rCat hcT).count PrimitiveGate.T ≤
        16 * (N - 1) * (b - 1) := by
  have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have hN1 : N - 1 < N := Nat.sub_lt hN Nat.zero_lt_one
  obtain ⟨a, c⟩ := cascadeProgram_count v b k rT rS rCat hcT (N - 1) hN1
  obtain ⟨a', c'⟩ := cascadeInvProgram_count v b k rT rS rCat hcT (N - 1) hN1
  have hzT : ((Circuit.Z (⟨0, hN⟩ : Wire N)).onRegister rT).count PrimitiveGate.T = 0 := by
    simp
  have hzO : ((Circuit.Z (⟨0, hN⟩ : Wire N)).onRegister rT).count PrimitiveGate.TOFF = 0 := by
    simp
  have e : 16 * (N - 1) * (b - 1) = 8 * (N - 1) * (b - 1) + 8 * (N - 1) * (b - 1) := by ring
  simp only [leafReflectProgram, DynamicCircuit.count, hzT, hzO]
  rw [e]
  exact ⟨by omega, by omega⟩

end QC14.GivensCascade
