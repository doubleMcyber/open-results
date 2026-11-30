/-
QC14 route A, unit U5 phase D. Original work for the Li outer PREPARE.
-/
module

public import THC.RouteA.Prep.Route.FrameSemSweep
public import THC.RouteA.Prep.Route.FrameSemBank
public import THC.RouteA.Prep.Route.FrameSemPlane
public import THC.RouteA.Prep.Route.FrameCirc

/-!
# Li outer PREPARE, phase D: per-address code chain of the frame circuits (QC14 route A, unit U5)

`liC1` .. `liC12` follow one address code through the decode or encode circuit, piece by piece,
using the code mirrors of `FrameSem*`. `liAddrOk` collects every per-code side condition of the
generic family lemmas, the phase cancellations and the final address. The decide shards in
`FrameShards03`/`FrameShards04` check it on all 512 addresses of each direction.
-/

@[expose] public section

namespace QC14.RouteA.Prep.Route
open QuantumComputationSpecs QuantumComputationSpecs.Algorithms
  QuantumComputationSpecs.Algorithms.P450GroundEnergy
  QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution
open QuantumComputation.Specs QuantumComputation.Specs.P450
open QC14.RouteA.Select QC14.RouteA.Prep
open Operator QProg Matrix Circuit HermitianMat Real
open scoped Matrix BigOperators ComplexOrder MatrixOrder Matrix.Norms.L2Operator Circuit.Notation

/-! ## One-hot sectors -/

/-- First set wire of a register on a code (default `d`). -/
def liHot {n H : ℕ} (r : QRegister H n) (x : ℕ) (d : Fin H) : Fin H :=
  ((List.finRange H).find? fun i ↦ x.testBit (r i).val).getD d

/-- The register is one-hot at `i0` on the code. -/
def liOneHotB {n H : ℕ} (r : QRegister H n) (i0 : Fin H) (x : ℕ) : Bool :=
  (List.finRange H).all fun i ↦ x.testBit (r i).val == decide (i = i0)

theorem toBA_of_oneHotB {n H : ℕ} (r : QRegister H n) (i0 : Fin H) (x : ℕ)
    (h : liOneHotB r i0 x = true) (i : Fin H) :
    (toBA x : BitAssignment n) (r i) = if i = i0 then 1 else 0 := by
  have hi := List.all_eq_true.1 h i (List.mem_finRange i)
  simp only [beq_iff_eq] at hi
  rw [toBA_apply, hi]
  by_cases e : i = i0 <;> simp [e]

/-- On a code one-hot at `(i0, j0)` the CZ-table phase is the table entry. -/
theorem czPhase_oneHot {n H L : ℕ} (hR : QRegister H n) (lR : QRegister L n)
    (M : Fin H → Fin L → ZMod 2) (x : ℕ) (i0 : Fin H) (j0 : Fin L)
    (hr : liOneHotB hR i0 x = true) (hl : liOneHotB lR j0 x = true) :
    (∑ i, (toBA x : BitAssignment n) (hR i) * ∑ j, M i j * (toBA x : BitAssignment n) (lR j)) =
      M i0 j0 := by
  simp only [toBA_of_oneHotB hR i0 x hr, toBA_of_oneHotB lR j0 x hl, mul_ite, mul_one, mul_zero,
    ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]

theorem b2z_foldr_xor {α : Type} (l : List α) (g : α → Bool) :
    b2z (l.foldr (fun b acc ↦ xor acc (g b)) false) = (l.map fun b ↦ b2z (g b)).sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.foldr_cons, b2z_xor, ih, List.map_cons, List.sum_cons, add_comm]

/-- The inverse-table entry is the measurement-outcome sign, once the displacement holds the
residual of the sector. -/
theorem liUnloadTab_eq_mxPhase {H : ℕ} (perm : Equiv.Perm (Fin (2 ^ 9))) (m : Fin (2 ^ 9))
    (i0 : Fin H) (j0 : Fin 16) (x : ℕ)
    (hd : ∀ b : Fin 9, x.testBit (liFrameDisp b).val = liResidTable perm (16 * i0.val + j0.val) b) :
    liUnloadTab perm m i0 j0 = mxPhase 9 liFrameDisp m.val x := by
  unfold liUnloadTab mxPhase
  rw [b2z_foldr_xor, Fin.sum_univ_def]
  congr 1
  refine List.map_congr_left fun b _ ↦ ?_
  rw [toBA_apply, hd b]
  cases m.val.testBit b.val <;> cases liResidTable perm (16 * i0.val + j0.val) b <;> rfl

theorem czPhase_zeroRows {n H L : ℕ} (hR : QRegister H n) (lR : QRegister L n)
    (M : Fin H → Fin L → ZMod 2) (x : ℕ)
    (hr : (List.finRange H).all (fun i ↦ !x.testBit (hR i).val) = true) :
    (∑ i, (toBA x : BitAssignment n) (hR i) * ∑ j, M i j * (toBA x : BitAssignment n) (lR j)) =
      0 := by
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have hi := List.all_eq_true.1 hr i (List.mem_finRange i)
  simp only [Bool.not_eq_true'] at hi
  rw [toBA_apply, hi, if_neg (by simp), zero_mul]

theorem mxPhase_zero {n b : ℕ} (r : QRegister b n) (m x : ℕ)
    (hd : (List.finRange b).all (fun i ↦ !x.testBit (r i).val) = true) :
    mxPhase b r m x = 0 := by
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have hi := List.all_eq_true.1 hd i (List.mem_finRange i)
  simp only [Bool.not_eq_true'] at hi
  rw [toBA_apply, hi]
  simp

/-! ## The code chain -/

def liC1 (z : ℕ) : ℕ := bankCode liLdHiTop liLdHiR0 liLdHiR1 liLdHiSteps liLdHiFin z
def liC2 (z : ℕ) : ℕ := bankCode liLdLoTop liLdLoR0 liLdLoR1 liLdLoSteps liLdLoFin (liC1 z)
def liC3 (pl : List (LiPlane liFrameN)) (z : ℕ) : ℕ := planesCode liT liD liD_ne pl (liC2 z)
def liC5 (pl : List (LiPlane liFrameN)) (z : ℕ) : ℕ :=
  unbankCode liLdLoTop liLdLoR0 liLdLoR1 liLdLoUn liLdLoFin (liC3 pl z)
def liC6 (pl : List (LiPlane liFrameN)) (z : ℕ) : ℕ :=
  unbankCode liLdHiTop liLdHiR0 liLdHiR1 liLdHiUn liLdHiFin (liC5 pl z)
def liC7 (pl : List (LiPlane liFrameN)) (z : ℕ) : ℕ := cnotsCode liDispToAddr (liC6 pl z)
def liC8 (pl : List (LiPlane liFrameN)) (z : ℕ) : ℕ :=
  bankCode liUlHiTop liUlHiR0 liUlHiR1 liUlHiSteps liUlHiFin (liC7 pl z)
def liC9 (pl : List (LiPlane liFrameN)) (z : ℕ) : ℕ :=
  bankCode liUlLoTop liUlLoR0 liUlLoR1 liUlLoSteps liUlLoFin (liC8 pl z)
def liC10 (pl : List (LiPlane liFrameN)) (z : ℕ) : ℕ := clearRegCode 9 liFrameDisp (liC9 pl z)
def liC11 (pl : List (LiPlane liFrameN)) (z : ℕ) : ℕ :=
  unbankCode liUlLoTop liUlLoR0 liUlLoR1 liUlLoUn liUlLoFin (liC10 pl z)
def liC12 (pl : List (LiPlane liFrameN)) (z : ℕ) : ℕ :=
  unbankCode liUlHiTop liUlHiR0 liUlHiR1 liUlHiUn liUlHiFin (liC11 pl z)

/-- Load-bank sector of the code after the planes. -/
def liLdI (pl : List (LiPlane liFrameN)) (z : ℕ) : Fin 47 := liHot liLdRows (liC3 pl z) ⟨0, by decide⟩
def liLdJ (pl : List (LiPlane liFrameN)) (z : ℕ) : Fin 8 := liHot liLdCols (liC3 pl z) ⟨0, by decide⟩
/-- Inverse-table sector of the code after the displacement is measured out. -/
def liUlI (pl : List (LiPlane liFrameN)) (z : ℕ) : Fin 23 := liHot liUlRows (liC10 pl z) ⟨0, by decide⟩
def liUlJ (pl : List (LiPlane liFrameN)) (z : ℕ) : Fin 16 := liHot liUlCols (liC10 pl z) ⟨0, by decide⟩

/-- Final address of the frame map `perm` on a code. -/
def liTarget (perm : Equiv.Perm (Fin (2 ^ 9))) (z : ℕ) : ℕ :=
  if h : z < 2 ^ 9 then (perm ⟨z, h⟩).val else 0

/-- Sweep condition: either the inverse-table bank is one-hot at a sector whose residual sits on
the displacement, or no row is set and the displacement is zero. -/
def liSweepOk (pl : List (LiPlane liFrameN)) (perm : Equiv.Perm (Fin (2 ^ 9))) (z : ℕ) : Bool :=
  (liOneHotB liUlRows (liUlI pl z) (liC10 pl z) &&
    (liOneHotB liUlCols (liUlJ pl z) (liC10 pl z) &&
    (List.finRange 9).all (fun b ↦ (liC9 pl z).testBit (liFrameDisp b).val ==
      liResidTable perm (16 * (liUlI pl z).val + (liUlJ pl z).val) b))) ||
  ((List.finRange 23).all (fun i ↦ !(liC10 pl z).testBit (liUlRows i).val) &&
    (List.finRange 9).all (fun b ↦ !(liC9 pl z).testBit (liFrameDisp b).val))

/-- Every per-code check of the frame circuit with load planes `pl` and sweep map `perm`. -/
def liAddrOk (pl : List (LiPlane liFrameN)) (perm : Equiv.Perm (Fin (2 ^ 9))) (z : ℕ) : Bool :=
  bankOk liLdHiTop liLdHiR0 liLdHiR1 liLdHiSteps z &&
  (bankOk liLdLoTop liLdLoR0 liLdLoR1 liLdLoSteps (liC1 z) &&
  (planesOk liT liD liD_ne pl (liC2 z) &&
  (liOneHotB liLdRows (liLdI pl z) (liC3 pl z) &&
  (liOneHotB liLdCols (liLdJ pl z) (liC3 pl z) &&
  (decide (planesSign liT liD liD_ne pl (liC2 z) +
      liSignTab liT liD liD_ne liLdRows liLdCols (pl.map fun p ↦ p.2.1) (liLdI pl z) (liLdJ pl z)
      = 0) &&
  (unlevelsOk liLdLoUn (cnotsCode liLdLoFin (liC3 pl z)) &&
  (unlevelsOk liLdHiUn (cnotsCode liLdHiFin (liC5 pl z)) &&
  (bankOk liUlHiTop liUlHiR0 liUlHiR1 liUlHiSteps (liC7 pl z) &&
  (bankOk liUlLoTop liUlLoR0 liUlLoR1 liUlLoSteps (liC8 pl z) &&
  (liSweepOk pl perm z &&
  (unlevelsOk liUlLoUn (cnotsCode liUlLoFin (liC10 pl z)) &&
  (unlevelsOk liUlHiUn (cnotsCode liUlHiFin (liC11 pl z)) &&
  (liC12 pl z == liTarget perm z)))))))))))))

/-- `liAddrOk` on the 8 addresses `[8 c, 8 c + 8)`. -/
def liChunk8 (c : ℕ) (f : ℕ → Bool) : Bool := (List.range 8).all fun i ↦ f (8 * c + i)

theorem liChunk8_all {f : ℕ → Bool} {K : ℕ} (h : ∀ c, c < K → liChunk8 c f = true) (x : ℕ)
    (hx : x < 8 * K) : f x = true := by
  have hc := h (x / 8) (by omega)
  rw [liChunk8, List.all_eq_true] at hc
  have := hc (x % 8) (List.mem_range.mpr (Nat.mod_lt _ (by omega)))
  rwa [Nat.div_add_mod] at this

/-! ## Structural checks -/

theorem liLdLoUn_wok : unlevelsWOk liLdLoUn = true := by decide +kernel
theorem liLdHiUn_wok : unlevelsWOk liLdHiUn = true := by decide +kernel
theorem liUlLoUn_wok : unlevelsWOk liUlLoUn = true := by decide +kernel
theorem liUlHiUn_wok : unlevelsWOk liUlHiUn = true := by decide +kernel

end QC14.RouteA.Prep.Route
