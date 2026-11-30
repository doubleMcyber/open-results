/-
QC14 route A, unit U5 phase D. Original work for the Li outer PREPARE.
-/
module

public import THC.RouteA.Prep.Route.FrameCircBase

/-!
# Li outer PREPARE, phase D: semantics framework for the frame circuits (QC14 route A, unit U5)

Basis states are indexed by natural-number codes (`toBA x`: wire `w` holds bit `w` of `x`).
`FamTR v c d s P` says that `P` realizes, in the `TransRealizes` sense, some unitary that sends
`ket (c y)` to `(-1)^(s y) ket (d y)` for every member `y` of a finite family, between the family
predicates of `c` and `d`. The projector commutation is derived from the ket action alone.

Each circuit block gets a computable code walker (`...Code`), a Boolean per-code check (`...Ok`)
and a generic `FamTR` lemma proved by induction over its step list. Concrete facts reduce to
`decide` over the family. This file holds the framework and the generic measured bank inverse.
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
open _root_.Function (update update_of_ne update_self update_eq_self)

local instance (priority := 1000000) instNeZeroTwoPowRouteFrameSem (k : ℕ) :
    NeZero (2 ^ k) :=
  ⟨(Nat.two_pow_pos k).ne'⟩

open Solution.SelectSwapQROM (czCircuit bitSign bitSign_add bitSign_mul_self)
open Solution.XMeasCircuit (xMeasUnloadWireDyn xorWireUnitary cleanFinsetProj
  restrictAssertionToCleanFinset)

/-! ## Codes -/

/-- Basis assignment of a natural-number code. -/
def toBA {n : ℕ} (x : ℕ) : BitAssignment n := fun w ↦ if x.testBit w.val then 1 else 0

theorem toBA_apply {n : ℕ} (x : ℕ) (w : Wire n) :
    (toBA x : BitAssignment n) w = if x.testBit w.val then 1 else 0 := rfl

theorem toBA_eq_zero {n : ℕ} (x : ℕ) (w : Wire n) :
    (toBA x : BitAssignment n) w = 0 ↔ x.testBit w.val = false := by
  rw [toBA_apply]; cases x.testBit w.val <;> decide

theorem toBA_xor_two_pow {n : ℕ} (x : ℕ) (q : Wire n) :
    (toBA (x ^^^ 2 ^ q.val) : BitAssignment n) = update (toBA x) q (toBA x q + 1) := by
  funext w
  by_cases hw : w = q
  · subst hw
    simp only [update_self, toBA, Nat.testBit_xor, Nat.testBit_two_pow_self]
    cases x.testBit w.val <;> decide
  · rw [update_of_ne hw]
    simp only [toBA, Nat.testBit_xor, Nat.testBit_two_pow_of_ne (fun h ↦ hw (Fin.ext h.symm)),
      Bool.xor_false]

/-- `CNOT c → t` on codes. -/
def cnotCode (c t : ℕ) (x : ℕ) : ℕ := if x.testBit c then x ^^^ 2 ^ t else x

theorem toBA_cnotCode {n : ℕ} (c t : Wire n) (x : ℕ) :
    (toBA (cnotCode c.val t.val x) : BitAssignment n) =
      update (toBA x) t (toBA x t + toBA x c) := by
  unfold cnotCode
  by_cases hc : x.testBit c.val
  · rw [if_pos hc, toBA_xor_two_pow, show (toBA x : BitAssignment n) c = 1 by simp [toBA, hc]]
  · rw [if_neg hc, show (toBA x : BitAssignment n) c = 0 by simp [toBA, hc], add_zero,
      update_eq_self]

/-- Clear bit `q`. -/
def clearCode (q : ℕ) (x : ℕ) : ℕ := if x.testBit q then x ^^^ 2 ^ q else x

theorem toBA_clearCode {n : ℕ} (q : Wire n) (x : ℕ) :
    (toBA (clearCode q.val x) : BitAssignment n) = update (toBA x) q 0 := by
  unfold clearCode
  by_cases hq : x.testBit q.val
  · rw [if_pos hq, toBA_xor_two_pow, show (toBA x : BitAssignment n) q = 1 by simp [toBA, hq]]
    rfl
  · rw [if_neg hq]
    conv_lhs => rw [← update_eq_self q (toBA x : BitAssignment n)]
    rw [show (toBA x : BitAssignment n) q = 0 by simp [toBA, hq]]

theorem toBA_mul {n : ℕ} (x : ℕ) (a b : Wire n) :
    (toBA x : BitAssignment n) a * toBA x b =
      if (x.testBit a.val && x.testBit b.val) then 1 else 0 := by
  simp only [toBA]; cases x.testBit a.val <;> cases x.testBit b.val <;> decide

/-! ## Families -/

/-- The family predicate: `β` is the assignment of some member code. -/
def famPred {n K : ℕ} (c : Fin K → ℕ) : BitAssignment n → Bool :=
  fun β ↦ decide (∃ y, toBA (c y) = β)

theorem famPred_iff {n K : ℕ} (c : Fin K → ℕ) (β : BitAssignment n) :
    famPred c β = true ↔ ∃ y, toBA (c y) = β := decide_eq_true_iff

theorem famPred_self {n K : ℕ} (c : Fin K → ℕ) (y : Fin K) :
    famPred c (toBA (c y) : BitAssignment n) = true := (famPred_iff c _).2 ⟨y, rfl⟩

theorem bitSign_zero' : bitSign 0 = 1 := if_pos rfl

theorem ket_xorWire {n : ℕ} (q : Wire n) (f : BitAssignment n → ZMod 2)
    (hf : ∀ β b, f (Function.update β q b) = f β) (β : BitAssignment n) :
    (xorWireUnitary q f hf).1.mulVec (SelectSwapQROM.ket β) =
      SelectSwapQROM.ket (update β q (β q + f β)) :=
  XMeasCircuit.xorWireUnitary_mulVec_ket q f hf β

theorem ket_cleanFinset {n : ℕ} (S : Finset (Wire n)) (β : BitAssignment n) :
    (cleanFinsetProj S).mulVec (SelectSwapQROM.ket β) =
      if ∀ w ∈ S, β w = 0 then SelectSwapQROM.ket β else 0 :=
  XMeasCircuit.ket_cleanFinsetProj S β

/-- Projector commutation from the ket action on a family (no injectivity needed). -/
theorem mapProj_of_fam {n K : ℕ} (U : Unitary (2 ^ n)) (c d : Fin K → ℕ) (s : Fin K → ZMod 2)
    (h : ∀ y, U.1.mulVec (SelectSwapQROM.ket (toBA (c y))) =
      bitSign (s y) • SelectSwapQROM.ket (toBA (d y))) :
    U.1 * GroupUnary.predProj (famPred c) = GroupUnary.predProj (famPred d) * U.1 := by
  have hu : U.1ᴴ * U.1 = 1 := congrArg Subtype.val (Unitary.star_mul_self U)
  have hadj : ∀ y, U.1ᴴ.mulVec (SelectSwapQROM.ket (toBA (d y))) =
      bitSign (s y) • SelectSwapQROM.ket (toBA (c y)) := by
    intro y
    have h1 := congrArg (fun ψ ↦ U.1ᴴ.mulVec ψ) (h y)
    simp only [Matrix.mulVec_mulVec, hu, Matrix.one_mulVec, Matrix.mulVec_smul] at h1
    rw [h1, smul_smul, bitSign_mul_self, one_smul]
  have h1 : GroupUnary.predProj (famPred d) * U.1 * GroupUnary.predProj (famPred c) =
      U.1 * GroupUnary.predProj (famPred c) := by
    refine SelectSwapQROM.matrix_ext_ket fun β ↦ ?_
    simp only [← Matrix.mulVec_mulVec, predProj_mulVec_ket]
    by_cases hb : famPred c β = true
    · obtain ⟨y, rfl⟩ := (famPred_iff c β).1 hb
      rw [if_pos hb, h y, Matrix.mulVec_smul, predProj_mulVec_ket, if_pos (famPred_self d y)]
    · rw [if_neg hb, Matrix.mulVec_zero, Matrix.mulVec_zero]
  have h2 : GroupUnary.predProj (famPred c) * U.1ᴴ * GroupUnary.predProj (famPred d) =
      U.1ᴴ * GroupUnary.predProj (famPred d) := by
    refine SelectSwapQROM.matrix_ext_ket fun β ↦ ?_
    simp only [← Matrix.mulVec_mulVec, predProj_mulVec_ket]
    by_cases hb : famPred d β = true
    · obtain ⟨y, rfl⟩ := (famPred_iff d β).1 hb
      rw [if_pos hb, hadj y, Matrix.mulVec_smul, predProj_mulVec_ket, if_pos (famPred_self c y)]
    · rw [if_neg hb, Matrix.mulVec_zero, Matrix.mulVec_zero]
  have h2' : GroupUnary.predProj (famPred d) * U.1 * GroupUnary.predProj (famPred c) =
      GroupUnary.predProj (famPred d) * U.1 := by
    have h3 := congrArg Matrix.conjTranspose h2
    simpa [Matrix.conjTranspose_mul, GroupUnary.predProj_conjTranspose, Matrix.mul_assoc]
      using h3
  rw [← h1, h2']

/-- Family transport: `P` realizes a unitary sending member `c y` to `±(d y)`. -/
def FamTR {Var : Type} [Fintype Var] [DecidableEq Var] {n K : ℕ} (v : Var) (c d : Fin K → ℕ)
    (s : Fin K → ZMod 2) (P : DynamicCircuit Var n) : Prop :=
  ∃ U : Unitary (2 ^ n), TransRealizes v (famPred c) (famPred d) U P ∧
    ∀ y, U.1.mulVec (SelectSwapQROM.ket (toBA (c y))) =
      bitSign (s y) • SelectSwapQROM.ket (toBA (d y))

section FamTR
variable {Var : Type} [Fintype Var] [DecidableEq Var] {n K : ℕ} {v : Var}

theorem FamTR.seq {c d e : Fin K → ℕ} {s t : Fin K → ZMod 2} {P₁ P₂ : DynamicCircuit Var n}
    (h₁ : FamTR v c d s P₁) (h₂ : FamTR v d e t P₂) :
    FamTR v c e (fun y ↦ s y + t y) (P₁.seq P₂) := by
  obtain ⟨U₁, hU₁, k₁⟩ := h₁
  obtain ⟨U₂, hU₂, k₂⟩ := h₂
  refine ⟨U₂ * U₁, hU₁.seq hU₂, fun y ↦ ?_⟩
  change (U₂.1 * U₁.1).mulVec _ = _
  rw [← Matrix.mulVec_mulVec, k₁, Matrix.mulVec_smul, k₂, smul_smul, bitSign_add, mul_comm]

theorem FamTR.congr {c d d' : Fin K → ℕ} {s s' : Fin K → ZMod 2} {P : DynamicCircuit Var n}
    (hd : ∀ y, d y = d' y) (hs : ∀ y, s y = s' y) (h : FamTR v c d s P) : FamTR v c d' s' P := by
  have hd' : d = d' := funext hd
  have hs' : s = s' := funext hs
  subst hd' hs'; exact h

theorem FamTR.congr_pre {c c' d : Fin K → ℕ} {s : Fin K → ZMod 2} {P : DynamicCircuit Var n}
    (hc : ∀ y, c y = c' y) (h : FamTR v c d s P) : FamTR v c' d s P := by
  have hc' : c = c' := funext hc
  subst hc'; exact h

theorem FamTR.circuit {c d : Fin K → ℕ} {s : Fin K → ZMod 2} (C : Circuit n)
    (htoff : C.count .TOFF = 0)
    (h : ∀ y, C.eval.1.mulVec (SelectSwapQROM.ket (toBA (c y))) =
      bitSign (s y) • SelectSwapQROM.ket (toBA (d y))) :
    FamTR v c d s (.circuit C : DynamicCircuit Var n) :=
  ⟨C.eval, TransRealizes.of_circuit v C htoff (mapProj_of_fam _ c d s h), h⟩

theorem FamTR.circuit0 {c d : Fin K → ℕ} (C : Circuit n) (htoff : C.count .TOFF = 0)
    (h : ∀ y, C.eval.1.mulVec (SelectSwapQROM.ket (toBA (c y))) =
      SelectSwapQROM.ket (toBA (d y))) :
    FamTR v c d (fun _ ↦ 0) (.circuit C : DynamicCircuit Var n) :=
  FamTR.circuit C htoff fun y ↦ by rw [h y, bitSign_zero', one_smul]

theorem FamTR.identity (c : Fin K → ℕ) :
    FamTR v c c (fun _ ↦ 0) (.circuit .identity : DynamicCircuit Var n) :=
  FamTR.circuit0 _ rfl fun y ↦ by
    rw [Circuit.eval_identity, Submonoid.coe_one, Matrix.one_mulVec]

end FamTR

/-! ## CNOT lists on codes -/

/-- `liCnots` on codes. -/
def cnotsCode {n : ℕ} : List (Wire n × Wire n) → ℕ → ℕ
  | [], x => x
  | p :: ps, x => if p.1 = p.2 then cnotsCode ps x else cnotsCode ps (cnotCode p.1.val p.2.val x)

theorem ket_liCnots {n : ℕ} (ps : List (Wire n × Wire n)) (x : ℕ) :
    (liCnots ps).eval.1.mulVec (SelectSwapQROM.ket (toBA x)) =
      SelectSwapQROM.ket (toBA (cnotsCode ps x)) := by
  induction ps generalizing x with
  | nil => rw [liCnots, Circuit.eval_identity, Submonoid.coe_one, Matrix.one_mulVec]; rfl
  | cons p ps ih =>
    simp only [liCnots, cnotsCode]
    by_cases h : p.1 = p.2
    · rw [dif_pos h, if_pos h, ih]
    · rw [dif_neg h, if_neg h, eval_seq_mv, SelectSwapQROM.ket_CNOT, ← toBA_cnotCode, ih]

theorem ket_X_code {n : ℕ} (q : Wire n) (x : ℕ) :
    (Circuit.X q).eval.1.mulVec (SelectSwapQROM.ket (toBA x)) =
      SelectSwapQROM.ket (toBA (x ^^^ 2 ^ q.val)) := by
  rw [SelectSwapQROM.ket_X, toBA_xor_two_pow]

section Cnots
variable {Var : Type} [Fintype Var] [DecidableEq Var] {n K : ℕ} {v : Var}

theorem FamTR.liCnots (c : Fin K → ℕ) (ps : List (Wire n × Wire n)) :
    FamTR v c (fun y ↦ cnotsCode ps (c y)) (fun _ ↦ 0)
      (.circuit (liCnots ps) : DynamicCircuit Var n) :=
  FamTR.circuit0 _ (liCnots_count_toff ps) fun y ↦ ket_liCnots ps (c y)

end Cnots

/-! ## Measured erase in family form -/

section Erase
variable {Var : Type} [Fintype Var] [DecidableEq Var] {n K : ℕ}

/-- A measured X-erase of wire `q` (unitary `xorWireUnitary q f`) as a `TransRealizes` step, from
its clean-restriction identity, when every pre state satisfies `β q = f β`. -/
theorem transRealizes_erase (v : Var) (q : Wire n) (f : BitAssignment n → ZMod 2)
    (hf : ∀ β b, f (Function.update β q b) = f β) (P : DynamicCircuit Var n)
    (A B : BitAssignment n → Bool) (htoff : P.count .TOFF = 0)
    (hupd : ∀ Θ : QCAssertion Var (2 ^ n), (∀ σ val, Θ (update σ v val) = Θ σ) →
      ∀ σ val, wp P.compile Θ (update σ v val) = wp P.compile Θ σ)
    (hP : ∀ Θ : QCAssertion Var (2 ^ n), (∀ σ val, Θ (update σ v val) = Θ σ) →
      restrictAssertionToCleanFinset (qcWpQAssign (xorWireUnitary q f hf) (wp P.compile Θ)) {q} =
        restrictAssertionToCleanFinset Θ {q})
    (hA : ∀ γ, A γ = true → γ q = f γ)
    (hmap : (xorWireUnitary q f hf).1 * GroupUnary.predProj A =
      GroupUnary.predProj B * (xorWireUnitary q f hf).1) :
    TransRealizes v A B (xorWireUnitary q f hf) P where
  toff_zero := htoff
  map_proj := hmap
  update_self := hupd
  wp_eq Θ hΘ := by
    have hXh : (xorWireUnitary q f hf).1ᴴ = (xorWireUnitary q f hf).1 :=
      XMeasCircuit.xorWireUnitary_conjTranspose q f hf
    have hXX : (xorWireUnitary q f hf).1 * (xorWireUnitary q f hf).1 = 1 :=
      congrArg Subtype.val (XMeasCircuit.xorWireUnitary_mul_self q f hf)
    have hK : GroupUnary.predProj A * (xorWireUnitary q f hf).1 * cleanFinsetProj {q} =
        GroupUnary.predProj A * (xorWireUnitary q f hf).1 := by
      refine SelectSwapQROM.matrix_ext_ket fun β ↦ ?_
      simp only [← Matrix.mulVec_mulVec, ket_cleanFinset]
      by_cases hβ : β q = 0
      · rw [if_pos (by simpa using hβ)]
      · rw [if_neg (by simpa using hβ), Matrix.mulVec_zero, Matrix.mulVec_zero, ket_xorWire,
          predProj_mulVec_ket, if_neg]
        intro hγ
        have h1 := hA _ hγ
        rw [update_self, hf] at h1
        exact hβ (by simpa using h1)
    funext σ
    apply Subtype.ext
    have h1 := congrArg Subtype.val (congrFun (hP Θ hΘ) σ)
    simp only [XMeasCircuit.restrictAssertionToCleanFinset_coe, qcWpQAssign, qcQAssignObsMap,
      Observable.conj_coe, Unitary.coe_star, Matrix.star_eq_conjTranspose, conj_conj] at h1
    simp only [GroupUnary.restrictPred_coe, qcWpQAssign, qcQAssignObsMap, Observable.conj_coe,
      Unitary.coe_star, Matrix.star_eq_conjTranspose, conj_conj]
    rw [hXh] at h1 ⊢
    calc (wp P.compile Θ σ).1.conj (GroupUnary.predProj A)
        = (wp P.compile Θ σ).1.conj (GroupUnary.predProj A * (xorWireUnitary q f hf).1 *
            cleanFinsetProj {q} * (xorWireUnitary q f hf).1) := by
          rw [hK, Matrix.mul_assoc, hXX, Matrix.mul_one]
      _ = ((wp P.compile Θ σ).1.conj (cleanFinsetProj {q} * (xorWireUnitary q f hf).1)).conj
            (GroupUnary.predProj A * (xorWireUnitary q f hf).1) := by
          rw [conj_conj]; simp only [Matrix.mul_assoc]
      _ = ((Θ σ).1.conj (cleanFinsetProj {q})).conj
            (GroupUnary.predProj A * (xorWireUnitary q f hf).1) := by rw [h1]
      _ = (Θ σ).1.conj (GroupUnary.predProj A * (xorWireUnitary q f hf).1) := by
          rw [conj_conj, hK]

/-- Family form of a measured X-erase: members satisfy `β q = f β`; bit `q` is cleared. -/
theorem FamTR.ofErase (v : Var) (q : Wire n) (f : BitAssignment n → ZMod 2)
    (hf : ∀ β b, f (Function.update β q b) = f β) (P : DynamicCircuit Var n) (c : Fin K → ℕ)
    (htoff : P.count .TOFF = 0)
    (hupd : ∀ Θ : QCAssertion Var (2 ^ n), (∀ σ val, Θ (update σ v val) = Θ σ) →
      ∀ σ val, wp P.compile Θ (update σ v val) = wp P.compile Θ σ)
    (hP : ∀ Θ : QCAssertion Var (2 ^ n), (∀ σ val, Θ (update σ v val) = Θ σ) →
      restrictAssertionToCleanFinset (qcWpQAssign (xorWireUnitary q f hf) (wp P.compile Θ)) {q} =
        restrictAssertionToCleanFinset Θ {q})
    (hc : ∀ y, (toBA (c y) : BitAssignment n) q = f (toBA (c y))) :
    FamTR v c (fun y ↦ clearCode q.val (c y)) (fun _ ↦ 0) P := by
  have hk : ∀ y, (xorWireUnitary q f hf).1.mulVec (SelectSwapQROM.ket (toBA (c y))) =
      bitSign 0 • SelectSwapQROM.ket (toBA (clearCode q.val (c y))) := by
    intro y
    rw [ket_xorWire, bitSign_zero', one_smul, toBA_clearCode, ← hc y, zmod2_add_self]
  refine ⟨xorWireUnitary q f hf, transRealizes_erase v q f hf P _ _ htoff hupd hP ?_
    (mapProj_of_fam _ c _ (fun _ ↦ 0) hk), hk⟩
  intro γ hγ
  obtain ⟨y, rfl⟩ := (famPred_iff c γ).1 hγ
  exact hc y

end Erase

/-! ## Measured bank inverse on codes -/

/-- Structural side condition of one erase `(ctrl, parent, right)`. -/
def eraseWOk {n : ℕ} (c p r : Wire n) : Bool := decide (c = p ∨ (r ≠ c ∧ r ≠ p))

/-- Per-code check of one erase: the right child equals `ctrl ∧ parent`. -/
def eraseCzOk {n : ℕ} (c p r : Wire n) (x : ℕ) : Bool :=
  decide (c = p) || (x.testBit r.val == (x.testBit c.val && x.testBit p.val))

/-- `liEraseCz` on codes. -/
def eraseCzCode {n : ℕ} (c p r : Wire n) (x : ℕ) : ℕ := if c = p then x else clearCode r.val x

section Unbank
variable {Var : Type} [Fintype Var] [DecidableEq Var] {n K : ℕ} {v : Var}

theorem FamTR.liEraseCz (c p r : Wire n) (hw : eraseWOk c p r = true) (cc : Fin K → ℕ)
    (hok : ∀ y, eraseCzOk c p r (cc y) = true) :
    FamTR v cc (fun y ↦ eraseCzCode c p r (cc y)) (fun _ ↦ 0) (liEraseCz v c p r) := by
  unfold QC14.RouteA.Prep.Route.liEraseCz
  by_cases h : c = p
  · rw [dif_pos h]
    exact (FamTR.identity cc).congr (fun y ↦ by simp [eraseCzCode, h]) (fun _ ↦ rfl)
  · rw [dif_neg h]
    have hw' : r ≠ c ∧ r ≠ p := by
      simpa [eraseWOk, h] using hw
    refine (FamTR.ofErase v r (andFn c p) (andFn_update hw'.1 hw'.2) _ cc ?_ ?_ ?_ ?_).congr
      (fun y ↦ by simp [eraseCzCode, h]) (fun _ ↦ rfl)
    · rw [XMeasCircuit.count_xMeasUnloadWireDyn_toff]; simp
    · intro Θ _ σ val; exact XMeasCircuit.wp_xMeasUnloadWireDyn_update_self v r _ Θ σ val
    · intro Θ hΘ
      exact restrict_wp_xorWire_xMeasUnload_cz v r c p hw'.1 hw'.2 h {r}
        (Finset.mem_singleton_self r) Θ hΘ
    · intro y
      have hy := hok y
      simp only [eraseCzOk, h, decide_false, Bool.false_or, beq_iff_eq] at hy
      rw [andFn, toBA_mul, ← hy, toBA_apply]

/-- Structural side conditions of an unsplit list. -/
def unsplitWOk {n : ℕ} (ts : List (Wire n × Wire n × Wire n)) : Bool :=
  ts.all fun t ↦ eraseWOk t.1 t.2.1 t.2.2

/-- `liUnsplit` on codes. -/
def unsplitCode {n : ℕ} : List (Wire n × Wire n × Wire n) → ℕ → ℕ
  | [], x => x
  | t :: ts, x => unsplitCode ts (eraseCzCode t.1 t.2.1 t.2.2 (cnotsCode [(t.2.2, t.2.1)] x))

/-- Per-code checks of an unsplit list. -/
def unsplitOk {n : ℕ} : List (Wire n × Wire n × Wire n) → ℕ → Bool
  | [], _ => true
  | t :: ts, x => eraseCzOk t.1 t.2.1 t.2.2 (cnotsCode [(t.2.2, t.2.1)] x) &&
      unsplitOk ts (eraseCzCode t.1 t.2.1 t.2.2 (cnotsCode [(t.2.2, t.2.1)] x))

theorem FamTR.liUnsplit (ts : List (Wire n × Wire n × Wire n)) (hw : unsplitWOk ts = true)
    (cc : Fin K → ℕ) (hok : ∀ y, unsplitOk ts (cc y) = true) :
    FamTR v cc (fun y ↦ unsplitCode ts (cc y)) (fun _ ↦ 0) (liUnsplit v ts) := by
  induction ts generalizing cc with
  | nil => exact FamTR.identity cc
  | cons t ts ih =>
    simp only [unsplitWOk, List.all_cons, Bool.and_eq_true] at hw
    have hok1 : ∀ y, eraseCzOk t.1 t.2.1 t.2.2 (cnotsCode [(t.2.2, t.2.1)] (cc y)) = true :=
      fun y ↦ by have := hok y; simp only [unsplitOk, Bool.and_eq_true] at this; exact this.1
    have hok2 : ∀ y, unsplitOk ts (eraseCzCode t.1 t.2.1 t.2.2
        (cnotsCode [(t.2.2, t.2.1)] (cc y))) = true :=
      fun y ↦ by have := hok y; simp only [unsplitOk, Bool.and_eq_true] at this; exact this.2
    refine ((FamTR.liCnots cc [(t.2.2, t.2.1)]).seq
      ((FamTR.liEraseCz t.1 t.2.1 t.2.2 hw.1 _ hok1).seq (ih hw.2 _ hok2))).congr
      (fun y ↦ rfl) (fun _ ↦ by simp)

/-- One inverse level: its unsplit list and the CNOT list undoing its fix. -/
abbrev LiUnlevel (n : ℕ) := List (Wire n × Wire n × Wire n) × List (Wire n × Wire n)

def unlevelsWOk {n : ℕ} (us : List (LiUnlevel n)) : Bool := us.all fun u ↦ unsplitWOk u.1

def unlevelsCode {n : ℕ} : List (LiUnlevel n) → ℕ → ℕ
  | [], x => x
  | u :: us, x => unlevelsCode us (cnotsCode u.2 (unsplitCode u.1 x))

def unlevelsOk {n : ℕ} : List (LiUnlevel n) → ℕ → Bool
  | [], _ => true
  | u :: us, x => unsplitOk u.1 x && unlevelsOk us (cnotsCode u.2 (unsplitCode u.1 x))

theorem FamTR.liUnlevels (us : List (LiUnlevel n)) (hw : unlevelsWOk us = true)
    (cc : Fin K → ℕ) (hok : ∀ y, unlevelsOk us (cc y) = true) :
    FamTR v cc (fun y ↦ unlevelsCode us (cc y)) (fun _ ↦ 0) (liUnlevels v us) := by
  induction us generalizing cc with
  | nil => exact FamTR.identity cc
  | cons u us ih =>
    simp only [unlevelsWOk, List.all_cons, Bool.and_eq_true] at hw
    have hok1 : ∀ y, unsplitOk u.1 (cc y) = true :=
      fun y ↦ by have := hok y; simp only [unlevelsOk, Bool.and_eq_true] at this; exact this.1
    have hok2 : ∀ y, unlevelsOk us (cnotsCode u.2 (unsplitCode u.1 (cc y))) = true :=
      fun y ↦ by have := hok y; simp only [unlevelsOk, Bool.and_eq_true] at this; exact this.2
    refine ((FamTR.liUnsplit u.1 hw.1 cc hok1).seq
      ((FamTR.liCnots _ u.2).seq (ih hw.2 _ hok2))).congr
      (fun y ↦ rfl) (fun _ ↦ by simp)

/-- `liUnbankDyn` on codes. -/
def unbankCode {n : ℕ} (top r0 r1 : Wire n) (us : List (LiUnlevel n))
    (fin : List (Wire n × Wire n)) (x : ℕ) : ℕ :=
  cnotsCode [(top, r0), (top, r1)] (unlevelsCode us (cnotsCode fin x) ^^^ 2 ^ r0.val)

/-- Generic measured bank inverse: from the structural checks and the per-code checks of the
erases, `liUnbankDyn` transports any family along `unbankCode`, with no phase. -/
theorem FamTR.liUnbankDyn (top r0 r1 : Wire n) (us : List (LiUnlevel n))
    (fin : List (Wire n × Wire n)) (hw : unlevelsWOk us = true) (cc : Fin K → ℕ)
    (hok : ∀ y, unlevelsOk us (cnotsCode fin (cc y)) = true) :
    FamTR v cc (fun y ↦ unbankCode top r0 r1 us fin (cc y)) (fun _ ↦ 0)
      (liUnbankDyn v top r0 r1 us fin) := by
  have hlast : FamTR v (fun y ↦ unlevelsCode us (cnotsCode fin (cc y)))
      (fun y ↦ unbankCode top r0 r1 us fin (cc y)) (fun _ ↦ 0)
      (.circuit (Circuit.X r0 ;;ᶜ QC14.RouteA.Prep.Route.liCnots [(top, r0), (top, r1)]) : DynamicCircuit Var n) := by
    refine FamTR.circuit0 _ ?_ fun y ↦ ?_
    · rw [Circuit.count_seq, liCnots_count_toff]; rfl
    · rw [eval_seq_mv, ket_X_code, ket_liCnots]; rfl
  refine ((FamTR.liCnots cc fin).seq ((FamTR.liUnlevels us hw _ hok).seq hlast)).congr
    (fun y ↦ rfl) (fun _ ↦ by simp)

end Unbank

end QC14.RouteA.Prep.Route
