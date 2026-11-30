/-
QC14 route A, unit U6 phase 3: paired-plane leaf.
-/
module

public import THC.RouteA.Prep.Route.PairedPlanes
public import THC.RouteA.Select.PrefixStep

/-!
# Li inner PREP, phase 3: paired-plane leaf

Statements frozen in `Spec_frozen.lean`; see `Bank/Tree` for the certificate format.
-/

@[expose] public section

namespace QC14.RouteA.Prep.Inner
open QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution
open QC14.RouteA.Select.Prefix (ketPredProj ketMapOp SubspaceStepU)
open Operator Matrix QProg
open scoped Matrix ComplexOrder MatrixOrder Circuit.Notation

/-! ## Paired-plane leaf -/

/-- One column pair of a plane: row-mask parity wires `A`, `B` and column rails `u`, `v`. -/
abbrev PairData (n : ℕ) (t : Wire n) : Type :=
  List (Route.CtrlWire n t) × List (Route.CtrlWire n t) × Route.CtrlWire n t × Route.CtrlWire n t

/-- Affine forms of a pair: `U = A ⊕ v`, `V = B ⊕ u`. -/
def pairForms {n : ℕ} {t : Wire n} (p : PairData n t) : Route.AffPair (Route.CtrlWire n t) :=
  ((false, p.1 ++ [p.2.2.2]), (false, p.2.1 ++ [p.2.2.1]))

/-- Plane leaf: the Lempel gadget on helper `t` (prefix rule; `T` on the positive parities, `T†`
on the negative ones, between `H` gates). -/
def pairLeafC {n : ℕ} (t : Wire n) (ps : List (PairData n t)) : Circuit n :=
  Route.hGadLempelC t (ps.map pairForms)

/-- Parity of a wire list. -/
def parZ {n : ℕ} {t : Wire n} (β : BitAssignment n) (l : List (Route.CtrlWire n t)) : ZMod 2 :=
  (l.map fun c ↦ β c.1).sum

/-- Loaded bit `⊕ᵢ (Aᵢ uᵢ ⊕ Bᵢ vᵢ)`. -/
def pairBit {n : ℕ} {t : Wire n} (ps : List (PairData n t)) (β : BitAssignment n) : ZMod 2 :=
  (ps.map fun p ↦ parZ β p.1 * β p.2.2.1.1 + parZ β p.2.1 * β p.2.2.2.1).sum

/-- Affine correction `⊕ᵢ Aᵢ Bᵢ`. -/
def pairAff {n : ℕ} {t : Wire n} (ps : List (PairData n t)) (β : BitAssignment n) : ZMod 2 :=
  (ps.map fun p ↦ parZ β p.1 * parZ β p.2.1).sum

/-- Helper content after the leaf. -/
def pairVal {n : ℕ} {t : Wire n} (ps : List (PairData n t)) (β : BitAssignment n) : ZMod 2 :=
  pairBit ps β + pairAff ps β

/-- Carry sign exponent left by the leaf. -/
def pairSign {n : ℕ} (t : Wire n) (ps : List (PairData n t)) (β : BitAssignment n) : ZMod 2 :=
  Route.b2z (Route.hGadLempelSign t (ps.map pairForms) β)

/-! ### Parity helpers -/

theorem parZ_nil {n : ℕ} {t : Wire n} (β : BitAssignment n) :
    parZ β ([] : List (Route.CtrlWire n t)) = 0 := by
  simp [parZ]

theorem parZ_cons {n : ℕ} {t : Wire n} (β : BitAssignment n) (c : Route.CtrlWire n t)
    (l : List (Route.CtrlWire n t)) : parZ β (c :: l) = β c.1 + parZ β l := by
  simp [parZ]

theorem parZ_append {n : ℕ} {t : Wire n} (β : BitAssignment n) (l₁ l₂ : List (Route.CtrlWire n t)) :
    parZ β (l₁ ++ l₂) = parZ β l₁ + parZ β l₂ := by
  simp [parZ, List.map_append, List.sum_append]

theorem b2z_evLin {n : ℕ} {t : Wire n} (β : BitAssignment n) :
    ∀ l : List (Route.CtrlWire n t),
      Route.b2z (Route.evLin (fun c ↦ Route.z2b (β c.1)) l) = parZ β l
  | [] => by rw [parZ_nil]; rfl
  | c :: l => by
      rw [Route.evLin, Route.b2z_xor, Route.b2z_z2b, b2z_evLin β l, parZ_cons]

theorem b2z_evStep_form {n : ℕ} {t : Wire n} (β : BitAssignment n) (l : List (Route.CtrlWire n t)) :
    Route.b2z (Route.evStep (fun c ↦ Route.z2b (β c.1)) (false, l)) = parZ β l := by
  rw [Route.evStep, Bool.xor_false, b2z_evLin]

/-- Signed parity identity: the gadget's pair product equals the loaded bit plus the affine
correction when every column pair is at most one-hot. -/
theorem xorPairs_pairForms {n : ℕ} {t : Wire n} (ps : List (PairData n t)) (β : BitAssignment n)
    (huv : ∀ p ∈ ps, β p.2.2.1.1 * β p.2.2.2.1 = 0) :
    Route.b2z (Route.xorPairs (fun c ↦ Route.z2b (β c.1)) (ps.map pairForms)) = pairVal ps β := by
  induction ps with
  | nil => simp [Route.xorPairs, pairVal, pairBit, pairAff, Route.b2z]
  | cons p ps ih =>
      obtain ⟨A, B, u, v⟩ := p
      have ih' := ih fun q hq ↦ huv q (List.mem_cons_of_mem _ hq)
      have h : β u.1 * β v.1 = 0 := huv (A, B, u, v) (by simp)
      show Route.b2z (xor (Route.evStep (fun c ↦ Route.z2b (β c.1)) (false, A ++ [v]) &&
          Route.evStep (fun c ↦ Route.z2b (β c.1)) (false, B ++ [u]))
        (Route.xorPairs (fun c ↦ Route.z2b (β c.1)) (ps.map pairForms))) = _
      rw [Route.b2z_xor, Route.b2z_and, b2z_evStep_form, b2z_evStep_form, ih', parZ_append,
        parZ_append, parZ_cons, parZ_cons, parZ_nil]
      have e : pairVal ((A, B, u, v) :: ps) β =
          (parZ β A * β u.1 + parZ β B * β v.1) + parZ β A * parZ β B + pairVal ps β := by
        simp only [pairVal, pairBit, pairAff, List.map_cons, List.sum_cons]
        ring
      rw [e]
      linear_combination h

theorem pairLeafC_ket {n : ℕ} (t : Wire n) (ps : List (PairData n t)) (β : BitAssignment n)
    (ht0 : β t = 0) (huv : ∀ p ∈ ps, β p.2.2.1.1 * β p.2.2.2.1 = 0) :
    (pairLeafC t ps).eval.1.mulVec (XMeasCircuit.ket β) =
      SelectSwapQROM.bitSign (pairSign t ps β) •
        XMeasCircuit.ket (Function.update β t (pairVal ps β)) := by
  rw [pairLeafC, Route.ket_hGadLempelC t _ β ht0, xorPairs_pairForms ps β huv]
  rfl

theorem pairLeafC_count {n : ℕ} (t : Wire n) (ps : List (PairData n t)) :
    (pairLeafC t ps).count .T = 2 * ps.length + 2 ∧ (pairLeafC t ps).count .TOFF = 0 := by
  refine ⟨?_, Route.count_hGadLempelC_toff t _⟩
  rw [pairLeafC, Route.count_hGadLempelC_t, List.length_map]

theorem pairLeaf_lens {n : ℕ} (t : Wire n) (ps : List (PairData n t)) :
    (Route.lempelSch (ps.map pairForms)).1.length = ps.length + 1 ∧
      (Route.lempelSch (ps.map pairForms)).2.1.length = ps.length + 1 := by
  have h := Route.lempel_lens (ps.map pairForms)
  rw [List.length_map] at h
  exact h

/-- Li plane: 29 pairs, 30 positive and 30 negative parities, 60 T. -/
theorem pairLeaf_li {n : ℕ} (t : Wire n) (ps : List (PairData n t)) (hps : ps.length = 29) :
    (Route.lempelSch (ps.map pairForms)).1.length = 30 ∧
      (Route.lempelSch (ps.map pairForms)).2.1.length = 30 ∧ (pairLeafC t ps).count .T = 60 := by
  obtain ⟨h1, h2⟩ := pairLeaf_lens t ps
  rw [hps] at h1 h2
  exact ⟨h1, h2, by rw [(pairLeafC_count t ps).1, hps]⟩

/-- Sequence of plane leaves on one helper. -/
def planesC {n : ℕ} (t : Wire n) : List (List (PairData n t)) → Circuit n
  | [] => .identity
  | ps :: pss => pairLeafC t ps ;;ᶜ planesC t pss

/-- 14 Li planes of 29 pairs: 840 T, 0 TOFF. -/
theorem planesC_li {n : ℕ} (t : Wire n) (pss : List (List (PairData n t))) (h14 : pss.length = 14)
    (h29 : ∀ ps ∈ pss, ps.length = 29) :
    (planesC t pss).count .T = 840 ∧ (planesC t pss).count .TOFF = 0 := by
  have key : ∀ l : List (List (PairData n t)), (∀ ps ∈ l, ps.length = 29) →
      (planesC t l).count .T = 60 * l.length ∧ (planesC t l).count .TOFF = 0 := by
    intro l hl
    induction l with
    | nil => simp [planesC]
    | cons ps l ih =>
        have ih' := ih fun q hq ↦ hl q (List.mem_cons_of_mem _ hq)
        have hc := pairLeafC_count t ps
        rw [hl ps (by simp)] at hc
        simp [planesC, hc.1, hc.2, ih'.1, ih'.2]; omega
  have h := key pss h29
  rw [h14] at h
  exact h

theorem pairVal_update {n : ℕ} (t : Wire n) (ps : List (PairData n t)) :
    ∀ (β : BitAssignment n) (b : ZMod 2), pairVal ps (Function.update β t b) = pairVal ps β := by
  intro β b
  have hz : ∀ c : Route.CtrlWire n t, Function.update β t b c.1 = β c.1 :=
    fun c ↦ Function.update_of_ne c.2 _ _
  simp only [pairVal, pairBit, pairAff, parZ, hz]

/-- Helper erase: X-measure `t` with a phase fix for the helper content; the helper ends clean. -/
theorem pairErase_step {Var : Type} [Fintype Var] [DecidableEq Var] {n : ℕ} (v : Var) (t : Wire n)
    (ps : List (PairData n t)) (cFix : Circuit n)
    (hFix : cFix.eval = XMeasCircuit.phaseFlipUnitary (pairVal ps))
    (R : Operator (2 ^ n)) (hR : XMeasCircuit.cleanFinsetProj {t} * R = R) :
    SubspaceStepU ((XMeasCircuit.xorWireUnitary t (pairVal ps) (pairVal_update t ps)).1 * R) R
      (XMeasCircuit.xMeasUnloadWireDyn v t (.circuit cFix)) := by
  exact Select.Prefix.SubspaceStepU.xMeasUnload_circuit v t (pairVal ps) (pairVal_update t ps)
    cFix hFix hR

/-- Two-pair instance with `A = B = 1`: helper wire 0, mask wire 1, rails 2..5, column 0 hot. -/
def exPairs : List (PairData 6 0) :=
  [([⟨1, by decide⟩], [⟨1, by decide⟩], ⟨2, by decide⟩, ⟨3, by decide⟩),
   ([⟨1, by decide⟩], [⟨1, by decide⟩], ⟨4, by decide⟩, ⟨5, by decide⟩)]

/-- Mask wire `1 = 1`, rail `u₀ = 1`, every other wire `0`. -/
def exPairBeta : BitAssignment 6 := ![0, 1, 1, 0, 0, 0]

theorem exPairs_val : pairBit exPairs exPairBeta = 1 ∧ pairAff exPairs exPairBeta = 0 ∧
    pairVal exPairs exPairBeta = 1 ∧ (∀ p ∈ exPairs, exPairBeta p.2.2.1.1 * exPairBeta p.2.2.2.1 = 0) := by
  decide +kernel

end QC14.RouteA.Prep.Inner
