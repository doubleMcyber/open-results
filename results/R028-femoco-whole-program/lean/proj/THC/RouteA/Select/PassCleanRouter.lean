/-
Copyright 2026 Google LLC

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.

Modified 2026 (QC14 route A): new router frame lemmas for the Li select pass (U7 phase H).
-/
module

public import THC.RouteA.Select.PassCleanBridge
public import THC.RouteA.Select.PassCircuit
public import THC.RouteA.Select.RouterWP

/-!
# `PassCleanRouter`: frame algebra of the Li router compute (QC14 route A, U7 H)

A basis map `f` is *local* to a wire set `A` when it fixes every wire outside `A` and its values
on `A` depend only on the input on `A`. The Li router assignment is local to the router wires.
The compute map `K = ketMapOp clean (ket ∘ f)` of a local `f` with an `A`-local predicate commutes
with every operator embedded on a register disjoint from `A`. The clean-projector identities of
the sandwich (`subspaceStepU_sandwich`) for the canonical layout follow.
-/

@[expose] public section

namespace QC14.RouteA.Select.Pass

open QuantumComputationSpecs QuantumComputationSpecs.Algorithms
  QuantumComputationSpecs.Algorithms.P450GroundEnergy
  QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution
open QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution.SelectSwapQROM (zeroProjOn)
open QuantumComputation.Specs
open QC14.RouteA.Select.Prefix QC14.RouteA.Select.Router
open Operator Matrix QProg
open scoped Matrix ComplexOrder MatrixOrder

/-! ## Basis kets under an embedded register operator -/

/-- `β` with register `r` overwritten by `γ`. -/
noncomputable def passWrite {n k : ℕ} (β : BitAssignment n) (r : QRegister k n)
    (γ : BitAssignment k) : BitAssignment n :=
  basisBits n (r.replaceIndex ((basisBits n).symm β) ((basisBits k).symm γ))

@[simp]
theorem passWrite_apply_reg {n k : ℕ} (β : BitAssignment n) (r : QRegister k n)
    (γ : BitAssignment k) (i : Fin k) : passWrite β r γ (r i) = γ i := by
  simp [passWrite, QRegister.basisBits_replaceIndex_apply]

theorem passWrite_apply_of_not_mem {n k : ℕ} (β : BitAssignment n) (r : QRegister k n)
    (γ : BitAssignment k) (w : Wire n) (hw : w ∉ Set.range r.wires) :
    passWrite β r γ w = β w := by
  simp [passWrite, QRegister.basisBits_replaceIndex_of_not_mem _ _ _ _ hw]

/-- Local basis index of register `r` in `β`. -/
noncomputable abbrev passLocalIdx {n k : ℕ} (r : QRegister k n) (β : BitAssignment n) :
    Fin (2 ^ k) :=
  (basisBits k).symm (fun i ↦ β (r i))

/-- Expansion of an embedded operator on a basis ket (copy of `JWPauliAux.embedMatrix_mulVec_ket`
in the `XMeasCircuit.ket` form). -/
theorem passEmbed_mulVec_ket {n k : ℕ} (r : QRegister k n)
    (A : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℂ) (β : BitAssignment n) :
    r.embedMatrix A *ᵥ XMeasCircuit.ket β =
      ∑ l : Fin (2 ^ k), A l (passLocalIdx r β) • XMeasCircuit.ket (passWrite β r (basisBits k l)) := by
  have hext : r.extractIndex ((basisBits n).symm β) = passLocalIdx r β := by
    simp [QRegister.extractIndex]
  have hcol (j : Fin (2 ^ k)) :
      A *ᵥ Pi.single j 1 = ∑ l : Fin (2 ^ k), A l j • Pi.single l 1 := by
    funext x
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  rw [XMeasCircuit.ket, basisState, r.embedMatrix_mulVec_single_factors, hext, hcol,
    QRegister.tensorState_sum_left]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [QRegister.tensorState_smul_left, QRegister.tensorState_single_replaceIndex]
  simp [passWrite, XMeasCircuit.ket, basisState]

/-! ## Local basis maps -/

/-- `g` fixes every wire outside `A`, and its values on `A` depend only on the input on `A`. -/
def PassLocal {n : ℕ} (A : Set (Wire n)) (g : BitAssignment n → BitAssignment n) : Prop :=
  (∀ β q, q ∉ A → g β q = β q) ∧
    ∀ β β', (∀ q ∈ A, β q = β' q) → ∀ q ∈ A, g β q = g β' q

theorem passLocal_id {n : ℕ} (A : Set (Wire n)) : PassLocal A (fun β ↦ β) :=
  ⟨fun _ _ _ ↦ rfl, fun _ _ h q hq ↦ h q hq⟩

theorem PassLocal.comp {n : ℕ} {A : Set (Wire n)} {f g : BitAssignment n → BitAssignment n}
    (hf : PassLocal A f) (hg : PassLocal A g) : PassLocal A (fun β ↦ g (f β)) :=
  ⟨fun β q hq ↦ by show g (f β) q = β q; rw [hg.1 _ q hq, hf.1 _ q hq],
    fun β β' h q hq ↦ hg.2 _ _ (fun q' hq' ↦ hf.2 β β' h q' hq') q hq⟩

theorem passLocal_update {n : ℕ} {A : Set (Wire n)} {t : Wire n} (ht : t ∈ A)
    (F : BitAssignment n → ZMod 2) (hF : ∀ β β', (∀ q ∈ A, β q = β' q) → F β = F β') :
    PassLocal A (fun β ↦ Function.update β t (F β)) := by
  refine ⟨fun β q hq ↦ ?_, fun β β' h q hq ↦ ?_⟩
  · show Function.update β t (F β) q = β q
    exact Function.update_of_ne (fun e ↦ hq (by rw [e]; exact ht)) _ _
  · by_cases e : q = t
    · subst e
      simp only [Function.update_self]
      exact hF β β' h
    · simp only [Function.update_of_ne e]
      exact h q hq

/-- A relocated router gate is local to the range of the relocation. -/
theorem rGate_map_passLocal {k W : ℕ} (R : QRegister k W) (g : RGate k) :
    PassLocal (Set.range R.wires) (RGate.map R.wires g).step := by
  cases g with
  | x t =>
    show PassLocal _ (fun β ↦ Function.update β (R.wires t) (β (R.wires t) + 1))
    exact passLocal_update (Set.mem_range_self t) _ fun β β' h ↦ by rw [h _ (Set.mem_range_self t)]
  | cnot c t _ =>
    show PassLocal _ (fun β ↦ Function.update β (R.wires t) (β (R.wires t) + β (R.wires c)))
    exact passLocal_update (Set.mem_range_self t) _ fun β β' h ↦ by
      rw [h _ (Set.mem_range_self t), h _ (Set.mem_range_self c)]
  | tand a b t _ _ _ =>
    show PassLocal _
      (fun β ↦ Function.update β (R.wires t) (β (R.wires t) + β (R.wires a) * β (R.wires b)))
    exact passLocal_update (Set.mem_range_self t) _ fun β β' h ↦ by
      rw [h _ (Set.mem_range_self t), h _ (Set.mem_range_self a), h _ (Set.mem_range_self b)]

theorem rRun_passLocal {n : ℕ} {A : Set (Wire n)} :
    ∀ gs : List (RGate n), (∀ g ∈ gs, PassLocal A g.step) → PassLocal A (rRun gs)
  | [], _ => passLocal_id A
  | g :: gs, h =>
    (h g (List.mem_cons_self ..)).comp
      (rRun_passLocal gs fun g' hg' ↦ h g' (List.mem_cons_of_mem _ hg'))

theorem prefixVal_congr {n w : ℕ} (L : PrefixLayout n w) {β β' : BitAssignment n}
    (h : ∀ i, β (L.addr i) = β' (L.addr i)) : ∀ d, prefixVal L β d = prefixVal L β' d
  | 0 => rfl
  | d + 1 => by
    simp only [prefixVal, prefixVal_congr L h d]
    split_ifs with hd
    · rw [h ⟨d, hd⟩]
    · rfl

theorem prefixAssign_passLocal {n w : ℕ} (L : PrefixLayout n w) {A : Set (Wire n)}
    (hA : ∀ i, L.addr i ∈ A) (hN : ∀ d j, L.node d j ∈ A) : PassLocal A (prefixAssign L) := by
  refine ⟨fun β q hq ↦ ?_, fun β β' h q hq ↦ ?_⟩
  · have hn : ¬ ∃ d : Fin w, ∃ j : Fin (2 ^ (d.val + 1)), L.node d j = q :=
      fun ⟨d, j, e⟩ ↦ hq (e ▸ hN d j)
    have hn' : ¬ ∃ d : Fin w, ∃ j : Fin (2 ^ (d.val + 1)),
        L.node d j = q ∧ prefixVal L β (d.val + 1) = j.val :=
      fun ⟨d, j, e, _⟩ ↦ hn ⟨d, j, e⟩
    simp only [prefixAssign, if_neg hn, if_neg hn']
  · have hpv : ∀ d, prefixVal L β d = prefixVal L β' d :=
      prefixVal_congr L fun i ↦ h _ (hA i)
    simp only [prefixAssign, hpv, h q hq]

/-- The Li router assignment is local to the router wires. -/
theorem liRouterAssign_passLocal {W : ℕ} (R : QRegister liRouterWidth W) (pass : Bool) :
    PassLocal (Set.range R.wires) (liRouterAssign R pass) := by
  have hX := prefixAssign_passLocal (liXLayout R) (A := Set.range R.wires)
    (fun _ ↦ ⟨_, rfl⟩) (fun _ _ ↦ ⟨_, rfl⟩)
  have hB := prefixAssign_passLocal (liBLayout R) (A := Set.range R.wires)
    (fun _ ↦ ⟨_, rfl⟩) (fun _ _ ↦ ⟨_, rfl⟩)
  have hR : PassLocal (Set.range R.wires) (rRun (liRouterGates R pass)) :=
    rRun_passLocal _ fun g hg ↦ by
      obtain ⟨g₀, _, rfl⟩ := List.mem_map.1 hg
      exact rGate_map_passLocal R g₀
  have h := hX.comp (hB.comp hR)
  unfold liRouterAssign
  exact h

/-- A local map commutes with overwriting a register disjoint from its wire set. -/
theorem PassLocal.write {n k : ℕ} {A : Set (Wire n)} {g : BitAssignment n → BitAssignment n}
    (hg : PassLocal A g) (r : QRegister k n) (hr : ∀ i, r i ∉ A) (β : BitAssignment n)
    (γ : BitAssignment k) : g (passWrite β r γ) = passWrite (g β) r γ := by
  have hrA : ∀ q ∈ A, q ∉ Set.range r.wires := fun q hq ⟨i, e⟩ ↦ hr i (e ▸ hq)
  funext q
  by_cases hq : q ∈ A
  · rw [hg.2 (passWrite β r γ) β (fun q' hq' ↦ passWrite_apply_of_not_mem _ _ _ _ (hrA q' hq')) q hq,
      passWrite_apply_of_not_mem _ _ _ _ (hrA q hq)]
  · rw [hg.1 _ q hq]
    by_cases hqr : q ∈ Set.range r.wires
    · obtain ⟨i, rfl⟩ := hqr
      exact (passWrite_apply_reg _ _ _ i).trans (passWrite_apply_reg _ _ _ i).symm
    · rw [passWrite_apply_of_not_mem _ _ _ _ hqr, passWrite_apply_of_not_mem _ _ _ _ hqr,
        hg.1 _ q hq]

theorem PassLocal.localIdx {n k : ℕ} {A : Set (Wire n)} {g : BitAssignment n → BitAssignment n}
    (hg : PassLocal A g) (r : QRegister k n) (hr : ∀ i, r i ∉ A) (β : BitAssignment n) :
    passLocalIdx r (g β) = passLocalIdx r β := by
  simp only [passLocalIdx, hg.1 _ _ (hr _)]

/-- The compute map of a local basis map with a local clean predicate commutes with every
operator embedded on a register disjoint from the local wires. -/
theorem ketMapOp_local_embed_comm {n k : ℕ} {A : Set (Wire n)} {S : BitAssignment n → Prop}
    {f : BitAssignment n → BitAssignment n} (hf : PassLocal A f)
    (hS : ∀ β β', (∀ q ∈ A, β q = β' q) → (S β ↔ S β')) (r : QRegister k n) (hr : ∀ i, r i ∉ A)
    (B : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℂ) :
    ketMapOp S (fun β ↦ XMeasCircuit.ket (f β)) * r.embedMatrix B =
      r.embedMatrix B * ketMapOp S (fun β ↦ XMeasCircuit.ket (f β)) := by
  classical
  have hrA : ∀ q ∈ A, q ∉ Set.range r.wires := fun q hq ⟨i, e⟩ ↦ hr i (e ▸ hq)
  refine XMeasCircuit.matrix_ext_ket fun β ↦ ?_
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ketMapOp_mulVec_ket, passEmbed_mulVec_ket,
    Matrix.mulVec_sum]
  have hw : ∀ l : Fin (2 ^ k), S (passWrite β r (basisBits k l)) ↔ S β := fun l ↦
    hS _ _ fun q hq ↦ passWrite_apply_of_not_mem _ _ _ _ (hrA q hq)
  by_cases hβ : S β
  · rw [if_pos hβ, passEmbed_mulVec_ket, hf.localIdx r hr]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Matrix.mulVec_smul, ketMapOp_mulVec_ket, if_pos ((hw l).2 hβ), hf.write r hr]
  · rw [if_neg hβ, Matrix.mulVec_zero]
    refine Finset.sum_eq_zero fun l _ ↦ ?_
    rw [Matrix.mulVec_smul, ketMapOp_mulVec_ket, if_neg fun h ↦ hβ ((hw l).1 h), smul_zero]

/-! ## Clean projectors -/

theorem zeroProjOn_eq_ketPredProj {N : ℕ} (S : Finset (Wire N)) :
    zeroProjOn S = ketPredProj (fun β ↦ ∀ w ∈ S, β w = 0) := by
  classical
  unfold zeroProjOn ketPredProj
  congr 1
  funext g
  congr 1

theorem ketPredProj_mul_of_imp {n : ℕ} {S T : BitAssignment n → Prop} (h : ∀ β, T β → S β) :
    ketPredProj S * ketPredProj T = ketPredProj T := by
  classical
  refine XMeasCircuit.matrix_ext_ket fun β ↦ ?_
  rw [← Matrix.mulVec_mulVec, ketPredProj_mulVec_ket T]
  by_cases hT : T β
  · rw [if_pos hT, ketPredProj_mulVec_ket, if_pos (h β hT)]
  · rw [if_neg hT, Matrix.mulVec_zero]

theorem ketMapOp_mul_ketPredProj {n : ℕ} (S T : BitAssignment n → Prop)
    (F : BitAssignment n → (Fin (2 ^ n) → ℂ)) :
    ketMapOp S F * ketPredProj T = ketMapOp (fun β ↦ S β ∧ T β) F := by
  classical
  refine XMeasCircuit.matrix_ext_ket fun β ↦ ?_
  rw [← Matrix.mulVec_mulVec, ketPredProj_mulVec_ket, ketMapOp_mulVec_ket]
  by_cases hT : T β
  · by_cases hS : S β
    · rw [if_pos hT, ketMapOp_mulVec_ket, if_pos hS, if_pos ⟨hS, hT⟩]
    · rw [if_pos hT, ketMapOp_mulVec_ket, if_neg hS, if_neg fun h ↦ hS h.1]
  · rw [if_neg hT, Matrix.mulVec_zero, if_neg fun h ↦ hT h.2]

theorem ketPredProj_mul_ketMapOp_ket {n : ℕ} {S T : BitAssignment n → Prop}
    {f : BitAssignment n → BitAssignment n} (h : ∀ β, S β → T (f β)) :
    ketPredProj T * ketMapOp S (fun β ↦ XMeasCircuit.ket (f β)) =
      ketMapOp S (fun β ↦ XMeasCircuit.ket (f β)) := by
  classical
  rw [mul_ketMapOp]
  exact ketMapOp_congr fun β hβ ↦ by rw [ketPredProj_mulVec_ket, if_pos (h β hβ)]

/-! ## The canonical layout -/

/-- Scratch wires the router does not touch. -/
noncomputable def liPassFreeScratch : Finset (Wire liPassN) :=
  liPassScratch.image \ liPassRouter.image

theorem liPassRouter_mem_image {q : Wire liPassN} :
    q ∈ liPassRouter.image ↔ q ∈ Set.range liPassRouter.wires := by
  simp [QRegister.image]

/-- Clean scratch implies a clean router. -/
theorem liPass_scratch_routerClean (β : BitAssignment liPassN)
    (hβ : ∀ w ∈ liPassScratch.image, β w = 0) : liRouterClean liPassRouter β :=
  fun k hk ↦ hβ _ (liPassRouter_scratch k hk)

theorem liPass_hRP :
    ketPredProj (liRouterClean liPassRouter) * zeroProjOn liPassScratch.image =
      zeroProjOn liPassScratch.image := by
  rw [zeroProjOn_eq_ketPredProj]
  exact ketPredProj_mul_of_imp liPass_scratch_routerClean

/-- The Li compute map. -/
noncomputable def liPassK (oddPass : Bool) : Operator (2 ^ liPassN) :=
  ketMapOp (liRouterClean liPassRouter)
    (fun β ↦ XMeasCircuit.ket (liRouterAssign liPassRouter oddPass β))

theorem liPassK_mul_scratch (oddPass : Bool) :
    liPassK oddPass * zeroProjOn liPassScratch.image =
      ketMapOp (fun β ↦ liRouterClean liPassRouter β ∧ ∀ w ∈ liPassScratch.image, β w = 0)
        (fun β ↦ XMeasCircuit.ket (liRouterAssign liPassRouter oddPass β)) := by
  rw [zeroProjOn_eq_ketPredProj, liPassK, ketMapOp_mul_ketPredProj]

/-- The compute map on clean scratch lands in the free-scratch clean subspace. -/
theorem liPass_hKP (oddPass : Bool) :
    zeroProjOn liPassFreeScratch * (liPassK oddPass * zeroProjOn liPassScratch.image) =
      liPassK oddPass * zeroProjOn liPassScratch.image := by
  rw [liPassK_mul_scratch, zeroProjOn_eq_ketPredProj]
  refine ketPredProj_mul_ketMapOp_ket fun β hβ w hw ↦ ?_
  obtain ⟨hws, hwr⟩ := Finset.mem_sdiff.1 hw
  rw [(liRouterAssign_passLocal liPassRouter oddPass).1 β w
    (fun h ↦ hwr (liPassRouter_mem_image.2 h))]
  exact hβ.2 w hws

/-- `liRouterClean` depends only on router wires. -/
theorem liRouterClean_local {W : ℕ} (R : QRegister liRouterWidth W) (β β' : BitAssignment W)
    (h : ∀ q ∈ Set.range R.wires, β q = β' q) : liRouterClean R β ↔ liRouterClean R β' := by
  unfold liRouterClean
  exact forall_congr' fun k ↦ imp_congr_right fun _ ↦ by rw [h _ ⟨k, rfl⟩]

/-- The Li compute map commutes with operators on registers disjoint from the router. -/
theorem liPassK_embed_comm {k : ℕ} (oddPass : Bool) (r : QRegister k liPassN)
    (hr : ∀ i, r i ∉ Set.range liPassRouter.wires) (B : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℂ) :
    liPassK oddPass * r.embedMatrix B = r.embedMatrix B * liPassK oddPass :=
  ketMapOp_local_embed_comm (liRouterAssign_passLocal liPassRouter oddPass)
    (liRouterClean_local liPassRouter) r hr B

end QC14.RouteA.Select.Pass
