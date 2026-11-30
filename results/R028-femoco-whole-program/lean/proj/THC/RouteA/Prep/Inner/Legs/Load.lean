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

QC14 route A, unit U6 phase 5.

Modified 2026 (QC14 route A, unit U6 phase 5): ambient copies of `ldPlane_step`,
`ldPlanes_step`, `addPays_off` and `addPays_out` of QC14 Prep/Inner/Plane/LoadClean, for the
planes placed by a 797-wire register.
-/
module

public import THC.RouteA.Prep.Inner.Legs.Bridge
public import THC.RouteA.Prep.Inner.Plane.LoadClean
public import THC.RouteA.Prep.Inner.Plane.Store

/-!
# Li inner PREP, phase 5: the load planes on ambient wires

`addPayA Pl k x` XORs `x` into the ambient payload wire `Pl (ldPay k)`. Restricting along `Pl`
turns it into `addPay`, so the 797-wire plane lemmas carry over to `(ldPlanes v ks).onRegister Pl`.
-/

@[expose] public section

namespace QC14.RouteA.Prep.Inner
open QuantumComputationSpecs QuantumComputationSpecs.Algorithms
  QuantumComputationSpecs.Algorithms.P450GroundEnergy
  QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution
open QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution.SelectSwapQROM hiding czCircuit
open QC14.RouteA.Select.Prefix (ketMapOp SubspaceStepU mul_ketMapOp ketMapOp_congr)
open Operator Matrix QProg
open scoped Matrix ComplexOrder MatrixOrder Circuit.Notation

local instance (priority := 1000000) instNeZeroTwoPowP13U6E2L (k : ℕ) : NeZero (2 ^ k) :=
  ⟨(Nat.two_pow_pos k).ne'⟩

section
variable {N : ℕ} (Pl : QRegister 797 N)

/-- Restriction of an ambient assignment along the load layout. -/
def liRes (γ : BitAssignment N) : BitAssignment 797 := fun i ↦ γ (Pl i)

theorem liRes_update (γ : BitAssignment N) (i : Wire 797) (y : ZMod 2) :
    liRes Pl (Function.update γ (Pl i) y) = Function.update (liRes Pl γ) i y := by
  funext j
  unfold liRes
  by_cases hj : j = i
  · subst hj
    simp
  · rw [Function.update_of_ne hj, Function.update_of_ne (fun h ↦ hj (Pl.wires.injective h))]

/-- XOR `x` into the ambient payload wire `Pl (ldPay k)`. -/
def addPayA (k : Fin 14) (x : ZMod 2) (γ : BitAssignment N) : BitAssignment N :=
  Function.update γ (Pl (ldPay k)) (γ (Pl (ldPay k)) + x)

/-- XOR `x k` into the ambient payload wire `k` for each `k` of the list. -/
def addPaysA (x : Fin 14 → ZMod 2) : List (Fin 14) → BitAssignment N → BitAssignment N
  | [], γ => γ
  | k :: ks, γ => addPaysA x ks (addPayA Pl k (x k) γ)

theorem liRes_addPayA (k : Fin 14) (x : ZMod 2) (γ : BitAssignment N) :
    liRes Pl (addPayA Pl k x γ) = addPay k x (liRes Pl γ) := by
  rw [addPayA, liRes_update, addPay]
  rfl

theorem liRes_addPaysA (x : Fin 14 → ZMod 2) :
    ∀ (ks : List (Fin 14)) (γ : BitAssignment N),
      liRes Pl (addPaysA Pl x ks γ) = addPays x ks (liRes Pl γ)
  | [], _ => rfl
  | k :: ks, γ => by
    show liRes Pl (addPaysA Pl x ks (addPayA Pl k (x k) γ)) =
      addPays x ks (addPay k (x k) (liRes Pl γ))
    rw [liRes_addPaysA x ks, liRes_addPayA]

theorem liWr_addPay (k : Fin 14) (x : ZMod 2) (γ : BitAssignment N) :
    CoherentAlias.writeReg γ Pl (addPay k x (liRes Pl γ)) = addPayA Pl k x γ := by
  rw [addPay, liWr_update]
  unfold liRes
  rw [liWr_self]
  rfl

theorem addPaysA_off (x : Fin 14 → ZMod 2) (q : Wire N) (hq : ∀ k, Pl (ldPay k) ≠ q) :
    ∀ (ks : List (Fin 14)) (γ : BitAssignment N), addPaysA Pl x ks γ q = γ q
  | [], _ => rfl
  | k :: ks, γ => by
    show addPaysA Pl x ks (addPayA Pl k (x k) γ) q = γ q
    rw [addPaysA_off x q hq ks, addPayA, Function.update_of_ne (hq k).symm]

theorem addPaysA_update (x : Fin 14 → ZMod 2) (q : Wire N) (y : ZMod 2)
    (hq : ∀ k, Pl (ldPay k) ≠ q) :
    ∀ (ks : List (Fin 14)) (γ : BitAssignment N),
      addPaysA Pl x ks (Function.update γ q y) = Function.update (addPaysA Pl x ks γ) q y
  | [], _ => rfl
  | k :: ks, γ => by
    show addPaysA Pl x ks (addPayA Pl k (x k) (Function.update γ q y)) =
      Function.update (addPaysA Pl x ks (addPayA Pl k (x k) γ)) q y
    rw [← addPaysA_update x q y hq ks]
    congr 1
    unfold addPayA
    rw [Function.update_of_ne (hq k), Function.update_comm (hq k)]

theorem addPaysA_out (B : ClassBank) (A : Fin B.w → Wire N) (S : ℕ → Wire N)
    (hS : ∀ (k : Fin 14) j, j < B.nSlots → S j ≠ Pl (ldPay k))
    (hA : ∀ (k : Fin 14) i, A i ≠ Pl (ldPay k)) (x : Fin 14 → ZMod 2) :
    ∀ (ks : List (Fin 14)) (γ : BitAssignment N),
      B.out A S (addPaysA Pl x ks γ) = addPaysA Pl x ks (B.out A S γ)
  | [], _ => rfl
  | k :: ks, γ => by
    show B.out A S (addPaysA Pl x ks (addPayA Pl k (x k) γ)) =
      addPaysA Pl x ks (addPayA Pl k (x k) (B.out A S γ))
    rw [addPaysA_out B A S hS hA x ks]
    simp only [addPayA]
    rw [ClassBank.out_update B A S γ _ _ (hS k) (hA k), ClassBank.out_off B A S γ _ (hS k)]

/-! ## Planes in context, ambient -/

theorem ldPlane_onRegister {Var : Type} (v : Var) (k : Fin 14) :
    (ldPlane v k).onRegister Pl =
      .seq (.circuit ((ldPlaneC k).onRegister Pl))
        (XMeasCircuit.xMeasUnloadWireDyn v (Pl ldT)
          (.circuit ((czGridC (fun r c ↦ liF r c k) (liRowRail ldSlot) (liColRail ldSlot) 58
            285).onRegister Pl))) := by
  simp only [ldPlane, DynamicCircuit.onRegister_seq, DynamicCircuit.onRegister_circuit,
    liXMeas_onRegister]

theorem ldPlaneA_step {Var : Type} [Fintype Var] [DecidableEq Var] (v : Var) (k : Fin 14)
    (Q : BitAssignment N → Prop) (φ : BitAssignment N → ℂ)
    (H : BitAssignment N → BitAssignment N) (r₀ c₀ : BitAssignment N → ℕ)
    (hH : ∀ β, Q β → Rails (liRes Pl (H β)) (r₀ β) (c₀ β)) :
    SubspaceStepU (ClassBank.ctxOp Q φ H)
      (ClassBank.ctxOp Q φ fun β ↦ addPayA Pl k (bz (liF (r₀ β) (c₀ β) k)) (H β))
      ((ldPlane v k).onRegister Pl) := by
  have hf : ∀ (β : BitAssignment 797) (b : ZMod 2),
      gridF (fun r c ↦ liF r c k) (liRowRail ldSlot) (liColRail ldSlot) 285 58
        (Function.update β ldT b) =
      gridF (fun r c ↦ liF r c k) (liRowRail ldSlot) (liColRail ldSlot) 285 58 β := by
    intro β b
    unfold gridF
    refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
    dsimp only [liRowRail, liColRail]
    rw [Function.update_of_ne (ldSlot_ne_t (liRowBank.rail r)),
      Function.update_of_ne (ldSlot_ne_t (liColBank.rail c + 593))]
  have hval : ∀ β, Q β →
      gridF (fun r c ↦ liF r c k) (liRowRail ldSlot) (liColRail ldSlot) 285 58
        (addPay k (bz (liF (r₀ β) (c₀ β) k)) (liRes Pl (H β))) = bz (liF (r₀ β) (c₀ β) k) := by
    intro β hβ
    have hR := (hH β hβ).pay k (bz (liF (r₀ β) (c₀ β) k))
    have hr₀ := hR.hr
    have hc₀ := hR.hc
    rw [gridF_oneHot (fun r c ↦ liF r c k) (liRowRail ldSlot) (liColRail ldSlot) 285 58 _ (r₀ β)
      (c₀ β) (fun r hr c hc ↦ row_ne_col (by omega) (by omega))
      (fun r hr ↦ hR.row r (by omega)) (fun c hc ↦ hR.col c (by omega))]
    exact liF_bz _ _ k (by omega) (by omega)
  have hpt : ldT ≠ ldPay k := ldT_ne_pay k
  have hpt' : Pl ldT ≠ Pl (ldPay k) := fun h ↦ hpt (Pl.wires.injective h)
  have ht0 : ∀ β, Q β → addPayA Pl k (bz (liF (r₀ β) (c₀ β) k)) (H β) (Pl ldT) = 0 := by
    intro β hβ
    rw [addPayA, Function.update_of_ne hpt']
    exact (hH β hβ).t0
  rw [ldPlane_onRegister]
  refine Select.Prefix.SubspaceStepU.seq
    (ClassBank.ctx_circuit Q φ H
      (fun β ↦ Function.update (addPayA Pl k (bz (liF (r₀ β) (c₀ β) k)) (H β)) (Pl ldT)
        (bz (liF (r₀ β) (c₀ β) k))) ((ldPlaneC k).onRegister Pl)
      (fun β hβ ↦ ?_)) ?_
  · rw [liCircuit_onRegister_ket Pl _ (H β) _ (ldPlaneC_ket k (liRes Pl (H β)) (hH β hβ)),
      liWr_update, liWr_addPay]
  refine ClassBank.ctx_unload v Q φ _ _ (Pl ldT)
    (fun γ ↦ gridF (fun r c ↦ liF r c k) (liRowRail ldSlot) (liColRail ldSlot) 285 58
      (liRes Pl γ)) (fun γ b ↦ by simp only [liRes_update, hf]) _ ?_ ht0 ?_
  · rw [Circuit.eval_onRegister, czGridC_eval, liEmbed_phase]
    rfl
  · intro β hβ
    rw [ht0 β hβ, zero_add]
    show Function.update (addPayA Pl k (bz (liF (r₀ β) (c₀ β) k)) (H β)) (Pl ldT) (gridF (fun r c ↦ liF r c k) (liRowRail ldSlot)
      (liColRail ldSlot) 285 58 (liRes Pl (addPayA Pl k (bz (liF (r₀ β) (c₀ β) k)) (H β)))) = _
    rw [liRes_addPayA, hval β hβ]

theorem ldPlanesA_step {Var : Type} [Fintype Var] [DecidableEq Var] (v : Var)
    (Q : BitAssignment N → Prop) (φ : BitAssignment N → ℂ) (r₀ c₀ : BitAssignment N → ℕ) :
    ∀ (ks : List (Fin 14)) (H : BitAssignment N → BitAssignment N),
      (∀ β, Q β → Rails (liRes Pl (H β)) (r₀ β) (c₀ β)) →
      SubspaceStepU (ClassBank.ctxOp Q φ H)
        (ClassBank.ctxOp Q φ fun β ↦ addPaysA Pl (fun k ↦ bz (liF (r₀ β) (c₀ β) k)) ks (H β))
        ((ldPlanes v ks).onRegister Pl)
  | [], H, _ => by
    simp only [ldPlanes, DynamicCircuit.onRegister_identity]
    exact Select.Prefix.SubspaceStepU.identity _
  | k :: ks, H, hH => by
    simp only [ldPlanes, DynamicCircuit.onRegister_seq]
    exact Select.Prefix.SubspaceStepU.seq (ldPlaneA_step Pl v k Q φ H r₀ c₀ hH)
      (ldPlanesA_step v Q φ r₀ c₀ ks _ fun β hβ ↦ by
        rw [liRes_addPayA]
        exact (hH β hβ).pay k _)

theorem ldPlanesA_storeFree {Var : Type} [Fintype Var] [DecidableEq Var] (v : Var) :
    ∀ ks : List (Fin 14), StoreFree v ((ldPlanes v ks).onRegister Pl)
  | [] => by
    simp only [ldPlanes, DynamicCircuit.onRegister_identity]
    exact StoreFree.identity v
  | k :: ks => by
    simp only [ldPlanes, DynamicCircuit.onRegister_seq]
    rw [ldPlane_onRegister]
    exact StoreFree.seq (StoreFree.seq (StoreFree.circuit v _) (StoreFree.xMeasUnload v _ _))
      (ldPlanesA_storeFree v ks)

theorem ldPlanesA_support {Var : Type} (v : Var) (ks : List (Fin 14)) :
    ((ldPlanes v ks).onRegister Pl).support ⊆ Pl.image :=
  DynamicCircuit.support_onRegister_subset Pl _

end

end QC14.RouteA.Prep.Inner
