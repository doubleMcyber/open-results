/-
QC14 route A, unit U6 phase 4: the Li inner table load realizes the table XOR, scratch clean.
-/
module

public import THC.RouteA.Prep.Inner.Plane.Load

/-!
# Li inner PREP, phase 4: load correctness

After both banks the scratch holds one-hot row and column rails at the classes of the address.
On such rails plane `k` puts bit `k` of the addressed entry on the helper `ldT` (the paired
Lempel leaf, its carry sign cancelled by the sign grid and its affine term by the CNOT sweep),
copies it into payload bit `k`, and the measured erase returns the helper to zero. Both bank
erases then leave the address, the loaded payload and a clean scratch, which is the table XOR.
-/

@[expose] public section

namespace QC14.RouteA.Prep.Inner
open QuantumComputationSpecs QuantumComputationSpecs.Algorithms
  QuantumComputationSpecs.Algorithms.P450GroundEnergy
  QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution
open QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution.SelectSwapQROM hiding czCircuit
open QC14.RouteA.Select.Prefix (ketPredProj ketMapOp SubspaceStepU mul_ketMapOp ketMapOp_congr
  ketMapOp_mulVec_ket)
open Operator Matrix QProg
open scoped Matrix ComplexOrder MatrixOrder Circuit.Notation

local instance (priority := 1000000) instNeZeroTwoPowP12U6DLoadClean (k : ℕ) : NeZero (2 ^ k) :=
  ⟨(Nat.two_pow_pos k).ne'⟩

/-! ## Wires -/

theorem ldSlot_val (k : ℕ) : (ldSlot k).val = 29 + k % 712 := rfl

theorem ldT_val : ldT.val = 741 := rfl

theorem ldPay_val (k : Fin 14) : (ldPay k).val = 15 + k.val := rfl

theorem ldIdx_val (j : Fin 15) : (ldIdx j).val = j.val := by
  rw [ldIdx, QRegister.block_apply_val, zero_add]

theorem ldCtrl_val (k : ℕ) : (ldCtrl k).1 = ldSlot k := rfl

theorem ldSlot_inj {a b : ℕ} (ha : a < 712) (hb : b < 712) : ldSlot a = ldSlot b ↔ a = b := by
  constructor
  · intro h
    have h' := congrArg Fin.val h
    rw [ldSlot_val, ldSlot_val] at h'
    omega
  · rintro rfl
    rfl

theorem ldSlot_ne_pay (j : ℕ) (k : Fin 14) : ldSlot j ≠ ldPay k := by
  intro h
  have h' := congrArg Fin.val h
  rw [ldSlot_val, ldPay_val] at h'
  omega

theorem ldT_ne_pay (k : Fin 14) : ldT ≠ ldPay k := by
  intro h
  have h' := congrArg Fin.val h
  rw [ldT_val, ldPay_val] at h'
  omega

theorem ldIdx_ne_slot (j : Fin 15) (k : ℕ) : ldIdx j ≠ ldSlot k := by
  intro h
  have h' := congrArg Fin.val h
  rw [ldIdx_val, ldSlot_val] at h'
  omega

theorem ldIdx_ne_pay (j : Fin 15) (k : Fin 14) : ldIdx j ≠ ldPay k := by
  intro h
  have h' := congrArg Fin.val h
  rw [ldIdx_val, ldPay_val] at h'
  omega

theorem liRowRails_nodup : liRowBank.rails.Nodup := by
  decide +kernel

theorem liColRails_nodup : liColBank.rails.Nodup := by
  decide +kernel

theorem rowRail_inj {r r' : ℕ} (hr : r < 287) (hr' : r' < 287) :
    liRowBank.rail r = liRowBank.rail r' ↔ r = r' := by
  have hl := liRowBank_shape.2.2.2
  unfold ClassBank.rail
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by rw [hl]; exact hr), List.getElem?_eq_getElem (by rw [hl]; exact hr'),
    Option.getD_some, Option.getD_some]
  exact liRowRails_nodup.getElem_inj_iff

theorem colRail_inj {c c' : ℕ} (hc : c < 59) (hc' : c' < 59) :
    liColBank.rail c = liColBank.rail c' ↔ c = c' := by
  have hl := liColBank_shape.2.2.2
  unfold ClassBank.rail
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by rw [hl]; exact hc), List.getElem?_eq_getElem (by rw [hl]; exact hc'),
    Option.getD_some, Option.getD_some]
  exact liColRails_nodup.getElem_inj_iff

theorem row_ne_col {r c : ℕ} (hr : r < 287) (hc : c < 59) :
    ldSlot (liRowBank.rail r) ≠ ldSlot (liColBank.rail c + 593) := by
  have h1 := liRowBank_rail_lt r hr
  have h2 := liColBank_rail_lt c hc
  intro h
  have := (ldSlot_inj (by omega) (by omega)).1 h
  omega

theorem ite_eq_flip {a b : ℕ} :
    (if a = b then (1 : ZMod 2) else 0) = if b = a then 1 else 0 := by
  by_cases h : a = b
  · subst h; rfl
  · rw [if_neg h, if_neg (Ne.symm h)]

/-! ## Payload updates -/

/-- `0/1` value of a bit. -/
def bz (b : Bool) : ZMod 2 := if b then 1 else 0

/-- XOR `x` into payload bit `k`. -/
def addPay (k : Fin 14) (x : ZMod 2) (γ : BitAssignment 797) : BitAssignment 797 :=
  Function.update γ (ldPay k) (γ (ldPay k) + x)

/-- XOR `x k` into payload bit `k` for each `k` of the list. -/
def addPays (x : Fin 14 → ZMod 2) : List (Fin 14) → BitAssignment 797 → BitAssignment 797
  | [], γ => γ
  | k :: ks, γ => addPays x ks (addPay k (x k) γ)

theorem addPays_off (x : Fin 14 → ZMod 2) (q : Wire 797) (hq : ∀ k, ldPay k ≠ q) :
    ∀ (ks : List (Fin 14)) (γ : BitAssignment 797), addPays x ks γ q = γ q
  | [], _ => rfl
  | k :: ks, γ => by
    show addPays x ks (addPay k (x k) γ) q = γ q
    rw [addPays_off x q hq ks, addPay, Function.update_of_ne (hq k).symm]

theorem addPays_apply (x : Fin 14 → ZMod 2) (q : Wire 797) :
    ∀ (ks : List (Fin 14)) (γ : BitAssignment 797),
      addPays x ks γ q = γ q + (ks.map fun k ↦ if ldPay k = q then x k else 0).sum
  | [], γ => by simp [addPays]
  | k :: ks, γ => by
    show addPays x ks (addPay k (x k) γ) q = _
    rw [addPays_apply x q ks, addPay, List.map_cons, List.sum_cons]
    by_cases h : ldPay k = q
    · subst h
      rw [Function.update_self, if_pos rfl]
      ring
    · rw [Function.update_of_ne (Ne.symm h), if_neg h]
      ring

theorem addPays_out (B : ClassBank) (A : Fin B.w → Wire 797) (S : ℕ → Wire 797)
    (hS : ∀ (k : Fin 14) j, j < B.nSlots → S j ≠ ldPay k) (hA : ∀ (k : Fin 14) i, A i ≠ ldPay k)
    (x : Fin 14 → ZMod 2) :
    ∀ (ks : List (Fin 14)) (γ : BitAssignment 797),
      B.out A S (addPays x ks γ) = addPays x ks (B.out A S γ)
  | [], _ => rfl
  | k :: ks, γ => by
    show B.out A S (addPays x ks (addPay k (x k) γ)) = addPays x ks (addPay k (x k) (B.out A S γ))
    rw [addPays_out B A S hS hA x ks]
    simp only [addPay]
    rw [ClassBank.out_update B A S γ _ _ (hS k) (hA k), ClassBank.out_off B A S γ _ (hS k)]

/-! ## One-hot rails -/

/-- Rails of the load: helper clear, row rail `r₀` and column rail `c₀` hot. -/
structure Rails (γ : BitAssignment 797) (r₀ c₀ : ℕ) : Prop where
  hr : r₀ < 287
  hc : c₀ < 59
  t0 : γ ldT = 0
  row : ∀ r, r < 287 → γ (ldSlot (liRowBank.rail r)) = if r = r₀ then 1 else 0
  col : ∀ c, c < 59 → γ (ldSlot (liColBank.rail c + 593)) = if c = c₀ then 1 else 0

theorem Rails.pay {γ : BitAssignment 797} {r₀ c₀ : ℕ} (h : Rails γ r₀ c₀) (k : Fin 14)
    (x : ZMod 2) : Rails (addPay k x γ) r₀ c₀ := by
  refine ⟨h.hr, h.hc, ?_, fun r hr ↦ ?_, fun c hc ↦ ?_⟩
  · rw [addPay, Function.update_of_ne (ldT_ne_pay k)]
    exact h.t0
  · rw [addPay, Function.update_of_ne (ldSlot_ne_pay _ k)]
    exact h.row r hr
  · rw [addPay, Function.update_of_ne (ldSlot_ne_pay _ k)]
    exact h.col c hc

theorem ldRailBeta_rails {r₀ c₀ : ℕ} (hr₀ : r₀ < 287) (hc₀ : c₀ < 59) :
    Rails (ldRailBeta r₀ c₀) r₀ c₀ := by
  refine ⟨hr₀, hc₀, ?_, fun r hr ↦ ?_, fun c hc ↦ ?_⟩
  · unfold ldRailBeta
    rw [if_neg]
    rintro (h | h)
    · exact ldSlot_ne_t _ h.symm
    · exact ldSlot_ne_t _ h.symm
  · have h1 := liRowBank_rail_lt r hr
    have h2 := liRowBank_rail_lt r₀ hr₀
    unfold ldRailBeta
    by_cases h : r = r₀
    · subst h
      rw [if_pos (Or.inl rfl), if_pos rfl]
    · rw [if_neg h, if_neg]
      rintro (h' | h')
      · exact h ((rowRail_inj hr hr₀).1 ((ldSlot_inj (by omega) (by omega)).1 h'))
      · exact row_ne_col hr hc₀ h'
  · have h1 := liColBank_rail_lt c hc
    have h2 := liColBank_rail_lt c₀ hc₀
    unfold ldRailBeta
    by_cases h : c = c₀
    · subst h
      rw [if_pos (Or.inr rfl), if_pos rfl]
    · rw [if_neg h, if_neg]
      rintro (h' | h')
      · exact row_ne_col hr₀ hc h'.symm
      · exact h ((colRail_inj hc hc₀).1 (by
          have := (ldSlot_inj (by omega) (by omega)).1 h'
          omega))

/-! ## Arithmetic of one plane -/

theorem z2_ind (x : ZMod 2) [Decidable (x = 1)] : (if x = 1 then (1 : ZMod 2) else 0) = x := by
  split_ifs with h
  · exact h.symm
  · have key : ∀ y : ZMod 2, y ≠ 1 → 0 = y := by decide
    exact key x h

theorem bitSign_mul_self (x : ZMod 2) :
    SelectSwapQROM.bitSign x * XMeasCircuit.bitSign x = 1 := by
  unfold SelectSwapQROM.bitSign XMeasCircuit.bitSign
  split_ifs <;> norm_num

theorem list_range_sum {M : Type} [AddCommMonoid M] (g : ℕ → M) :
    ∀ N, ((List.range N).map g).sum = ∑ i ∈ Finset.range N, g i
  | 0 => by simp
  | N + 1 => by
    rw [List.range_succ, List.map_append, List.sum_append, list_range_sum g N,
      Finset.sum_range_succ]
    simp

theorem pairSum (g : ℕ → ZMod 2) (c : ℕ) :
    ∀ N, (∑ i ∈ Finset.range N, (g (2 * i) * (if 2 * i = c then 1 else 0) +
      g (2 * i + 1) * (if 2 * i + 1 = c then 1 else 0))) = if c < 2 * N then g c else 0
  | 0 => by simp
  | N + 1 => by
    rw [Finset.sum_range_succ, pairSum g c N]
    by_cases h1 : c < 2 * N
    · rw [if_pos h1, if_pos (by omega : c < 2 * (N + 1)), if_neg (by omega : ¬ 2 * N = c),
        if_neg (by omega : ¬ 2 * N + 1 = c)]
      ring
    · by_cases h2 : c = 2 * N
      · subst h2
        rw [if_neg h1, if_pos (by omega : 2 * N < 2 * (N + 1)), if_pos rfl,
          if_neg (by omega : ¬ 2 * N + 1 = 2 * N)]
        ring
      · by_cases h3 : c = 2 * N + 1
        · subst h3
          rw [if_neg h1, if_pos (by omega : 2 * N + 1 < 2 * (N + 1)),
            if_neg (by omega : ¬ 2 * N = 2 * N + 1), if_pos rfl]
          ring
        · rw [if_neg h1, if_neg (by omega : ¬ c < 2 * (N + 1)), if_neg (by omega : ¬ 2 * N = c),
            if_neg (by omega : ¬ 2 * N + 1 = c)]
          ring

/-- Parity of the row rails selected by `p` below `R`. -/
theorem rowPar (γ : BitAssignment 797) (r₀ : ℕ)
    (hrow : ∀ r, r < 287 → γ (ldSlot (liRowBank.rail r)) = if r = r₀ then 1 else 0)
    (p : ℕ → Bool) :
    ∀ R, R ≤ 287 → parZ γ (((List.range R).filter p).map fun r ↦ ldCtrl (liRowBank.rail r)) =
      if r₀ < R ∧ p r₀ = true then 1 else 0
  | 0, _ => by simp [parZ]
  | R + 1, hR => by
    rw [List.range_succ, List.filter_append, List.map_append, parZ_append,
      rowPar γ r₀ hrow p R (by omega)]
    have hv : γ (ldCtrl (liRowBank.rail R)).1 = if R = r₀ then 1 else 0 := by
      rw [ldCtrl_val]
      exact hrow R (by omega)
    by_cases hp : p R = true
    · simp only [List.filter_cons, hp, if_true, List.filter_nil, List.map_cons, List.map_nil,
        parZ_cons, parZ_nil, hv, add_zero]
      rcases lt_trichotomy r₀ R with h | h | h
      · simp [h, show r₀ < R + 1 by omega, show R ≠ r₀ by omega]
      · subst h
        simp [hp]
      · simp [show ¬ r₀ < R by omega, show ¬ r₀ < R + 1 by omega, show R ≠ r₀ by omega]
    · have hpf : p R = false := by simpa using hp
      simp only [List.filter_cons, hpf, List.filter_nil, List.map_nil, parZ_nil, add_zero]
      rcases lt_trichotomy r₀ R with h | h | h
      · simp [h, show r₀ < R + 1 by omega, parZ_nil]
      · subst h
        simp [hpf, parZ_nil]
      · simp [show ¬ r₀ < R by omega, show ¬ r₀ < R + 1 by omega, parZ_nil]

theorem liF_bz (r c : ℕ) (k : Fin 14) (hr : r < 512) (hc : c < 64) :
    (if r < 285 ∧ c < 58 ∧ liF r c k = true then (1 : ZMod 2) else 0) = bz (liF r c k) := by
  unfold bz
  by_cases h : r < 285 ∧ c < 58
  · simp [h.1, h.2]
  · rw [liF_zero r c k (by omega) hr hc]
    simp

theorem liF_class (x y : ℕ) (k : Fin 14) (hx : x < 512) (hy : y < 64) :
    liF (liRowClass x) (liColClass y) k = liF x y k := by
  by_cases h : x < 285 ∧ y < 58
  · have e1 : liRowClass x = x := by unfold liRowClass; rw [if_pos h.1]
    have e2 : liColClass y = y := by unfold liColClass; omega
    rw [e1, e2]
  · have b1 : liRowClass x < 512 := by unfold liRowClass; split_ifs <;> omega
    have b2 : liColClass y < 64 := by unfold liColClass; omega
    have b3 : 285 ≤ liRowClass x ∨ 58 ≤ liColClass y := by
      unfold liRowClass liColClass; split_ifs <;> omega
    rw [liF_zero _ _ k b3 b1 b2, liF_zero x y k (by omega) hx hy]

/-- Row indicator of the entry of plane `k` at row class `r₀`, column `j`. -/
def ldA (k : Fin 14) (r₀ j : ℕ) : ZMod 2 := if r₀ < 285 ∧ liF r₀ j k = true then 1 else 0

theorem ldPair_rows (γ : BitAssignment 797) {r₀ c₀ : ℕ} (hR : Rails γ r₀ c₀) (k : Fin 14)
    (j : ℕ) :
    parZ γ (((List.range 285).filter fun r ↦ liF r j k).map fun r ↦ ldCtrl (liRowBank.rail r)) =
      ldA k r₀ j :=
  rowPar γ r₀ hR.row (fun r ↦ liF r j k) 285 (by omega)

theorem ld_pairBit (γ : BitAssignment 797) {r₀ c₀ : ℕ} (hR : Rails γ r₀ c₀) (k : Fin 14) :
    pairBit (ldPairs k) γ = bz (liF r₀ c₀ k) := by
  have key : ∀ i ∈ Finset.range 29,
      (fun p : PairData 797 ldT ↦ parZ γ p.1 * γ p.2.2.1.1 + parZ γ p.2.1 * γ p.2.2.2.1)
        (ldPair k i) =
      ldA k r₀ (2 * i) * (if 2 * i = c₀ then 1 else 0) +
        ldA k r₀ (2 * i + 1) * (if 2 * i + 1 = c₀ then 1 else 0) := by
    intro i hi
    rw [Finset.mem_range] at hi
    show parZ γ (((List.range 285).filter fun r ↦ liF r (2 * i) k).map
          fun r ↦ ldCtrl (liRowBank.rail r)) * γ (ldSlot (liColBank.rail (2 * i) + 593)) +
        parZ γ (((List.range 285).filter fun r ↦ liF r (2 * i + 1) k).map
          fun r ↦ ldCtrl (liRowBank.rail r)) * γ (ldSlot (liColBank.rail (2 * i + 1) + 593)) = _
    rw [ldPair_rows γ hR, ldPair_rows γ hR, hR.col _ (by omega), hR.col _ (by omega)]
  have e : pairBit (ldPairs k) γ = ∑ i ∈ Finset.range 29,
      (ldA k r₀ (2 * i) * (if 2 * i = c₀ then 1 else 0) +
        ldA k r₀ (2 * i + 1) * (if 2 * i + 1 = c₀ then 1 else 0)) := by
    unfold pairBit ldPairs
    rw [List.map_map, list_range_sum]
    exact Finset.sum_congr rfl key
  rw [e, pairSum (ldA k r₀) c₀ 29]
  have hr₀ := hR.hr
  have hc₀ := hR.hc
  unfold ldA bz
  by_cases h : r₀ < 285 ∧ c₀ < 58
  · rw [if_pos (by omega : c₀ < 2 * 29)]
    cases liF r₀ c₀ k <;> simp [h.1]
  · rw [liF_zero r₀ c₀ k (by omega) (by omega) (by omega)]
    simp

theorem ld_pairAff (γ : BitAssignment 797) {r₀ c₀ : ℕ} (hR : Rails γ r₀ c₀) (k : Fin 14) :
    pairAff (ldPairs k) γ = if r₀ < 285 ∧ ldAff k r₀ = true then 1 else 0 := by
  have e : pairAff (ldPairs k) γ = ∑ i ∈ Finset.range 29, ldA k r₀ (2 * i) * ldA k r₀ (2 * i + 1) := by
    unfold pairAff ldPairs
    rw [List.map_map, list_range_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    show parZ γ (((List.range 285).filter fun r ↦ liF r (2 * i) k).map
          fun r ↦ ldCtrl (liRowBank.rail r)) *
        parZ γ (((List.range 285).filter fun r ↦ liF r (2 * i + 1) k).map
          fun r ↦ ldCtrl (liRowBank.rail r)) = _
    rw [ldPair_rows γ hR, ldPair_rows γ hR]
  rw [e]
  by_cases hr : r₀ < 285
  · simp only [hr, true_and, ldAff, decide_eq_true_eq]
    rw [z2_ind]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    unfold ldA
    simp only [hr, true_and]
    cases liF r₀ (2 * i) k <;> cases liF r₀ (2 * i + 1) k <;> simp
  · rw [if_neg (fun h ↦ hr h.1)]
    exact Finset.sum_eq_zero fun i _ ↦ by unfold ldA; simp [hr]

theorem ld_huv (γ : BitAssignment 797) {r₀ c₀ : ℕ} (hR : Rails γ r₀ c₀) (k : Fin 14) :
    ∀ p ∈ ldPairs k, γ p.2.2.1.1 * γ p.2.2.2.1 = 0 := by
  intro p hp
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hp
  rw [List.mem_range] at hi
  show γ (ldSlot (liColBank.rail (2 * i) + 593)) * γ (ldSlot (liColBank.rail (2 * i + 1) + 593)) = 0
  rw [hR.col _ (by omega), hR.col _ (by omega)]
  by_cases h : 2 * i = c₀
  · rw [if_pos h, if_neg (by omega : ¬ 2 * i + 1 = c₀), mul_zero]
  · rw [if_neg h, zero_mul]

theorem parZ_rails (γ γ' : BitAssignment 797)
    (hrow : ∀ r, r < 287 → γ (ldSlot (liRowBank.rail r)) = γ' (ldSlot (liRowBank.rail r)))
    (P : ℕ → Bool) (e : Route.CtrlWire 797 ldT) (he : γ e.1 = γ' e.1) :
    parZ γ ((((List.range 285).filter P).map fun r ↦ ldCtrl (liRowBank.rail r)) ++ [e]) =
      parZ γ' ((((List.range 285).filter P).map fun r ↦ ldCtrl (liRowBank.rail r)) ++ [e]) := by
  unfold parZ
  congr 1
  apply List.map_congr_left
  intro c hc
  rw [List.mem_append, List.mem_map, List.mem_singleton] at hc
  rcases hc with ⟨r, hr, rfl⟩ | rfl
  · rw [List.mem_filter, List.mem_range] at hr
    exact hrow r (by omega)
  · exact he

theorem ld_pairSign (γ : BitAssignment 797) {r₀ c₀ : ℕ} (hR : Rails γ r₀ c₀) (k : Fin 14) :
    pairSign ldT (ldPairs k) (ldRailBeta r₀ c₀) = pairSign ldT (ldPairs k) γ := by
  have hB := ldRailBeta_rails hR.hr hR.hc
  have hrow : ∀ r, r < 287 → ldRailBeta r₀ c₀ (ldSlot (liRowBank.rail r)) =
      γ (ldSlot (liRowBank.rail r)) := fun r hr ↦ by rw [hB.row r hr, hR.row r hr]
  have hcol : ∀ c, c < 59 → ldRailBeta r₀ c₀ (ldSlot (liColBank.rail c + 593)) =
      γ (ldSlot (liColBank.rail c + 593)) := fun c hc ↦ by rw [hB.col c hc, hR.col c hc]
  apply pairSign_congr
  intro p hp
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hp
  rw [List.mem_range] at hi
  exact ⟨parZ_rails _ _ hrow (fun r ↦ liF r (2 * i) k) _ (hcol _ (by omega)),
    parZ_rails _ _ hrow (fun r ↦ liF r (2 * i + 1) k) _ (hcol _ (by omega))⟩

/-! ## One plane on kets -/

theorem ket_CNOT' {n : ℕ} (c t : Wire n) (h : c ≠ t) (β : BitAssignment n) :
    (Circuit.CNOT c t h).eval.1.mulVec (XMeasCircuit.ket β) =
      XMeasCircuit.ket (Function.update β t (β t + β c)) :=
  SelectSwapQROM.ket_CNOT c t h β

theorem ldPlaneC_ket (k : Fin 14) (γ : BitAssignment 797) {r₀ c₀ : ℕ} (hR : Rails γ r₀ c₀) :
    (ldPlaneC k).eval.1.mulVec (XMeasCircuit.ket γ) =
      XMeasCircuit.ket (Function.update (addPay k (bz (liF r₀ c₀ k)) γ) ldT (bz (liF r₀ c₀ k))) := by
  have hr₀ := hR.hr
  have hc₀ := hR.hc
  have hab : ∀ r, r < 287 → ∀ c, c < 59 → liRowRail ldSlot r ≠ liColRail ldSlot c :=
    fun r hr c hc ↦ row_ne_col hr hc
  have hs : gridF (ldSignP k) (liRowRail ldSlot) (liColRail ldSlot) 287 59
      (Function.update γ ldT (pairVal (ldPairs k) γ)) = pairSign ldT (ldPairs k) γ := by
    rw [gridF_oneHot (ldSignP k) (liRowRail ldSlot) (liColRail ldSlot) 287 59 _ r₀ c₀ hab
      (fun r hr ↦ by
        rw [liRowRail, Function.update_of_ne (ldSlot_ne_t (liRowBank.rail r))]
        exact hR.row r hr)
      (fun c hc ↦ by
        rw [liColRail, Function.update_of_ne (ldSlot_ne_t (liColBank.rail c + 593))]
        exact hR.col c hc)]
    simp only [hr₀, hc₀, true_and, ldSignP, decide_eq_true_eq]
    rw [z2_ind, ld_pairSign γ hR k]
  have hA := ld_pairAff γ hR k
  have hc : (∑ r ∈ Finset.range 285, if ldAff k r = true ∧ liRowRail ldSlot r ≠ ldT then
      Function.update γ ldT (pairVal (ldPairs k) γ) (liRowRail ldSlot r) else 0) =
      pairAff (ldPairs k) γ := by
    rw [hA]
    trans ∑ r ∈ Finset.range 285, if r = r₀ then (if ldAff k r₀ = true then (1 : ZMod 2) else 0)
      else 0
    · refine Finset.sum_congr rfl fun r hr ↦ ?_
      rw [Finset.mem_range] at hr
      have hne : liRowRail ldSlot r ≠ ldT := ldSlot_ne_t (liRowBank.rail r)
      rw [Function.update_of_ne hne]
      simp only [hne, ne_eq, not_false_eq_true, and_true]
      rw [liRowRail, hR.row r (by omega)]
      by_cases h : r = r₀
      · subst h
        simp
      · simp [h]
    · rw [Finset.sum_ite_eq']
      by_cases hr : r₀ < 285 <;> simp [hr, Finset.mem_range]
  have hb := ld_pairBit γ hR k
  have hpt : ldPay k ≠ ldT := (ldT_ne_pay k).symm
  have hv : ∀ a b : ZMod 2, a + b + b = a := by decide
  rw [ldPlaneC, Route.eval_seq_mv, pairLeafC_ket ldT _ γ hR.t0 (ld_huv γ hR k), Matrix.mulVec_smul,
    Route.eval_seq_mv, czGridC_eval, XMeasCircuit.phaseFlipUnitary_mulVec_ket, Matrix.mulVec_smul,
    Route.eval_seq_mv, cnotRowsC_ket, ket_CNOT', smul_smul, hs, bitSign_mul_self, one_smul, hc]
  refine congrArg XMeasCircuit.ket ?_
  simp only [Function.update_self, Function.update_idem, Function.update_of_ne hpt]
  rw [show pairVal (ldPairs k) γ + pairAff (ldPairs k) γ = bz (liF r₀ c₀ k) by
    rw [pairVal, hb]; exact hv _ _]
  exact Function.update_comm hpt.symm _ _ γ

/-! ## Planes in context -/

theorem ldPlane_step {Var : Type} [Fintype Var] [DecidableEq Var] (v : Var) (k : Fin 14)
    (Q : BitAssignment 797 → Prop) (φ : BitAssignment 797 → ℂ)
    (H : BitAssignment 797 → BitAssignment 797) (r₀ c₀ : BitAssignment 797 → ℕ)
    (hH : ∀ β, Q β → Rails (H β) (r₀ β) (c₀ β)) :
    SubspaceStepU (ClassBank.ctxOp Q φ H)
      (ClassBank.ctxOp Q φ fun β ↦ addPay k (bz (liF (r₀ β) (c₀ β) k)) (H β)) (ldPlane v k) := by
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
        (addPay k (bz (liF (r₀ β) (c₀ β) k)) (H β)) = bz (liF (r₀ β) (c₀ β) k) := by
    intro β hβ
    have hR := (hH β hβ).pay k (bz (liF (r₀ β) (c₀ β) k))
    have hr₀ := hR.hr
    have hc₀ := hR.hc
    rw [gridF_oneHot (fun r c ↦ liF r c k) (liRowRail ldSlot) (liColRail ldSlot) 285 58 _ (r₀ β) (c₀ β)
      (fun r hr c hc ↦ row_ne_col (by omega) (by omega))
      (fun r hr ↦ hR.row r (by omega)) (fun c hc ↦ hR.col c (by omega))]
    exact liF_bz _ _ k (by omega) (by omega)
  refine Select.Prefix.SubspaceStepU.seq
    (ClassBank.ctx_circuit Q φ H
      (fun β ↦ Function.update (addPay k (bz (liF (r₀ β) (c₀ β) k)) (H β)) ldT
        (bz (liF (r₀ β) (c₀ β) k))) (ldPlaneC k)
      (fun β hβ ↦ ldPlaneC_ket k (H β) (hH β hβ))) ?_
  refine ClassBank.ctx_unload v Q φ _ _ ldT _ hf _ (czGridC_eval _ _ _ 285 58) ?_ ?_
  · intro β hβ
    rw [addPay, Function.update_of_ne (ldT_ne_pay k)]
    exact (hH β hβ).t0
  · intro β hβ
    have h0 : addPay k (bz (liF (r₀ β) (c₀ β) k)) (H β) ldT = 0 := by
      rw [addPay, Function.update_of_ne (ldT_ne_pay k)]
      exact (hH β hβ).t0
    rw [h0, zero_add, hval β hβ]

theorem ldPlanes_step {Var : Type} [Fintype Var] [DecidableEq Var] (v : Var)
    (Q : BitAssignment 797 → Prop) (φ : BitAssignment 797 → ℂ) (r₀ c₀ : BitAssignment 797 → ℕ) :
    ∀ (ks : List (Fin 14)) (H : BitAssignment 797 → BitAssignment 797),
      (∀ β, Q β → Rails (H β) (r₀ β) (c₀ β)) →
      SubspaceStepU (ClassBank.ctxOp Q φ H)
        (ClassBank.ctxOp Q φ fun β ↦ addPays (fun k ↦ bz (liF (r₀ β) (c₀ β) k)) ks (H β))
        (ldPlanes v ks)
  | [], H, _ => Select.Prefix.SubspaceStepU.identity _
  | k :: ks, H, hH =>
    Select.Prefix.SubspaceStepU.seq (ldPlane_step v k Q φ H r₀ c₀ hH)
      (ldPlanes_step v Q φ r₀ c₀ ks _ fun β hβ ↦ (hH β hβ).pay k _)

theorem ldPlanes_storeFree {Var : Type} [Fintype Var] [DecidableEq Var] (v : Var) :
    ∀ ks : List (Fin 14), StoreFree v (ldPlanes v ks)
  | [] => StoreFree.identity v
  | _ :: ks => StoreFree.seq (StoreFree.seq (StoreFree.circuit v _) (StoreFree.xMeasUnload v _ _))
      (ldPlanes_storeFree v ks)

/-! ## The load -/

/-- Payload register of the load: wires `15..28`. -/
def ldPayR : QRegister 14 797 := QRegister.block 15 14 (by decide)

theorem ldPayR_val (j : Fin 14) : (ldPayR j).val = 15 + j.val := by
  rw [ldPayR, QRegister.block_apply_val]

theorem ldPay_eq_payR (k j : Fin 14) : ldPay k = ldPayR j ↔ k = j := by
  constructor
  · intro h
    have h' := congrArg Fin.val h
    rw [ldPay_val, ldPayR_val] at h'
    exact Fin.ext (by omega)
  · rintro rfl
    exact Fin.ext (by rw [ldPay_val, ldPayR_val])

theorem ldIdx_payR_disj : ldIdx.DisjointWires ldPayR :=
  QRegister.block_disjoint_of_le 0 15 15 14 (by decide) (by decide) le_rfl

theorem ld_reg_eq : (QRegister.block 0 29 (by decide) : QRegister 29 797) =
    ldIdx.concat ldPayR ldIdx_payR_disj := by
  refine QRegister.ext (Function.Embedding.ext fun q ↦ ?_)
  refine Fin.addCases (m := 15) (n := 14) (fun i ↦ ?_) (fun j ↦ ?_) q
  · change (QRegister.block 0 29 (by decide) : QRegister 29 797) (Fin.castAdd 14 i) =
      ldIdx.concat ldPayR ldIdx_payR_disj (Fin.castAdd 14 i)
    rw [QRegister.concat_apply_left]
    exact Fin.ext (by rw [QRegister.block_apply_val, ldIdx_val]; simp)
  · change (QRegister.block 0 29 (by decide) : QRegister 29 797) (Fin.natAdd 15 j) =
      ldIdx.concat ldPayR ldIdx_payR_disj (Fin.natAdd 15 j)
    rw [QRegister.concat_apply_right]
    exact Fin.ext (by rw [QRegister.block_apply_val, ldPayR_val]; simp)

/-- Row class of the address. -/
def ldR (β : BitAssignment 797) : ℕ := liRowClass (addrNum (liRowA ldIdx) β)

/-- Column class of the address. -/
def ldC (β : BitAssignment 797) : ℕ := liColClass (addrNum (liColA ldIdx) β)

/-- Payload word loaded for the address of `β`. -/
def ldX (β : BitAssignment 797) (k : Fin 14) : ZMod 2 := bz (liF (ldR β) (ldC β) k)

theorem ld_embed_ket (β : BitAssignment 797) :
    ((QRegister.block 0 29 (by decide) : QRegister 29 797).embedUnitary
      (xorLoadUnitary 15 14 32768 liInnerFlatP)).1.mulVec (XMeasCircuit.ket β) =
      XMeasCircuit.ket (addPays (ldX β) (List.finRange 14) β) := by
  rw [ld_reg_eq, embed_xorLoadUnitary_mulVec_ket ldIdx ldPayR ldIdx_payR_disj liInnerFlatP β]
  refine congrArg XMeasCircuit.ket ?_
  funext q
  rw [addPays_apply, ← Fin.sum_univ_def]
  unfold xorRegBits
  by_cases h : ∃ j, ldPayR j = q
  · rw [dif_pos h]
    have spec := Classical.choose_spec h
    generalize Classical.choose h = j₀ at spec ⊢
    subst spec
    simp only [ldPay_eq_payR]
    rw [Finset.sum_ite_eq', if_pos (Finset.mem_univ _)]
    unfold ldX ldR ldC bz
    rw [liRowA_addrNum, liColA_addrNum]
    generalize ((basisBits 15).symm fun i ↦ β (ldIdx i)) = J
    have hJ : J.val < 32768 := J.isLt
    rw [liF_class _ _ _ (by omega) (by omega), ← liInnerFlatP_eq_liF]
    simp [hJ]
  · rw [dif_neg h]
    have hne : ∀ k, ldPay k ≠ q := fun k hk ↦ h ⟨k, ((ldPay_eq_payR k k).2 rfl).symm.trans hk⟩
    simp [hne]

theorem ld_embed_P0 :
    ((QRegister.block 0 29 (by decide) : QRegister 29 797).embedUnitary
      (xorLoadUnitary 15 14 32768 liInnerFlatP)).1 *
        (QRegister.block 29 768 (by decide) : QRegister 768 797).basisOutcomeProjector 0 =
      ketMapOp (fun β ↦ ∀ w ∈ (QRegister.block 29 768 (by decide) : QRegister 768 797).image,
          β w = 0)
        (fun β ↦ (1 : ℂ) • XMeasCircuit.ket (addPays (ldX β) (List.finRange 14) β)) := by
  rw [P0_eq_ketMap, mul_ketMapOp]
  exact ketMapOp_congr fun β _ ↦ by rw [Matrix.mulVec_smul, ld_embed_ket β]

theorem ldSlot_mem (k : ℕ) :
    ldSlot k ∈ (QRegister.block 29 768 (by decide) : QRegister 768 797).image :=
  (QRegister.mem_image _ _).2 ⟨⟨k % 712, by omega⟩, Fin.ext (by
    rw [QRegister.block_apply_val, ldSlot_val])⟩

theorem ldT_mem : ldT ∈ (QRegister.block 29 768 (by decide) : QRegister 768 797).image :=
  (QRegister.mem_image _ _).2 ⟨⟨712, by omega⟩, Fin.ext (by
    rw [QRegister.block_apply_val, ldT_val]; rfl)⟩

theorem liInnerLoad_clean {Var : Type} [Fintype Var] [DecidableEq Var]
    (v : Var) : Solution.CleanDyn.CleanRealizes v (QRegister.block 0 29 (by decide) :
      QRegister 29 797)
      (QRegister.block 29 768 (by decide) : QRegister 768 797)
      (xorLoadUnitary 15 14 32768 liInnerFlatP) (liInnerLoad v) := by
  have hRn := liRowBank_shape.2.2.1
  have hCn := liColBank_shape.2.2.1
  have hd : (QRegister.block 0 29 (by decide) : QRegister 29 797).DisjointWires
      (QRegister.block 29 768 (by decide) : QRegister 768 797) :=
    QRegister.block_disjoint_of_le 0 29 29 768 (by decide) (by decide) le_rfl
  have hsf : StoreFree v (liInnerLoad v) :=
    StoreFree.seq (StoreFree.encDyn v _ _ _) (StoreFree.seq (StoreFree.encDyn v _ _ _)
      (StoreFree.seq (ldPlanes_storeFree v _)
        (StoreFree.seq (StoreFree.decDyn v _ _ _) (StoreFree.decDyn v _ _ _))))
  -- Scratch facts.
  have hRowCol : ∀ j, j < 593 → ∀ c, c < 119 → ldSlot j ≠ ldSlot (c + 593) := fun j hj c hc h ↦ by
    have := (ldSlot_inj (by omega) (by omega)).1 h
    omega
  have hQR : ∀ β : BitAssignment 797,
      (∀ w ∈ (QRegister.block 29 768 (by decide) : QRegister 768 797).image, β w = 0) →
      liRowBank.clean ldSlot β := fun β hβ k _ ↦ hβ _ (ldSlot_mem k)
  have hQC : ∀ β : BitAssignment 797,
      (∀ w ∈ (QRegister.block 29 768 (by decide) : QRegister 768 797).image, β w = 0) →
      liColBank.clean (liColS ldSlot) (liRowBank.out (liRowA ldIdx) ldSlot β) := fun β hβ k hk ↦ by
    rw [hCn] at hk
    rw [liColS, ClassBank.out_off liRowBank (liRowA ldIdx) ldSlot β _ (fun j hj ↦ by
      rw [hRn] at hj
      exact hRowCol j hj k hk)]
    exact hβ _ (ldSlot_mem _)
  have hPayRow : ∀ (k : Fin 14) j, j < liRowBank.nSlots → ldSlot j ≠ ldPay k :=
    fun k j _ ↦ ldSlot_ne_pay j k
  have hPayCol : ∀ (k : Fin 14) j, j < liColBank.nSlots → liColS ldSlot j ≠ ldPay k :=
    fun k j _ ↦ ldSlot_ne_pay (j + 593) k
  have hARow : ∀ (k : Fin 14) i, liRowA ldIdx i ≠ ldPay k := fun k i ↦ ldIdx_ne_pay _ k
  have hACol : ∀ (k : Fin 14) i, liColA ldIdx i ≠ ldPay k := fun k i ↦ ldIdx_ne_pay _ k
  have hRails : ∀ β : BitAssignment 797,
      (∀ w ∈ (QRegister.block 29 768 (by decide) : QRegister 768 797).image, β w = 0) →
      Rails (liColBank.out (liColA ldIdx) (liColS ldSlot) (liRowBank.out (liRowA ldIdx) ldSlot β))
        (ldR β) (ldC β) := by
    intro β hβ
    have hcolA : addrNum (liColA ldIdx) (liRowBank.out (liRowA ldIdx) ldSlot β) =
        addrNum (liColA ldIdx) β := by
      unfold addrNum
      exact ClassBank.topVal_congr _ (fun i ↦ ClassBank.out_off _ _ _ _ _
        (fun k _ ↦ (ldIdx_ne_slot _ k).symm)) _
    refine ⟨?_, ?_, ?_, fun r hr ↦ ?_, fun c hc ↦ ?_⟩
    · unfold ldR liRowClass; split_ifs <;> omega
    · unfold ldC liColClass; omega
    · refine (ClassBank.out_off liColBank (liColA ldIdx) (liColS ldSlot) _ ldT
        (fun k _ ↦ ldSlot_ne_t _)).trans ?_
      refine (ClassBank.out_off liRowBank (liRowA ldIdx) ldSlot β ldT
        (fun k _ ↦ ldSlot_ne_t _)).trans ?_
      exact hβ _ ldT_mem
    · have h1 := liRowBank_rail_lt r hr
      refine (ClassBank.out_off liColBank (liColA ldIdx) (liColS ldSlot) _ _ (fun k hk ↦ by
        rw [hCn] at hk
        exact (hRowCol _ h1 k hk).symm)).trans ?_
      rw [liRow_out_rail _ _ ld_row_placed β r hr, ite_eq_flip]
      rfl
    · rw [liCol_out_rail _ _ ld_col_placed _ c hc, hcolA, ite_eq_flip]
      rfl
  refine cleanRealizes_of_step v _ _ hd _ _ (liInnerLoad_toff v) hsf ?_
  refine Select.Prefix.SubspaceStepU.congr (P0_eq_ketMap _).symm ld_embed_P0.symm ?_
  unfold liInnerLoad liRowEnc liColEnc liRowDec liColDec
  refine Select.Prefix.SubspaceStepU.seq (ClassBank.encDyn_ctx liRowBank (liRowA ldIdx) ldSlot
    liRowBank_ok ld_row_placed _ (fun β ↦ β) (fun _ ↦ 1) hQR) ?_
  refine Select.Prefix.SubspaceStepU.seq (ClassBank.encDyn_ctx liColBank (liColA ldIdx)
    (liColS ldSlot) liColBank_ok ld_col_placed _ (fun β ↦ liRowBank.out (liRowA ldIdx) ldSlot β)
    (fun _ ↦ 1) hQC) ?_
  refine Select.Prefix.SubspaceStepU.seq (ldPlanes_step v _ (fun _ ↦ 1) ldR ldC
    (List.finRange 14)
    (fun β ↦ liColBank.out (liColA ldIdx) (liColS ldSlot) (liRowBank.out (liRowA ldIdx) ldSlot β))
    hRails) ?_
  refine Select.Prefix.SubspaceStepU.seq (Select.Prefix.SubspaceStepU.congr ?_ rfl
    (ClassBank.decDyn_ctx v liColBank (liColA ldIdx) (liColS ldSlot) liColBank_ok ld_col_placed _
      (fun β ↦ addPays (ldX β) (List.finRange 14) (liRowBank.out (liRowA ldIdx) ldSlot β))
      (fun _ ↦ 1) (fun β hβ k hk ↦ by
        rw [addPays_off _ _ (fun j ↦ (hPayCol j k hk).symm)]
        exact hQC β hβ k hk))) ?_
  · unfold ClassBank.ctxOp
    exact ketMapOp_congr fun β _ ↦ congrArg (fun γ ↦ (1 : ℂ) • XMeasCircuit.ket γ)
      (addPays_out liColBank (liColA ldIdx) (liColS ldSlot) hPayCol hACol (ldX β)
        (List.finRange 14) _)
  refine Select.Prefix.SubspaceStepU.congr ?_ rfl
    (ClassBank.decDyn_ctx v liRowBank (liRowA ldIdx) ldSlot liRowBank_ok ld_row_placed _
      (fun β ↦ addPays (ldX β) (List.finRange 14) β) (fun _ ↦ 1) (fun β hβ k hk ↦ by
        rw [addPays_off _ _ (fun j ↦ (hPayRow j k hk).symm)]
        exact hQR β hβ k hk))
  exact ketMapOp_congr fun β _ ↦ congrArg (fun γ ↦ (1 : ℂ) • XMeasCircuit.ket γ)
    (addPays_out liRowBank (liRowA ldIdx) ldSlot hPayRow hARow (ldX β) (List.finRange 14) _)

end QC14.RouteA.Prep.Inner
