/-
Copyright 2026 QC14 route A contributors.

Li SELECT router for QC14 route A (unit U7 phase D). Builds on the DeepMind lean-discoveries
framework (a88de8f) through the accepted `THC.RouteA.Engine` and `THC.RouteA.Select` modules.
-/
module

public import THC.RouteA.Select.PrefixSpec

/-!
# Li SELECT router: wire layout

Local wire map on `liRouterWidth = 1609` wires (bit `i` of `x` and `b` is wire `i` of its block):
`x` 0..8, `b` 9..14, `σout` 15, `σin` 16, outer tree 17..1038, column tree 1039..1100, row flags
1101..1115, group one-hot 1116..1589 (index 0 is the base row, dyad `g` is index `g + 1`), the six
extra AND targets 1590..1595, `sub` 1596, `spin` 1597, `active` 1598, `high` 1599, `nonneg` 1600,
helpers 1601..1608.
-/

@[expose] public section

namespace QC14.RouteA.Select.Router
open QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution
open Operator Matrix QProg
open scoped Matrix ComplexOrder MatrixOrder Circuit.Notation
open QC14.RouteA.Select.Prefix

/-! ## Layout -/

/-- Number of router wires. -/
abbrev liRouterWidth : ℕ := 1609

def liXReg : QRegister 9 liRouterWidth := QRegister.block 0 9 (by norm_num)
def liBReg : QRegister 6 liRouterWidth := QRegister.block 9 6 (by norm_num)
def liSigOutReg : QRegister 1 liRouterWidth := QRegister.block 15 1 (by norm_num)
def liSigInReg : QRegister 1 liRouterWidth := QRegister.block 16 1 (by norm_num)
def liXTreeReg : QRegister 1022 liRouterWidth := QRegister.block 17 1022 (by norm_num)
def liBTreeReg : QRegister 62 liRouterWidth := QRegister.block 1039 62 (by norm_num)
def liRowReg : QRegister 15 liRouterWidth := QRegister.block 1101 15 (by norm_num)
def liGroupReg : QRegister 474 liRouterWidth := QRegister.block 1116 474 (by norm_num)
def liAndReg : QRegister 6 liRouterWidth := QRegister.block 1590 6 (by norm_num)
def liSubReg : QRegister 1 liRouterWidth := QRegister.block 1596 1 (by norm_num)
def liSpinReg : QRegister 1 liRouterWidth := QRegister.block 1597 1 (by norm_num)
def liActiveReg : QRegister 1 liRouterWidth := QRegister.block 1598 1 (by norm_num)
def liHighReg : QRegister 1 liRouterWidth := QRegister.block 1599 1 (by norm_num)
def liNonnegReg : QRegister 1 liRouterWidth := QRegister.block 1600 1 (by norm_num)
def liHelperReg : QRegister 8 liRouterWidth := QRegister.block 1601 8 (by norm_num)

/-- All router registers. -/
def liRouterRegisters : List (Σ k, QRegister k liRouterWidth) :=
  [⟨9, liXReg⟩, ⟨6, liBReg⟩, ⟨1, liSigOutReg⟩, ⟨1, liSigInReg⟩, ⟨1022, liXTreeReg⟩,
    ⟨62, liBTreeReg⟩, ⟨15, liRowReg⟩, ⟨474, liGroupReg⟩, ⟨6, liAndReg⟩, ⟨1, liSubReg⟩,
    ⟨1, liSpinReg⟩, ⟨1, liActiveReg⟩, ⟨1, liHighReg⟩, ⟨1, liNonnegReg⟩, ⟨8, liHelperReg⟩]

theorem liRouterRegisters_disjoint :
    liRouterRegisters.Pairwise (fun r s ↦ r.2.DisjointWires s.2) := by
  simp only [liRouterRegisters, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true]
  repeat' apply And.intro
  all_goals first
    | exact QRegister.block_disjoint_of_le _ _ _ _ _ _ (by norm_num)
    | simp

/-- A wire in the numeric range of a block lies in its image. -/
theorem mem_block_image {n o w : ℕ} (h : o + w ≤ n) (q : Wire n) (h1 : o ≤ q.val)
    (h2 : q.val < o + w) : q ∈ (QRegister.block o w h).image := by
  rw [QRegister.mem_image]
  exact ⟨⟨q.val - o, by omega⟩, Fin.ext (by simp only [QRegister.block_apply_val]; omega)⟩

theorem liRouterRegisters_cover (q : Wire liRouterWidth) :
    ∃ r ∈ liRouterRegisters, q ∈ r.2.image := by
  have key : ∀ (r : Σ k, QRegister k liRouterWidth), r ∈ liRouterRegisters → q ∈ r.2.image →
      ∃ r ∈ liRouterRegisters, q ∈ r.2.image := fun r hr hq ↦ ⟨r, hr, hq⟩
  have hq : q.val < 1609 := q.isLt
  by_cases h0 : q.val < 9
  · exact key ⟨9, liXReg⟩ (by simp [liRouterRegisters])
      (mem_block_image _ q (by omega) (by omega))
  by_cases h1 : q.val < 15
  · exact key ⟨6, liBReg⟩ (by simp [liRouterRegisters])
      (mem_block_image _ q (by omega) (by omega))
  by_cases h2 : q.val < 16
  · exact key ⟨1, liSigOutReg⟩ (by simp [liRouterRegisters])
      (mem_block_image _ q (by omega) (by omega))
  by_cases h3 : q.val < 17
  · exact key ⟨1, liSigInReg⟩ (by simp [liRouterRegisters])
      (mem_block_image _ q (by omega) (by omega))
  by_cases h4 : q.val < 1039
  · exact key ⟨1022, liXTreeReg⟩ (by simp [liRouterRegisters])
      (mem_block_image _ q (by omega) (by omega))
  by_cases h5 : q.val < 1101
  · exact key ⟨62, liBTreeReg⟩ (by simp [liRouterRegisters])
      (mem_block_image _ q (by omega) (by omega))
  by_cases h6 : q.val < 1116
  · exact key ⟨15, liRowReg⟩ (by simp [liRouterRegisters])
      (mem_block_image _ q (by omega) (by omega))
  by_cases h7 : q.val < 1590
  · exact key ⟨474, liGroupReg⟩ (by simp [liRouterRegisters])
      (mem_block_image _ q (by omega) (by omega))
  by_cases h8 : q.val < 1596
  · exact key ⟨6, liAndReg⟩ (by simp [liRouterRegisters])
      (mem_block_image _ q (by omega) (by omega))
  by_cases h9 : q.val < 1597
  · exact key ⟨1, liSubReg⟩ (by simp [liRouterRegisters])
      (mem_block_image _ q (by omega) (by omega))
  by_cases h10 : q.val < 1598
  · exact key ⟨1, liSpinReg⟩ (by simp [liRouterRegisters])
      (mem_block_image _ q (by omega) (by omega))
  by_cases h11 : q.val < 1599
  · exact key ⟨1, liActiveReg⟩ (by simp [liRouterRegisters])
      (mem_block_image _ q (by omega) (by omega))
  by_cases h12 : q.val < 1600
  · exact key ⟨1, liHighReg⟩ (by simp [liRouterRegisters])
      (mem_block_image _ q (by omega) (by omega))
  by_cases h13 : q.val < 1601
  · exact key ⟨1, liNonnegReg⟩ (by simp [liRouterRegisters])
      (mem_block_image _ q (by omega) (by omega))
  exact key ⟨8, liHelperReg⟩ (by simp [liRouterRegisters])
    (mem_block_image _ q (by omega) (by omega))

/-! ### Named local wires -/

def liXW (i : Fin 9) : Fin liRouterWidth := ⟨i.val, by show _ < 1609; omega⟩
def liBW (i : Fin 6) : Fin liRouterWidth := ⟨9 + i.val, by show _ < 1609; omega⟩
def liSigOutW : Fin liRouterWidth := 15
def liSigInW : Fin liRouterWidth := 16
/-- Outer tree node at depth `d + 1`, prefix `j`. -/
def liXNode (d : Fin 9) (j : Fin (2 ^ (d.val + 1))) : Fin liRouterWidth :=
  ⟨15 + 2 ^ (d.val + 1) + j.val, by
    have := j.isLt
    have : 2 ^ (d.val + 1) ≤ 2 ^ 9 := Nat.pow_le_pow_right (by norm_num) (by omega)
    show _ < 1609
    omega⟩
/-- Column tree node at depth `d + 1`, prefix `j`. -/
def liBNode (d : Fin 5) (j : Fin (2 ^ (d.val + 1))) : Fin liRouterWidth :=
  ⟨1037 + 2 ^ (d.val + 1) + j.val, by
    have := j.isLt
    have : 2 ^ (d.val + 1) ≤ 2 ^ 5 := Nat.pow_le_pow_right (by norm_num) (by omega)
    show _ < 1609
    omega⟩
/-- Outer decoder leaf `[x = i]`. -/
def liXLeaf (i : Fin 512) : Fin liRouterWidth := ⟨527 + i.val, by show _ < 1609; omega⟩
/-- Column decoder leaf `[b / 2 = p]`. -/
def liBLeaf (p : Fin 32) : Fin liRouterWidth := ⟨1069 + p.val, by show _ < 1609; omega⟩
def liRowW (r : Fin 15) : Fin liRouterWidth := ⟨1101 + r.val, by show _ < 1609; omega⟩
def liGroupW (g : Fin 474) : Fin liRouterWidth := ⟨1116 + g.val, by show _ < 1609; omega⟩
def liTSubW : Fin liRouterWidth := 1590
def liTSpinW : Fin liRouterWidth := 1591
def liTValidW : Fin liRouterWidth := 1592
def liTTbW : Fin liRouterWidth := 1593
def liTObW : Fin liRouterWidth := 1594
def liTHighW : Fin liRouterWidth := 1595
def liSubW : Fin liRouterWidth := 1596
def liSpinW : Fin liRouterWidth := 1597
def liActiveW : Fin liRouterWidth := 1598
def liHighW : Fin liRouterWidth := 1599
def liNonnegW : Fin liRouterWidth := 1600
def liFragW : Fin liRouterWidth := 1601
def liOneW : Fin liRouterWidth := 1602
def liDiffW : Fin liRouterWidth := 1603
def liNb0W : Fin liRouterWidth := 1604
def liValidW : Fin liRouterWidth := 1605
def liNsiW : Fin liRouterWidth := 1606
def liPassOneW : Fin liRouterWidth := 1607
def liDeltaW : Fin liRouterWidth := 1608

/-! ### The two prefix trees (U7 phase C instances) -/

/-- Two positions of a binary tree stored level by level coincide only if level and index agree. -/
theorem tree_index_inj {d₁ j₁ d₂ j₂ : ℕ} (h₁ : j₁ < 2 ^ (d₁ + 1)) (h₂ : j₂ < 2 ^ (d₂ + 1))
    (h : 2 ^ (d₁ + 1) + j₁ = 2 ^ (d₂ + 1) + j₂) : d₁ = d₂ ∧ j₁ = j₂ := by
  have key : ∀ {a i b k : ℕ}, i < 2 ^ (a + 1) → a < b → 2 ^ (a + 1) + i ≠ 2 ^ (b + 1) + k := by
    intro a i b k hi hab
    have h2 : 2 ^ (a + 2) ≤ 2 ^ (b + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h3 : 2 ^ (a + 2) = 2 ^ (a + 1) + 2 ^ (a + 1) := by rw [pow_succ]; omega
    omega
  rcases Nat.lt_trichotomy d₁ d₂ with hd | hd | hd
  · exact absurd h (key h₁ hd)
  · subst hd; exact ⟨rfl, by omega⟩
  · exact absurd h.symm (key h₂ hd)

/-- Outer `9`-bit tree: address bit `i` (MSB first) is `x` wire `8 - i`. -/
def liXLayout {W : ℕ} (R : QRegister liRouterWidth W) : PrefixLayout W 9 where
  addr i := R (liXW ⟨8 - i.val, by omega⟩)
  node d j := R (liXNode d j)
  addr_inj := by
    intro i j h
    have hv := congrArg Fin.val (R.wires.injective h)
    simp only [liXW] at hv
    exact Fin.ext (by omega)
  node_inj := by
    intro d₁ j₁ d₂ j₂ h
    have hv := congrArg Fin.val (R.wires.injective h)
    simp only [liXNode] at hv
    have := tree_index_inj j₁.isLt j₂.isLt (by omega)
    exact ⟨Fin.ext this.1, this.2⟩
  addr_ne_node := by
    intro i d j h
    have hv := congrArg Fin.val (R.wires.injective h)
    simp only [liXW, liXNode] at hv
    have : 2 ≤ 2 ^ (d.val + 1) := Nat.le_self_pow (by omega) 2
    omega

/-- Column `5`-bit tree on bits `5..1` of `b`: address bit `i` (MSB first) is `b` wire `5 - i`. -/
def liBLayout {W : ℕ} (R : QRegister liRouterWidth W) : PrefixLayout W 5 where
  addr i := R (liBW ⟨5 - i.val, by omega⟩)
  node d j := R (liBNode d j)
  addr_inj := by
    intro i j h
    have hv := congrArg Fin.val (R.wires.injective h)
    simp only [liBW] at hv
    exact Fin.ext (by omega)
  node_inj := by
    intro d₁ j₁ d₂ j₂ h
    have hv := congrArg Fin.val (R.wires.injective h)
    simp only [liBNode] at hv
    have := tree_index_inj j₁.isLt j₂.isLt (by omega)
    exact ⟨Fin.ext this.1, this.2⟩
  addr_ne_node := by
    intro i d j h
    have hv := congrArg Fin.val (R.wires.injective h)
    simp only [liBW, liBNode] at hv
    have : 2 ≤ 2 ^ (d.val + 1) := Nat.le_self_pow (by omega) 2
    omega

/-! ## Inputs and the clean subspace -/

/-- Outer address held by `β` (little-endian). -/
def liInX {W : ℕ} (R : QRegister liRouterWidth W) (β : BitAssignment W) : Fin (2 ^ 9) :=
  (basisBits 9).symm fun i ↦ β (R (liXW i))
/-- Post-alias column held by `β` (little-endian). -/
def liInB {W : ℕ} (R : QRegister liRouterWidth W) (β : BitAssignment W) : Fin (2 ^ 6) :=
  (basisBits 6).symm fun i ↦ β (R (liBW i))
/-- Every router scratch wire (local index `≥ 17`) is `0`. -/
def liRouterClean {W : ℕ} (R : QRegister liRouterWidth W) (β : BitAssignment W) : Prop :=
  ∀ k : Fin liRouterWidth, 17 ≤ k.val → β (R k) = 0

/-- Wire `i` of the outer address holds bit `i` of `liInX`. -/
theorem liInX_bit {W : ℕ} (R : QRegister liRouterWidth W) (β : BitAssignment W) (i : Fin 9) :
    (β (R (liXW i))).val = (liInX R β).val / 2 ^ i.val % 2 := by
  have h : basisBits 9 (liInX R β) i = β (R (liXW i)) := by
    simp [liInX]
  rw [← h, basisBits_eq_div_mod, ZMod.val_natCast, Nat.mod_mod]

/-- Wire `i` of the column address holds bit `i` of `liInB`. -/
theorem liInB_bit {W : ℕ} (R : QRegister liRouterWidth W) (β : BitAssignment W) (i : Fin 6) :
    (β (R (liBW i))).val = (liInB R β).val / 2 ^ i.val % 2 := by
  have h : basisBits 6 (liInB R β) i = β (R (liBW i)) := by
    simp [liInB]
  rw [← h, basisBits_eq_div_mod, ZMod.val_natCast, Nat.mod_mod]

/-- Prefixes of the outer address are its high bits. -/
theorem liXLayout_prefixVal {W : ℕ} (R : QRegister liRouterWidth W) (β : BitAssignment W) :
    ∀ d, d ≤ 9 → prefixVal (liXLayout R) β d = (liInX R β).val / 2 ^ (9 - d)
  | 0, _ => by
      have := (liInX R β).isLt
      simp only [prefixVal, Nat.sub_zero]
      exact (Nat.div_eq_of_lt this).symm
  | d + 1, h => by
      have ih := liXLayout_prefixVal R β d (by omega)
      have hd : d < 9 := by omega
      have hb : (β ((liXLayout R).addr ⟨d, hd⟩)).val =
          (liInX R β).val / 2 ^ (8 - d) % 2 := liInX_bit R β ⟨8 - d, by omega⟩
      have h1 : 9 - d = (8 - d) + 1 := by omega
      have h2 : 9 - (d + 1) = 8 - d := by omega
      rw [prefixVal, dif_pos hd, ih, hb, h1, h2, pow_succ 2 (8 - d), ← Nat.div_div_eq_div_mul]
      omega

/-- Prefixes of the column address are the high bits of `b`. -/
theorem liBLayout_prefixVal {W : ℕ} (R : QRegister liRouterWidth W) (β : BitAssignment W) :
    ∀ d, d ≤ 5 → prefixVal (liBLayout R) β d = (liInB R β).val / 2 ^ (6 - d)
  | 0, _ => by
      have := (liInB R β).isLt
      simp only [prefixVal, Nat.sub_zero]
      exact (Nat.div_eq_of_lt this).symm
  | d + 1, h => by
      have ih := liBLayout_prefixVal R β d (by omega)
      have hd : d < 5 := by omega
      have hb : (β ((liBLayout R).addr ⟨d, hd⟩)).val =
          (liInB R β).val / 2 ^ (5 - d) % 2 := liInB_bit R β ⟨5 - d, by omega⟩
      have h1 : 6 - d = (5 - d) + 1 := by omega
      have h2 : 6 - (d + 1) = 5 - d := by omega
      rw [prefixVal, dif_pos hd, ih, hb, h1, h2, pow_succ 2 (5 - d), ← Nat.div_div_eq_div_mul]
      omega

theorem liXLayout_addrVal {W : ℕ} (R : QRegister liRouterWidth W) (β : BitAssignment W) :
    addrVal (liXLayout R) β = (liInX R β).val := by
  rw [addrVal, liXLayout_prefixVal R β 9 le_rfl]
  simp

theorem liBLayout_addrVal {W : ℕ} (R : QRegister liRouterWidth W) (β : BitAssignment W) :
    addrVal (liBLayout R) β = (liInB R β).val / 2 := by
  rw [addrVal, liBLayout_prefixVal R β 5 le_rfl]
  norm_num

end QC14.RouteA.Select.Router
