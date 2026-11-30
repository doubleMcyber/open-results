/-
QC14 route A, U7 phase H: canonical layout and circuit of the Li physical SELECT pass.
New statements (not copies of DeepMind declarations).  Generated from `tpl` (not published) by
gen.py; statements checked against `Spec_frozen.lean` by stmt_diff.py.
-/

module

public import THC.RouteA.Select.IdealLayout
public import THC.RouteA.Select.RouterCount
public import THC.RouteA.Select.ReflectCount
public import THC.RouteA.Select.BellSandwich

/-!
# `PassCircuit`: the 4276-wire layout and `liCanonicalSelectPass`

Main register `0..179` (`rUB` at `wOuter = wInner2 = 0`, then the 11-qubit catalyst); clean
scratch `180..4275`.  The router inputs alias the main register.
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

/-- Canonical width: main register `nUB 0 0 + 11 = 180` (system `152`, `x 9`, `σ_out`, `b 6`,
`σ_in`, catalyst `11`) followed by `4096` clean scratch wires. -/
abbrev liPassN : ℕ := nUB 0 0 + 11 + 4096

/-- Main register `(UB at wOuter = wInner2 = 0) ⊗ catalyst`, wires `0..179`. -/
def liPassMain : QRegister (nUB 0 0 + 11) liPassN :=
  QRegister.block 0 (nUB 0 0 + 11) (by dsimp [liPassN, nUB, mAncUB, mOutUB, mMidUB]; omega)

/-- Clean scratch, wires `180..4275`. -/
def liPassScratch : QRegister 4096 liPassN :=
  QRegister.block (nUB 0 0 + 11) 4096 (by dsimp [liPassN, nUB, mAncUB, mOutUB, mMidUB]; omega)

/-- The `152` system wires. -/
def liPassSys : QRegister (2 * 76) liPassN :=
  QRegister.block 0 (2 * 76) (by dsimp [liPassN, nUB, mAncUB, mOutUB, mMidUB]; omega)

/-- Spin block `0` of the system (the orbital core acts here). -/
def liPassSpin : QRegister 76 liPassN :=
  QRegister.block 0 76 (by dsimp [liPassN, nUB, mAncUB, mOutUB, mMidUB]; omega)

/-- The `11`-qubit phase-gradient catalyst, wires `169..179`. -/
def liPassCatReg : QRegister 11 liPassN :=
  QRegister.block (nUB 0 0) 11 (by dsimp [liPassN, nUB, mAncUB, mOutUB, mMidUB]; omega)

/-- Router wire `j` in the canonical layout: inputs `x, b, σ_out, σ_in` aliased to the main
register, the other `1592` router wires at `180..1771`. -/
def liRouterWireNat (j : ℕ) : ℕ :=
  if j < 9 then 152 + j else if j < 15 then 153 + j else if j = 15 then 161 else if j = 16 then 168
  else 163 + j

theorem liRouterWireNat_lt (j : Fin liRouterWidth) : liRouterWireNat j.val < liPassN := by
  have hj := j.isLt
  dsimp only [liRouterWidth] at hj
  unfold liRouterWireNat
  dsimp only [liPassN, nUB, mAncUB, mOutUB, mMidUB]
  split_ifs <;> omega

theorem liRouterWireNat_inj (i j : Fin liRouterWidth)
    (h : liRouterWireNat i.val = liRouterWireNat j.val) : i = j := by
  have hi := i.isLt
  have hj := j.isLt
  dsimp only [liRouterWidth] at hi hj
  unfold liRouterWireNat at h
  apply Fin.ext
  split_ifs at h <;> omega

/-- The `1609`-wire router register. -/
def liPassRouter : QRegister liRouterWidth liPassN :=
  ⟨⟨fun j ↦ ⟨liRouterWireNat j.val, liRouterWireNat_lt j⟩,
    fun i j h ↦ liRouterWireNat_inj i j (congrArg Fin.val h)⟩⟩

/-- The `23` plane work wires, `1772..1794`. -/
def liPassWork : QRegister 23 liPassN :=
  QRegister.block 1772 23 (by dsimp [liPassN, nUB, mAncUB, mOutUB, mMidUB]; omega)

/-- Bell parity destination, Jones scratch and the fixed-zero entry control. -/
def liPassBellDst : Wire liPassN := ⟨1795, by dsimp [liPassN, nUB, mAncUB, mOutUB, mMidUB]; omega⟩
def liPassBellTmp : Wire liPassN := ⟨1796, by dsimp [liPassN, nUB, mAncUB, mOutUB, mMidUB]; omega⟩
def liPassZeroCtrl : Wire liPassN := ⟨1797, by dsimp [liPassN, nUB, mAncUB, mOutUB, mMidUB]; omega⟩

/-- Router group wires `1..473` (the plane selectors; group `0` is the always-off slot). -/
def liPassSelHot : QRegister 473 liRouterWidth :=
  QRegister.block 1117 473 (by dsimp [liRouterWidth]; omega)

theorem liPassRouter_val (j : Fin liRouterWidth) :
    (liPassRouter j).val = liRouterWireNat j.val := rfl

theorem liPassSpin_val (i : Fin 76) : (liPassSpin i).val = i.val := by
  simp [liPassSpin]

theorem liPassSys_val (i : Fin (2 * 76)) : (liPassSys i).val = i.val := by
  simp [liPassSys]

theorem liPassMain_val (i : Fin (nUB 0 0 + 11)) : (liPassMain i).val = i.val := by
  simp [liPassMain]

theorem liPassScratch_val (i : Fin 4096) : (liPassScratch i).val = 180 + i.val := by
  simp [liPassScratch, nUB, mAncUB, mOutUB, mMidUB]

theorem liPassCatReg_val (i : Fin 11) : (liPassCatReg i).val = 169 + i.val := by
  simp [liPassCatReg, nUB, mAncUB, mOutUB, mMidUB]

theorem liPassWork_val (i : Fin 23) : (liPassWork i).val = 1772 + i.val := by
  simp [liPassWork]

theorem liPassBellDst_val : liPassBellDst.val = 1795 := rfl
theorem liPassBellTmp_val : liPassBellTmp.val = 1796 := rfl
theorem liPassZeroCtrl_val : liPassZeroCtrl.val = 1797 := rfl

/-- A wire of `r.concat s h` is a wire of `r` or a wire of `s`. -/
theorem concat_cases {k m n : ℕ} (r : QRegister k n) (s : QRegister m n) (h : r.DisjointWires s)
    (i : Fin (k + m)) : (∃ a, r.concat s h i = r a) ∨ (∃ a, r.concat s h i = s a) :=
  Fin.addCases (motive := fun i ↦ (∃ a, r.concat s h i = r a) ∨ (∃ a, r.concat s h i = s a))
    (fun a ↦ Or.inl ⟨a, QRegister.concat_apply_left r s h a⟩)
    (fun a ↦ Or.inr ⟨a, QRegister.concat_apply_right r s h a⟩) i

theorem liPass_hsc : liPassSpin.DisjointWires liPassRouter := by
  rw [QRegister.disjoint_iff]
  intro i j h
  have h1 := congrArg Fin.val h
  rw [liPassSpin_val, liPassRouter_val] at h1
  have hi := i.isLt
  unfold liRouterWireNat at h1
  split_ifs at h1 <;> omega

theorem liPass_hac : (liPassSpin.concat liPassRouter liPass_hsc).DisjointWires liPassCatReg := by
  rw [QRegister.disjoint_iff]
  intro i j h
  have h1 := congrArg Fin.val h
  rw [liPassCatReg_val] at h1
  have hj := j.isLt
  rcases concat_cases liPassSpin liPassRouter liPass_hsc i with ⟨a, ha⟩ | ⟨a, ha⟩ <;>
    rw [ha] at h1
  · rw [liPassSpin_val] at h1
    have := a.isLt
    omega
  · rw [liPassRouter_val] at h1
    unfold liRouterWireNat at h1
    split_ifs at h1 <;> omega

theorem liPass_hdisj :
    ((liPassSpin.concat liPassRouter liPass_hsc).concat liPassCatReg liPass_hac).DisjointWires
      liPassWork := by
  rw [QRegister.disjoint_iff]
  intro i j h
  have h1 := congrArg Fin.val h
  rw [liPassWork_val] at h1
  have hj := j.isLt
  rcases concat_cases _ _ liPass_hac i with ⟨a, ha⟩ | ⟨a, ha⟩ <;> rw [ha] at h1
  · rcases concat_cases _ _ liPass_hsc a with ⟨c, hc⟩ | ⟨c, hc⟩ <;> rw [hc] at h1
    · rw [liPassSpin_val] at h1
      have := c.isLt
      omega
    · rw [liPassRouter_val] at h1
      have := c.isLt
      dsimp only [liRouterWidth] at this
      unfold liRouterWireNat at h1
      split_ifs at h1 <;> omega
  · rw [liPassCatReg_val] at h1
    have := a.isLt
    omega

theorem liPass_h74 : liPassRouter liHighW ≠ liPassSpin 74 := by
  intro h
  have h1 := congrArg Fin.val h
  rw [liPassRouter_val, liPassSpin_val] at h1
  revert h1
  decide

theorem liPass_h75 : liPassRouter liHighW ≠ liPassSpin 75 := by
  intro h
  have h1 := congrArg Fin.val h
  rw [liPassRouter_val, liPassSpin_val] at h1
  revert h1
  decide

theorem liPass_h0 : liPassRouter liActiveW ≠ liPassSpin 0 := by
  intro h
  have h1 := congrArg Fin.val h
  rw [liPassRouter_val, liPassSpin_val] at h1
  revert h1
  decide

theorem liPass_hObNn : liPassRouter liTObW ≠ liPassRouter liNonnegW := by
  intro h
  have h1 := congrArg Fin.val h
  simp only [liPassRouter_val] at h1
  revert h1
  decide

/-- Standalone `CSWAP_76`: Bell exit on the router spin bit, identity middle, Bell entry on the
fixed-zero control. -/
noncomputable def liPassCswap : DynamicCircuit Unit liPassN :=
  .seq (dBellExit76Dyn () (liPassRouter liSpinW) liPassSys liPassBellDst liPassBellTmp)
    (.seq .identity (dBellEntry76Dyn () liPassZeroCtrl liPassSys liPassBellDst))

/-- The signed orbital core (phase F) on spin block `0`, selected by the router groups. -/
noncomputable def liPassCore : DynamicCircuit Unit liPassN :=
  Reflect.coreDyn () Reflect.liPlaneRow Reflect.liPlaneRow liPassSpin liPassRouter liPass_hsc
    liPassSelHot liSubW liPassCatReg liPassWork le_rfl liPass_hac liPass_hdisj
    (liPassRouter liHighW) (liPassRouter liActiveW) liPass_h74 liPass_h75 liPass_h0

/-- One physical SELECT pass: router compute, `CSWAP_76`, signed core, two-body sign `Z`,
one-body sign `CZ`, `CSWAP_76`, router erase. -/
noncomputable def liCanonicalSelectPass (oddPass : Bool) : DynamicCircuit Unit liPassN :=
  .seq (liRouterComputeDyn () liPassRouter oddPass)
    (.seq liPassCswap
      (.seq liPassCore
        (.seq (.circuit (Circuit.Z (liPassRouter liTTbW)))
          (.seq (.circuit (QC14.RouteA.Select.CircuitModular.UnsignedGivens.czCircuit
              (liPassRouter liTObW) (liPassRouter liNonnegW) liPass_hObNn))
            (.seq liPassCswap (liRouterEraseDyn () liPassRouter oddPass))))))

theorem liPassMain_disjoint_scratch : liPassMain.DisjointWires liPassScratch := by
  rw [QRegister.disjoint_iff]
  intro i j h
  have h1 := congrArg Fin.val h
  rw [liPassMain_val, liPassScratch_val] at h1
  have := i.isLt
  dsimp only [nUB, mAncUB, mOutUB, mMidUB] at this
  omega

theorem liPassRouter_input (j : Fin liRouterWidth) (hj : j.val < 17) :
    liPassRouter j ∈ liPassMain.image := by
  rw [QRegister.mem_image]
  have hb : liRouterWireNat j.val < nUB 0 0 + 11 := by
    dsimp only [nUB, mAncUB, mOutUB, mMidUB]
    unfold liRouterWireNat
    split_ifs <;> omega
  exact ⟨⟨_, hb⟩, Fin.ext (by rw [liPassMain_val, liPassRouter_val])⟩

theorem liPassRouter_scratch (j : Fin liRouterWidth) (hj : 17 ≤ j.val) :
    liPassRouter j ∈ liPassScratch.image := by
  rw [QRegister.mem_image]
  have hj' := j.isLt
  dsimp only [liRouterWidth] at hj'
  have e : liRouterWireNat j.val = 163 + j.val := by
    unfold liRouterWireNat
    split_ifs <;> omega
  refine ⟨⟨j.val - 17, by omega⟩, Fin.ext ?_⟩
  rw [liPassScratch_val, liPassRouter_val, e]
  show 180 + (j.val - 17) = 163 + j.val
  omega

theorem liPassWork_scratch (i : Fin 23) : liPassWork i ∈ liPassScratch.image := by
  rw [QRegister.mem_image]
  refine ⟨⟨1592 + i.val, by omega⟩, Fin.ext ?_⟩
  rw [liPassScratch_val, liPassWork_val]
  show 180 + (1592 + i.val) = 1772 + i.val
  omega

theorem liPassBell_scratch :
    liPassBellDst ∈ liPassScratch.image ∧ liPassBellTmp ∈ liPassScratch.image ∧
      liPassZeroCtrl ∈ liPassScratch.image := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [QRegister.mem_image]
  · refine ⟨⟨1615, by omega⟩, Fin.ext ?_⟩
    simp [liPassScratch_val, liPassBellDst_val]
  · refine ⟨⟨1616, by omega⟩, Fin.ext ?_⟩
    simp [liPassScratch_val, liPassBellTmp_val]
  · refine ⟨⟨1617, by omega⟩, Fin.ext ?_⟩
    simp [liPassScratch_val, liPassZeroCtrl_val]

end QC14.RouteA.Select.Pass
