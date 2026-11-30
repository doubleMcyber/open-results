/-
QC14 route A, U7 phase F: gate counts of the Li signed core.
New statements (not copies of DeepMind declarations).  Generated from `tpl` (not published) by
gen_mods.py; statements checked against `Spec_frozen.lean` by stmt_diff.py.
-/

module

public import THC.RouteA.Select.ReflectCZ
public import THC.RouteA.Select.ReflectCore

/-!
# `ReflectCount`: the signed core costs `15300` T gates and no Toffoli gates

The `CZ` gates are Clifford; all `T` gates come from the `2 · 75` planes.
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

def coreDyn {Var : Type} {n k_ctrl G' m : ℕ} (v : Var)
    (rowPos rowNeg : Fin 75 → Fin (G' + 1) → Bool → ℕ) (rSpin : QRegister 76 n)
    (rCtrl : QRegister k_ctrl n) (hsc : rSpin.DisjointWires rCtrl) (selHot' : QRegister G' k_ctrl)
    (subIdx : Fin k_ctrl) (rCat : QRegister 11 n) (rWork : QRegister m n) (hm : 23 ≤ m)
    (hac : (rSpin.concat rCtrl hsc).DisjointWires rCat)
    (hdisj : ((rSpin.concat rCtrl hsc).concat rCat hac).DisjointWires rWork)
    (hw act : Wire n) (h74 : hw ≠ rSpin 74) (h75 : hw ≠ rSpin 75) (h0 : act ≠ rSpin 0) :
    DynamicCircuit Var n :=
  .seq (.circuit (czHigh hw (rSpin 74) (rSpin 75) h74 h75))
    (.seq (planesPosDyn v rowPos rSpin rCtrl hsc selHot' subIdx rCat rWork hm hac hdisj)
      (.seq (.circuit (czMid act (rSpin 0) h0))
        (.seq (planesNegDyn v rowNeg rSpin rCtrl hsc selHot' subIdx rCat rWork hm hac hdisj)
          (.circuit (czHigh hw (rSpin 74) (rSpin 75) h74 h75)))))

theorem count_coreDyn_t_eq_planes {Var : Type} {n k_ctrl G' m : ℕ} (v : Var)
    (rowPos rowNeg : Fin 75 → Fin (G' + 1) → Bool → ℕ) (rSpin : QRegister 76 n)
    (rCtrl : QRegister k_ctrl n) (hsc : rSpin.DisjointWires rCtrl) (selHot' : QRegister G' k_ctrl)
    (subIdx : Fin k_ctrl) (rCat : QRegister 11 n) (rWork : QRegister m n) (hm : 23 ≤ m)
    (hac : (rSpin.concat rCtrl hsc).DisjointWires rCat)
    (hdisj : ((rSpin.concat rCtrl hsc).concat rCat hac).DisjointWires rWork)
    (hw act : Wire n) (h74 : hw ≠ rSpin 74) (h75 : hw ≠ rSpin 75) (h0 : act ≠ rSpin 0) :
    (coreDyn v rowPos rowNeg rSpin rCtrl hsc selHot' subIdx rCat rWork hm hac hdisj hw act h74 h75
        h0).count .T =
      (DynamicCircuit.seq
        (planesPosDyn v rowPos rSpin rCtrl hsc selHot' subIdx rCat rWork hm hac hdisj)
        (planesNegDyn v rowNeg rSpin rCtrl hsc selHot' subIdx rCat rWork hm hac hdisj)).count .T +
        0 := by
  simp [coreDyn, DynamicCircuit.count, count_czHigh_t, count_czMid_t]

theorem count_coreDyn_t {Var : Type} {n k_ctrl G' m : ℕ} (v : Var)
    (rowPos rowNeg : Fin 75 → Fin (G' + 1) → Bool → ℕ) (rSpin : QRegister 76 n)
    (rCtrl : QRegister k_ctrl n) (hsc : rSpin.DisjointWires rCtrl) (selHot' : QRegister G' k_ctrl)
    (subIdx : Fin k_ctrl) (rCat : QRegister 11 n) (rWork : QRegister m n) (hm : 23 ≤ m)
    (hac : (rSpin.concat rCtrl hsc).DisjointWires rCat)
    (hdisj : ((rSpin.concat rCtrl hsc).concat rCat hac).DisjointWires rWork)
    (hw act : Wire n) (h74 : hw ≠ rSpin 74) (h75 : hw ≠ rSpin 75) (h0 : act ≠ rSpin 0) :
    (coreDyn v rowPos rowNeg rSpin rCtrl hsc selHot' subIdx rCat rWork hm hac hdisj hw act h74 h75
        h0).count .T = 15300 := by
  rw [count_coreDyn_t_eq_planes, count_li_pass_planes_t]

theorem count_coreDyn_toff {Var : Type} {n k_ctrl G' m : ℕ} (v : Var)
    (rowPos rowNeg : Fin 75 → Fin (G' + 1) → Bool → ℕ) (rSpin : QRegister 76 n)
    (rCtrl : QRegister k_ctrl n) (hsc : rSpin.DisjointWires rCtrl) (selHot' : QRegister G' k_ctrl)
    (subIdx : Fin k_ctrl) (rCat : QRegister 11 n) (rWork : QRegister m n) (hm : 23 ≤ m)
    (hac : (rSpin.concat rCtrl hsc).DisjointWires rCat)
    (hdisj : ((rSpin.concat rCtrl hsc).concat rCat hac).DisjointWires rWork)
    (hw act : Wire n) (h74 : hw ≠ rSpin 74) (h75 : hw ≠ rSpin 75) (h0 : act ≠ rSpin 0) :
    (coreDyn v rowPos rowNeg rSpin rCtrl hsc selHot' subIdx rCat rWork hm hac hdisj hw act h74 h75
        h0).count .TOFF = 0 := by
  simp [coreDyn, DynamicCircuit.count, count_czHigh_toff, count_czMid_toff,
    count_planesPosDyn_toff, count_planesNegDyn_toff]

end QC14.RouteA.Select.Reflect

end
