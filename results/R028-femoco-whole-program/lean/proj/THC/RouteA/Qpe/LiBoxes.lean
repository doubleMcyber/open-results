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

Modified 2026 (QC14 route A): adapted from DeepMind lean-discoveries a88de8f, TailShiftBox47487.lean, for the Li instance.
-/
module

public import THC.RouteA.Qpe.TailShiftWindow46847

/-!
# Rational error-budget constants and boxes for the Li instance (`M = 68095`, `(11, 8)`)

`dhLi = 4 / 10 ^ 6` is the assumed Hamiltonian-simulation error `δ_H`; it is not derived here.
-/

@[expose] public section

namespace QC14.RouteA
open QuantumComputation.Specs QuantumComputation.Specs.P450
open QC14.RouteA.Qpe.TwoGearBox
open QC14.RouteA.Qpe.TailShiftBox

/-- Rational CI error bound `6000 / 10 ^ 11` for the Li instance. -/
noncomputable abbrev cLi : ℝ := 6000 / 10 ^ 11

/-- Assumed `δ_H = 4 · 10 ^ -6` (not derived here). -/
noncomputable abbrev dhLi : ℝ := 40000 / 10 ^ 10

/-- Rational reference-energy lower bound `-208.7191`. -/
noncomputable abbrev eLi : ℝ := -208719100 / 10 ^ 6

/-- Rational spectral gap bound `5.154856`. -/
noncomputable abbrev gLi : ℝ := 644357 / 125000

/-- Rational effective-norm bound `42.736256711`. -/
noncomputable abbrev fLi : ℝ := 42736256711 / 1000000000

/-- Clamp slope `κ = 1`. -/
noncomputable abbrev kpLi : ℝ := 1

theorem dhBounds_Li : (0 : ℝ) ≤ dhLi ∧ dhLi ≤ 2 / 1000 := by
  unfold dhLi; norm_num

theorem eRef_Li_le : (-208.7191 : ℝ) ≤ eLi := by
  unfold eLi; norm_num

theorem refStatic_Li :
    RefStaticBox 68095 eLi gLi fLi kpLi
      (706631105922132102782452425643 / 716800000000000000000000000000000) := by
  unfold RefStaticBox eLi gLi fLi kpLi; norm_num

theorem uTS_Li_11 {ci d dS dT dM dh e g f kp : ℝ}
    (hb : BaseRayQuantBox 68095 ci w5 (d15 d) dh e g f kp)
    (h : d15 dS ≤ (2048 : ℝ) * d15 d ∧ d15 dT ≤ (512 : ℝ) * d15 d ∧
      d15 dM ≤ (2 ^ 8 : ℝ) * d15 d) :
    TailShiftRayQuantSuperBox 68095 32 11 8 ci w5
      (d15 dS) (d15 dT) (d15 dM) (d15 d) dh e g f kp :=
  tailShiftRayQuantSuperBox_of_baseBox (lStd := 2048) (lTail := 512) (by decide) hb h.1 h.2.1
    h.2.2 le_rfl

theorem tailShiftBox_Li_68095_11_8_dh1e5 {dh : ℝ}
    (hdh0 : 0 ≤ dh) (hdhUb : dh ≤ 100000 / 10 ^ 10) :
    TailShiftRayQuantSuperBox 68095 32 11 8 cLi w5 0 0 0 0 dh
      eLi gLi fLi kpLi := by
  have hBase : BaseRayQuantBox 68095 cLi w5 (d15 0) dh eLi gLi fLi kpLi :=
    baseRayQuantBox_of_refStatic refStatic_Li ⟨hdh0, by linarith⟩
      (by unfold cLi w5 d15 gLi; norm_num; linarith)
  simpa only [d15, zero_div] using
    uTS_Li_11 (d := 0) (dS := 0) (dT := 0) (dM := 0) hBase (by norm_num [d15])

end QC14.RouteA
