/-
Copyright 2026 doubleMcyber. Licensed under the Apache License, Version 2.0.

QC14 route A: the two numeric side conditions of the U10 closure
`Top.Gear.realizesEst_liGear_of_box` at `eLB = liLowerBound`, `Λ = liLambda`.
-/
module

public import THC.RouteA.Qpe.LiBoxes
public import THC.RouteA.LiSosTables
public import THC.RouteA.Engine.MeasuresLowEnergiesAux

/-!
# Gap and effective-norm bounds for the Li box (exact rationals)

`liGap_le`: `(eLi + 0.1) - liLowerBound ≤ gLi`, i.e. `5.1548556748… ≤ 5.154856`.
`liEff_le`: `spectralAmpEffNorm liLambda gLi ≤ fLi`, i.e. `1826.3876376505… ≤ fLi ^ 2 = 1826.3876376685…`.
Both are tight (margins `3.3e-7` and `1.8e-8`), so they are proved from the exact rational value
`liLowerBound_eq_rat` and `lamOuter = 1580918079225663 / 2 ^ 43`.
-/

@[expose] public section

namespace QC14.RouteA.Top

open QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution (spectralAmpEffNorm)

theorem liGap_le : (eLi + 0.1) - liLowerBound ≤ gLi := by
  rw [liLowerBound_eq_rat]
  unfold eLi gLi
  norm_num

theorem liEff_le : spectralAmpEffNorm liLambda gLi ≤ fLi := by
  unfold spectralAmpEffNorm
  rw [show fLi = √(fLi ^ 2) from (Real.sqrt_sq (by unfold fLi; norm_num)).symm]
  apply Real.sqrt_le_sqrt
  unfold liLambda QC14.E8.LiData.lamOuter gLi fLi
  push_cast
  norm_num

end QC14.RouteA.Top

end
