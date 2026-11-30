/-
Copyright 2026 doubleMcyber. Licensed under the Apache License, Version 2.0.
-/
module

public import THC.E8.LiInst
public import THC.E8.LiKBase
public import THC.E8.LiKSum
public import THC.E8.LiKCols
public import THC.E8.LiKOne
public import THC.E8.LiKData
public import THC.E8.LiKRot0
public import THC.E8.LiKRot1
public import THC.E8.LiKLeaf0
public import THC.E8.LiKAlpha0
public import THC.E8.LiKPair0
public import THC.E8.LiKBlk0
public import THC.E8.LiKLeaf1
public import THC.E8.LiKAlpha1
public import THC.E8.LiKPair1
public import THC.E8.LiKBlk1
public import THC.E8.LiKLeaf2
public import THC.E8.LiKAlpha2
public import THC.E8.LiKPair2
public import THC.E8.LiKBlk2
public import THC.E8.LiKLeaf3
public import THC.E8.LiKAlpha3
public import THC.E8.LiKPair3
public import THC.E8.LiKBlk3
public import THC.E8.LiKLeaf4
public import THC.E8.LiKAlpha4
public import THC.E8.LiKPair4
public import THC.E8.LiKBlk4
public import THC.E8.LiKLeaf5
public import THC.E8.LiKAlpha5
public import THC.E8.LiKPair5
public import THC.E8.LiKBlk5
public import THC.E8.LiKLeaf6
public import THC.E8.LiKAlpha6
public import THC.E8.LiKPair6
public import THC.E8.LiKBlk6
public import THC.E8.LiKLeaf7
public import THC.E8.LiKAlpha7
public import THC.E8.LiKPair7
public import THC.E8.LiKBlk7
public import THC.E8.LiKLeaf8
public import THC.E8.LiKAlpha8
public import THC.E8.LiKPair8
public import THC.E8.LiKBlk8
public import THC.E8.LiKLeaf9
public import THC.E8.LiKAlpha9
public import THC.E8.LiKPair9
public import THC.E8.LiKBlk9
public import THC.E8.LiKLeaf10
public import THC.E8.LiKAlpha10
public import THC.E8.LiKPair10
public import THC.E8.LiKBlk10
public import THC.E8.LiKLeaf11
public import THC.E8.LiKAlpha11
public import THC.E8.LiKPair11
public import THC.E8.LiKBlk11
public import THC.E8.LiKLeaf12
public import THC.E8.LiKAlpha12
public import THC.E8.LiKPair12
public import THC.E8.LiKBlk12
public import THC.E8.LiKLeaf13
public import THC.E8.LiKAlpha13
public import THC.E8.LiKPair13
public import THC.E8.LiKBlk13
public import THC.E8.LiKLeaf14
public import THC.E8.LiKAlpha14
public import THC.E8.LiKPair14
public import THC.E8.LiKBlk14

/-!
# Route A step 8: the kernel check of the Li evaluator (QC14 P8)

FROZEN STATEMENTS (2026-11-27). Only the proof was written afterwards; helper modules
(`THC.E8.LiK*`, imported here) hold the checkpoint literals and the `decide +kernel` lemmas.
-/

@[expose] public section

namespace QC14.E8.LiInst

open QC14.E8Eval

/-- Kernel target: the evaluator's integer upper end for the Li instance is at most `liBoundZ`. -/
theorem li_evalUp_le : liEvIn.evalUp ≤ liBoundZ := by
  rw [QC14.E8.LiK.liEvIn_eq]
  exact QC14.E8.LiK.liEvK_le

end QC14.E8.LiInst
