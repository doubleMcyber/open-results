/-
Copyright 2026 QC14 route A contributors.

Li SELECT router for QC14 route A (unit U7 phase D). Builds on the DeepMind lean-discoveries
framework (a88de8f) through the accepted `THC.RouteA.Engine` and `THC.RouteA.Select` modules.
-/
module

public import THC.RouteA.Select.IdealBranch
public import THC.RouteA.LiSosTables

/-!
# Li SELECT router: classical function and independent arithmetic oracle
-/

@[expose] public section

namespace QC14.RouteA.Select.Router
open QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution
open QC14.RouteA.Select (liXoEquiv liRowIdx)
open QC14.E8.LiSpec (leafAngle oneBodyAngle)
open QC14.RouteA (oneBodyWeightInt)

attribute [local irreducible] QC14.E8.LiData.leafAngles1 QC14.E8.LiData.leafAngles2
  QC14.E8.LiData.leafAngles3 QC14.E8.LiData.oneBodyAngles QC14.E8.LiData.outerZ

/-! ## Classical router function and the independent oracle -/

/-- `1` if `p` holds, else `0`. -/
def liBit (p : Prop) [Decidable p] : ZMod 2 := if p then 1 else 0
/-- The router outputs on one input. -/
structure LiRouterBits where
  group : Fin 474 → ZMod 2
  sub : ZMod 2
  spin : ZMod 2
  tbAct : ZMod 2
  obAct : ZMod 2
  high : ZMod 2
  nonneg : ZMod 2

/-- Activity bit (`tbAct ⊕ obAct`). -/
def LiRouterBits.active (y : LiRouterBits) : ZMod 2 := y.tbAct + y.obAct

/-- π-sign bit (`tbAct ⊕ (obAct ∧ nonneg)`), applied downstream by `Z` and `CZ`. -/
def LiRouterBits.neg (y : LiRouterBits) : ZMod 2 := y.tbAct + y.obAct * y.nonneg

/-! ### Table data read by the router -/

/-- Top (14th) bit of the last angle word of two-body leaf `m = 57 r + b`; `false` outside. -/
def liLeafHigh (m : ℕ) : Bool :=
  if h : m < 855 then decide (8192 ≤ leafAngle ⟨m, h⟩ 74) else false

/-- Top (14th) bit of the last angle word of one-body row `k`; `false` outside. -/
def liOneHigh (k : ℕ) : Bool :=
  if h : k < 76 then decide (8192 ≤ oneBodyAngle ⟨k, h⟩ 74) else false

/-- Nonnegative stored one-body weight; `false` outside. -/
def liNonnegAt (k : ℕ) : Bool :=
  if h : k < 76 then decide (0 ≤ oneBodyWeightInt ⟨k, h⟩) else false

/-- High-bit mask by group index and half `s` (the design's paired-group table; base row and unused
halves are zero rows). -/
def liHiTab (g : Fin 474) (s : Bool) : Bool :=
  if g.val = 0 then false
  else if g.val - 1 < 435 then
    if 2 * ((g.val - 1) % 29) + s.toNat < 57 then
      liLeafHigh (57 * ((g.val - 1) / 29) + (2 * ((g.val - 1) % 29) + s.toNat))
    else false
  else liOneHigh (2 * (g.val - 1 - 435) + s.toNat)

/-- Sign mask of the one-body rows. -/
def liNonnegTab (k : Fin 76) : Bool := liNonnegAt k.val

/-! ### Signal equations (`route` in `li_router.py`) -/

def liSigXs (x : Fin (2 ^ 9)) (i : ℕ) : ZMod 2 := liBit (i = x.val)
def liSigBs (b : Fin (2 ^ 6)) (p : ℕ) : ZMod 2 := liBit (p = b.val / 2)
def liSigB0 (b : Fin (2 ^ 6)) : ZMod 2 := liBit (b.val % 2 = 1)
def liSigRow (x : Fin (2 ^ 9)) (r : Fin 15) : ZMod 2 :=
  ∑ c : Fin 19, liSigXs x (19 * r.val + c.val)
def liSigOnes (x : Fin (2 ^ 9)) (k : Fin 76) : ZMod 2 := liSigXs x (285 + k.val)
def liSigDyad (x : Fin (2 ^ 9)) (b : Fin (2 ^ 6)) (d : Fin 473) : ZMod 2 :=
  if h : d.val < 435 then
    liSigRow x ⟨d.val / 29, by omega⟩ * liSigBs b (d.val % 29)
  else
    liSigOnes x ⟨2 * (d.val - 435), by omega⟩ + liSigOnes x ⟨2 * (d.val - 435) + 1, by omega⟩
def liSigGroup (x : Fin (2 ^ 9)) (b : Fin (2 ^ 6)) (g : Fin 474) : ZMod 2 :=
  if h : g.val = 0 then 1 + ∑ d : Fin 473, liSigDyad x b d
  else liSigDyad x b ⟨g.val - 1, by omega⟩
def liSigFragment (x : Fin (2 ^ 9)) : ZMod 2 := ∑ r : Fin 15, liSigRow x r
def liSigOne (x : Fin (2 ^ 9)) : ZMod 2 := ∑ k : Fin 76, liSigOnes x k
def liSigOddK (x : Fin (2 ^ 9)) : ZMod 2 :=
  ∑ k : Fin 76, if k.val % 2 = 1 then liSigOnes x k else 0
def liSigSub (x : Fin (2 ^ 9)) (b : Fin (2 ^ 6)) : ZMod 2 :=
  liSigFragment x * liSigB0 b + liSigOddK x
def liSigSpin (x : Fin (2 ^ 9)) (so si : ZMod 2) : ZMod 2 := si + liSigOne x * (si + so)
def liSigValidB (b : Fin (2 ^ 6)) : ZMod 2 :=
  (∑ p : Fin 28, liSigBs b p.val) + liSigBs b 28 * (1 + liSigB0 b)
def liSigTbAct (x : Fin (2 ^ 9)) (b : Fin (2 ^ 6)) : ZMod 2 := liSigFragment x * liSigValidB b
def liSigPassOne (x : Fin (2 ^ 9)) (pass : Bool) : ZMod 2 :=
  ∑ k : Fin 76, if decide (k.val % 2 = 1) = pass then liSigOnes x k else 0
def liSigObAct (x : Fin (2 ^ 9)) (si : ZMod 2) (pass : Bool) : ZMod 2 :=
  liSigPassOne x pass * (1 + si)
def liSigDelta (x : Fin (2 ^ 9)) (b : Fin (2 ^ 6)) : ZMod 2 :=
  ∑ g : Fin 474, if (liHiTab g false != liHiTab g true) then liSigGroup x b g else 0
def liSigHigh (x : Fin (2 ^ 9)) (b : Fin (2 ^ 6)) : ZMod 2 :=
  (∑ g : Fin 474, if liHiTab g false then liSigGroup x b g else 0) +
    liSigSub x b * liSigDelta x b
def liSigNonneg (x : Fin (2 ^ 9)) : ZMod 2 :=
  ∑ k : Fin 76, if liNonnegTab k then liSigOnes x k else 0

/-- The classical router function. `pass = false` is forward (even `k`), `true` backward. -/
def liRouterBits (x : Fin (2 ^ 9)) (b : Fin (2 ^ 6)) (so si : ZMod 2) (pass : Bool) :
    LiRouterBits :=
  { group := liSigGroup x b
    sub := liSigSub x b
    spin := liSigSpin x so si
    tbAct := liSigTbAct x b
    obAct := liSigObAct x si pass
    high := liSigHigh x b
    nonneg := liSigNonneg x }

/-! ### Arithmetic oracle (design table; no circuit signal is used) -/

/-- Group one-hot index: `1 + 29 r + p` (`r = x / 19`, `p = b / 2`) on fragments with `b < 58`,
`436 + q` (`q = k / 2`) on one-body rows `x = 285 + k`, base row `0` otherwise. -/
def liOracleGroup (x : Fin (2 ^ 9)) (b : Fin (2 ^ 6)) : Fin 474 :=
  if h : x.val < 285 ∧ b.val < 58 then ⟨1 + 29 * (x.val / 19) + b.val / 2, by omega⟩
  else if h' : 285 ≤ x.val ∧ x.val < 361 then ⟨436 + (x.val - 285) / 2, by omega⟩
  else 0

/-- Half `s`: `b mod 2` on fragments, `k mod 2` on one-body rows. -/
def liOracleSub (x : Fin (2 ^ 9)) (b : Fin (2 ^ 6)) : ZMod 2 :=
  if x.val < 285 then liBit (b.val % 2 = 1)
  else if x.val < 361 then liBit ((x.val - 285) % 2 = 1) else 0

/-- High bit of the addressed angle row. -/
def liOracleHigh (x : Fin (2 ^ 9)) (b : Fin (2 ^ 6)) : Bool :=
  if x.val < 285 then decide (b.val < 57) && liLeafHigh (57 * (x.val / 19) + b.val)
  else decide (x.val < 361) && liOneHigh (x.val - 285)

/-- The independent arithmetic oracle. -/
def liRouterOracle (x : Fin (2 ^ 9)) (b : Fin (2 ^ 6)) (so si : ZMod 2) (pass : Bool) :
    LiRouterBits :=
  { group := fun g ↦ liBit (g = liOracleGroup x b)
    sub := liOracleSub x b
    spin := if 285 ≤ x.val ∧ x.val < 361 then so else si
    tbAct := liBit (x.val < 285 ∧ b.val < 57)
    obAct := liBit ((285 ≤ x.val ∧ x.val < 361) ∧ decide ((x.val - 285) % 2 = 1) = pass ∧ si = 0)
    high := liBit (liOracleHigh x b = true)
    nonneg := liBit ((285 ≤ x.val ∧ x.val < 361) ∧ liNonnegAt (x.val - 285) = true) }

/-- Effective angle row in the design's wording: the group only when it is active, else base row. -/
def liOracleRow (x : Fin (2 ^ 9)) (b : Fin (2 ^ 6)) (si : ZMod 2) (pass : Bool) : ℕ :=
  if x.val < 285 ∧ b.val < 57 then 1 + 29 * (x.val / 19) + b.val / 2
  else if (285 ≤ x.val ∧ x.val < 361) ∧ decide ((x.val - 285) % 2 = 1) = pass ∧ si = 0 then
    436 + (x.val - 285) / 2
  else 0

/-! ### Binding to the U5 order and the phase A row index (definition) -/

/-- Last angle word of the `931`-row semantic table. -/
def liRowLastWord (i : Fin 931) : ℕ :=
  if h : i.val < 76 then oneBodyAngle ⟨i.val, h⟩ 74 else leafAngle ⟨i.val - 76, by omega⟩ 74

end QC14.RouteA.Select.Router
