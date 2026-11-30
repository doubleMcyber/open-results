/-
QC14 route A, unit U5 phase C.
-/
module

public import THC.RouteA.Prep.Route.Unary
public import THC.RouteA.Prep.Route.PairedPlanes
public import THC.RouteA.Prep.Route.XErase

/-!
# Li outer PREPARE, phase C: generic lookup statements (re-export)

The stage-1 frozen statements are
proved in `Route/Unary.lean`, `Route/PairedPlanes.lean` and `Route/XErase.lean`; this module
only re-exports them. `stmt_diff.py` checks the statements token by token.
-/
