/-
Copyright 2026 QC14 route A contributors.

Li SELECT router for QC14 route A (unit U7 phase D). Builds on the DeepMind lean-discoveries
framework (a88de8f) through the accepted `THC.RouteA.Engine` and `THC.RouteA.Select` modules.
-/
module

public import THC.RouteA.Select.RouterTruthDefs

/-!
# Li SELECT router: truth-table shards

The `x`-dependent signal aggregates, decided by the kernel on `16` shards of `32` outer addresses,
and the column validity bit on all `64` columns.
-/

@[expose] public section

namespace QC14.RouteA.Select.Router

/-- Meaning of every `x`-dependent signal aggregate at one outer address. -/
abbrev liXFacts (x : Fin (2 ^ 9)) : Prop :=
  (∀ r : Fin 15, liSigRow x r = liBit (x.val < 285 ∧ x.val / 19 = r.val)) ∧
  liSigFragment x = liBit (x.val < 285) ∧
  liSigOne x = liBit (285 ≤ x.val ∧ x.val < 361) ∧
  liSigOddK x = liBit ((285 ≤ x.val ∧ x.val < 361) ∧ (x.val - 285) % 2 = 1) ∧
  (∀ pass : Bool, liSigPassOne x pass =
    liBit ((285 ≤ x.val ∧ x.val < 361) ∧ decide ((x.val - 285) % 2 = 1) = pass)) ∧
  (∀ q : Fin 38, liSigOnes x ⟨2 * q.val, by omega⟩ + liSigOnes x ⟨2 * q.val + 1, by omega⟩ =
    liBit ((285 ≤ x.val ∧ x.val < 361) ∧ (x.val - 285) / 2 = q.val))

theorem liSigValidB_eq (b : Fin (2 ^ 6)) : liSigValidB b = liBit (b.val < 57) := by
  revert b
  decide +kernel

theorem liXFacts_shard0 : ∀ i : Fin 32, liXFacts ⟨32 * 0 + i.val, by omega⟩ := by
  decide +kernel

theorem liXFacts_shard1 : ∀ i : Fin 32, liXFacts ⟨32 * 1 + i.val, by omega⟩ := by
  decide +kernel

theorem liXFacts_shard2 : ∀ i : Fin 32, liXFacts ⟨32 * 2 + i.val, by omega⟩ := by
  decide +kernel

theorem liXFacts_shard3 : ∀ i : Fin 32, liXFacts ⟨32 * 3 + i.val, by omega⟩ := by
  decide +kernel

theorem liXFacts_shard4 : ∀ i : Fin 32, liXFacts ⟨32 * 4 + i.val, by omega⟩ := by
  decide +kernel

theorem liXFacts_shard5 : ∀ i : Fin 32, liXFacts ⟨32 * 5 + i.val, by omega⟩ := by
  decide +kernel

theorem liXFacts_shard6 : ∀ i : Fin 32, liXFacts ⟨32 * 6 + i.val, by omega⟩ := by
  decide +kernel

theorem liXFacts_shard7 : ∀ i : Fin 32, liXFacts ⟨32 * 7 + i.val, by omega⟩ := by
  decide +kernel

theorem liXFacts_shard8 : ∀ i : Fin 32, liXFacts ⟨32 * 8 + i.val, by omega⟩ := by
  decide +kernel

theorem liXFacts_shard9 : ∀ i : Fin 32, liXFacts ⟨32 * 9 + i.val, by omega⟩ := by
  decide +kernel

theorem liXFacts_shard10 : ∀ i : Fin 32, liXFacts ⟨32 * 10 + i.val, by omega⟩ := by
  decide +kernel

theorem liXFacts_shard11 : ∀ i : Fin 32, liXFacts ⟨32 * 11 + i.val, by omega⟩ := by
  decide +kernel

theorem liXFacts_shard12 : ∀ i : Fin 32, liXFacts ⟨32 * 12 + i.val, by omega⟩ := by
  decide +kernel

theorem liXFacts_shard13 : ∀ i : Fin 32, liXFacts ⟨32 * 13 + i.val, by omega⟩ := by
  decide +kernel

theorem liXFacts_shard14 : ∀ i : Fin 32, liXFacts ⟨32 * 14 + i.val, by omega⟩ := by
  decide +kernel

theorem liXFacts_shard15 : ∀ i : Fin 32, liXFacts ⟨32 * 15 + i.val, by omega⟩ := by
  decide +kernel

end QC14.RouteA.Select.Router
