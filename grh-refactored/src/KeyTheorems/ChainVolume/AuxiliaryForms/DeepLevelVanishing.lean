module

public import AutomorphicTheory.AutomorphicForm.Adelic.TraceFormula.StationaryRestrictionPoint

/-!
# Reindexed stationary restriction points

The signs of the larger group transport the archimedean stationary point used in the deep-level
restriction criterion.
-/

open DiscreteSeries NumberField NumberFields

@[expose] public section


open Exchange


namespace UnitaryGroups

/-- `reindexedStationaryRestrictionPoint h_signs … = h_signs ▸ stationaryRestrictionPoint …`
transports the restriction point to the signs of the larger group. -/
noncomputable def reindexedStationaryRestrictionPoint {E n X : Type} [Field E] [CMType E]
    [Fintype n] [DecidableEq n] [Nonempty n] [Fintype X] {s : n → ℤˣ}
    {t : n ⊕ Unit → ℤˣ} {l : InfinitePlace E → HCParam s}
    {l' : InfinitePlace E → HCParam (Sum.elim s (1 : Unit → ℤˣ))}
    {B : InfinitePlace E → ℝ} {M h : ℕ} {e : X ⊕ Fin M ≃ n}
    {e' : X ⊕ Fin (M + 1) ≃ n ⊕ Unit} (h_signs : Sum.elim s (1 : Unit → ℤˣ) = t)
    (hM : Even M) (h_steep : ∀ w, IsSteep (l w) (B w) e)
    (h_steep' : ∀ w, IsSteep (-(l' w)) (B w) e')
    (hB : ∀ w, 1 ≤ B w) (hl : ∀ w, (l w).HasLargeGap h) : GInf E t :=
  h_signs ▸ stationaryRestrictionPoint hM h_steep h_steep' hB hl

end UnitaryGroups
