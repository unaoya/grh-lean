module

public import New.LowerBound.AuxiliaryForms.DeepLevelRestriction
public import AutomorphicTheory.AutomorphicForm.Adelic.TraceFormula.StationaryRestrictionPoint
public import NumberTheory.NumberFields.General.NumberTheory.CMEmbeddingNorms
public import Representations.DiscreteSeries.YoungDiagram.General.RowBasis

/-!
# Reindexed stationary restriction points

The signs of the larger group transport the archimedean stationary point used in the deep-level
restriction criterion.
-/

open DiscreteSeries NumberField NumberFields

@[expose] public section

namespace UnitaryGroups

/-- The archimedean point of a stationary restriction, in the signs of the larger group.
The name `New.Data.gridRestrictionPoint` denoted this point at the origin of the grid. -/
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

namespace Space

open Analysis AutomorphicForm Fintype UnitaryGroups.Weil

/-- At the stationary point, the local pairing bounds imply that a form orthogonal
to all deep principal-level Petersson restrictions vanishes. -/
theorem eq_zero_of_stationary_petersson_restrictions
    {E n X : Type} [Field E] [CMType E] [HasPrimitiveRoot5040 E]
    [Fintype n] [DecidableEq n] [Nonempty n] [Fintype X]
    {M conductor A L depth : ℕ} [NeZero M] [NeZero conductor]
    {a : RingOfIntegers E} [Fact (a ≠ 0)] {β : ℝ}
    {s : n → ℤˣ} {t : n ⊕ Unit → ℤˣ} {V : Space E n s}
    {K : Subgroup (Gf E n)}
    {l : InfinitePlace E → HCParam s}
    {l' : InfinitePlace E → HCParam (Sum.elim s (1 : Unit → ℤˣ))}
    {B : InfinitePlace E → ℝ} {e : X ⊕ Fin depth ≃ n}
    {e' : X ⊕ Fin (depth + 1) ≃ n ⊕ Unit}
    (h_signs : Sum.elim s (1 : Unit → ℤˣ) = t)
    (h_even : Even depth)
    (h_steep : ∀ w, IsSteep (l w) (B w) e)
    (h_steep' : ∀ w, IsSteep (-(l' w)) (B w) e')
    (hB : ∀ w, 1 ≤ B w)
    {gap : ℕ} (hl : ∀ w, (l w).HasLargeGap gap)
    (hl' : ∀ w, (l' w).HasLargeGap gap)
    (h_lower_gap : ∀ w, (l w).HasLargeGap (4 * A))
    (h_upper_gap : ∀ w, (toHCParam t (l' w)).HasLargeGap (2 * A))
    (hL : ∀ w i, |l w i| ≤ L) (hL' : ∀ w i, |l' w i| ≤ L)
    (hβ : 10 ^ 12 ≤ β)
    (h_rank_entry : card (n ⊕ Unit) + card n + L ≤ β)
    (h_weight : ∀ w, card (n ⊕ Unit) ^ 4 * (6 * B w) ^ (2 * depth + 2) ≤ β)
    (h_log : 10 ^ 30 * ((card (n ⊕ Unit) + card n) ^ 2 * β.log) ^ 3 ≤ gap)
    (h_rank : 8 * (card n + 1) ^ 2 < A)
    (h_exponent : 20 * (card (n ⊕ Unit) + card n) ^ 2 < A)
    (h_dim : 2 * card (InfinitePlace E) * (card n + 1) + 2 ≤ A)
    (h_cusp : M * cuspConst E n conductor ^ 2 ≤ β)
    (h_polynomial : 2000 * (card n + L + 1) ^ 6 ≤ β)
    (h_places : card (InfinitePlace E) ≤ β)
    (h_generator : ∀ w : InfinitePlace E,
      (β ^ (20 * A * (card (InfinitePlace E) + 1))) ^ (3 * card n + 2) ≤ ‖Φ w (a : E)‖)
    (h_shallow : principalLevel n (M : RingOfIntegers E) ≤ K)
    (h_deep : principalLevel n a ≤ K)
    (h_different : (conductor : RingOfIntegers E) ∈ differentIdeal ℤ (RingOfIntegers E)) :
    let g := reindexedStationaryRestrictionPoint h_signs h_even h_steep h_steep' hB hl
    ∀ y ∈ levelSpace (V.formRep (typeKernel l s)) K,
      (∀ φ ∈ levelSpace
          (((V.sum (signedSpace E 1)).reindex (.refl (n ⊕ Unit)) h_signs).formRep
            (typeKernel (fun w ↦ toHCParam t (l' w)) t))
          (principalLevel (n ⊕ Unit) a),
        V.petersson y
          (fun x : G E s ↦ φ (G.reindex (.refl (n ⊕ Unit)) h_signs (.sum (x, 1)) * (g, 1))) = 0) →
      y.val = 0 := by
  cases h_signs
  have h_sizes : HasDeepLevelSizes E n M conductor a A L
      (20 * (card (n ⊕ Unit) + card n) ^ 2) β (β ^ (20 * A * (card (InfinitePlace E) + 1))) :=
    ⟨h_rank, h_exponent, h_dim, h_cusp, h_polynomial, h_places, le_rfl, h_generator⟩
  exact eq_zero_of_deepLevel_petersson_restrictions (h_signs := rfl) h_lower_gap h_upper_gap
    hL h_sizes h_shallow h_deep h_different (stationaryRestrictionPoint h_even h_steep h_steep' hB hl)
    (stationaryRestrictionPoint_spec h_even h_steep h_steep' hB hl hl' hL hL' hβ h_rank_entry h_weight h_log)

end Space

end UnitaryGroups
