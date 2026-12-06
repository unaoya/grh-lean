module

public import AutomorphicTheory.ThetaLift.DescentPair.Basic
public import Representations.DiscreteSeries.HarishChandra.SignedBasisNumber
public import Representations.SchurModule.YoungDiagram.Weights.WeightColumns

/-!
# Descent pairs from signed spaces with an added block

## Relation to the literature

Source: undetermined.
-/

open AutomorphicForm ClassField NumberFields SchurModule UnitaryGroups Weil

@[expose] public section


open Exchange

noncomputable section

namespace ThetaLift.DescentPair

open Fintype NumberField

/-- The pair with source `signedSpace E signs` and target indexed by `ι ⊕ Fin t`.
The two sets of column counts use the cuts `t / 2 - liftWeight τ` and
`-liftWeight τ - t / 2` in the supplied parameter. -/
abbrev ofSignedSpaceWithBlock {E ι : Type} [Field E] [CMType E] [WeilData E]
    [Fintype ι] [DecidableEq ι] {r t : ℕ} (places : LevelPlaces E) (signs : ι → ℤˣ)
    (number : ι ≃ Fin r) (param : InfinitePlace E → ℕ → ℤ) (χ : AutChar E)
    (liftWeight : InfinitePlace E → ℤ) {tamePart : ∀ w : FinPlace E, MulChar (ResField w) ℂ}
    (h_weight : χ.HasWeight (fun τ ↦ -liftWeight τ) tamePart)
    (h_unramified : ∀ w ∉ places.places, tamePart w = 1) (ht : 0 < t) :
    DescentPair E ι (ι ⊕ Fin t) where
  toLevelPlaces := places
  signs := signs
  W := signedSpace E signs
  incl := Function.Embedding.inl
  numbering := DiscreteSeries.signedBasisNumber signs number
  colsPlus τ := positiveColumnCounts (param τ) ((t : ℤ) / 2 - liftWeight τ)
  colsMinus τ := negativeColumnCounts (param τ) (-liftWeight τ - (t : ℤ) / 2) r
  u1Char := χ
  weight τ := -liftWeight τ
  tamePart := tamePart
  hasWeight := h_weight
  tame_eq_one := h_unramified
  rank_lt := by simp [ht]

end ThetaLift.DescentPair

end
