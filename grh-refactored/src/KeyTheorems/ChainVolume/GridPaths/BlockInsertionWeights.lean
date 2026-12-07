module

public import KeyTheorems.ChainVolume.GridPaths.PathData
public import AutomorphicTheory.Weil.YoungDiagram.Grids.Parameters

/-!
# Weights and lifts on upward grid edges

Inserting an up block gives a correspondence of grid parameters and an edge family.

## Relation to the literature

Source: undetermined.
-/

open Analysis AutomorphicForm ClassField DiscreteSeries MatrixAlgebra NumberFields SchurModule ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section


open Exchange

open Rows

noncomputable section

namespace ThetaLift

open NumberField Space Matrix Fintype

/-- The adjacent nodes in the row direction satisfy the correspondence for the
negative grid parameters. -/
lemma paramsCorrespond_grid_insert_up {E A : Type} [Field E] [CMType E] [Fintype A]
    {r k t m halfGap i j : ℕ} (number : A ≃ Fin r) (z : Bool)
    (weight : InfinitePlace E → ℕ)
    (hk : 0 < k) (h_size : k + t + 1 ≤ halfGap) (h_rank : r + 1 = k + m)
    (hr : Odd r) (ht : Odd t) (hi : i + 1 ≤ m) (hj : j ≤ m)
    (h_sep : 500 * (card (GridNodeIndex A t z i j) + card (GridNodeIndex A t z (i + 1) j)) ^ 3 ≤
      2 * halfGap - t - 2) :
    let N b := GridNodeIndex A t z b j
    let sign b := gridSignsAt number k t 0 z b j
    let param b τ := gridParamAt number t 0 z b j
      (targetParameterAt k (weight τ) halfGap) (liftWeightAt (weight τ) halfGap)
    let w b τ := gridWeightAt z (card (N b)) (liftWeightAt (weight τ) halfGap (i + 1))
    ParamsCorrespond (w i) (w (i + 1)) (-param i) (-param (i + 1)) (sign i) (sign (i + 1)) := by
  intro N sign param w τ
  simpa only [Pi.neg_apply] using
    DiscreteSeries.isBlockRule_neg_grid_insert_up (i := i) (j := j) (weight := weight τ)
      number z hk h_size h_rank hr ht hi hj h_sep

open ThetaLift.Exchange in
/-- The row-direction lift along an inserted up block gives an edge family. -/
lemma isEdgeFamily_grid_insert_up {E I A : Type} [Field E] [CMType E] [WeilData E]
    [Fintype A] [DecidableEq A] [Nonempty A]
    {r k t m halfGap i j level : ℕ} (number : A ≃ Fin r) (z : Bool)
    {χ₀ χ : AutChar E} {weight : InfinitePlace E → ℕ}
    {ω : (w : FinPlace E) → MulChar (ResField w) ℂ}
    (h₀ : χ₀.HasWeight (fun τ ↦ -(liftWeightAt (weight τ) halfGap 0 : ℤ)) 1)
    (hχ : χ.HasWeight 0 ω) (ϑ : I → TameChar E level)
    (hk : 0 < k) (h_size : k + t + 1 ≤ halfGap) (h_rank : r + 1 = k + m)
    (hr : Odd r) (ht : Odd t) (hi : i + 1 ≤ m) (hj : j ≤ m)
    (h_sep : 500 * (card (GridNodeIndex A t z i j) + card (GridNodeIndex A t z (i + 1) j)) ^ 3 ≤
      2 * halfGap - t - 2) :
    let N b := GridNodeIndex A t z b j
    let sign b := gridSignsAt number k t 0 z b j
    let param b τ := gridParamAt number t 0 z b j
      (targetParameterAt k (weight τ) halfGap) (liftWeightAt (weight τ) halfGap)
    let w b τ := gridWeightAt z (card (N b)) (liftWeightAt (weight τ) halfGap (i + 1))
    IsEdgeFamily (fun a (J : Type) [Fintype J] ↦ gridLiftChar χ₀ χ (2 * halfGap) (ϑ a) z i (card J))
      (kernelPair (param i) (sign i)) (kernelPair (param (i + 1)) (sign (i + 1))) true
      (jointHarmonic (w i) (w (i + 1)) (-param i) (-param (i + 1)) (sign i) (sign (i + 1))) := by
  intro N sign param w
  let : Nonempty (N i) := nonempty_gridNodeIndex_of_nonempty (inferInstance : Nonempty A) t z i j
  let : Nonempty (N (i + 1)) := nonempty_gridNodeIndex_of_nonempty (inferInstance : Nonempty A) t z (i + 1) j
  refine gridLiftChar_isEdgeFamily (n := N i) (n' := N (i + 1)) (l := param i) (l' := param (i + 1))
    (w := fun τ ↦ liftWeightAt (weight τ) halfGap (i + 1))
    h₀ hχ (2 * halfGap) ϑ z true i ?_ ?_
  · intro τ
    simp only [liftWeightAt, shiftedWeightAt]
    ring
  · exact paramsCorrespond_grid_insert_up number z weight hk h_size h_rank hr ht hi hj h_sep

end ThetaLift

end
