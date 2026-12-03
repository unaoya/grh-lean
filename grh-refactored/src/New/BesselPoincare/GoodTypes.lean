module

public import New.BesselPoincare.AmplitudeBlocks
public import KeyTheorems.PoincareMap.AmplitudeBlocks.GoodTypes

/-!
# Good types on the two residue groups

The product of the central idempotents for the allowed tuples acts by
the good projection. The coefficient at the identity measures the share
discarded by each idempotent.
-/

open New Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section

open PoincareMap

open FiniteGL

namespace New.Data

open Module Submodule Filling BesselSeriesData Fintype

variable {P : Parameters} (D : Data P)

/-- The tensor product of the two idempotents `D.filling.goodIdempotentAbove (P.q₂ D.towerExp) i` acts through
the reindexed principal-level representation as the projector `D.e₀` onto the good forms. -/
lemma levelRepresentation_goodIdempotentAbove_eq :
    (D.filling.levelRepresentation (D.principalRep (D.spaceY 0))).asAlgebraHom (piTensorElem (D.filling.goodIdempotentAbove (P.q₂ D.towerExp))) =
      (D.principalRep (D.spaceY 0)).asAlgebraHom D.e₀ := by
  classical
  have : Fintype D.chosenGL := .ofFinite D.chosenGL
  let e : D.filling.ResidueGL ≃* D.chosenGL := D.filling.residueGLMulEquivChosenGL
  have h_coeff (s : D.filling.ResidueGL) :
      (piTensorElem (D.filling.goodIdempotentAbove (P.q₂ D.towerExp))).coeff s = D.e₀.coeff (e s) := by
    have h_uncurry : e s = Sigma.uncurry s :=
      funext fun w ↦ D.filling.residueGLMulEquivChosenGL_apply s w.1 w.2
    have h_e₀ (x : D.chosenGL) :
        D.e₀.coeff x = ∑ c ∈ D.goodTupleFamilies, (tupleIdem D.RowIndex c).coeff x := by
      rw [e₀, MonoidAlgebra.coeff_sum]
      exact map_sum (Finsupp.applyAddHom x) _ _
    rw [h_e₀, h_uncurry]
    simp [-Fin.prod_univ_two, goodIdempotentAbove, goodTupleFamilies, tupleIdem, Finset.prod_univ_sum,
      Finset.sum_apply', piTensorElem, groupAlgElem, Fintype.prod_sigma, Sigma.uncurry]
    rfl
  simp_rw [asAlgebraHom_eq_sum]
  refine Fintype.sum_equiv e.toEquiv _ _ fun s ↦ ?_
  rw [h_coeff]
  rfl

end New.Data
