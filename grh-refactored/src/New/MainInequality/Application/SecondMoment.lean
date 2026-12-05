module

public import Representations.DiscreteSeries.YoungDiagram.General.RegularParameters.WeightsOfRegularParameters
public import New.AutomorphicForm.FormSpaces.GoodFormMultiplicities
public import New.AutomorphicForm.FormSpaces.PrincipalLevelDimension
public import AutomorphicTheory.AutomorphicForm.Adelic.TraceFormula.CuspidalComparison
public import AutomorphicTheory.AutomorphicForm.Adelic.TraceFormula.CuspidalType
public import New.ThetaLift.SingleLifts.LiftHeckePolynomials
public import New.BesselPoincare.NearIsometry
public import New.ThetaLift.SingleLifts.ParamWOrdering
public import KeyTheorems.PoincareMap.SecondMoment

/-!
# Target dimension and the second moment of Poincaré translates

The principal-level dimension bound cancels the mass and degree in the second moment.
-/

open New Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section

open Exchange

open PoincareMap

namespace New.Data

variable {P : Parameters} (D : Data P)

section TargetDimension

/-- The dimension of the good forms on `Y₀` is at most the order of `D.chosenGL` times
the formal degree product `D.filling.besselDegree` and the mass `mass D.E D.r`. -/
theorem targetDim_le_card_mul_besselDegree_mul_mass :
    D.targetDim ≤ Nat.card D.chosenGL * D.filling.besselDegree * mass D.E D.r := by
  -- The target has the dimension of the good forms on `D.spaceW D.m`, which are among the forms
  -- of principal level there.
  have h_wt := Exchange.weightsOfRegularParameter_spec D.hasGap_signsY_paramW
  -- both degrees are given by Weyl's dimension formula
  have h_deg : ∏ v, (toHCParam 1 (D.paramW v)).formalDegree = D.filling.besselDegree := by
    simp [BesselSeriesData.besselDegree, (D.filling_fits.isDiscreteSeriesBessel _).deg_eq,
      Orbital.harish_chandra_degree_and_orbital, h_wt.hasGap]
  calc (D.targetDim : ℝ)
      = Module.finrank ℂ (D.GoodForm (D.spaceW D.m)) :=
        mod_cast D.targetDim_eq_finrank_goodForm_spaceW ⟨D.m, D.nat_le_of_hasLogBound, le_rfl⟩
    _ ≤ Module.finrank ℂ (D.PrincipalForm (D.spaceW D.m)) := mod_cast Submodule.finrank_le _
    _ = Nat.card D.chosenGL * D.filling.besselDegree * mass D.E D.r := by
      rw [D.finrank_principalForm_spaceW, h_deg, mul_right_comm]

end TargetDimension

section Spreading

open Module Submodule Filling BesselSeriesData Fintype

/-- **Second moment.** For the scaled Poincaré map `P = D.filling_fits.scaledPoincare`, the sum over `s` in
`Ḡ = D.chosenGL` of the squared Hilbert–Schmidt norm `hilbertSchmidtNorm` of `P* s P` is at most
`secondMomentFactor b` times `D.filling.mainSecondMoment = D_X² / (deg · mass_r)`, where `D_X` is
the dimension of the source. -/
theorem sum_hilbertSchmidtNorm_scaledPoincare_sq_le [Fintype D.chosenGL] :
    let L : _ →ₗ[ℂ] D.PrincipalForm (D.spaceY 0) := D.filling_fits.scaledPoincare
    ∑ s : D.chosenGL,
      hilbertSchmidtNorm (L.adjoint ∘ₗ D.principalRep (D.spaceY 0) s ∘ₗ L) ^ 2 ≤
      secondMomentFactor D.b * D.filling.mainSecondMoment := by
  intro L
  -- The bound holds for the group with the chosen places sorted by primes; uncurry the index.
  have h_blocks : D.filling.HasAmplitudeBlocks
      (D.filling.levelRepresentation (D.principalRep (D.spaceY 0))) L :=
    D.filling_fits.hasAmplitudeBlocks_scaledPoincare
  refine le_of_eq_of_le (Eq.symm ?_)
    (h_blocks.sum_hilbertSchmidtNorm_sq_le
      D.filling_hasBesselLocalBounds (fun s x y ↦ Space.inner_formRep ..))
  let e : D.filling.ResidueGL ≃* D.chosenGL := D.filling.residueGLMulEquivChosenGL
  refine Finset.sum_equiv e.toEquiv (by simp) fun s _ ↦ ?_
  exact congrArg
    (fun T : D.PrincipalForm (D.spaceY 0) →ₗ[ℂ] D.PrincipalForm (D.spaceY 0) ↦
      hilbertSchmidtNorm (L.adjoint ∘ₗ T ∘ₗ L) ^ 2)
    (D.filling.levelRepresentation_apply (D.principalRep (D.spaceY 0)) s)

/-- The second moment with the bound for the dimension of the target: `D.targetDim` times the sum
over `s` in `D.chosenGL` of `‖L* s L‖²` is at most
`#D.chosenGL secondMomentFactor D.b D.filling.sourceDim²`. Here `L = D.filling_fits.scaledPoincare` is the Poincaré
map times `D.filling.poincareScale`, and `L*` is its adjoint. `‖·‖` is the Hilbert–Schmidt norm, `D.b` is
the scale `b` of the data, and `D.filling.sourceDim` is the dimension of the source. -/
lemma targetDim_mul_sum_hilbertSchmidtNorm_sq_le [Fintype D.chosenGL] :
    let L : _ →ₗ[ℂ] D.PrincipalForm (D.spaceY 0) := D.filling_fits.scaledPoincare
    D.targetDim * ∑ s : D.chosenGL,
      hilbertSchmidtNorm (L.adjoint ∘ₗ D.principalRep (D.spaceY 0) s ∘ₗ L) ^ 2 ≤
      card D.chosenGL * (secondMomentFactor D.b * D.filling.sourceDim ^ 2) := by
  intro L
  -- The factor `deg · mass_r` in the bound for the dimension cancels the denominator of
  -- `mainSecondMoment = D_X² / (deg · mass_r)`.
  have h_deg : 0 < D.filling.besselDegree := D.filling.besselDegree_pos
  have h_mass : 0 < mass D.E D.r := mass_pos D.E D.r
  calc _ ≤ (Nat.card D.chosenGL * D.filling.besselDegree * mass D.E D.r) *
        (secondMomentFactor D.b * D.filling.mainSecondMoment) :=
      mul_le_mul D.targetDim_le_card_mul_besselDegree_mul_mass
        D.sum_hilbertSchmidtNorm_scaledPoincare_sq_le (by positivity) (by positivity)
    _ = _ := by
      rw [mainSecondMoment, Shape.r, card_rowIndex, Nat.card_eq_fintype_card]
      field

end Spreading

end New.Data
