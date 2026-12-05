module

public import New.ThetaLift.LowerRow.RowChainLift
public import New.AutomorphicForm.PoincareMap
public import New.AutomorphicForm.FormSpaces.GoodProjection
public import New.UpperBound.Seesaw.SeesawIdentity

/-!
# The projected Poincaré map

The seesaw constant scales the Poincaré map before projecting its translates to the good part.
-/

open New Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section

noncomputable section

/-- Multiplying the inclusion of a submodule by a unit does not change its image
under a linear map. -/
lemma _root_.LinearMap.range_comp_units_smul_subtype
    {R V W : Type*} [Field R] [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
    (f : V →ₗ[R] W) (S : Submodule R V) (c : Rˣ) :
    (f ∘ₗ ((c : R) • S.subtype)).range = S.map f := by
  simp [LinearMap.range_comp, LinearMap.range_smul]

namespace New.Data

open Submodule Module Real Finset LevelPlaces.LevelForm Parameters

variable {P : Parameters} (D : Data P)

variable (scale : ℂˣ) in
/-- The inclusion of the ramified source forms, multiplied by the inverse of `scale`. -/
def scaledInclusion : D.RamifiedSourceForm →ₗ[ℂ] D.SourceForm :=
  (scale⁻¹ : ℂˣ).val • D.RamifiedSourceForm.subtype

variable (g₀ : GInf D.E (D.signsY 0))
  (t₀ : (WeylIndex (D.X 0) (columnCountsAt D.k D.t D.gap (D.liftWeight 1) (firstRowExcessAt D.aPlaces D.a)) → ℂ) →ₗ[ℂ] ℂ) (scale : ℂˣ)

/-- Apply the Poincaré map at the real point `g₀` with the coefficient `t₀` to a ramified source
form divided by `scale`. Then project its translate by `s` onto the good forms and multiply by
the order of the chosen residue group. The former name `projectedPoincare` used the point and
coefficient supplied by the Bessel system. -/
def projectedPoincareAt (s : D.chosenGL) : D.RamifiedSourceForm →ₗ[ℂ] D.TargetForm := by
  classical
  let action : Representation ℂ D.chosenGL (D.PrincipalForm (D.spaceY 0)) :=
    levelRep ((D.spaceY 0).formRep (typeKernel D.paramW (D.signsY 0))) 1
      (MonoidHom.id D.chosenGL) (by simp)
  let idempotent : MonoidAlgebra ℂ D.chosenGL :=
    ∑ c ∈ D.goodTupleFamilies, FiniteGL.tupleIdem D.RowIndex c
  let projection : D.PrincipalForm (D.spaceY 0) →ₗ[ℂ] D.TargetForm :=
    (action.asAlgebraHom idempotent).rangeRestrict
  let period := (D.gradingY 0).besselPeriodOn (odd_two_mul_add_one D.ϱ)
    D.SourceForm (D.PrincipalForm (D.spaceY 0)) g₀ t₀
  exact (((Nat.card D.chosenGL : ℂ) • (projection ∘ₗ action s)) ∘ₗ rieszMap period) ∘ₗ
    D.scaledInclusion scale

/-- Evaluate the projected map at a ramified source form using the scaled inclusion. -/
lemma projectedPoincareAt_apply (s : D.chosenGL) (φ : D.RamifiedSourceForm) :
    D.projectedPoincareAt g₀ t₀ scale s φ =
      D.goodProjTranslate s (D.poincareAt g₀ t₀ (D.scaledInclusion scale φ)) := rfl

/-- The nonzero seesaw scale preserves the image of the ramified source subspace. -/
lemma range_projectedPoincareAt (s : D.chosenGL) :
    (D.projectedPoincareAt g₀ t₀ scale s).range =
      D.RamifiedSourceForm.map (D.goodProjTranslate s ∘ₗ D.poincareAt g₀ t₀) := by
  exact LinearMap.range_comp_units_smul_subtype
    (D.goodProjTranslate s ∘ₗ D.poincareAt g₀ t₀) D.RamifiedSourceForm scale⁻¹

end New.Data

end
