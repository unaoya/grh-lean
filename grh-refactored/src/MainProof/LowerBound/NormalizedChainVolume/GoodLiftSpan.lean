module

public import MainProof.Data.ThetaLifts

public import KeyTheorems.GoodTwists.RegularFamily.SelmerHypothesesData
public import KeyTheorems.GoodTwists.RegularFamily.ProjectedHeckeSpan
public import MainProof.Data.Defs
public import MainProof.Data.HermitianSpaces
public import MainProof.Data.LevelsAndForms

/-! # The span of the good lifts in the normalized chain -/

open ClassField CyclotomicTower NumberFields ThetaLift

@[expose] public section

open Selmer

open ThetaLift.Rows

open Rows

namespace AdmissibleData

variable {P : Parameters} {D : AdmissibleData P}

/-- The good-lift range is spanned by forms in the image of the chosen
idempotent that have a Hecke polynomial. -/
theorem goodLift_range_le_span_hasLiftHeckePolynomial
    (j : D.LiftIndex) (ϑ : ClassField.Twist D.E (D.M * D.N)) :
    (D.goodLift ϑ j).range ≤ Submodule.span ℂ
      {y | y ∈ ((D.descentPair ϑ j).groupAlgAction D.e₀).range ∧
        ∃ z : FinPlace D.E → ℕ → ℂ, (D.descentPair ϑ j).HasLiftHeckePolynomial y z} := by
  let _ : Module.Finite ℂ ((D.descentPair ϑ j).PrincipalFormW D.paramW) :=
    inferInstanceAs (Module.Finite ℂ (D.PrincipalForm (D.spaceW j)))
  let O := D.descentPair ϑ j
  have h_span := GoodTwists.Selmer.range_projectedPrincipalLift_le_span_hasLiftHeckePolynomial
    O (_chosenDecEq := Classical.decEq _) (D.fitsParams_descentPair ϑ j) D.e₀
  have h_lift : O.thetaLiftAtPrincipalLevelOnStages D.m j
        (fun hj ↦ D.fitsParams_descentPair ϑ ⟨j, hj⟩) =
      O.thetaLiftAtPrincipalLevel (D.fitsParams_descentPair ϑ j) := dite_eq_left j.property
  rw [← h_lift] at h_span
  exact h_span

end AdmissibleData
