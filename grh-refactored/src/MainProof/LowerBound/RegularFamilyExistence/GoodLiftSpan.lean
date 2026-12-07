module

public import MainProof.LowerBound.RegularFamilyExistence.RegularLiftEigenspaces
public import MainProof.LowerBound.RegularFamilyExistence.RegularLiftParameters
public import MainProof.Data.ThetaLifts

public import KeyTheorems.GoodTwists.RegularFamily.ProjectionForLifts
public import AutomorphicTheory.AutomorphicForm.FormSpaces.GoodFormMultiplicities
public import KeyTheorems.GoodTwists.RegularFamily.LevelBounds
public import MainProof.LowerBound.RegularFamilyExistence.StandardLiftSettings
public import MainProof.Data.ChosenPlaces
public import MainProof.Data.Sizes.Field
public import MainProof.Data.Sizes.LogBound
public import MainProof.Data.Sizes.Ranks
public import MainProof.Data.Sizes.Scales
public import MainProof.Data.Defs
public import MainProof.Data.HermitianSpaces
public import MainProof.Data.LevelsAndForms

/-!
# Spanning the space of good lifts at a regular twist

The general spanning theorem is expressed here in terms of the standard good
lift and the eigensystems of the last source space.
-/

open AutomorphicForm ClassField CyclotomicTower DiscreteSeries GoodTwists.Selmer NumberFields
  Submodule ThetaLift UnitaryGroups

@[expose] public section

open GoodTwists

open Selmer

open ThetaLift.Rows

open Rows

namespace AdmissibleData

variable {P : Parameters} (D : AdmissibleData P)

noncomputable section GoodEigenspaces

open Submodule MonoidAlgebra Representation Gf Module ComplexOrder

variable {s s' : D.RowIndex → ℤˣ}
variable (V : Space D.E D.RowIndex s) (V' : Space D.E D.RowIndex s')

/-- Let the parameter `D.paramW` have gap `D.gap` for the signs of `V` and of `V'`. An eigensystem
`q` that does not occur in the good forms of `V'` does not occur in those of `V`. -/
private lemma goodForm_inf_eigenPart_eq_bot_of_eq_bot
    [hs : ∀ v : D.Φ, (toHCParam s (D.paramW v)).HasGap D.gap]
    [hs' : ∀ v : D.Φ, (toHCParam s' (D.paramW v)).HasGap D.gap] {q : FinPlace D.E × ℕ → ℂ}
    (h_bot : D.GoodForm V' ⊓ D.eigenPart V' q = ⊥) : D.GoodForm V ⊓ D.eigenPart V q = ⊥ := by
  classical
  exact (AutomorphicForm.finrank_goodTupleFamilies_inf_iInf_eigenspace_eq_and_eq_bot
    (C := D.ChosenPlace) (B := D.halfGap) (FinPlace.ofAbovePrimeDividing D.piM D.levelPrime)
    D.f_even D.nat_le_of_hasLogBound V V' D.paramW
    (by simpa only [D.card_rowIndex] using (D.nat_le_of_hasLogBound : 500 * D.r ^ 3 ≤ D.halfGap))
    (D.nat_le_of_hasLogBound : gapThreshold D.RowIndex (10 * Fintype.card D.RowIndex ^ 5) ≤ D.gap)
    hs hs' (P.q₂ D.towerExp) (0 : Fin 2) q).2 h_bot

end GoodEigenspaces

/-- The source principal forms in the descent datum are the standard principal forms. -/
private lemma descentPair_principalFormW_eq (ϑ : ClassField.TameChar D.E (D.M * D.N))
    (j : D.LiftIndex) :
    (D.descentPair ϑ j).PrincipalFormW D.paramW = D.PrincipalForm (D.spaceW j) := rfl

/-- Apply the principal-level spanning theorem with the eigensystems compared at the last stage. -/
private theorem goodLift_range_le_span_of_principalStageLift
    (j : D.LiftIndex) (ϑ : ClassField.Twist D.E (D.M * D.N))
    [Module.Finite ℂ ((D.descentPair ϑ j).PrincipalFormW D.paramW)]
    (h_absent : ∀ q : FinPlace D.E × ℕ → ℂ,
      D.GoodForm (D.spaceW D.m) ⊓ D.eigenPart (D.spaceW D.m) q = ⊥ →
        D.GoodForm (D.spaceW j) ⊓ D.eigenPart (D.spaceW j) q = ⊥) :
    (D.goodLift ϑ j).range ≤ span ℂ
      {y ∈ (D.goodLift ϑ j).range |
        (∃ c, y ∈ (typeProjection (D.descentPair ϑ j) c).range ∧
          D.regularLiftLevel.IsLiftSetting D.regularLiftRanks D.chiMLocal (D.descentPair ϑ j) c
            (LevelPlaces.ofFamilyAndFinset (FinPlace.ofAbovePrimeDividing D.piM D.levelPrime)
              ϑ.Q (D.levelPlaces ϑ).apart) ϑ.tamePart ∧
          (typeProjection (D.descentPair ϑ j) c).range ≤ ((D.descentPair ϑ j).groupAlgAction D.e₀).range) ∧
        ∃ q, D.GoodForm (D.spaceW D.m) ⊓ D.eigenPart (D.spaceW D.m) q ≠ ⊥ ∧
          (D.descentPair ϑ j).HasLiftHeckePolynomial y (fun w i ↦ q (w, i))} := by
  let O := D.descentPair ϑ j
  let stagedLift := O.thetaLiftAtPrincipalLevelOnStages D.m j
    (fun hj ↦ D.fitsParams_descentPair ϑ ⟨j, hj⟩)
  have h_lift : stagedLift = O.thetaLiftAtPrincipalLevel (D.fitsParams_descentPair ϑ j) :=
    dite_eq_left j.property
  have h_rep : O.principalSourceRep D.paramW = D.principalRep (D.spaceW j) := rfl
  have h_range : (stagedLift.domRestrict ((O.principalSourceRep D.paramW).asAlgebraHom D.e₀).range).range =
      (D.goodLift ϑ j).range := by
    rw [h_rep]
    rfl
  have h_span := range_thetaLiftAtPrincipalLevel_le_span_hasLiftHeckePolynomial
    (r := D.RowIndex) (level := D.regularLiftLevel) (ranks := D.regularLiftRanks)
    (ω := D.chiMLocal) (θ := ϑ.tamePart)
    (places := LevelPlaces.ofFamilyAndFinset (FinPlace.ofAbovePrimeDividing D.piM D.levelPrime)
      ϑ.Q (D.levelPlaces ϑ).apart)
    (e₀ := D.e₀) (O := O) (chosenDecEq := Classical.decEq _)
    (h_fit := D.fitsParams_descentPair ϑ j)
    (D.GoodForm (D.spaceW D.m)) (D.eigenPart (D.spaceW D.m)) D.goodTupleFamilies rfl
    (fun _ hc ↦ Selmer.isLiftSetting_of_goodTupleFamilies ϑ j hc)
    (fun q hq h_bot ↦ by
      have h_stage := h_absent q h_bot
      apply hq
      apply h_stage)
  dsimp only at h_span
  rw [← h_lift, h_range] at h_span
  with_reducible apply h_span

/-- The range of the standard good lift is spanned by the lifts with one allowed local label
and an eigensystem occurring in the final source space. -/
theorem goodLift_range_le_span_hasLiftHeckePolynomial_of_regularLevel
    (j : D.LiftIndex) (ϑ : ClassField.Twist D.E (D.M * D.N)) :
    (D.goodLift ϑ j).range ≤ span ℂ
      {y ∈ (D.goodLift ϑ j).range |
        (∃ c, y ∈ (typeProjection (D.descentPair ϑ j) c).range ∧
          D.regularLiftLevel.IsLiftSetting D.regularLiftRanks D.chiMLocal (D.descentPair ϑ j) c
            (LevelPlaces.ofFamilyAndFinset (FinPlace.ofAbovePrimeDividing D.piM D.levelPrime)
              ϑ.Q (D.levelPlaces ϑ).apart) ϑ.tamePart ∧
          (typeProjection (D.descentPair ϑ j) c).range ≤ ((D.descentPair ϑ j).groupAlgAction D.e₀).range) ∧
        ∃ q, D.GoodForm (D.spaceW D.m) ⊓ D.eigenPart (D.spaceW D.m) q ≠ ⊥ ∧
          (D.descentPair ϑ j).HasLiftHeckePolynomial y (fun w i ↦ q (w, i))} := by
  let O := D.descentPair ϑ j
  have h_finite : Module.Finite ℂ (D.PrincipalForm (D.spaceW j)) :=
    UnitaryGroups.Space.finite_levelSpace (V := D.spaceW j)
      (D.isCuspKernel_typeKernel_paramW (s := D.signsW j) (hs := D.hasGap_paramW j))
      ⟨D.chosenLevel, isOpen_levelOf⟩
  let _ : Module.Finite ℂ (O.PrincipalFormW D.paramW) := by
    rw [D.descentPair_principalFormW_eq]
    exact h_finite
  apply D.goodLift_range_le_span_of_principalStageLift j ϑ
  exact fun q ↦ D.goodForm_inf_eigenPart_eq_bot_of_eq_bot (D.spaceW j) (D.spaceW D.m) (q := q)

end AdmissibleData
