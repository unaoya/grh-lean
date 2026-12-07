module

public import MainProof.Data.ThetaLifts
public import MainProof.Data.PoincareMap
public import AutomorphicTheory.ThetaLift.Chains.BlockParabolicLevelLifts
import AutomorphicTheory.ThetaLift.LowerRow.GoodProjectionLifts
public import MainProof.Data.ChosenPlaces
public import MainProof.Data.PrimeLosses
public import MainProof.Data.Defs
public import MainProof.Data.HermitianSpaces
public import MainProof.Data.LevelsAndForms

/-! # Finite right translates of the projected lower lift -/

open AutomorphicForm ClassField CyclotomicTower DiscreteSeries NumberFields ThetaLift UnitaryGroups

@[expose] public section

noncomputable section

namespace AdmissibleData

open LevelPlaces.LevelForm

variable {P : Parameters} (D : AdmissibleData P)

/-- Lifting the translated good projection is the corresponding weighted sum of right translates. -/
lemma lowerChain_goodProjTranslate_apply [Fintype D.chosenGL]
    (s : D.chosenGL) (z : D.PrincipalForm (D.spaceY 0)) (g : Gf D.E (D.Y D.m)) :
    (D.Θ 1 (D.goodProjTranslate s z)) g =
      ∑ u : D.chosenGL, (Nat.card D.chosenGL * D.e₀.coeff u) •
        (D.lowerChain ClassField.TameChar.one z).val
          (g * ThetaLift.liftFirstBlockResidue (T := Fin D.t)
            (D.levelPlaces ClassField.TameChar.one) D.m (u * s)) := by
  change (D.lowerChain ClassField.TameChar.one (D.goodProjTranslate s z).val).val g = _
  let ϑ : ClassField.TameChar D.E (D.M * D.N) := .one
  let ρ := D.principalRep (D.spaceY 0)
  let rightTranslate := ThetaLift.liftFirstBlockResidue (R := RowBasisIndex (D.n 0) D.m)
    (T := Fin D.t) (D.levelPlaces ϑ) D.m
  have h_translate (u : D.chosenGL) (v : D.PrincipalForm (D.spaceY 0)) (a : Gf D.E (D.Y D.m)) :
      (D.lowerChain ϑ (ρ u v)).val a = (D.lowerChain ϑ v).val (a * rightTranslate u) :=
    congrArg (fun f ↦ f.val a) <|
      ThetaLift.algForm_firstBlockLift (R := RowBasisIndex (D.n 0) D.m) (T := Fin D.t)
        (D.levelPlaces ϑ) D.m ρ (lowerChain ϑ)
        (fun x l ↦ chainTamePart ϑ l ((D.levelPlaces ϑ).placeAt x))
        (hasBlockParabolicLiftLaw_lowerChain ϑ) u v
  exact ThetaLift.lift_scaledCentralProjection_translate_apply (ε := D.e₀) (L := D.lowerChainLevelLift ϑ)
    (ρ := ρ) (rightTranslate := rightTranslate) h_translate s z g

end AdmissibleData

end
