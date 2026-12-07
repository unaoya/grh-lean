module

public import MainProof.Data.FirstTriangleLift
public import MainProof.Data.ChosenPlaces
public import KeyTheorems.ChainVolume.ChainDeterminants.GridTriangleModuli
public import MainProof.Data.CriticalPairs
public import MainProof.Data.TriangleLifts
public import MainProof.Data.Defs
public import MainProof.Data.GridPathData
public import MainProof.Data.Sizes.LiftIndices
public import MainProof.Data.Sizes.Ranks

/-!
# Arithmetic data for the standard grid triangles

The quotient pairs at the distances in the grid supply the tame characters
in the square law. The product of two edge characters is the corresponding rank twist.

## Relation to the literature

Source: undetermined.
-/

open AutomorphicForm ClassField CyclotomicTower DiscreteSeries Fintype MatrixAlgebra NumberFields
  Exchange ThetaLift UnitaryGroups Weil WeilData Weil.Exchange

@[expose] public section

open ThetaLift

open Selmer

noncomputable section

namespace AdmissibleData

/-- The quotient character times the twist power is tame at the modulus of
the triangle. The sign flag selects the twist and the depth of the modulus. -/
lemma isTameFor_triangleModulus_quotient {P : Parameters} (D : AdmissibleData P) (z : Bool)
    (dist : D.LiftIndex) (ϑ : MFoldTwist D.E (D.M * D.N) D.m) :
    IsTameFor (triangleModulus z ϑ)
      ((D.quotientPair dist).character * (triangleTwist ϑ z).toAutChar ^ dist.val)⁻¹
      (fun τ ↦ ((D.quotientPair dist).negWeight τ : ℤ))
      ((triangleModulus z ϑ).charOfTamePart
        ((D.quotientPair dist).tamePart * (triangleTwist ϑ z).tamePart ^ dist.val))⁻¹ := by
  exact ClassField.CriticalPair.isTameFor_inv_mul_pow (D.quotientPair dist)
    (fun w ↦ D.chiMLocal_zpow_ne_one_iff_isChosen (dist.val : ℤ)
      (by grind [dist.2]) (by grind [dist.2]) w)
    (D.levelPlaces (triangleTwist ϑ z).toTameChar) D.range_chosenPlace
    (D.triangleExponent z) dist (triangleTwist ϑ z) Subtype.range_coe

/-- The characters of the horizontal and left edges of a grid square multiply
to the rank twist by the quotient character at distance `n + 1`. -/
lemma gridSquare_character_product {P : Parameters} (D : AdmissibleData P) (z : Bool)
    (i n : ℕ) (hn : n + 1 ≤ D.m) (ϑ : MFoldTwist D.E (D.M * D.N) D.m)
    (p q J : Type) [Fintype p] [Fintype q] [Fintype J]
    (h_rank : card p + card q = card J) (h_even : Even (card J)) :
    D.gridChar ϑ (!z) (n + i + 1) p * D.leftPairChar z ϑ i q =
      rankTwist ((D.quotientPair ⟨n + 1, n.succ_pos, hn⟩).character *
        (triangleTwist ϑ z).toAutChar ^ (n + 1)) J := by
  have h_mul := ThetaLift.gridLiftChar_mul_oppositeChar_eq_rankTwist
    D.chiZero D.chiM D.gap ϑ.toTwist.toTameChar (!z) i n p q J h_rank h_even
  have h_twist : (bif !z then ϑ.toTwist.toTameChar.toAutChar else 1) =
      (triangleTwist ϑ z).toAutChar := by cases z <;> rfl
  rw [h_twist] at h_mul
  simpa only [leftPairChar, oppositeChar_eq, gridChar,
    ThetaLift.gridLiftChar, AdmissibleData.liftChar, Nat.zero_add] using! h_mul


end AdmissibleData

end
