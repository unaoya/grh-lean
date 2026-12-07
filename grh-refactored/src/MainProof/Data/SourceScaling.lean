module

public import MainProof.Data.ChosenPlaces
public import AutomorphicTheory.AutomorphicForm.General.ChosenPlaceLevel
public import AutomorphicTheory.AutomorphicForm.General.CentralTranslation
public import AutomorphicTheory.AutomorphicForm.General.CyclicAverages
public import AutomorphicTheory.AutomorphicForm.General.LocalScalingUnits
public import AutomorphicTheory.AutomorphicForm.Adelic.AutomorphicForms.HeckeEigenforms
public import AutomorphicTheory.ThetaLift.Kernels.ArithmeticScaleBounds
public import NumberTheory.ClassField.NumberTheory.Twists.TameTwists
public import MainProof.Data.Sizes.LevelPrimes
public import AutomorphicTheory.ThetaLift.Kernels.JetRowCosts
public import MainProof.Data.SourceFormSpace
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelN.ScalarFinAtPlace
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelM.ChosenPlaceIdeal
public import AutomorphicTheory.AutomorphicForm.SourceForms.RamificationProjection
public import MainProof.Data.RamificationProjection
public import MainProof.Data.Defs
public import MainProof.Data.PrimeLosses
public import MainProof.Data.Sizes.LiftIndices
public import MainProof.Data.WeightParameters

/-!
## Relation to the literature

Source: undetermined.

# Scaling actions on source forms

The split-prime scaling acts through the central representation on the source
forms. Its order divides the size of the residue-field unit group.
-/

open AutomorphicForm CyclotomicTower NumberFields UnitaryGroups Weil

@[expose] public section

open Selmer

noncomputable section

namespace AdmissibleData

open NumberField Representation Module Valued Subgroup

/-- The scaling generator is integral and has component `1` at every place
other than `w` and its conjugate. -/
lemma isScalingAt_scalingGenerator {P : Parameters} (D : AdmissibleData P) (w : D.piNPlaces) :
    AutomorphicForm.IsScalingAt w.val (D.scalingGenerator w) :=
  divStar_locIdele_mem_Ô_and_eq_one w.val _

/-- On `D.SourceForm` at stage zero, the central action of `scalingGenerator w` has
`(N - 1)`-th power equal to the identity. -/
lemma centralRep_scalingGenerator_pow_eq_one {P : Parameters} (D : AdmissibleData P) (w : D.piNPlaces) :
    D.centralRep (D.scalingGenerator w) ^ (D.N - 1) = 1 := by
  have h_mod := Parameters.modEq_one_of_q₂_sq
    (P := P) (s := D.towerExp) D.N_modEq_one_q₂_sq
  exact AutomorphicForm.algFormCentralRep_divStar_locIdele_pow_eq_one
    (isSplitLevel_placesDividingLevelGenerator h_mod D.piN_mul_star)
    (fun _ hu ↦ Parameters.intValuation_eq_exp_neg_one_of_mul_star_eq_natCast h_mod D.piN_mul_star hu)
    w levelOf_le_stdLevel
    (localUnitOfNatResidueNeZero w.val (D.scalingResidue w) (D.scalingResidue_spec w).2.1)
    (D.scalarFin_scalingGenerator_mem_chosenLevel w)

/-- Since `D.N` is prime, `D.N - 1` is nonzero in the complex numbers. -/
lemma cast_N_sub_one_ne_zero {P : Parameters} (D : AdmissibleData P) : (↑(D.N - 1) : ℂ) ≠ 0 :=
  Nat.cast_ne_zero.2 (Nat.sub_ne_zero_of_lt D.N_prime.one_lt)

end AdmissibleData

end
