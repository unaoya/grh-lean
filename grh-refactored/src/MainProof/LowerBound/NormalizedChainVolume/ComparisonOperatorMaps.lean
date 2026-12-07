module

public import MainProof.LowerBound.NormalizedChainVolume.ComparisonGluingData
public import KeyTheorems.ChainVolume.ComparisonOperators.StageGluing
public import KeyTheorems.ChainVolume.ComparisonOperators.GluingData
public import KeyTheorems.ChainVolume.ComparisonOperators.GluingMap
public import MainProof.LowerBound.NormalizedChainVolume.ComparisonData
public import MainProof.LowerBound.NormalizedChainVolume.ExchangeModuli

/-! # Carrier splittings and class product maps for comparison operators -/

@[expose] public section

open AutomorphicForm ClassField CyclotomicTower NumberFields ThetaLift UnitaryGroups Weil
open ThetaLift.Rows _root_.Exchange

namespace AdmissibleData

open AutChar Finset Module Submodule LevelPlaces.LevelForm DescentPair
open scoped ComplexOrder NumberFields.HasFiniteType

variable {P : Parameters} {D : AdmissibleData P}

/-- The carrier splitting for the descent pair at a specified stage and twist. -/
noncomputable abbrev comparisonCarrierSplitting (D : AdmissibleData P) (j : D.LiftIndex)
    (ϑ : ClassField.Twist D.E (D.M * D.N)) :=
  DividedSplitting.ofCarrierIndices (D.descentPair ϑ j) D.basisNumber (fun _ ↦ rfl) j.property.2
    (AdmissibleData.rowRank_add_nine_mul_m_add_one_le_blockLength (D := D))
    (AdmissibleData.hasColumnsBelow_carrierFactors j ϑ)

/-- The class product map formed from a stage's short bases and gluing lattices. -/
noncomputable abbrev gluedClassProductMapAt
    (bases : Exchange.ShortRowBases D.m D.piM) (j : D.LiftIndex) (L : AdmissibleData.GluingLattices j)
    (ϑ : ClassField.Twist D.E (D.M * D.N)) : FormTuple j →ₗ[ℂ] (D.descentPair ϑ j).FormV :=
  (D.comparisonCarrierSplitting j ϑ).classProductMap
    (D.M ^ (D.comparisonCarrierSplitting j ϑ).denominatorExponent : ℂ)
    (fun i ↦ i.1) (AdmissibleData.glueLattice j ϑ L)
    (fun c : Exchange.SecondFactorClasses D.RowIndex D.m D.t D.r D.piM ↦ c.out)
    (AdmissibleData.firstFactor (bases := bases) j ϑ)

end AdmissibleData
