module

public import Representations.DiscreteSeries.YoungDiagram.General.RegularParameters.WeightsOfRegularParameters
public import AutomorphicTheory.AutomorphicForm.General.TraceTupleIdempotent
public import Foundations.LinearAlgebra.TraceEigenspaceProjection
public import AutomorphicTheory.AutomorphicForm.General.ChosenPlaceLevel
public import AutomorphicTheory.AutomorphicForm.General.SphericalHeckeAction
public import AutomorphicTheory.AutomorphicForm.General.SphericalHeckeAtSplitPlace
public import MainProof.Data.PrincipalForms
public import AutomorphicTheory.AutomorphicForm.FormSpaces.PrincipalHeckeActions
public import AutomorphicTheory.AutomorphicForm.Adelic.TraceFormula.LevelAlgebra
public import NumberTheory.ClassField.NumberTheory.Twists.TameTwists
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelM.ChosenIdeles
public import NumberTheory.NumberFields.Adelic.Adeles.Modulus
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelM.ChosenPlaceIdeal
public import MainProof.Data.ChosenResidueGroupOrders
public import AutomorphicTheory.ThetaLift.Kernels.ArithmeticScaleBounds
public import MainProof.Data.Size
public import AutomorphicTheory.ThetaLift.Kernels.JetRowCosts
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelM.ChosenPlaceFamily
public import New.NumberTheory.Levels.LevelM.ChosenPlaces
public import MainProof.Data.TargetParameter
public import MainProof.Data.TwistLevelPlaces
public import New.AutomorphicForm.Spaces.GradedLiftSpaces
public import AutomorphicTheory.ThetaLift.Weil.Seesaw
public import MainProof.Data.RowIndices
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelN.Residues
public import MainProof.Data.LiftRanks
public import MainProof.Data.SourceLevel
public import MainProof.Data.SourceFormSpace
public import GaloisRepresentations.Selmer.GaloisRep.LocalGlobal.HeckeBaseChange
public import AutomorphicTheory.Weil.TameAndSplittingCharacters.TameModulus
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelN.ScalarFinAtPlace
public import Representations.SchurModule.GLn.Branching.IntegralMap
public import AutomorphicTheory.Weil.DualPair.LevelModulus
public import MainProof.Data.ChosenLevel
public import New.Setting.Sizes.ResidueCharacterOrder
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelN.SplitPrimeValuations
public import NumberTheory.CyclotomicTower.NumberTheory.Field.SplitPrimePlaces
public import Foundations.LinearAlgebra.General.LinearAlgebra.BlockEmbeddings
public import GaloisRepresentations.Existence.Shimura.HeckeTower.HeckeData
public import AutomorphicTheory.ThetaLift.Weil.CompactLift.ThetaKernelDefs
public import New.Setting.Sizes.ScaleAndTowerBounds
public import Representations.FiniteGL.Shintani.LabelCharacters
public import AutomorphicTheory.Weil.TameAndSplittingCharacters.SplitTameCharacters
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelN.MatrixReduction
public import Foundations.LinearAlgebra.General.LinearAlgebra.TensorChains
public import Representations.SchurModule.YoungDiagram.Weights.Weights
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelN.SquarefreeIdeles
public import AutomorphicTheory.AutomorphicForm.Spaces.GradedLattices
public import Representations.UnitaryGroups.Weil.Periods.Grading
public import AutomorphicTheory.AutomorphicForm.Adelic.AutomorphicForms.PAdicGauge
public import Foundations.LinearAlgebra.Adelic.Unitary.NegativeSignCounts
public import NumberTheory.ClassField.HeckeCharacter.AlgebraicValues
public import AutomorphicTheory.Weil.DualPair.WeilAction
public import New.LowerBound.SpanningAuxiliaryForms.Parameters
public import AutomorphicTheory.AutomorphicForm.FormSpaces.HeckeEigensystems
public import AutomorphicTheory.AutomorphicForm.FormSpaces.GoodFormMultiplicities
public import AutomorphicTheory.AutomorphicForm.Adelic.AutomorphicForms.HeckeEigenforms
public import KeyTheorems.PoincareMap.SiegelWeil.Mass
public import KeyTheorems.PoincareMap.SiegelWeil.PrincipalLevelDimension
public import AutomorphicTheory.AutomorphicForm.Adelic.TraceFormula.CuspidalComparison
public import AutomorphicTheory.AutomorphicForm.Adelic.TraceFormula.CuspidalType
public import AutomorphicTheory.ThetaLift.SingleLifts.LiftHeckePolynomials
public import KeyTheorems.PoincareMap.BesselPoincare.NearIsometry
public import KeyTheorems.PoincareMap.BesselPoincare.Map
public import MainProof.Data.BesselFillingBounds
public import MainProof.Data.PoincareMap
public import AutomorphicTheory.ThetaLift.SingleLifts.ParamWOrdering
public import KeyTheorems.PoincareMap.SecondMoment

/-!
# Target dimension and the second moment of Poincaré translates

The principal-level dimension bound cancels the mass and degree in the second moment.
-/

open New Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section

open Exchange

open PoincareMap

namespace PoincareMap.BesselSeriesData

open Finset Fintype

/-- The target dimension bound cancels the formal degree and unitary mass
in the second moment of the scaled Poincaré map. -/
theorem rank_mul_secondMoment_le_of_card_mul_degree_mass
    {E : Type} [Field E] [CMType E] {shape : Shape} (S : BesselSeriesData E shape)
    {Γ T : Type} [Group Γ] [Fintype Γ]
    [NormedAddCommGroup T] [InnerProductSpace ℂ T] [FiniteDimensional ℂ T]
    (ρ : Representation ℂ Γ T)
    (L : EuclideanSpace ℂ (S.Classes × S.BesselCoord) →ₗ[ℂ] T) {rank : ℕ}
    (h_rank : (rank : ℝ) ≤ card Γ * S.besselDegree * mass E shape.r)
    (h_moment : ∑ s : Γ, hilbertSchmidtNorm (L.adjoint ∘ₗ ρ s ∘ₗ L) ^ 2 ≤
      secondMomentFactor S.b * S.mainSecondMoment)
    {ε : ℝ} (hε : secondMomentFactor S.b - 1 ≤ ε) :
    rank * ∑ s : Γ, hilbertSchmidtNorm (L.adjoint ∘ₗ ρ s ∘ₗ L) ^ 2 ≤
      card Γ * ((1 + ε) * Module.finrank ℂ (EuclideanSpace ℂ (S.Classes × S.BesselCoord)) ^ 2) := by
  rw [finrank_source_eq_sourceDim]
  have h_deg : 0 < S.besselDegree := S.besselDegree_pos
  have h_mass : 0 < mass E shape.r := mass_pos E shape.r
  calc _ ≤ (card Γ * S.besselDegree * mass E shape.r) *
        (secondMomentFactor S.b * S.mainSecondMoment) :=
      mul_le_mul h_rank h_moment (by positivity) (by positivity)
    _ = card Γ * (secondMomentFactor S.b * S.sourceDim ^ 2) := by
      rw [mainSecondMoment]
      field
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (by linarith only [hε]) (by positivity)) (Nat.cast_nonneg _)

/-- Reindexing the chosen-place residue group along an isomorphism preserves the
Hilbert–Schmidt second moment. The amplitude-block estimate applies to the
pullback of the representation. -/
theorem sum_hilbertSchmidtNorm_sq_le_of_residueGroupEquiv
    {E : Type} [Field E] [CMType E] [WeilData E] {shape : Shape}
    (S : BesselSeriesData E shape) [S.HasLevelAndSizeBounds]
    {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    {Γ : Type} [Group Γ] [fintypeResidue : Fintype Γ] (e : S.ResidueGL ≃* Γ)
    (ρ : Representation ℂ Γ V)
    (L : EuclideanSpace ℂ (S.Classes × S.BesselCoord) →ₗ[ℂ] V)
    (h_blocks : S.HasAmplitudeBlocks (.comp ρ e.toMonoidHom) L)
    (h_bounds : S.HasBesselLocalBounds)
    (h_unitary : ∀ s (x y : V), inner ℂ (ρ s x) (ρ s y) = inner ℂ x y) :
    ∑ s : Γ, hilbertSchmidtNorm (L.adjoint ∘ₗ ρ s ∘ₗ L) ^ 2 ≤
      secondMomentFactor S.b * S.mainSecondMoment := by
  refine le_of_eq_of_le (Eq.symm ?_)
    (h_blocks.sum_hilbertSchmidtNorm_sq_le h_bounds (fun s x y ↦ h_unitary (e s) x y))
  exact Finset.sum_equiv e.toEquiv (by simp) (fun _ _ ↦ rfl)

end PoincareMap.BesselSeriesData

namespace New.Data

variable {P : Parameters} (D : Data P)

section TargetDimension

/-- The product of the formal degrees of the standard weight equals the
degree of the discrete-series Bessel filling. -/
theorem prod_formalDegree_paramW_eq_filling_besselDegree :
    ∏ v, (toHCParam 1 (D.paramW v)).formalDegree = D.filling.besselDegree := by
  have h_wt := Exchange.weightsOfRegularParameter_spec D.hasGap_signsY_paramW
  simp [BesselSeriesData.besselDegree, (D.filling_fits.isDiscreteSeriesBessel _).deg_eq,
    Orbital.harish_chandra_degree_and_orbital, h_wt.hasGap]

end TargetDimension

end New.Data
