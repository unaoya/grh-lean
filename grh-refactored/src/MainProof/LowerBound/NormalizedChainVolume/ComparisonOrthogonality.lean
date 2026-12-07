module

public import MainProof.LowerBound.NormalizedChainVolume.ComparisonOperatorMaps
public import MainProof.Data.ThetaLifts
public import MainProof.LowerBound.NormalizedChainVolume.ComparisonData
import KeyTheorems.ChainVolume.ComparisonOperators.ClassProductOrthogonality
import MainProof.Data.LevelsAndForms
import MainProof.Data.ChosenPlaces
import MainProof.Data.Sizes.LevelPrimes
import MainProof.LowerBound.NormalizedChainVolume.ExchangeModuli
import MainProof.LowerBound.NormalizedChainVolume.FirstFactorBounds
import AutomorphicTheory.ThetaLift.DescentPair.Gluing.KernelClassPairing
public import MainProof.Data.Defs
public import MainProof.Data.HermitianSpaces
public import MainProof.LowerBound.NormalizedChainVolume.ComparisonGluingData

/-! # Orthogonality of standard comparison maps to false lifts -/

@[expose] public section

open AutomorphicForm ClassField CyclotomicTower NumberFields ThetaLift UnitaryGroups Weil
open ThetaLift.Rows _root_.Exchange

namespace AdmissibleData

open AutChar Finset Module Submodule LevelPlaces.LevelForm DescentPair
open scoped ComplexOrder NumberFields.HasFiniteType

variable {P : Parameters} {D : AdmissibleData P}

open LinearMap Space MeasureTheory

/-- The integral expression for the carrier trace at the untwisted stage. -/
noncomputable def carrierTraceIntegral
    (bases : Exchange.ShortRowBases D.m D.piM) (j : D.LiftIndex)
    (L : AdmissibleData.GluingLattices j)
    (y : D.GoodForm (D.spaceW j)) (ζ : FormTuple j) : ℂ :=
  let I := Exchange.ChoiceIndex D.RowIndex D.m j D.reducedHalfGap D.piM (D.untwistedModulus 2)
  let J := Exchange.SecondFactorClasses D.RowIndex D.m D.t D.r D.piM
  let O (ϑ : ClassField.Twist D.E (D.M * D.N)) := D.descentPair ϑ j
  let V (ϑ : ClassField.Twist D.E (D.M * D.N)) := D.comparisonCarrierSplitting j ϑ
  let glued (ϑ : ClassField.Twist D.E (D.M * D.N)) := AdmissibleData.glueLattice j ϑ L
  let x (q : J) := q.out
  let secondChar : AutChar D.E := WeilData.upsilonU1 ^ (D.m / 2 - j : ℤ)
  let kernel (i : I) (ζ : FormTuple j) (g : G D.E (D.signsW j)) :=
    kernelClassPairing
      (fun g q ↦ (O 1).secondFactorKernel secondChar .inl g (x q))
      (fun q : J ↦ ζ (i, q)) g
  ∑ i : I, (V 1).gluingPeriodFactor ((D.M : ℝ) ^ (V 1).denominatorExponent)
      (glued 1 i) (leftSideSeriesScale j) *
    ∫ g : G D.E (D.signsW j),
      (y : G D.E (D.signsW j) → ℂ) g *
        traceDatumCarrierPeriod (bases := bases) j i g * kernel i ζ g
      ∂(D.spaceW j).quotMeasure

/-- A product map applied to a period with the reference integral is orthogonal
to the false lifts at the specified twist. -/
theorem gluedClassProductMapAt_isOrthogonalToFalseLifts
    (bases : Exchange.ShortRowBases D.m D.piM)
    (j : D.LiftIndex) (L : AdmissibleData.GluingLattices j)
    (ϑ : ClassField.Twist D.E (D.M * D.N))
    (v : D.GoodForm (D.spaceW j)) (period : FormTuple j)
    (h_reference : ∀ ζ : FormTuple j,
      inner ℂ ζ period = carrierTraceIntegral bases j L v ζ) :
    (D.descentPair ϑ j).IsOrthogonalToFalseLifts D.e₀ (D.goodLift ϑ j).rangeᗮ
      (gluedClassProductMapAt bases j L ϑ period) := by
  let I := Exchange.ChoiceIndex D.RowIndex D.m j D.reducedHalfGap D.piM (D.untwistedModulus 2)
  let O (ϑ : ClassField.Twist D.E (D.M * D.N)) := D.descentPair ϑ j
  let V (ϑ : ClassField.Twist D.E (D.M * D.N)) := D.comparisonCarrierSplitting j ϑ
  let glued (ϑ : ClassField.Twist D.E (D.M * D.N)) := AdmissibleData.glueLattice j ϑ L
  let secondChar : AutChar D.E := WeilData.upsilonU1 ^ (D.m / 2 - j : ℤ)
  classical
  let : Module.Finite ℂ ((O ϑ).PrincipalFormW D.paramW) :=
    (inferInstance : Module.Finite ℂ (D.PrincipalForm (signedSpace D.E (D.signsW j))))
  intro w hw hS
  rw [← AdmissibleData.projectedLiftOrthogonal_eq_goodLift_range_orthogonal j ϑ]
  simp only [gluedClassProductMapAt]
  let labels : Finset (∀ i : (O ϑ).ChosenIndex, Polynomial (ResField ((O ϑ).chosenPlace i))) :=
    D.goodTupleFamilies
  have h_orth := (V ϑ).classProductMap_apply_mem_orthogonal_of_allowedPolynomials
    (O := O ϑ) (l₀ := D.paramW) (w := w) (hw := hw) (hw_off := hS)
    (D.fitsParams_descentPair ϑ j)
    (ThetaLift.liftTamePart_ne_one_of_mem_Q D.chiMLocal ϑ j D.piM D.piM_mul_star
      (fun _ hw ↦ D.chiMLocal_eq_one_of_not_isChosen hw))
    labels
    ⟨AdmissibleData.descentPair_tamePart_chosenPlace_pow_q₂_eq_one j ϑ, by
      intro c hc i
      exact (FiniteGL.mem_goodTuples.1 (D.goodTupleFamily_mem_goodTuples hc i.1)).1 i.2⟩
    (AdmissibleData.two_mul_card_add_firstFactor_lt_targetRank j)
    D.ideal_untwistedModulus_eq_span
    (f := fun w : D.ChosenPlace 0 ↦ ⟨0, w⟩)
    ⟨Subtype.val_injective, D.card_chosenPlace 0, fun w ↦ D.q_eq_levelPrime w.property.right⟩
    (D.sq_two_mul_card_secondFactorIndex_lt_levelPrime)
    (principalLevel_le_levelOf_of_dvd (fun ⟨_, _, hw, _⟩ ↦ hw) ⟨_, sq _⟩)
    ((D.M : ℝ) ^ (V ϑ).denominatorExponent)
    (fun i : I ↦ i.1) (glued ϑ) (AdmissibleData.firstFactor (bases := bases) j ϑ) secondChar
    (D.spaceW j).quotMeasure (v : G D.E (D.signsW j) → ℂ)
    (traceDatumCarrierPeriod (bases := bases) j)
    (fun i ↦ (V 1).gluingPeriodFactor ((D.M : ℝ) ^ (V 1).denominatorExponent) (glued 1 i)
      (leftSideSeriesScale j))
    (period := period)
    h_reference
  simp only [Complex.ofReal_pow, Complex.ofReal_natCast] at h_orth ⊢
  apply h_orth

end AdmissibleData
