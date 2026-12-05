module

public import New.NumberTheory.Levels.LevelM.ChosenPlaceIdeal
public import New.NumberTheory.Twists.TwistConductorPlaces
public import New.NumberTheory.Levels.LevelM.ChosenIdeles
public import New.YoungDiagram.Grids.TargetParameter
public import New.AutomorphicForm.Levels.TwistLevels
public import New.AutomorphicForm.Spaces.GradedLiftSpaces
public import AutomorphicTheory.ThetaLift.Weil.Seesaw
public import New.YoungDiagram.Indices.RowIndices
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelN.Residues
public import New.YoungDiagram.Indices.LiftRanks
public import New.AutomorphicForm.Levels.SourceLevel
public import New.AutomorphicForm.Levels.SourceForms
public import GaloisRepresentations.Selmer.GaloisRep.LocalGlobal.HeckeBaseChange
public import AutomorphicTheory.Weil.TameAndSplittingCharacters.TameModulus
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelN.ScalarFinAtPlace
public import Representations.SchurModule.GLn.Branching.IntegralMap
public import AutomorphicTheory.Weil.DualPair.LevelModulus
public import New.AutomorphicForm.Levels.ChosenLevel
public import New.NumberTheory.Levels.LevelM.ChosenResidueGroupOrders
public import New.Setting.Sizes.ResidueCharacterOrder
public import New.NumberTheory.Levels.LevelN.SplitPrimeValuations
public import Foundations.LinearAlgebra.General.LinearAlgebra.BlockEmbeddings
public import GaloisRepresentations.Existence.Shimura.HeckeTower.HeckeData
public import AutomorphicTheory.ThetaLift.Weil.CompactLift.ThetaKernelDefs
public import New.NumberTheory.Sizes.ArithmeticScaleBounds
public import New.Setting.Sizes.ScaleAndTowerBounds
public import New.NumberTheory.Twists.TameCharacters
public import New.NumberTheory.Levels.LevelM.ChosenPlaceFamily
public import Representations.FiniteGL.Shintani.LabelCharacters
public import AutomorphicTheory.Weil.TameAndSplittingCharacters.SplitTameCharacters
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelN.MatrixReduction
public import Foundations.LinearAlgebra.General.LinearAlgebra.TensorChains
public import New.YoungDiagram.Weights.Weights
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelN.SquarefreeIdeles
public import AutomorphicTheory.AutomorphicForm.Spaces.GradedLattices
public import Representations.UnitaryGroups.Weil.Periods.Grading
public import AutomorphicTheory.AutomorphicForm.Adelic.AutomorphicForms.PAdicGauge
public import Foundations.LinearAlgebra.Adelic.Unitary.NegativeSignCounts
public import NumberTheory.ClassField.HeckeCharacter.AlgebraicValues
public import AutomorphicTheory.Weil.DualPair.WeilAction
public import New.YoungDiagram.Grids.Parameters

/-!
# Twist levels for the exchange

Level moduli and tameness conditions for the twist characters.
-/

open New Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section

open Exchange

noncomputable section

namespace Weil.Exchange.IsTameFor

open NumberField

/-- If two elements cannot both be nontrivial, their product is nontrivial exactly where
one of them is. -/
private lemma mul_ne_one_iff_of_ne_one_imp_eq_one {G : Type*} [MulOneClass G] {a b : G}
    (h : a ≠ 1 → b = 1) : a * b ≠ 1 ↔ a ≠ 1 ∨ b ≠ 1 := by
  by_cases ha : a = 1
  · simp [ha]
  · simp [ha, h ha]

/-- When the two tame parts have disjoint supports, their product is nontrivial
exactly on the union. A nonempty modulus with those places gives the tame
character obtained from that product. -/
theorem of_hasWeight_mul_of_disjoint_support
    {E : Type} [Field E] [CMType E] {𝔪 : Modulus E} {ν : AutChar E}
    {γ : InfinitePlace E → ℤ}
    {ψ₁ ψ₂ : (w : FinPlace E) → MulChar (ResField w) ℂ} {S T : Set (FinPlace E)}
    (h_nonempty : Nonempty 𝔪.places) (h_places : 𝔪.places = S ∪ T)
    (h_disjoint : Disjoint S T) (hν : ν.HasWeight γ (ψ₁ * ψ₂))
    (h₁ : ∀ w, ψ₁ w ≠ 1 ↔ w ∈ S) (h₂ : ∀ w, ψ₂ w ≠ 1 ↔ w ∈ T) :
    IsTameFor 𝔪 ν γ (𝔪.charOfTamePart (ψ₁ * ψ₂)) := by
  refine ⟨h_nonempty, ψ₁ * ψ₂, hν, fun w ↦ ?_, rfl⟩
  have h_disj (hw : ψ₁ w ≠ 1) : ψ₂ w = 1 := by
    by_contra hne
    exact Set.disjoint_left.1 h_disjoint ((h₁ w).1 hw) ((h₂ w).1 hne)
  simp only [h_places, Pi.mul_def, mul_ne_one_iff_of_ne_one_imp_eq_one h_disj,
    h₁ w, h₂ w, Set.mem_union]

end Weil.Exchange.IsTameFor

namespace AutomorphicForm.LevelPlaces

open NumberField Sum

/-- The finite places of the level modulus are those dividing the chosen generator
together with the twist places. -/
lemma places_levelModulus_ofAbovePrimeDividing
    {E : Type} [Field E] [CMType E] {a : RingOfIntegers E} {p : Fin 2 → ℕ}
    [∀ i, Fintype (FinPlace.AbovePrimeDividing a (p i))]
    (h_norm : a * star a = (p 0 * p 1 : ℕ))
    (Q : Finset (FinPlace E))
    (apart : IsConjApart (Sum.elim (FinPlace.ofAbovePrimeDividing a p) (Subtype.val : ↥Q → FinPlace E)))
    {c : ℕ} [NeZero c] :
    ((ofFamilyAndFinset (FinPlace.ofAbovePrimeDividing a p) Q apart).levelModulus c).places =
      {w : FinPlace E | a ∈ w.asIdeal} ∪ Q := by
  simp [Weil.Rows.places_levelModulus, ofFamilyAndFinset, FinPlace.range_ofAbovePrimeDividing h_norm]

end AutomorphicForm.LevelPlaces

/-! ## Standard data -/

namespace New.Data

open Ideal Matrix Rows WeilData Fintype Sum LevelPlaces NumberField

variable {P : Parameters} (D : Data P)

/-- The modulus ϖ^c, the c-th power of the product of the chosen places above p₀, p₁. It is the
modulus `D.twistModulus` of the trivial character; the argument `false` leaves out the factor Q, the
product of the places of the character. -/
abbrev untwistedModulus : ℕ → Modulus D.E := fun c : ℕ ↦ D.twistModulus ClassField.TameChar.one c false

/-- Since the product of the chosen places is generated by `D.piM`, its `c`-th power
is generated by `D.piM ^ c`. -/
lemma ideal_untwistedModulus_eq_span {c : ℕ} :
    (D.untwistedModulus c).ideal = span {D.piM ^ c} := by
  rw [← span_singleton_pow, NumberFields.span_singleton_eq_prod_asIdeal (FinPlace.ofAbovePrimeDividing D.piM D.levelPrime) D.piM_ne_zero D.range_chosenPlace
      D.isConjApart_chosenPlace.injective D.intValuation_piM]
  exact mul_one ((∏ i : (k : Fin 2) × D.ChosenPlace k, ((FinPlace.ofAbovePrimeDividing D.piM D.levelPrime) i).asIdeal) ^ c)

end New.Data

namespace New.Data

section TwistTameness

variable {P : Parameters} {D : Data P}

/-- The powers of `ϖ = D.piM` are not zero. -/
instance fact_piM_pow_ne_zero (c : ℕ) : Fact (D.piM ^ c ≠ 0) := ⟨pow_ne_zero c D.piM_ne_zero⟩

/-- For c ≠ 0 and a tame character ϑ, the finite places of E dividing the modulus
`D.twistModulus ϑ c` are exactly the chosen places (`New.Data.IsChosen`) together with the places in
the set Q of ϑ. -/
lemma places_twistModulus {c : ℕ} [NeZero c] (ϑ : (ClassField.TameChar D.E (D.M * D.N))) :
    (D.twistModulus ϑ c).places = {w : FinPlace D.E | D.IsChosen w} ∪ ϑ.Q :=
  LevelPlaces.places_levelModulus_ofAbovePrimeDividing D.piM_mul_star ϑ.Q
    (D.levelPlaces ϑ).apart

end TwistTameness

end New.Data

end
