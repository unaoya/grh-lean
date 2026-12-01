module

public import New.NumberTheory.Fields.ChosenPlaceFacts
public import New.NumberTheory.Fields.ChosenPlaces.UpperBoundChosenPlaces
public import New.NumberTheory.Fields.ChosenIdeles
public import New.YoungDiagram.TargetParameter
public import New.AutomorphicForm.Levels.TwistLevels
public import New.AutomorphicForm.Spaces.UpperBoundSpaces
public import New.AutomorphicForm.Forms
public import Lib.Weil.Seesaw
public import New.YoungDiagram.LabelsAndIndexTypesCore
public import New.NumberTheory.Fields.SplitLevel.SplitLevelFacts
public import New.YoungDiagram.LiftRankIndices
public import New.AutomorphicForm.Levels.UpperBoundLevels
public import New.AutomorphicForm.SourceForms
public import New.AutomorphicForm.RamifiedSourceForms.ScalarFinAtPlace
public import Lib.ClassField.Avatar.HeckeBaseChange
public import Lib.ClassField.HeckeCharacter.TameModulus
public import Lib.GLn.Branching.IntegralMap
public import Lib.Weil.DualPair.LevelModulus
public import New.AutomorphicForm.Levels.FoundationLevels
public import New.NumberTheory.Fields.ChosenPlaces.LiftChainChosenPlaces
public import New.Setting.LiftChainSizes
public import New.NumberTheory.Fields.SplitLevel.LiftChainSplitLevel
public import Lib.General.LinearAlgebra.BlockEmbeddings
public import Lib.Shimura.HeckeTower.HeckeData
public import Lib.Weil.CompactLift.ThetaKernelDefs
public import New.NumberTheory.Fields.FieldSizes.FoundationFieldSizes
public import New.Setting.Fields.SizesCore
public import New.NumberTheory.Fields.LevelAndTwists
public import New.NumberTheory.Fields.ChosenPlaces.FoundationChosenPlaces
public import Lib.LocalGL.Shintani.LabelCharacters
public import New.NumberTheory.Fields.SplitLevel.FoundationSplitLevel
public import Lib.ClassField.HeckeCharacter.SplitTameCharacters
public import Lib.General.LinearAlgebra.TensorChains
public import New.YoungDiagram.Weights
public import New.NumberTheory.Fields.SplitLevel.UpperBoundSplitLevel
public import New.Lattice.GradedLattices
public import Lib.Weil.Periods.Grading
public import Lib.Adelic.AutomorphicForms.PAdicGauge
public import Lib.Adelic.Unitary.NegativeSignCounts
public import Lib.ClassField.HeckeCharacter.AlgebraicValues
public import Lib.Weil.DualPair.WeilAction
public import New.YoungDiagram.Parameters

/-!
# Twist levels for the exchange

Level moduli and tameness conditions for the twist characters.
-/

@[expose] public section

noncomputable section

namespace New.Data

open Ideal Matrix Rows WeilData Fintype Sum LevelPlaces NumberField

variable {P : Parameters} (D : Data P)

/-- The modulus ϖ^c, the c-th power of the product of the chosen places above p₀, p₁. It is the
modulus `D.twistModulus` of the trivial character; the argument `false` leaves out the factor Q, the
product of the places of the character. -/
abbrev untwistedModulus : ℕ → Modulus D.E := fun c : ℕ ↦ D.twistModulus TameChar.one c false

lemma ideal_untwistedModulus_eq_span {c : ℕ} :
    (D.untwistedModulus c).ideal = span {D.piM ^ c} := by
  rw [← span_singleton_pow, span_piM]
  exact mul_one ((∏ i : (k : Fin 2) × D.ChosenPlace k, (D.chosenPlace i).asIdeal) ^ c)

end New.Data

namespace New.Data

section TwistTameness

variable {P : Parameters} {D : Data P}

/-- The powers of `ϖ = D.piM` are not zero. -/
instance fact_piM_pow_ne_zero (c : ℕ) : Fact (D.piM ^ c ≠ 0) := ⟨by simp⟩

/-- For c ≠ 0 and a tame character ϑ, the finite places of E dividing the modulus
`D.twistModulus ϑ c` are exactly the chosen places (`New.Data.IsChosen`) together with the places in
the set Q of ϑ. -/
lemma places_twistModulus {c : ℕ} [NeZero c] (ϑ : D.TameChar) :
    (D.twistModulus ϑ c).places = {w : FinPlace D.E | D.IsChosen w} ∪ ϑ.Q := by
  simp [Rows.places_levelModulus, levelPlaces, range_chosenPlace]

/-- Let `ϑ` be a twist: a character of `U(1)(𝔸)` of weight `0` whose tame part, a family of
characters of the residue fields, is non-trivial exactly on the finite set of places `ϑ.Q`. Let
`c ≠ 0` and let `D.twistModulus ϑ c` be the `c`-th power of the product of the chosen places
`D.IsChosen` times the product of the places in `ϑ.Q`. Let `ν` be a character of `U(1)(𝔸)`, trivial
on rational points, of weight `γ` and tame part `ψ * ϑ.tamePart`, where `ψ` is non-trivial exactly
at the chosen places. Then `ν` is tame for this modulus: its tame part is non-trivial exactly at the
places dividing it. -/
lemma isTameFor_of_hasWeight {c : ℕ} [NeZero c] {ν : AutChar D.E}
    {γ : NumberField.InfinitePlace D.E → ℤ} {ψ : (w : FinPlace D.E) → MulChar (ResField w) ℂ}
    (ϑ : D.Twist) (hν : AutChar.HasWeight ν γ (ψ * ϑ.tamePart))
    (hψ : ∀ w : FinPlace D.E, ψ w ≠ 1 ↔ D.IsChosen w) :
    Exchange.IsTameFor (D.twistModulus ϑ c) ν γ
      (Modulus.charOfTamePart (D.twistModulus ϑ c) (ψ * ϑ.tamePart)) := by
  refine ⟨nonempty_modulus_places, ψ * ϑ.tamePart, hν, fun w ↦ ?_, rfl⟩
  -- `ψ` is non-trivial exactly at the chosen places, `ϑ.tamePart` exactly on `ϑ.Q`; these two sets
  -- are disjoint and their union is the support of the modulus.
  have ne_one_iff : ϑ.tamePart w ≠ 1 ↔ w ∈ ϑ.Q := by grind [Twist, TameChar]
  have not_chosen (hw : w ∈ ϑ.Q) : ¬D.IsChosen w := by
    grind [IsChosen, → normQ_mem_and_notMem_of_mem_Q]
  grind [places_twistModulus, Pi.mul_def]

end TwistTameness

end New.Data

end
