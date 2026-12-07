module

public meta import Mathlib.Tactic.Eqns
public import AutomorphicTheory.ThetaLift.DescentPair.ThetaLift
public import AutomorphicTheory.ThetaLift.PairLifts.CharacterLiftNorm
public import MainProof.Data.ChosenPlaces
public import MainProof.Data.ChosenResidueGroupOrders
public import MainProof.Data.CriticalPairs
public import AutomorphicTheory.ThetaLift.DescentPair.CriticalCharacterPairLift
public import AutomorphicTheory.ThetaLift.DescentPair.PairLiftLocalFactors
public import AutomorphicTheory.ThetaLift.Weil.CompactLift.DefiniteThetaLift
public import AutomorphicTheory.ThetaLift.DescentPair.VectorKernel
public import Representations.DiscreteSeries.YoungDiagram.General.RegularParameters.CompatibleDiagramBoxes
public import AutomorphicTheory.Weil.TameAndSplittingCharacters.SplitTameCharacters
public import AutomorphicTheory.ThetaLift.Weil.CompactLift.ThetaKernelDefs
public import AutomorphicTheory.ThetaFunction.Weil.DualPair.GaloisLaw
public import AutomorphicTheory.ThetaFunction.NumberTheory.Field.CyclotomicFrames
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelN.SquarefreeIdeles
public import AutomorphicTheory.AutomorphicForm.Spaces.GradedLattices
public import AutomorphicTheory.ThetaLift.Chains.AdmissibleTranslateCombinations
public import Representations.UnitaryGroups.Weil.Periods.Grading
public import AutomorphicTheory.AutomorphicForm.Adelic.AutomorphicForms.PAdicGauge
public import Foundations.LinearAlgebra.Adelic.Unitary.NegativeSignCounts
public import NumberTheory.ClassField.HeckeCharacter.AlgebraicValues
public import Foundations.LinearAlgebra.General.LinearAlgebra.TensorChains
public import AutomorphicTheory.Weil.DualPair.WeilAction
public import MainProof.Data.Defs

/-!
# Lift data and the integral algebraic part for a critical pair

For a critical pair `p = (ν, z)` with `2 ≤ z` and a tame twist `ϑ`, the lift data have
character `νϑ` and rank `2 * z`. If `φ` is the normalized lift, the integral algebraic part
is `D.chosenGroupOrder * n_ν ^ 2 * ‖φ‖ ^ 2 / ϑ.normQ ^ (2 * z - 1)`, where `n_ν` is the lift
denominator at level `D.M`.

## Main definitions and results

* `AdmissibleData.CriticalPair.mul_tamePart_eq_one_off_levelPlaces` gives
  `p.tamePart w * ϑ.tamePart w = 1` outside the chosen places and the twist conductor.
* `AdmissibleData.CriticalPair.lValueData` specifies the level, the row lengths `p.negWeight τ - p.z`,
  and the character `p.character * ϑ.toAutChar`.
* `AdmissibleData.CriticalPair.integralAlgebraicPart` is the displayed integral multiple of the
  normalized squared norm.

Notions from other files:

* `ThetaLift.LValueData` supplies the level places, row lengths, and character for a lift from
  the definite line.
* `ClassField.CriticalPair.normalizedPairLiftAtLevel` supplies `φ`, and
  `ClassField.CriticalPair.liftDenominator` supplies `n_ν`.
* `AdmissibleData.chosenGroupOrder` is a common multiple of the stabilizer orders in the class sums.

## Relation to the literature

Source: variant of known. G. Shimura, On some arithmetic properties of modular forms of one and
several variables, 1975. The normalization uses the local factors for the chosen level and the
tame twist. The formula for the squared norm is in
`AutomorphicTheory.ThetaLift.PairLifts.CharacterLiftNorm`.
-/

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section

open Selmer

open PoincareMap

noncomputable section

/-! ## The lift of a pair, its denominator and the algebraic part -/

section AlgebraicPartDefs

open Fintype

namespace AdmissibleData.CriticalPair

/-- The product of the residue characters of a critical pair and a tame twist is
trivial outside the chosen places and the twist conductor. -/
lemma mul_tamePart_eq_one_off_levelPlaces {P : Parameters} {D : AdmissibleData P}
    (p : D.CriticalPair) (ϑ : ClassField.TameChar D.E (D.M * D.N)) :
    ∀ w ∉ (D.levelPlaces ϑ).places, p.tamePart w * ϑ.tamePart w = 1 :=
  ClassField.CriticalPair.mul_tamePart_eq_one_of_subset ϑ (D.levelPlaces ϑ)
    D.range_chosenPlace.symm.subset

variable {P : Parameters} {D : AdmissibleData P} {p : D.CriticalPair}
  {n : Type} [Fintype n] [DecidableEq n] (H : p.HasLiftRank n)
  (ϑ : (ClassField.TameChar D.E (D.M * D.N)))

/-- The lift data `ThetaLift.LValueData` for the pair `p = (ν, z)` twisted by the tame character `ϑ`, when
`n` has `2 z ≥ 4` elements: the chosen places together with the set `Q` of `ϑ`, the row lengths
`c τ - z` and the character `ν ϑ`. -/
abbrev lValueData : LValueData D.E n :=
  ClassField.CriticalPair.lValueData H ϑ (D.levelPlaces ϑ)
    (p.mul_tamePart_eq_one_off_levelPlaces ϑ)

/-- The algebraic part `L^alg(z, ν ϑ)` times the group order and squared lift denominator. -/
def integralAlgebraicPart : ℂ :=
  ClassField.CriticalPair.integralAlgebraicPartAtLevel H ϑ (D.levelPlaces ϑ)
    (p.mul_tamePart_eq_one_off_levelPlaces ϑ) (D.piMBar : ℂ) D.M D.f D.chosenGroupOrder

end AdmissibleData.CriticalPair

end AlgebraicPartDefs

end
