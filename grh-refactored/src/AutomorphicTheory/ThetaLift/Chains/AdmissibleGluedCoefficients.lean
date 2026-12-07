module

public import AutomorphicTheory.ThetaLift.Chains.AdmissibleTranslateCombinations
public import AutomorphicTheory.ThetaLift.Chains.LiftChains
public import AutomorphicTheory.ThetaLift.EdgePairs.GluedVacuumTensors
public import NumberTheory.NumberFields.ClassField.Places.Ideles

/-!
# Coefficients of a glued chain of theta lifts

## Relation to the literature

Source: new.
-/

@[expose] public section

open NumberFields UnitaryGroups Weil

namespace ThetaLift.Seesaw

/-- The coefficients of a glued chain are admissible of denominator one, on translations
that are weighted integral away from `q` and vanish outside the places dividing `M * q`.
The associated sum of glued, scaled vacuum tensors is invariant at the chosen levels. -/
def IsAdmissibleGluedChainCoeffs
    {E : Type} [Field E] [CMType E] [WeilData E]
    {X : ℕ → Type} [∀ j, Fintype (X j)] [∀ j, DecidableEq (X j)]
    {ε : ∀ j, X j → ℤˣ} {κ : NumberField.InfinitePlace E → ℕ → ℕ}
    {e : ℕ → NumberField.InfinitePlace E → ℤ} {K : ∀ j, Subgroup (Gf E (X j))}
    (V : ∀ j, Space E (X j) (ε j))
    (k : ∀ j, Kernel (X j) (X (j + 1)) κ (e j) (e (j + 1)) (K j)
      ((V j).hom (V (j + 1))).finitePart)
    (glue : ∀ i, Module.End ℂ (PairFinitePart V i))
    (z : ℂ) (m M q : ℕ) (d : 𝔸f E) (p : Prop) (B : ℝ)
    (Ψ : (∀ j, X (j + 1) × X j → 𝔸f E) →₀ ℂ) : Prop :=
  IsAdmissibleCoeffs
    (weightedChainTranslations X q d ∩ translationsSupportedOn X (placesDividing E (M * q)))
    q 1 p B Ψ ∧
  IsPairedTensorInvariant k m (gluedScaledVacuumTensorSum V glue z m Ψ)

end ThetaLift.Seesaw
