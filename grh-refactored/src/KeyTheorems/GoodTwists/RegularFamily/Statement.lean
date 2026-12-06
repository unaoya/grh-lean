module

public import AutomorphicTheory.ThetaLift.DescentPair.CharacterPairLift
public import AutomorphicTheory.ThetaLift.DescentPair.ProjectionDenominators
public import NumberTheory.ClassField.NumberTheory.Twists.LValues.TwistRatioBounds
public import NumberTheory.ProductFormula.PrimePadicIso

/-!
# Good twist criteria

Denominator and inverse-ratio bounds control the twists used in the determinant comparison.
-/

open ClassField NumberFields PadicHodge ProductFormula ThetaLift UnitaryGroups Weil

@[expose] public section


open Rows

namespace ThetaLift.Selmer

/-- The projection to `Z` is cleared by an operator with controlled determinant.
On test forms the projection to each specified lift line has bounded pairing.
This generalizes `AdmissibleData.HasProjectionAndPairingBounds`. -/
structure HasProjectionAndPairingBounds
    {E r n Pair : Type} [Field E] [CMType E] [WeilData E]
    [Fintype r] [DecidableEq r] [Fintype n] [DecidableEq n]
    {pairRank : Pair → Type} [∀ a, Fintype (pairRank a)] [∀ a, DecidableEq (pairRank a)]
    {p : ℕ} [Fact p.Prime] (embedding : ℂ ≃+* PadicAlgCl p)
    (O : DescentPair E r n) (e₀ : MonoidAlgebra ℂ (O.ChosenGL r))
    (Z : Submodule ℂ O.FormV) (pairData : ∀ a, LValueData E (pairRank a))
    (liftVector : ∀ a, (pairData a).descentPair.FormV)
    (projectionBound mainPairBound : ℝ) : Prop where
  /-- An operator of controlled determinant clears the denominator of the projection. -/
  clearsProjection : ∃ Λ : Module.End ℂ Z,
    ClearsProjectionAt embedding O e₀ Z projectionBound Λ
  /-- The pairings of the projections of test forms to the chosen lift line are bounded. -/
  mainPair (a : Pair) {Ξ Ξ' : (pairData a).descentPair.FormV}
    (hΞ : (pairData a).descentPair.IsTestForm p Ξ)
    (hΞ' : (pairData a).descentPair.IsTestForm p Ξ') :
    ‖embedding (inner ℂ ((ℂ ∙ liftVector a).starProjection Ξ)
      ((ℂ ∙ liftVector a).starProjection Ξ'))‖ ≤ Real.exp mainPairBound

/-- At each prime and power, the twist satisfies the inverse-ratio bound and the two
projection bounds for the supplied lift spaces and main-pair vectors.
This generalizes `AdmissibleData.HasPrimewiseTwistBounds`. -/
structure HasPrimewiseTwistBounds
    {E r n : Type} [Field E] [CMType E] [WeilData E]
    [Fintype r] [DecidableEq r] [Fintype n] [DecidableEq n]
    {levelModulus m : ℕ}
    {Pair : ↥(Set.Icc 1 m) → Type} {pairRank : ∀ j, Pair j → Type}
    [∀ j a, Fintype (pairRank j a)] [∀ j a, DecidableEq (pairRank j a)]
    (allowed : Set (FinPlace E)) (pointUpper : ℕ) (weightUpper : ℝ)
    (θ : PrimePadicIso → ClassField.MFoldTwist E levelModulus m)
    (descent : ClassField.TameChar E levelModulus → ↥(Set.Icc 1 m) → DescentPair E r n)
    (levelElement : ∀ ϑ j, MonoidAlgebra ℂ ((descent ϑ j).ChosenGL r))
    (liftRange : ∀ ϑ j, Submodule ℂ (descent ϑ j).FormV)
    (pairData : ∀ (_ : ClassField.TameChar E levelModulus) j (a : Pair j),
      LValueData E (pairRank j a))
    (liftVector : ∀ ϑ j a, (pairData ϑ j a).descentPair.FormV)
    (ratioBound projectionBound mainPairBound : ℕ → ℝ) : Prop where
  /-- At each embedding, the modulus is coprime to the prime and the inverse ratios are bounded. -/
  inverseRatioBoundAt (ι : PrimePadicIso) :
    (θ ι).HasInverseRatioBoundAt (allowed := allowed) (pointUpper := pointUpper)
      (weightUpper := weightUpper) ι (ratioBound ι.prime)
  /-- The two projection estimates at the specified embedding and power. -/
  hasDenominatorsLe (j : ↥(Set.Icc 1 m)) (ι : PrimePadicIso) :
    let ϑ := ((θ ι).powTwist j).toTameChar
    HasProjectionAndPairingBounds ι.2 (descent ϑ j) (levelElement ϑ j) (liftRange ϑ j)
      (pairData ϑ j) (liftVector ϑ j) (projectionBound ι.prime) (mainPairBound ι.prime)

/-- `∃ θ, HasPrimewiseTwistBounds … θ …` holds exactly when each prime and embedding
admits a twist satisfying the coprimality, inverse-ratio and projection bounds. -/
lemma HasPrimewiseTwistBounds.exists_iff_pointwise
    {E r n : Type} [Field E] [CMType E] [WeilData E]
    [Fintype r] [DecidableEq r] [Fintype n] [DecidableEq n]
    {levelModulus m : ℕ}
    {Pair : ↥(Set.Icc 1 m) → Type} {pairRank : ∀ j, Pair j → Type}
    [∀ j a, Fintype (pairRank j a)] [∀ j a, DecidableEq (pairRank j a)]
    {allowed : Set (FinPlace E)} {pointUpper : ℕ} {weightUpper : ℝ}
    {descent : ClassField.TameChar E levelModulus → ↥(Set.Icc 1 m) → DescentPair E r n}
    {levelElement : ∀ ϑ j, MonoidAlgebra ℂ ((descent ϑ j).ChosenGL r)}
    {liftRange : ∀ ϑ j, Submodule ℂ (descent ϑ j).FormV}
    {pairData : ∀ (_ : ClassField.TameChar E levelModulus) j (a : Pair j),
      LValueData E (pairRank j a)}
    {liftVector : ∀ ϑ j a, (pairData ϑ j a).descentPair.FormV}
    {ratioBound projectionBound mainPairBound : ℕ → ℝ} :
    (∃ θ, HasPrimewiseTwistBounds allowed pointUpper weightUpper θ descent levelElement liftRange
      pairData liftVector ratioBound projectionBound mainPairBound) ↔
    ∀ ι : PrimePadicIso, ∃ τ : ClassField.MFoldTwist E levelModulus m,
      τ.HasInverseRatioBoundAt (allowed := allowed) (pointUpper := pointUpper)
        (weightUpper := weightUpper) ι (ratioBound ι.prime) ∧
      ∀ j : Set.Icc 1 m,
        let ϑ := (τ.powTwist j).toTameChar
        HasProjectionAndPairingBounds ι.iso (descent ϑ j) (levelElement ϑ j) (liftRange ϑ j)
          (pairData ϑ j) (liftVector ϑ j) (projectionBound ι.prime) (mainPairBound ι.prime) := by
  constructor
  · rintro ⟨θ, hθ⟩ ι
    exact ⟨θ ι, hθ.inverseRatioBoundAt ι, fun j ↦ hθ.hasDenominatorsLe j ι⟩
  · intro h_twist
    choose θ h_at h_denominators using h_twist
    exact ⟨θ, { inverseRatioBoundAt := h_at
                hasDenominatorsLe j ι := h_denominators ι j }⟩

end ThetaLift.Selmer
