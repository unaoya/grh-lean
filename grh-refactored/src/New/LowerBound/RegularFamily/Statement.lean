module

public import New.ThetaLift.SingleLifts.DescentPairOfData
public import New.Setting.Sizes.RegularFamilyBudget
public import AutomorphicTheory.ThetaLift.DescentPair.ProjectionDenominators
public import New.ThetaLift.SingleLifts.TwistGoodLifts
public import New.NumberTheory.Twists.LValues.CriticalPairRatio
public import New.ThetaLift.PairLifts.CharacterLiftNorm
public import NumberTheory.ProductFormula.PrimePadicIso

/-!
# Good twist criteria

Denominator and inverse-ratio bounds control the twists used in the determinant comparison.
-/

open New Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section

open ProductFormula

namespace ClassField

/-- At each prime and embedding, the twist has prime-to-`p` modulus and the inverse
L-value ratios of ramified critical pairs have the given logarithmic bound.
This generalizes `New.Data.HasCoprimeModuliAndInverseRatioBounds`. -/
structure HasCoprimeModuliAndInverseRatioBounds
    {E : Type} [Field E] [CMType E] {levelModulus m : ℕ}
    (allowed : Set (FinPlace E)) (pointUpper : ℕ) (weightUpper : ℝ)
    (θ : PrimePadicIso → MFoldTwist E levelModulus m) (ratioBound : ℕ → ℝ) : Prop where
  /-- The norm of the modulus of `θ ι` is prime to the prime of `ι`. -/
  coprime (ι : PrimePadicIso) : Nat.Coprime ι.prime (θ ι).normQ
  /-- The bound at `ι` for the inverse ratio of the `j`-th power, with either sign. -/
  norm_inv_ratio_le (ι : PrimePadicIso) (j : ↥(Set.Icc 1 m))
    (pair : CriticalPair E allowed pointUpper weightUpper) (s : ℤˣ) (hp : pair.IsRamified) :
    ‖ι.iso (pair.ratio ((θ ι).powTwist j).toTameChar s)⁻¹‖ ≤ Real.exp (ratioBound ι.prime)

end ClassField

namespace ThetaLift.Selmer

/-- The projection to `Z` is cleared by an operator with controlled determinant.
On test forms the projection to each specified lift line has bounded pairing.
This generalizes `New.Data.HasProjectionAndPairingBounds`. -/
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
This generalizes `New.Data.HasPrimewiseTwistBounds`. -/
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
    (ratioBound projectionBound mainPairBound : ℕ → ℝ) : Prop
    extends toHasCoprimeModuliAndInverseRatioBounds :
      ClassField.HasCoprimeModuliAndInverseRatioBounds allowed pointUpper weightUpper θ ratioBound where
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
      Nat.Coprime ι.prime τ.normQ ∧
      (∀ (j : Set.Icc 1 m) (pair : CriticalPair E allowed pointUpper weightUpper)
          (u : ℤˣ), pair.IsRamified →
        ‖ι.iso (pair.ratio (τ.powTwist j).toTameChar u)⁻¹‖ ≤ Real.exp (ratioBound ι.prime)) ∧
      ∀ j : Set.Icc 1 m,
        let ϑ := (τ.powTwist j).toTameChar
        HasProjectionAndPairingBounds ι.iso (descent ϑ j) (levelElement ϑ j) (liftRange ϑ j)
          (pairData ϑ j) (liftVector ϑ j) (projectionBound ι.prime) (mainPairBound ι.prime) := by
  constructor
  · rintro ⟨θ, hθ⟩ ι
    exact ⟨θ ι, hθ.coprime ι, hθ.norm_inv_ratio_le ι, fun j ↦ hθ.hasDenominatorsLe j ι⟩
  · intro h_twist
    choose θ h_coprime h_ratio h_denominators using h_twist
    exact ⟨θ, { coprime := h_coprime
                norm_inv_ratio_le := h_ratio
                hasDenominatorsLe j ι := h_denominators ι j }⟩

end ThetaLift.Selmer
