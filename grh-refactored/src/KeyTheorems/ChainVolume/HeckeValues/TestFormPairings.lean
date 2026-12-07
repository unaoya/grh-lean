module

public import AutomorphicTheory.ThetaLift.SingleLifts.DescentPairOfData
public import AutomorphicTheory.ThetaLift.DescentPair.TestFormMultiplier
public import AutomorphicTheory.ThetaLift.DescentPair.TestFormColumns
public import Foundations.LinearAlgebra.General.Groups.FiniteProductCancellation
public import AutomorphicTheory.ThetaFunction.IntegralVacuum
public import AutomorphicTheory.ThetaLift.PairLifts.MonomialWeylCoefficients
public import AutomorphicTheory.ThetaFunction.JetEstimates.Sharpness.AdmissibleData
public import KeyTheorems.Exchange.DefiniteSpace.CarrierClassSumIntegrals
public import KeyTheorems.Exchange.DefiniteSpace.CarrierHeckeIndices
public import KeyTheorems.Exchange.DefiniteSpace.DeterminantKernels
public import KeyTheorems.Exchange.DefiniteClassSums
public import KeyTheorems.Exchange.DefiniteSpace.ClassSumConjugation
public import NumberTheory.ClassField.NumberTheory.Twists.TrivialTwist
public import NumberTheory.ClassField.NumberTheory.Twists.LValues.CriticalPairRatios
public import KeyTheorems.GoodTwists.RegularFamily.Statement
public import AutomorphicTheory.ThetaLift.PairLifts.CharacterLiftNorm
public import AutomorphicTheory.ThetaLift.DescentPair.PointForms
public import AutomorphicTheory.ThetaLift.DescentPair.FalseLifts
public import Representations.FiniteGL.Shintani.LabelCharacters
public import AutomorphicTheory.ThetaLift.DescentPair.AuxiliaryPair
public import AutomorphicTheory.ThetaLift.DescentPair.EmptyRowPair
public import NumberTheory.ProductFormula.PrimePadicIso
public import AutomorphicTheory.ThetaFunction.NumberTheory.PrimeSums.PrimeSumBounds
public import AutomorphicTheory.ThetaLift.DescentPair.FalseLifts.PeriodVanishing
public import AutomorphicTheory.ThetaLift.PairLifts.AlgebraicPartJetBounds
public import AutomorphicTheory.ThetaLift.PairLifts.UntwistedPairNorm
public import AutomorphicTheory.ThetaLift.PairLifts.AlgebraicPartIntegrality
public import AutomorphicTheory.ThetaLift.PairLifts.AlgebraicPart
public import NumberTheory.ClassField.NumberTheory.Twists.LValues.LValueRatios
public import KeyTheorems.Exchange.SiegelWeil.Tower.FiniteTateIntegral
public import AutomorphicTheory.ThetaLift.PairLifts.CentralTranslationKernel
public import AutomorphicTheory.AutomorphicForm.General.StandardLevelBlocks
public import AutomorphicTheory.ThetaLift.DescentPair.ProjectionDenominators
public import AutomorphicTheory.AutomorphicForm.General.ChosenPlaceLevel
public import AutomorphicTheory.AutomorphicForm.Levels.ChosenLevel
public import AutomorphicTheory.AutomorphicForm.FormSpaces.ClassNumberBounds

public import KeyTheorems.ChainVolume.HeckeValues.MonomialTestForms
public import KeyTheorems.ChainVolume.HeckeValues.TestCoefficientConjugates
public import KeyTheorems.ChainVolume.HeckeValues.CharacterAverageTestBounds
import all KeyTheorems.ChainVolume.HeckeValues.MonomialTestForms
import all KeyTheorems.ChainVolume.HeckeValues.CharacterAverageTestBounds
import all KeyTheorems.ChainVolume.HeckeValues.TestCoefficientConjugates

/-!
# Local pairings with test forms

A Taylor coefficient of the integral vacuum determines a monomial test form.
The pairing factors over the four blocks of the lift. The complex bound is the product
of the vacuum bound and the three empty-row bounds, and the finite-place bound
uses one term of the character average.

| Symbol | Meaning |
| --- | --- |
| `p`, `ϑ` | Prime of the embedding and a twist of coprime modulus |
| `τ`, `weight τ` | Infinite place and its weight for the prime sum |
| `z`, `degree τ` | Point of the main pair and derivative order at `τ` |
| `chosen i`, `M` | Chosen finite place and the integer in the product of their ideals |
| `G` | Integer defining a principal level used for the short-basis class counts |
| `c₀` | Vacuum scale times the untwisted second-block value times the character mean |

The column counts of the four blocks are `12`, `4`, `4` and `2 * z - 20`.
The local sum evaluates each partner place via `P.placeOfInt s (-p ^ e)`.

## Relation to the literature

Source: undetermined. The argument combines the local Taylor coefficient with seesaw
factorization and averaging over tame characters.
-/

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil ThetaLift Weil

@[expose] public section


open Exchange

open Exchange

open ThetaLift.Rows

open ThetaLift.Rows

open Exchange

open PoincareMap

noncomputable section

open Matrix Fintype Real Finset IsUltrametricDist Rows ThetaLift.LValueData Submodule AutChar

namespace ThetaLift

open NumberField Ideal MvPowerSeries in
/-- The coefficient `c₀ = t * L₂ * mean` is nonzero and is detected by an integral test form
at every prime and coprime twist. Its conjugates are bounded by the product of the vacuum
bound and the bounds for the three empty-row blocks, with sizes `4`, `4` and `2 * z - 20`.
The four blocks share the chosen places, and the degree couplings determine the local Taylor estimate. -/
theorem mainPairTestCoefficientAtLevel_spec
    {P : Parameters} {s M k h R levelModulus pointUpper : ℕ} [NeZero M]
    {I J : Type} [Fintype I] [Fintype J] [Nontrivial (InfinitePlace (P.E s))]
    {allowed : Set (FinPlace (P.E s))} {weightUpper : ℝ}
    {mainPair q₂ : ClassField.CriticalPair (P.E s) allowed pointUpper weightUpper}
    (h_main : mainPair.HasLiftRank (RankOneIndex mainPair.z)) (hq₂ : q₂.HasEmptyRow (Fin 4))
    (h_bound : (pointUpper : ℝ) ≤ weightUpper) (h_lastPoint : 2 * mainPair.z - 20 ≤ pointUpper)
    (chosen : I → FinPlace (P.E s)) (h_chosen : Set.range chosen = allowed)
    (h_apart : ∀ ψ : TameChar (P.E s) levelModulus,
      IsConjApart (Sum.elim chosen (Subtype.val : ↥ψ.Q → FinPlace (P.E s))))
    (h_tame : ∀ i, mainPair.tamePart (chosen i) ≠ 1) (h_large : 45 < 2 * mainPair.z)
    (subfamily : J → I) (h_inj : Function.Injective (chosen ∘ subfamily))
    (h_card : card J = Core.numInfPlaces (P.E s)) {residueCard rank ambientRank : ℕ}
    (h_q : ∀ i, (chosen (subfamily i)).q = residueCard)
    (h_rankSize : (2 * rank) ^ 2 < residueCard) (h_ambient : rank ≤ ambientRank)
    (h_lastRank : 2 * mainPair.z - 20 ≤ rank)
    (scaleGenerator : 𝓞 P.K)
    (hlevel : IsSharpnessLevel P s M scaleGenerator)
    (h_support : Set.range chosen = {w : FinPlace (P.E s) |
      star (algebraMap (𝓞 P.K) (𝓞 (P.E s)) scaleGenerator) ∈ w.asIdeal})
    (h_order : ∀ {w : FinPlace (P.E s)},
      star (algebraMap (𝓞 P.K) (𝓞 (P.E s)) scaleGenerator) ∈ w.asIdeal →
      w.intValuation (star (algebraMap (𝓞 P.K) (𝓞 (P.E s)) scaleGenerator)) = WithZero.exp (-1))
    (weight : P.Φ s → ℕ)
    (h_frame : P.q₁ s * P.pairedOrbitLength s + R * (P.q₁ s + P.pairedOrbitLength s) ≤ M)
    (h_degree : 3 * (Finsupp.equivFunOnFinite.symm
      (fun x : P.Φ s × Unit ↦ mainPair.negWeight x.1 - mainPair.z)).degree ≤ R)
    (h_couplings : HasSharpnessCouplings P s k h weight
      (Finsupp.equivFunOnFinite.symm (fun x : P.Φ s × Unit ↦ mainPair.negWeight x.1 - mainPair.z)))
    (y : Fin 12 × Unit → 𝔸f (P.E s)) (hy : P.intVacuum (V₁₂ P s) (finVec y) ≠ 0) :
    let hAllowed : allowed.Finite := h_chosen ▸ Set.finite_range chosen
    letI : Fintype (tameChars hAllowed.toFinset) := ofFinite _
    let degree := fun τ : P.Φ s ↦ mainPair.negWeight τ - mainPair.z
    let u : TameChar (P.E s) levelModulus := .one
    let level (ψ : TameChar (P.E s) levelModulus) := LevelPlaces.ofFamilyAndFinset chosen ψ.Q (h_apart ψ)
    let unram (pair : ClassField.CriticalPair (P.E s) allowed pointUpper weightUpper)
        (ψ : TameChar (P.E s) levelModulus) :=
      pair.mul_tamePart_eq_one_of_subset ψ (level ψ) h_chosen.symm.subset
    let part {n : Type} [Fintype n] [DecidableEq n]
        (pair : ClassField.CriticalPair (P.E s) allowed pointUpper weightUpper)
        (H : pair.HasLiftRank n) (ψ : TameChar (P.E s) levelModulus) :=
      pair.integralAlgebraicPartAtLevel H ψ (level ψ) (unram pair ψ) (scaleGenerator : ℂ)
        M (Core.numInfPlaces (P.E s)) (NumberFields.residueLinearGroupOrder chosen ambientRank)
    let h_last : 12 ≤ mainPair.z := by omega
    let h_fourPoint : 4 ≤ pointUpper := by omega
    let q₁ := emptyRowPairAtLastBlock hAllowed h_bound mainPair.z h_last h_lastPoint
    let q₃ := emptyRowPair hAllowed h_bound (Fin 4) (by simp) (by simpa only [Fintype.card_fin] using h_fourPoint)
    let part₁ := fun χ ↦ part (q₁ χ) (emptyRowPairAtLastBlock_spec hAllowed h_bound h_last h_lastPoint χ).2.2 u
    let part₃ := fun χ ↦ part (q₃ χ) (emptyRowPair_spec hAllowed h_bound (Fin 4) (by simp)
      (by simpa only [Fintype.card_fin] using h_fourPoint) (by simp) χ).2.2 u
    let mean := finiteProductGeometricMean part₃ part₁
    let c₀ := testFormMultiplier P s M h degree y (part q₂ hq₂.hasLiftRank u) mean
    let vacuumBound := sharpnessVacuumConjugateBound P s M h degree
    let emptyRowBound (m : ℕ) := emptyRowConjugateNormBound P s M M rank ambientRank m chosen
    c₀ ≠ 0 ∧ (∀ σ : ℂ ≃+* ℂ, ‖σ c₀‖ ≤
      vacuumBound * emptyRowBound 4 * (emptyRowBound 4 * emptyRowBound (2 * mainPair.z - 20))) ∧
      ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p] (ϑ : Twist (P.E s) levelModulus), p.Coprime ϑ.normQ →
        let X := ClassField.CriticalPair.lValueData h_main ϑ.toTameChar (level ϑ.toTameChar) (unram mainPair ϑ.toTameChar)
        ∃ Ξ : X.descentPair.FormV, X.descentPair.IsTestForm p Ξ ∧
          ‖ιₚ (c₀ * q₂.ratio ϑ.toTameChar)‖ *
              (p : ℝ) ^ (-(localPrimeSumTotal P.d p (fun e ↦ P.placeOfInt s (-p ^ e)) weight)) ≤
            ‖ιₚ (inner ℂ Ξ (mainPair.normalizedPairLiftAtLevel h_main ϑ.toTameChar
              X.toLevelPlaces X.unramified (scaleGenerator : ℂ)))‖ := by
  classical
  intro hAllowed degree u level unram part h_last h_fourPoint q₁ q₃ part₁ part₃ mean c₀
    vacuumBound emptyRowBound
  let f := Core.numInfPlaces (P.E s)
  let groupOrder := NumberFields.residueLinearGroupOrder chosen ambientRank
  let : Fintype (tameChars hAllowed.toFinset) := ofFinite _
  let ν : P.Φ s × Unit →₀ ℕ := Finsupp.equivFunOnFinite.symm fun x ↦ degree x.1
  let t := sharpnessVacuumScale P s M h degree y
  have h_genC : (scaleGenerator : ℂ) ≠ 0 := hlevel.coe_ne_zero
  -- The vacuum and the three empty-row blocks give a nonzero coefficient and its conjugate bound.
  have h₁ := emptyRowPairAtLastBlock_spec hAllowed h_bound h_last h_lastPoint
  have h₃ := emptyRowPair_spec hAllowed h_bound (Fin 4) (by simp)
    (by simpa only [Fintype.card_fin] using h_fourPoint) (by simp)
  have hq₁ (χ : tameChars hAllowed.toFinset) : (q₁ χ).HasEmptyRow (Fin (2 * mainPair.z - 20)) := (h₁ χ).2
  have hq₃ (χ : tameChars hAllowed.toFinset) : (q₃ χ).HasEmptyRow (Fin 4) := (h₃ χ).2
  -- The level frame supplies the depth bound used for the local Taylor coefficient.
  have h_depth := (ThetaFunction.sharpnessVacuumScale_spec_of_levelFrame
    scaleGenerator hlevel weight ν h_frame h_degree h_couplings y hy).2.2
  have h_generator : scaleGenerator ≠ 0 := NumberFields.ne_zero_of_mul_star_eq_natCast hlevel.1
  have h_fourRank : 4 ≤ rank := by omega
  have h_M_mem :=
    ThetaFunction.IsSharpnessLevel.natCast_mem_prod_asIdeal_of_star_generator hlevel chosen
    ((h_apart u).injective.comp Sum.inl_injective) h_support h_order
  have h_M_each (i : I) : (↑M : 𝓞 (P.E s)) ∈ (chosen i).asIdeal := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)] at h_M_mem
    exact Ideal.mul_le_left h_M_mem
  have h_lastRank' : card (Fin (2 * mainPair.z - 20)) ≤ rank := (Fintype.card_fin _).le.trans h_lastRank
  let A := part q₂ hq₂.hasLiftRank u
  obtain ⟨ht_ne, hc_ne, hc_bound, h_mean⟩ := ThetaLift.testCoefficientGeometricMeanAtLevel_spec
    (M := M) (h := h) (rank := rank) (ambientRank := ambientRank) chosen h_chosen h_apart
    q₁ q₃ q₂ hq₁ hq₂ hq₃ scaleGenerator h_generator h_lastRank' h_fourRank M h_M_each degree y hy
  have hc₀ : c₀ = t * A * mean := rfl
  rw [hc₀]
  refine ⟨hc_ne, fun σ ↦ by simpa only [Fintype.card_fin] using hc_bound σ, ?_⟩
  -- At a prime coprime to the twist, read off the Taylor coefficient at the common level.
  intro p _ _ ϑ hp X
  let θ := ϑ.toTameChar
  let Y₂ := ClassField.CriticalPair.lValueData hq₂.hasLiftRank θ (level θ) (unram q₂ θ)
  let χ₀ := X.descentPair.charV / Y₂.descentPair.charV
  let a := star (algebraMap (𝓞 P.K) (𝓞 (P.E s)) scaleGenerator)
  have ha : a ≠ 0 := by simp [a, h_generator]
  have h_modulus : ((level θ).levelModulus 1 false).ideal = Ideal.span {a} := by
    simpa only [pow_one] using!
      levelModulus_ideal_eq_span_pow_of_chosenFamily chosen θ.Q (h_apart θ) 1 ha h_support h_order
  obtain ⟨α, x₀, hα, h_coeff⟩ := h_depth ((level θ).levelModulus 1 false) h_modulus p
  have h_free (g : Gf (P.E s) Unit) : classAut stdRatPoints X.chosenLevel g = ⊥ := by
    have h_rank : card Unit ≤ rank := (card_unit.trans_le (by decide : 1 ≤ 4)).trans h_fourRank
    exact AutomorphicForm.classAut_eq_bot_along_restricted_level_family
      chosen subfamily h_inj h_card h_q le_rfl
      ((by gcongr : (2 * card Unit) ^ 2 ≤ (2 * rank) ^ 2).trans_lt h_rankSize) g
  have h_chosen_mem (i : X.ChosenIndex) : X.chosenPlace i ∈ hAllowed.toFinset :=
    hAllowed.mem_toFinset.2 (h_chosen ▸ Set.mem_range_self i)
  have h_ramified (i : I) : mainPair.tamePart (chosen i) * θ.tamePart (chosen i) ≠ 1 := by
    have h_at : θ.tamePart (chosen i) = 1 :=
      (level θ).tamePart_eq_one_of_mem_range_chosenPlace θ Subtype.range_coe (Set.mem_range_self i)
    simpa [h_at] using h_tame i
  have h_ratio := ClassField.CriticalPair.ratio_eq_integralAlgebraicPartAtLevel_div
    hq₂.hasLiftRank chosen h_apart h_chosen (scaleGenerator : ℂ) h_genC M f groupOrder θ
  let V := P.vacuumScale s
  let jetBase := starRingEnd ℂ (scaleGenerator : ℂ) * P.jetScale s
  let jet := jetBase ^ (∑ τ, degree τ)
  have h_lift : mainPair.normalizedPairLiftAtLevel h_main θ X.toLevelPlaces X.unramified (scaleGenerator : ℂ) =
      (V ^ 12 * V ^ (2 * mainPair.z - 20 + 8) * jet) • X.pairLift := by
    have h_card : card (RankOneIndex mainPair.z) = 12 + (2 * mainPair.z - 20 + 8) := by
      simp only [card_sum, Fintype.card_fin]
      ring
    rw [ClassField.CriticalPair.normalizedPairLiftAtLevel_eq_scale_smul, h_card, pow_add]
    rfl
  rw [h_lift]
  refine exists_testForm_norm_ge_of_taylorCoeff ιₚ X hAllowed.toFinset h_chosen_mem h_free part₁ part₃ mean h_mean
    ((level θ).levelModulus 1 false) χ₀ degree α x₀ hα (V ^ 12) (V ^ (2 * mainPair.z - 20 + 8))
    jetBase t A (part q₂ hq₂.hasLiftRank θ) (q₂.ratio θ) ht_ne h_ratio
    (ClassField.CriticalPair.ratio_ne_zero q₂ θ hAllowed 1) h_coeff ?_
  -- Realize each character term by a monomial test form with the same kernel pairing.
  intro ψ₁ ψ₃
  let ψ := ψ₃ * ψ₁
  let Y₁ := ClassField.CriticalPair.lValueData (hq₁ ψ₁).hasLiftRank u (level u) (unram (q₁ ψ₁) u)
  let Y₃ := ClassField.CriticalPair.lValueData (hq₃ ψ₃).hasLiftRank u (level u) (unram (q₃ ψ₃) u)
  have hχ₁ : rankTwist (q₁ ψ₁).character (Fin (2 * mainPair.z - 20)) = ψ₁.val.1 := (h₁ ψ₁).1.1
  have hχ₃ : rankTwist (q₃ ψ₃).character (Fin 4) = ψ₃.val.1 := (h₃ ψ₃).1.1
  have h_char : χ₀ / ψ.1.1 * (Y₂.descentPair.charV * Y₃.descentPair.charV) * Y₁.descentPair.charV =
      X.descentPair.charV := by
    simp [χ₀, X, Y₁, Y₂, Y₃, u, DescentPair.charV, ψ, div_div, mul_assoc, hχ₁, hχ₃]
  obtain ⟨Ξ, h_test, h_pair⟩ := ThetaLift.exists_monomialTestForm_of_common_chosenPlaces
    h_main (hq₁ ψ₁) hq₂ (hq₃ ψ₃) θ chosen h_chosen.symm.subset (h_apart θ) (h_apart u)
    h_ramified (fun i ↦ ϑ.tamePart_ne_one _ i.2) h_large subfamily h_inj h_card h_q h_rankSize
    h_ambient h_lastRank h_fourRank scaleGenerator M (NeZero.ne M) h_M_mem hp x₀ α hα (χ₀ / ψ.1.1) h_char
  refine ⟨Ξ, h_test, fun g ↦ ?_⟩
  rw [h_pair g, modKernel_div_apply, mul_assoc (_ / _), mul_comm (part₁ ψ₁)]
  rfl

end ThetaLift

end
