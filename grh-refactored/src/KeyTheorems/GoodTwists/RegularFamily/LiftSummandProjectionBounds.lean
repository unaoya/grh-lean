module

public import KeyTheorems.GoodTwists.RegularFamily.DenominatorForLifts
public import KeyTheorems.GoodTwists.RegularFamily.LevelBounds
public import KeyTheorems.GoodTwists.RegularFamily.Statement
public import KeyTheorems.GoodTwists.Denominators.DenominatorBound
public import KeyTheorems.GoodTwists.RegularFamily.CrystallineDefectData
public import KeyTheorems.GoodTwists.RegularFamily.LocalExponents
public import KeyTheorems.GoodTwists.RegularFamily.RibetBounds
import KeyTheorems.GoodTwists.RegularFamily.RepresentationData
public import KeyTheorems.GoodTwists.RegularFamily.RankOnePairLiftProjection
public import KeyTheorems.GoodTwists.RegularFamily.SelmerHypothesesData
public import AutomorphicTheory.ThetaLift.PairLifts.RankOneProjectionBound

/-!
# Projection denominators for lift generators

The operator construction bounds the denominators for the projection to the lift space and
for the main-pair lines. The local lattice defects and the odd classes give the valuation
allowance, and the common class-stabiliser multiple clears the integral pairings.

## Relation to the literature

Source: undetermined.
-/

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section

open GoodTwists

open Rows

open GoodTwists

open FiniteGL

namespace GoodTwists.Selmer
open ClassField.Selmer CyclotomicTower.Selmer MatrixAlgebra.Selmer NumberFields.Selmer PadicHodge.Selmer Selmer ThetaLift.Selmer
open GoodTwists.Selmer

open Polynomial Fintype Module Filter Patching Isotypic Real LinearMap LevelPlaces.LevelForm
  Submodule IsLiftSetting NeZero OddPart PadicInt Units


open GoodTwists.Selmer (liftGeneratorDataAtSystem)

open NumberFields.Selmer in
/-- The lift of the trivial rank-one eigensystem is a lift generator for its line
when its untwisted main summand has short Selmer length after twisting.
Formerly `Selmer.denominatorLe_span_normalizedPairLift` assembled these
hypotheses for the standard main pair. -/
private lemma span_pairLift_le_span_liftGenerators
    {F : Type} [Field F] [CMType F] [CMFieldWithRoot5040 F] [WeilData F]
    {p levelModulus : ℕ} [ThePrime p] [PadicIso p]
    {n : Type} [Fintype n] [DecidableEq n]
    (X : LValueData F n) [DecidableEq X.descentPair.ChosenIndex]
    {level : LiftLevel F} {ranks : LiftRankBounds} {weights : LiftWeightSchedule F}
    {ω : (w : FinPlace F) → MulChar (ResField w) ℂ} {places : LevelPlaces F} {groupOrder : ℕ}
    {ϑ : ClassField.Twist F levelModulus} {O₀ : DescentPair F Unit n}
    {sel : ENNReal} {R : GalRep p F Unit}
    (h_char : X.descentPair.u1Char = O₀.u1Char * ϑ.toAutChar)
    (h_setting : level.IsLiftSetting ranks ω X.descentPair
      (fun _ ↦ Polynomial.X - 1) places ϑ.tamePart)
    (hR : IsConjSelfDualLiftTraceSummand level.placesAboveLevel level groupOrder ranks weights O₀ 1 R)
    (h_selmer : ∃ (γ : Gal(Ω/F)) (ζ : intQpBar p),
      HasDivisibleSelmerLengthLe level.placesAboveLevel ϑ.invAvatar R ϑ.Q γ ζ sel) :
    (ℂ ∙ X.pairLift) ≤ span ℂ (liftGenerators level ranks weights ω places groupOrder ϑ X.descentPair
      (tupleIdem Unit fun _ : X.descentPair.ChosenIndex ↦ Polynomial.X - 1) (ℂ ∙ X.pairLift) sel) := by
  obtain ⟨γ, ζ, h_length⟩ := h_selmer
  refine span_mono (Set.singleton_subset_iff.2 ?_)
  refine ⟨⟨(fun _ ↦ Polynomial.X - 1), 1, R, O₀, γ, ζ⟩,
    mem_span_singleton_self _, ⟨?_, h_setting, le_rfl⟩,
    X.hasLiftHeckePolynomial_pairLift, hR, h_char, h_length⟩
  -- The decidable equality of the label index is supplied by the caller.
  convert X.pairLift_mem_range_typeProjection

section ProjectionDenominators

open Period Lift CoeffRing NumberField
open scoped NumberField

variable {F : Type} [Field F] [CMType F] [CMFieldWithRoot5040 F] [WeilData F]
    {p levelModulus : ℕ} [ThePrime p] [ι : PadicIso p]
    {level : LiftLevel F} {ranks : LiftRankBounds} {weights : LiftWeightSchedule F}
    {ω : (w : FinPlace F) → MulChar (ResField w) ℂ} {groupOrder : ℕ}
    {I : Type} [Fintype I] {chosen : I → FinPlace F}
    {ram sel : ENNReal} (ϑ : ClassField.Twist F levelModulus)
    (apart : IsConjApart (Sum.elim chosen (Subtype.val : ↥ϑ.Q → FinPlace F)))

/-- At an auxiliary twist, the good lift space and the main-pair lines satisfy
`HasProjectionAndPairingBounds ι.ιℓ O e₀ Z pairData liftVector projectionBound mainPairBound`.
The main summands give lift generators for both denominator estimates. -/
private theorem _root_.ThetaLift.Selmer.HasProjectionAndPairingBounds.of_lift_summands
    -- Level and twist
    (h_level : level.HasProjectionLevel ranks ω groupOrder)
    {bad : Finset (FinPlace F)} (h_bad : placesDividing F p ∪ level.placesAboveLevel ⊆ bad)
    (hϑ : IsAuxTwist bad ϑ.Q ϑ.invAvatar ram) (h_sel_ne_top : sel ≠ ⊤)
    -- Weights and jumps
    (windows : LiftJumpWindows F)
    (h_windows : windows.HasWeightEndpoints ranks weights)
    (h_letters : ∀ {Γ : Type} [Group Γ] [𝒥 : OverGp Γ p] [TopologicalSpace Γ]
      {e : F →+* PadicAlgCl p}, IsCompletionGroup e 𝒥.toGp →
      ∀ᶠ A : CoeffRing p in Filter.atTop,
        ∃ (k : KummerChart ⟨Γ⟩) (ζ : k.LetterRoot (Γ := ⟨Γ⟩) A)
          (T : ℂ_[p] → Prop) (s : ℂ_[p] → ℤˣ),
          LettersReadThick k (fun g : Gp p ↦ coefficientEmbedding A g ζ)
            (fun g : Gp p ↦ InfinitePlace.mk (complexEmbeddingOf e g) ∈ windows.highPlaces)
            (fun g : Gp p ↦ cmSign (complexEmbeddingOf e g)) (ranks.k * ranks.t) weights.halfGap T s)
    -- Local defect bounds
    {primary : ℕ} (h_primary_ne : primary ≠ 0) (h_primary : ∀ i, level.levelPrime i ∣ primary)
    (h_inertia : ∀ {Γ : Type} [Group Γ] [𝒥 : OverGp Γ p] [TopologicalSpace Γ]
      {e : F →+* PadicAlgCl p}, IsCompletionGroup e 𝒥.toGp →
      ∀ i : Fin 2, p = level.levelPrime i → Function.Surjective 𝒥.toGp)
    (h_large : ∀ j, ∀ i ≤ ranks.m, ∀ σ : F →+* ℂ,
      windows.start i σ + 6 * (4 * ranks.t + (weights.halfGap ^ 2 + 1)) +
        ranks.r ^ 2 * ((ranks.r + ranks.t) * ranks.r + 1) ^ 2 + 2 < level.levelPrime j)
    (h_three_t : 3 * ranks.t ≤ weights.halfGap)
    (h_low : 2 * ranks.m * (2 * weights.halfGap) ≤ weights.halfGap ^ 2)
    (h_sizes : ∀ i ≤ ranks.m, CrystallineSizes (ranks.k * ranks.t) ranks.m weights.halfGap
      windows.otherBase windows.highBase (windows.shift i) (weights.halfGap ^ 2 + 1) (4 * ranks.t))
    -- Cyclotomic estimates
    {conductor : ℕ} [NeZero conductor]
    (h_cyclotomic : ∀ x : F, algebraMap F Ω x ∈ cycloField conductor)
    (h_conductor_gap : conductor + ranks.t < weights.halfGap)
    (h_inf : 4 ≤ Core.numInfPlaces F)
    -- Odd-class bound
    {oddBound : ℕ} (h_oddBound : oddBound ≠ 0)
    (h_odd_length : ∀ᶠ A : CoeffRing p in Filter.atTop, ∀ a < ranks.t, ∀ ν : ℕ,
      Module.length A (shaOdd p F A a ν) ≤ IsDiscreteValuationRing.addVal A oddBound)
    {r n Pair : Type} [Fintype r] [DecidableEq r] [Fintype n] [DecidableEq n]
    {pairRank : Pair → Type} [∀ a, Fintype (pairRank a)] [∀ a, DecidableEq (pairRank a)]
    {O O₀ : DescentPair F r n} {e₀ : MonoidAlgebra ℂ (O.ChosenGL r)} {Z : Submodule ℂ O.FormV}
    {pairData : ∀ a, LValueData F (pairRank a)} {pairRef : ∀ a, DescentPair F Unit (pairRank a)}
    {liftVector : ∀ a, (pairData a).descentPair.FormV}
    {occurs : (FinPlace F × ℕ → ℂ) → Prop} {R : Pair → GalRep p F Unit}
    {bound : NNReal} {projectionBound mainPairBound : ℝ}
    (h_char : O.u1Char = O₀.u1Char * ϑ.toAutChar)
    (h_lift_span : Z ≤ span ℂ {y ∈ Z |
      (∃ c, y ∈ (typeProjection O c).range ∧ level.IsLiftSetting ranks ω O c
        (LevelPlaces.ofFamilyAndFinset chosen ϑ.Q apart) ϑ.tamePart ∧
        (typeProjection O c).range ≤ (O.groupAlgAction e₀).range) ∧
      ∃ q, occurs q ∧ O.HasLiftHeckePolynomial y (fun w i ↦ q (w, i))})
    (h_summand : ∀ q, occurs q → ∃ T : GalRep p F r,
      IsConjSelfDualLiftTraceSummand level.placesAboveLevel level groupOrder ranks weights O₀
        (fun w i ↦ q (w, i)) T ∧
      ∃ (γ : Gal(Ω/F)) (ζ : intQpBar p),
        HasDivisibleSelmerLengthLe level.placesAboveLevel ϑ.invAvatar T ϑ.Q γ ζ sel)
    (h_pair_char : ∀ a, (pairData a).descentPair.u1Char = (pairRef a).u1Char * ϑ.toAutChar)
    (h_pair_setting : ∀ a, level.IsLiftSetting ranks ω (pairData a).descentPair
      (fun _ ↦ Polynomial.X - 1) (LevelPlaces.ofFamilyAndFinset chosen ϑ.Q apart) ϑ.tamePart)
    (h_pair_rep : ∀ a, IsConjSelfDualLiftTraceSummand level.placesAboveLevel
      level groupOrder ranks weights (pairRef a) 1 (R a))
    (h_pair_selmer : ∀ a, ∃ (γ : Gal(Ω/F)) (ζ : intQpBar p),
      HasDivisibleSelmerLengthLe level.placesAboveLevel ϑ.invAvatar (R a) ϑ.Q γ ζ sel)
    (h_line : ∀ a, ℂ ∙ liftVector a = ℂ ∙ (pairData a).pairLift)
    (h_free : ∀ a (g : Gf F Unit), classAut stdRatPoints (pairData a).chosenLevel g = ⊥)
    (h_projection_budget : (bound : ℝ) * log p ≤ projectionBound)
    (h_pair_budget : ∀ a, (bound : ℝ) * log p +
      padicValNat p (Nat.card (StdClasses (pairData a).chosenLevel)) * log p ≤ mainPairBound)
    (chosenGL_dvd : ∀ {i k : Type} [Fintype i] [DecidableEq i] [Fintype k] [DecidableEq k]
      {Q : DescentPair F i k} {e : MonoidAlgebra ℂ (Q.ChosenGL i)} {U : Submodule ℂ Q.FormV} v d,
      IsLiftGenerator level ranks weights ω (LevelPlaces.ofFamilyAndFinset chosen ϑ.Q apart)
        groupOrder ϑ Q e U sel v d → Nat.card (Q.ChosenGL i) ∣ groupOrder)
    (classAut_dvd : ∀ {i k : Type} [Fintype i] [DecidableEq i] [Fintype k] [DecidableEq k]
      {Q : DescentPair F i k} {e : MonoidAlgebra ℂ (Q.ChosenGL i)} {U : Submodule ℂ Q.FormV} v d,
      IsLiftGenerator level ranks weights ω (LevelPlaces.ofFamilyAndFinset chosen ϑ.Q apart)
        groupOrder ϑ Q e U sel v d →
        ∀ K ≤ stdLevel F k, ∀ g : Gf F k, Nat.card (classAut stdRatPoints K g) ∣ groupOrder)
    (h_budget :
      let defect := tameCrystallineDefectBound p primary
        (tameDefectValuationCoefficient ranks.r ranks.t weights.halfGap)
        ranks.m ranks.k weights.halfGap windows.highBase
      let localDefect := localDefectPerRankBound (Core.numInfPlaces F) defect
      let error := ribetErrorAtGroupVal ranks.t (Core.numInfPlaces F) (padicValNat p oddBound)
        (padicValNat p groupOrder) weights.halfGap
      ∀ {i k : Type} [Fintype i] [DecidableEq i] [Fintype k] [DecidableEq k]
        {Q : DescentPair F i k} {e : MonoidAlgebra ℂ (Q.ChosenGL i)} {U : Submodule ℂ Q.FormV} v d,
        IsLiftGenerator level ranks weights ω (LevelPlaces.ofFamilyAndFinset chosen ϑ.Q apart)
          groupOrder ϑ Q e U sel v d →
        liftValuationBound (card i) Q.rankDiff ram sel localDefect error + padicValNat p groupOrder ≤
          card i * bound) :
    HasProjectionAndPairingBounds ι.ιℓ O e₀ Z pairData liftVector projectionBound mainPairBound := by
  classical
  have h_projection := denominatorLe_of_lift_generators (bound := bound)
    ϑ apart h_level h_bad hϑ h_sel_ne_top windows h_windows h_letters
    h_primary_ne h_primary h_inertia h_large h_three_t h_low h_sizes h_cyclotomic
    h_conductor_gap h_inf h_oddBound h_odd_length
    (le_span_liftGenerators_of_mainSummands h_char h_lift_span h_summand)
    chosenGL_dvd classAut_dvd h_budget
  refine ⟨h_projection.clearsProjection h_projection_budget, fun a _ _ hΞ hΞ' ↦ ?_⟩
  have h_pair := denominatorLe_of_lift_generators (bound := bound)
    ϑ apart h_level h_bad hϑ h_sel_ne_top windows h_windows h_letters
    h_primary_ne h_primary h_inertia h_large h_three_t h_low h_sizes h_cyclotomic
    h_conductor_gap h_inf h_oddBound h_odd_length
    (span_pairLift_le_span_liftGenerators (pairData a) (h_pair_char a)
      (h_pair_setting a) (h_pair_rep a) (h_pair_selmer a))
    chosenGL_dvd classAut_dvd h_budget
  simpa only [h_line a] using
    (h_pair.norm_inner_starProjection_le (pairData a) (h_free a) hΞ hΞ').trans
      (exp_le_exp.2 (h_pair_budget a))

end ProjectionDenominators

section CyclotomicProjectionDenominators

open Period Lift CoeffRing NumberField
open scoped NumberField

variable {P : Parameters} {stage p levelModulus : ℕ} [ThePrime p] [ι : PadicIso p]
    {level : LiftLevel (P.E stage)} {ranks : LiftRankBounds} {weights : LiftWeightSchedule (P.E stage)}
    {ω : (w : FinPlace (P.E stage)) → MulChar (ResField w) ℂ} {groupOrder : ℕ}
    {I : Type} [Fintype I] {chosen : I → FinPlace (P.E stage)}
    {ram sel : ENNReal} (ϑ : ClassField.Twist (P.E stage) levelModulus)
    (apart : IsConjApart (Sum.elim chosen (Subtype.val : ↥ϑ.Q → FinPlace (P.E stage))))

/-- At an auxiliary twist in a cyclotomic tower, lifts with a sparse set of high
places have projection and main-pair denominator bounds. The high-place signs
give the Kummer letters, the conductor congruence splits the level completions,
and the odd-class allowance is the bound for the tower conductor. -/
theorem _root_.ThetaLift.Selmer.HasProjectionAndPairingBounds.of_lift_summands_at_cyclotomicTower
    -- Level and twist
    (h_level : level.HasProjectionLevel ranks ω groupOrder)
    {bad : Finset (FinPlace (P.E stage))} (h_bad : placesDividing (P.E stage) p ∪ level.placesAboveLevel ⊆ bad)
    (hϑ : IsAuxTwist bad ϑ.Q ϑ.invAvatar ram) (h_sel_ne_top : sel ≠ ⊤)
    -- Weights and jumps
    (windows : LiftJumpWindows (P.E stage))
    (h_windows : windows.HasWeightEndpoints ranks weights)
    (h_sparse : P.IsSparse stage (ranks.k * ranks.t) windows.highPlaces)
    (h_class : ∀ τ ∈ windows.highPlaces, P.placeClass (P.q₀.dvd_mul_right (towerDeg stage)) τ = -1)
    (h_degree : Nat.card ((P.E stage) →+* ℂ) ≤ weights.halfGap)
    (h_cutoff : P.q₀ * P.d ≤ ranks.k * ranks.t) (h_gap : weights.halfGap ^ 3 ≤ (2 ^ stage) ^ 12)
    -- Local defect bounds
    {primary : ℕ} (h_primary_ne : primary ≠ 0) (h_primary : ∀ i, level.levelPrime i ∣ primary)
    (h_split_mod : ∀ j, level.levelPrime j ≡ 1 [MOD P.q₁ stage * P.d])
    (h_large : ∀ j, ∀ i ≤ ranks.m, ∀ σ : (P.E stage) →+* ℂ,
      windows.start i σ + 6 * (4 * ranks.t + (weights.halfGap ^ 2 + 1)) +
        ranks.r ^ 2 * ((ranks.r + ranks.t) * ranks.r + 1) ^ 2 + 2 < level.levelPrime j)
    (h_three_t : 3 * ranks.t ≤ weights.halfGap)
    (h_low : 2 * ranks.m * (2 * weights.halfGap) ≤ weights.halfGap ^ 2)
    (h_sizes : ∀ i ≤ ranks.m, CrystallineSizes (ranks.k * ranks.t) ranks.m weights.halfGap
      windows.otherBase windows.highBase (windows.shift i) (weights.halfGap ^ 2 + 1) (4 * ranks.t))
    (h_conductor_gap : P.q₁ stage * P.d + ranks.t < weights.halfGap)
    (h_inf : 4 ≤ Core.numInfPlaces (P.E stage))
    {r n Pair : Type} [Fintype r] [DecidableEq r] [Fintype n] [DecidableEq n]
    {pairRank : Pair → Type} [∀ a, Fintype (pairRank a)] [∀ a, DecidableEq (pairRank a)]
    {O O₀ : DescentPair (P.E stage) r n} {e₀ : MonoidAlgebra ℂ (O.ChosenGL r)} {Z : Submodule ℂ O.FormV}
    {pairData : ∀ a, LValueData (P.E stage) (pairRank a)} {pairRef : ∀ a, DescentPair (P.E stage) Unit (pairRank a)}
    {liftVector : ∀ a, (pairData a).descentPair.FormV}
    {occurs : (FinPlace (P.E stage) × ℕ → ℂ) → Prop} {R : Pair → GalRep p (P.E stage) Unit}
    {bound : NNReal} {projectionBound mainPairBound : ℝ}
    (h_char : O.u1Char = O₀.u1Char * ϑ.toAutChar)
    (h_lift_span : Z ≤ span ℂ {y ∈ Z |
      (∃ c, y ∈ (typeProjection O c).range ∧ level.IsLiftSetting ranks ω O c
        (LevelPlaces.ofFamilyAndFinset chosen ϑ.Q apart) ϑ.tamePart ∧
        (typeProjection O c).range ≤ (O.groupAlgAction e₀).range) ∧
      ∃ q, occurs q ∧ O.HasLiftHeckePolynomial y (fun w i ↦ q (w, i))})
    (h_summand : ∀ q, occurs q → ∃ T : GalRep p (P.E stage) r,
      IsConjSelfDualLiftTraceSummand level.placesAboveLevel level groupOrder ranks weights O₀
        (fun w i ↦ q (w, i)) T ∧
      ∃ (γ : Gal(Ω/(P.E stage))) (ζ : intQpBar p),
        HasDivisibleSelmerLengthLe level.placesAboveLevel ϑ.invAvatar T ϑ.Q γ ζ sel)
    (h_pair_char : ∀ a, (pairData a).descentPair.u1Char = (pairRef a).u1Char * ϑ.toAutChar)
    (h_pair_setting : ∀ a, level.IsLiftSetting ranks ω (pairData a).descentPair
      (fun _ ↦ Polynomial.X - 1) (LevelPlaces.ofFamilyAndFinset chosen ϑ.Q apart) ϑ.tamePart)
    (h_pair_rep : ∀ a, IsConjSelfDualLiftTraceSummand level.placesAboveLevel
      level groupOrder ranks weights (pairRef a) 1 (R a))
    (h_pair_selmer : ∀ a, ∃ (γ : Gal(Ω/(P.E stage))) (ζ : intQpBar p),
      HasDivisibleSelmerLengthLe level.placesAboveLevel ϑ.invAvatar (R a) ϑ.Q γ ζ sel)
    (h_line : ∀ a, ℂ ∙ liftVector a = ℂ ∙ (pairData a).pairLift)
    (h_free : ∀ a (g : Gf (P.E stage) Unit), classAut stdRatPoints (pairData a).chosenLevel g = ⊥)
    (h_projection_budget : (bound : ℝ) * log p ≤ projectionBound)
    (h_pair_budget : ∀ a, (bound : ℝ) * log p +
      padicValNat p (Nat.card (StdClasses (pairData a).chosenLevel)) * log p ≤ mainPairBound)
    (h_costs :
      let defect := tameCrystallineDefectBound p primary
        (tameDefectValuationCoefficient ranks.r ranks.t weights.halfGap)
        ranks.m ranks.k weights.halfGap windows.highBase
      let localDefect := localDefectPerRankBound (Core.numInfPlaces (P.E stage)) defect
      let oddBound := oddClassLengthBoundingInteger ranks.t
        (P.algebraMap_mem_cycloField (s := stage))
      let error := ribetErrorAtGroupVal ranks.t (Core.numInfPlaces (P.E stage)) (padicValNat p oddBound)
        (padicValNat p groupOrder) weights.halfGap
      ∀ {i k : Type} [Fintype i] [DecidableEq i] [Fintype k] [DecidableEq k]
        {Q : DescentPair (P.E stage) i k} {e : MonoidAlgebra ℂ (Q.ChosenGL i)} {U : Submodule ℂ Q.FormV} v d,
        IsLiftGenerator level ranks weights ω (LevelPlaces.ofFamilyAndFinset chosen ϑ.Q apart)
          groupOrder ϑ Q e U sel v d →
        Nat.card (Q.ChosenGL i) ∣ groupOrder ∧
          (∀ K ≤ stdLevel (P.E stage) k, ∀ g : Gf (P.E stage) k,
            Nat.card (classAut stdRatPoints K g) ∣ groupOrder) ∧
          liftValuationBound (card i) Q.rankDiff ram sel localDefect error + padicValNat p groupOrder ≤
            card i * bound) :
    HasProjectionAndPairingBounds ι.ιℓ O e₀ Z pairData liftVector projectionBound mainPairBound := by
  have h_cyclotomic := P.algebraMap_mem_cycloField (s := stage)
  exact HasProjectionAndPairingBounds.of_lift_summands ϑ apart h_level h_bad hϑ h_sel_ne_top
    windows h_windows
    (fun h_group ↦ eventually_exists_lettersReadThick_of_cyclotomicPlaces h_group
      h_sparse h_class h_degree h_cutoff h_gap)
    h_primary_ne h_primary
    (fun h_group j hj g ↦ mem_range_of_modEq_one h_group (hj.symm ▸ h_split_mod j) g)
    h_large h_three_t h_low h_sizes h_cyclotomic h_conductor_gap h_inf
    (oddClassLengthBoundingInteger_ne_zero ranks.t h_cyclotomic)
    (eventually_length_shaOdd_le (lengthBound := ranks.t) p h_cyclotomic)
    h_char h_lift_span h_summand h_pair_char h_pair_setting h_pair_rep h_pair_selmer
    h_line h_free h_projection_budget h_pair_budget
    (fun v d hv ↦ (h_costs v d hv).1) (fun v d hv ↦ (h_costs v d hv).2.1)
    (fun v d hv ↦ (h_costs v d hv).2.2)

end CyclotomicProjectionDenominators

end GoodTwists.Selmer
