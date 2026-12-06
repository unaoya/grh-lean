module

public import KeyTheorems.GoodTwists.RegularFamily.Twisting.TwistingTheorem
public import KeyTheorems.GoodTwists.RegularFamily.RepresentationData
public import NumberTheory.NumberFields.ClassField.Places.LargeResidueField
public import KeyTheorems.GoodTwists.RegularFamily.LocalExponents
public import KeyTheorems.GoodTwists.Selmer.AuxiliaryTwists
public import KeyTheorems.GoodTwists.Selmer.DivisibleTwists
public import KeyTheorems.GoodTwists.RegularFamily.Twisting.IntegralLValueMeasures
public import KeyTheorems.GoodTwists.RegularFamily.Twisting.ClassSums
public import AutomorphicTheory.ThetaLift.Chains.TameCharacterMeasures
public import KeyTheorems.GoodTwists.RegularFamily.SelmerHypothesesData
public import KeyTheorems.GoodTwists.LiftRepresentations.SelmerHypotheses
public import KeyTheorems.GoodTwists.Selmer.AuxiliaryPrimes
public import KeyTheorems.Exchange.DefiniteClassSums
public import AutomorphicTheory.AutomorphicForm.Levels.FirstFactorModulus
public import NumberTheory.ClassField.NumberTheory.Twists.TameTwists
public import NumberTheory.ClassField.NumberTheory.Twists.TrivialTwist
public import NumberTheory.ClassField.NumberTheory.Twists.LValues.CriticalPairRatios
public import MainProof.Data.CriticalPairs
public import MainProof.Data.CharacterLiftNorm
public import AutomorphicTheory.ThetaLift.Kernels.DefiniteKernelSize
public import AutomorphicTheory.ThetaLift.PairLifts.AlgebraicPartIntegrality
public import New.LowerBound.NormalizedChainVolume.ClassNumberBounds
public import KeyTheorems.GoodTwists.Periods.DeterminantKernel
public import AutomorphicTheory.ThetaLift.PairLifts.AlgebraicPart
public import KeyTheorems.Exchange.NumberTheory.Twists.LValueRatios
public import KeyTheorems.Exchange.SiegelWeil.Tower.FiniteTateIntegral
public import GaloisRepresentations.Selmer.GaloisRep.LocalGlobal.HeckeBaseChange
public import MainProof.Data.ExchangeModuli
public import KeyTheorems.GoodTwists.RegularFamily.Twisting.DeterminantPeriodMeasures
public import KeyTheorems.GoodTwists.RegularFamily.Twisting.MainSummands

/-!
# The twisting theorem

The general twisting theorem is applied to the Selmer data of finitely many representations of
main-summand type and to the Stickelberger systems of the ramified pairs, and the Galois character
it gives is read as the `p`-adic avatar of a tame character.

* `GoodTwists.Selmer.SelmerDatum.TwistedLengthLe.hasDivisibleSelmerLengthLe`: a bound for the twisted
  Selmer group of a datum bounds the crystalline Selmer group of the twisted representation.
* `GoodTwists.Selmer.exists_mFoldTwist_for_two_families_at_splitLevel`: one tame character whose powers
  have small ramification, short Selmer groups on the two families of main summands, and bounded
  inverse norms of critical `L`-value ratios.

Notions from other files:
* `GoodTwists.Selmer.HasDivisibleSelmerLengthLe`: a bound for the length of the Selmer group of a twisted
  representation with coefficients in `Frac(O) / O`.
* `GoodTwists.Selmer.IsConjSelfDualWithInertiaBounds`: the hypotheses on an `p`-adic representation of the Galois group
  of `D.E` under which its Selmer groups are estimated.
* `GoodTwists.Selmer.SelmerDatum`: a lattice `T` with Galois action, local conditions and an inertial
  element that acts by a scalar.
* `twistRamificationAllowance`, `twistedSelmerLengthBudget`, and `inverseRatioValuationAwayFromPrime`:
  the geometric, Selmer length and inverse-ratio allowances at each prime.
* `New.Data.MFoldTwist`: a tame character whose tame part has non-trivial `n`-th power at every
  place of its modulus `Q`, for `1 ≤ n ≤ D.m`.
* `New.Data.CriticalPair.ratio`: the ratio `|L(z, (νϑ^s)⁻¹)| / |L(z, ν⁻¹)|` for a sign `s`, without
  the Euler factors at the chosen places, the modulus and their conjugates.

## Relation to the literature

For finitely many main summands of Galois representations of lifts, one finite-order anticyclotomic
twist ramified at new primes makes, for each of its first m powers, all Selmer groups short and the
ratios of twisted to untwisted Hecke values barely divisible by p. This limits congruences. Twists
of p-power order at new primes that kill a Selmer group or keep L-values barely divisible are known
in the literature. Related work: Mazur–Rubin, Diophantine stability, 2018; Kriz–Nordentoft,
Horizontal p-adic L-functions, 2023; Hida, Non-vanishing modulo p of Hecke L-values, 2004.
-/

open New Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section

open GoodTwists

namespace GoodTwists.Selmer

open ClassField.Selmer CyclotomicTower.Selmer MatrixAlgebra.Selmer NumberFields.Selmer PadicHodge.Selmer Selmer ThetaLift.Selmer
open scoped NNReal ENNReal

open NumberField in
/-- At a split level, one multi-fold twist with `p.Coprime τ.normQ` bounds both families'
twisted Selmer lengths and gives
`‖ιℓ (pair.ratio ξ.toTameChar u)⁻¹‖ ≤ exp (inverseRatioValuationAtLevelPrime p w.q ε * log p)`.
Use the determinant-period modulus with exponent two at the allowed places
and exponent one at the places in the tame support. -/
private theorem exists_mFoldTwist_for_two_families_at_splitLevel
    {P : Parameters} {s p modulus m : ℕ} [ThePrime p] [PadicIso p] [NeZero modulus]
    {A B r₀ r₁ : Type} [Finite A] [Finite B]
    [Fintype r₀] [DecidableEq r₀] [Fintype r₁] [DecidableEq r₁]
    {R₀ : A → GalRep p (P.E s) r₀} {R₁ : B → GalRep p (P.E s) r₁}
    {level : LiftLevel (P.E s)} {groupOrder : ℕ} {ranks : LiftRankBounds}
    {weights : LiftWeightSchedule (P.E s)}
    {allowed : Set (FinPlace (P.E s))} {pointUpper : ℕ} {weightUpper : ℝ}
    [Finite (CriticalPair (P.E s) allowed pointUpper weightUpper)] {ε : ℝ≥0}
    (hm : 1 ≤ m) (hε : 0 < ε)
    -- The main summands and the split level.
    (h₀ : ∀ i : A, ∃ (t : ℕ) (J : (P.E s →+* ℂ) → Multiset ℤ),
      IsConjSelfDualWithInertiaBounds (placesAbovePrimes (P.E s) level.levelPrime)
        level groupOrder ranks weights t J (R₀ i))
    (h₁ : ∀ i : B, ∃ (t : ℕ) (J : (P.E s →+* ℂ) → Multiset ℤ),
      IsConjSelfDualWithInertiaBounds (placesAbovePrimes (P.E s) level.levelPrime)
        level groupOrder ranks weights t J (R₁ i))
    {a : 𝓞 (P.E s)}
    (h_splitNorm : P.IsSplitPrimeProductNorm s level.levelPrime a)
    (h_order : groupOrder = residueLinearGroupOrder
      (FinPlace.ofAbovePrimeDividing a level.levelPrime)
      (ranks.r * ranks.t)) (ht : 0 < ranks.t)
    -- Ramification and the reference place for the critical-point measures.
    {w : FinPlace (P.E s)} (hw : w ∈ level.chosenPlaces)
    (hwℓ : w ∈ placesAbovePrimes (P.E s) level.levelPrime \ placesDividing (P.E s) p)
    (h_allowed : allowed ⊆ placesAbovePrimes (P.E s) level.levelPrime)
    (hw_allowed : w ∈ allowed) (h_conj : ∀ v ∈ allowed, star v ∉ allowed)
    (atLargerPoint : ∀ pair : CriticalPair (P.E s) allowed pointUpper weightUpper,
      2 ≤ pair.z → TameChar (P.E s) modulus → ℂ)
    -- The integral algebraic part and its interpolation at the larger critical points.
    (h_measure : ∀ (pair : CriticalPair (P.E s) allowed pointUpper weightUpper) hz,
      pair.IsIntegralLValueMeasure (atLargerPoint pair hz))
    -- The modulus and the arithmetic data of the determinant period at point one.
    (h_finite : allowed.Finite)
    (h_aut : ∀ x : Gf (P.E s) (Fin 2),
      Nat.card (classAut stdRatPoints (stdLevel (P.E s) (Fin 2)) x) ∣ groupOrder)
    (h_level_dvd : ∀ i, level.levelPrime i ∣ modulus) :
    let bad := badPlaces (P.E s) (p * modulus)
    ∃ τ : ClassField.MFoldTwist (P.E s) modulus m, p.Coprime τ.normQ ∧ ∀ j : Set.Icc 1 m,
      let ξ := τ.powTwist j
      IsAuxTwist bad ξ.Q ξ.invAvatar ε ∧
      (∀ i : A, ∃ (γ : Gal(Ω/P.E s)) (ζ : intQpBar p),
        HasDivisibleSelmerLengthLe (placesAbovePrimes (P.E s) level.levelPrime)
          ξ.invAvatar (R₀ i) ξ.Q γ ζ
            (twistedSelmerLengthBudget p (Core.numInfPlaces (P.E s)) ranks.r groupOrder ε)) ∧
      (∀ i : B, ∃ (γ : Gal(Ω/P.E s)) (ζ : intQpBar p),
        HasDivisibleSelmerLengthLe (placesAbovePrimes (P.E s) level.levelPrime)
          ξ.invAvatar (R₁ i) ξ.Q γ ζ
            (twistedSelmerLengthBudget p (Core.numInfPlaces (P.E s)) ranks.r groupOrder ε)) ∧
      ∀ (pair : CriticalPair (P.E s) allowed pointUpper weightUpper) (u : ℤˣ), pair.IsRamified →
        ‖(ιℓ (pair.ratio ξ.toTameChar u)⁻¹ : PadicAlgCl p)‖ ≤
          Real.exp (inverseRatioValuationAtLevelPrime p w.q ε * Real.log p) := by
  intro bad
  have h_bad : ↑(placesDividing (P.E s) p) ∪ placesAbovePrimes (P.E s) level.levelPrime ⊆ ↑bad := by
    intro w hw
    suffices hmem : ↑(p * modulus) ∈ w.asIdeal by
      simpa [bad, badPlaces] using hmem
    obtain hp | ⟨i, hi⟩ := hw
    · simpa using w.asIdeal.mul_mem_right _ hp
    · exact w.asIdeal.mem_of_dvd (Nat.cast_dvd_cast ((h_level_dvd i).mul_left p)) hi
  let : ∀ i : A ⊕ B, Fintype (i.elim (fun _ ↦ r₀) (fun _ ↦ r₁)) := fun
    | .inl _ => inferInstanceAs (Fintype r₀)
    | .inr _ => inferInstanceAs (Fintype r₁)
  let : ∀ i : A ⊕ B, DecidableEq (i.elim (fun _ ↦ r₀) (fun _ ↦ r₁)) := fun
    | .inl _ => inferInstanceAs (DecidableEq r₀)
    | .inr _ => inferInstanceAs (DecidableEq r₁)
  let S : ∀ i : A ⊕ B, GalRep p (P.E s) (i.elim (fun _ ↦ r₀) (fun _ ↦ r₁))
    | .inl a => R₀ a
    | .inr b => R₁ b
  have hS₀ : placesDividing (P.E s) p ⊆ bad := Set.subset_union_left.trans h_bad
  have hg₀ : (w.isPlaceOver_placeOver.tameGenerator : Gal(Ω/P.E s)) ∈
      inertiaAbove (bad \ placesDividing (P.E s) p) :=
    ⟨w, ⟨h_bad (.inr hwℓ.1), hwℓ.2⟩, placeOver w, w.isPlaceOver_placeOver, Subtype.property _⟩
  obtain ⟨O, T, h_lattice, h_places, h_crys, hβ, h_level⟩ :=
    exists_selmerData_isTorsionLevel_of_splitLevel
      (R := S) (Sum.forall.2 ⟨h₀, h₁⟩) h_splitNorm h_order ht h_bad hw hwℓ
  have h_outside (v : FinPlace (P.E s)) (hv : v ∉ bad) :
      v ∉ placesDividing (P.E s) p ∧ v ∉ allowed ∧ star v ∉ allowed := by
    refine ⟨fun h ↦ hv (h_bad (.inl h)), fun h ↦ hv (h_bad (.inr (h_allowed h))), ?_⟩
    exact fun h ↦ hv (h_bad (.inr ((star_mem_placesAbovePrimes level.levelPrime).1 (h_allowed h))))
  let primary := level.levelPrime 0 * level.levelPrime 1
  have h_primary : primary ≠ 0 := mul_ne_zero (h_splitNorm.prime 0).ne_zero (h_splitNorm.prime 1).ne_zero
  have h_group : groupOrder ≠ 0 := by
    let : ∀ i, Fact (level.levelPrime i).Prime := fun i ↦ ⟨h_splitNorm.prime i⟩
    rw [h_order]
    exact NeZero.ne _
  have h_away (ϑ : TameChar (P.E s) modulus) (v : FinPlace (P.E s)) (hv : v ∈ ϑ.Q) :
      v ∉ allowed ∧ star v ∉ allowed := by
    have h_not_above : v ∉ placesAbovePrimes (P.E s) level.levelPrime := by
      rintro ⟨i, hi⟩
      exact ϑ.notMem_Q_of_natCast_mem (h_level_dvd i) hi hv
    exact ⟨fun h ↦ h_not_above (h_allowed h),
      fun h ↦ h_not_above ((star_mem_placesAbovePrimes level.levelPrime).1 (h_allowed h))⟩
  have h_disjoint (ϑ : TameChar (P.E s) modulus) : Disjoint allowed (ϑ.Q : Set (FinPlace (P.E s))) :=
    Set.disjoint_right.2 fun v hv ↦ (h_away ϑ v hv).1
  let : Fintype allowed := h_finite.fintype
  have h_apart (ϑ : TameChar (P.E s) modulus) :
      IsConjApart (Sum.elim (Subtype.val : allowed → FinPlace (P.E s))
        (Subtype.val : ϑ.Q → FinPlace (P.E s))) := by
    refine ⟨Subtype.val_injective.sumElim Subtype.val_injective (fun u v h ↦
      (h_away ϑ v v.prop).1 (h ▸ u.prop)), ?_⟩
    rintro (u | u) (v | v) h
    · exact h_conj u u.prop (h.symm ▸ v.prop)
    · have hv : star (v : FinPlace (P.E s)) = u := by
        change star (u : FinPlace (P.E s)) = v at h
        rw [← h, star_star]
      exact (h_away ϑ v v.prop).2 (hv.symm ▸ u.prop)
    · exact (h_away ϑ u u.prop).2 (h.symm ▸ v.prop)
    · exact ϑ.star_notMem u u.prop (h.symm ▸ v.prop)
  let periodModulus (ϑ : TameChar (P.E s) modulus) : Modulus (P.E s) :=
    (LevelPlaces.ofFamilyAndFinset (Subtype.val : allowed → FinPlace (P.E s)) ϑ.Q
      (h_apart ϑ)).levelModulus 2
  have h_support (ϑ : TameChar (P.E s) modulus) :
      (periodModulus ϑ).places = allowed ∪ (ϑ.Q : Set (FinPlace (P.E s))) := by
    simp [periodModulus, Weil.Rows.places_levelModulus, LevelPlaces.ofFamilyAndFinset]
  have h_same (ϑ ϑ' : TameChar (P.E s) modulus) (hQ : ϑ'.Q = ϑ.Q) :
      periodModulus ϑ' = periodModulus ϑ := by
    cases ϑ with | mk Q μ h_star h_coprime =>
      cases ϑ' with | mk Q' μ' h_star' h_coprime' =>
        change Q' = Q at hQ
        subst Q'
        rfl
  have h_mem_primary : (primary : 𝓞 (P.E s)) ∈ ∏ v : allowed, (v : FinPlace (P.E s)).asIdeal := by
    apply (UnitaryGroups.mem_prod_finPlace_iff Subtype.val_injective).2
    intro v
    obtain ⟨i, hi⟩ := h_allowed v.prop
    simp only [primary, Nat.cast_mul]
    fin_cases i
    · exact Ideal.mul_mem_right _ _ hi
    · exact Ideal.mul_mem_left _ _ hi
  have h_mem_modulus (ϑ : TameChar (P.E s) modulus) :
      (↑(ϑ.normQ * primary ^ 2) : 𝓞 (P.E s)) ∈ (periodModulus ϑ).ideal := by
    change _ ∈ (∏ v : allowed, (v : FinPlace (P.E s)).asIdeal) ^ 2 *
      ∏ v : ϑ.Q, (v : FinPlace (P.E s)).asIdeal
    simp only [TameChar.normQ, TameChar.normQ_eq_prod_places, Nat.cast_mul, Nat.cast_pow, Nat.cast_prod]
    exact Ideal.mul_mem_mul_rev (Ideal.pow_mem_pow h_mem_primary 2)
      (Ideal.prod_mem_prod fun v _ ↦ Ideal.absNorm_mem v.1.1)
  have h_nonempty (ϑ : TameChar (P.E s) modulus) : Nonempty ↑(periodModulus ϑ).places :=
    ⟨⟨w, by rw [h_support]; exact Or.inl hw_allowed⟩⟩
  have h_larger (pair : CriticalPair (P.E s) allowed pointUpper weightUpper) (hz : 2 ≤ pair.z) :
      pair.IsTwistMeasure {pair.z} 0 (atLargerPoint pair hz) := by
    exact ClassField.CriticalPair.isTwistMeasure_of_mul_L hz h_finite h_away (h_measure pair hz)
  obtain ⟨τ, h_coprime, hτ⟩ := exists_mFoldTwist_of_selmerData
    (m := m) (ε := ε) (B := 4 * ellVal (w.q - 1 : PadicAlgCl p))
    (fun (a : {pair : CriticalPair (P.E s) allowed pointUpper weightUpper // pair.IsRamified} × ℤˣ) ξ ↦
      ellVal (ιℓ (a.1.val.ratio ξ.toTameChar a.2))) hm hε
    T hS₀ hg₀ h_lattice h_places h_crys hβ h_level fun ⟨⟨pair, hp⟩, u⟩ ↦
      exists_stickelbergerSystem_ellVal_le_of_criticalTwistMeasures h_outside hw_allowed (h_conj w hw_allowed) hwℓ.2
        ((hp w).2 hw_allowed) u (atLargerPoint pair)
        (fun ϑ ↦ pair.detPeriodMeasure primary groupOrder (periodModulus ϑ) ϑ) (h_larger pair)
        (fun hz ↦ pair.isTwistMeasure_detPeriodMeasure hp hz h_finite periodModulus
          h_primary h_group h_support h_same h_mem_modulus h_aut h_nonempty h_disjoint)
  have h_cast : ((w.q - 1 : ℕ) : PadicAlgCl p) = (w.q : PadicAlgCl p) - 1 := by
    rw [Nat.cast_sub w.one_le_q, Nat.cast_one]
  refine ⟨τ, h_coprime, fun j ↦ ?_⟩
  obtain ⟨h_aux, h_length, h_ratio⟩ := hτ j
  have h_length' (i : A ⊕ B) :
      ∃ (γ : Gal(Ω/P.E s)) (ζ : intQpBar p),
        HasDivisibleSelmerLengthLe (placesAbovePrimes (P.E s) level.levelPrime)
          (τ.powTwist j).invAvatar (S i) (τ.powTwist j).Q γ ζ
            (twistedSelmerLengthBudget p (Core.numInfPlaces (P.E s)) ranks.r groupOrder ε) := by
    simpa [twistedSelmerLengthBudget] using h_length i
  refine ⟨h_aux, fun a ↦ h_length' (.inl a), fun b ↦ h_length' (.inr b), fun pair u hp ↦ ?_⟩
  have h_val : ellVal (ιℓ (pair.ratio (τ.powTwist j).toTameChar u) : PadicAlgCl p) ≤
      (4 * padicValNat p (w.q - 1) : ℝ≥0∞) + ε := by
    simpa only [← h_cast, ellVal_natCast (Nat.sub_ne_zero_of_lt w.one_lt_q)] using
      h_ratio (⟨pair, hp⟩, u)
  refine New.Selmer.norm_inv_le_exp_of_ellVal_le (p := p) (x := pair.ratio (τ.powTwist j).toTameChar u)
    (c := 4 * padicValNat p (w.q - 1) + ε) ?_
  simpa only [ENNReal.coe_add, ENNReal.coe_mul, ENNReal.coe_ofNat, ENNReal.coe_natCast] using h_val

open NumberField in
/-- The level generator selects a reference place over the level prime away
from `p`. The twist bounds the two Selmer families and gives the inverse-ratio
logarithmic allowance at that prime. -/
theorem exists_mFoldTwist_for_two_families_of_generator
    {P : Parameters} {s p modulus m : ℕ} [ThePrime p] [PadicIso p] [NeZero modulus]
    {A B r₀ r₁ : Type} [Finite A] [Finite B]
    [Fintype r₀] [DecidableEq r₀] [Fintype r₁] [DecidableEq r₁]
    {R₀ : A → GalRep p (P.E s) r₀} {R₁ : B → GalRep p (P.E s) r₁}
    {level : LiftLevel (P.E s)} {groupOrder : ℕ} {ranks : LiftRankBounds}
    {weights : LiftWeightSchedule (P.E s)}
    {allowed : Set (FinPlace (P.E s))} {pointUpper : ℕ} {weightUpper : ℝ}
    [Finite (CriticalPair (P.E s) allowed pointUpper weightUpper)] {ε : ℝ≥0}
    (hm : 1 ≤ m) (hε : 0 < ε)
    -- The main summands and the split level.
    (h₀ : ∀ i : A, ∃ (t : ℕ) (J : (P.E s →+* ℂ) → Multiset ℤ),
      IsConjSelfDualWithInertiaBounds (placesAbovePrimes (P.E s) level.levelPrime)
        level groupOrder ranks weights t J (R₀ i))
    (h₁ : ∀ i : B, ∃ (t : ℕ) (J : (P.E s →+* ℂ) → Multiset ℤ),
      IsConjSelfDualWithInertiaBounds (placesAbovePrimes (P.E s) level.levelPrime)
        level groupOrder ranks weights t J (R₁ i))
    {a : 𝓞 (P.E s)}
    (h_splitNorm : P.IsSplitPrimeProductNorm s level.levelPrime a)
    (h_order : groupOrder = residueLinearGroupOrder
      (FinPlace.ofAbovePrimeDividing a level.levelPrime)
      (ranks.r * ranks.t)) (ht : 0 < ranks.t)
    -- Ramification and the reference place for the critical-point measures.
    (h_chosen : level.chosenPlaces =
      {v | a ∈ v.asIdeal})
    (h_allowed : allowed = level.chosenPlaces)
    (atLargerPoint : ∀ pair : CriticalPair (P.E s) allowed pointUpper weightUpper,
      2 ≤ pair.z → TameChar (P.E s) modulus → ℂ)
    -- The integral algebraic part and its interpolation at the larger critical points.
    (h_measure : ∀ (pair : CriticalPair (P.E s) allowed pointUpper weightUpper) hz,
      pair.IsIntegralLValueMeasure (atLargerPoint pair hz))
    -- The modulus and the arithmetic data of the determinant period at point one.
    (h_aut : ∀ x : Gf (P.E s) (Fin 2),
      Nat.card (classAut stdRatPoints (stdLevel (P.E s) (Fin 2)) x) ∣ groupOrder)
    (h_level_dvd : ∀ i, level.levelPrime i ∣ modulus) :
    let bad := badPlaces (P.E s) (p * modulus)
    ∃ τ : ClassField.MFoldTwist (P.E s) modulus m, p.Coprime τ.normQ ∧ ∀ j : Set.Icc 1 m,
      let ξ := τ.powTwist j
      IsAuxTwist bad ξ.Q ξ.invAvatar ε ∧
      (∀ i : A, ∃ (γ : Gal(Ω/P.E s)) (ζ : intQpBar p),
        HasDivisibleSelmerLengthLe (placesAbovePrimes (P.E s) level.levelPrime)
          ξ.invAvatar (R₀ i) ξ.Q γ ζ
            (twistedSelmerLengthBudget p (Core.numInfPlaces (P.E s)) ranks.r groupOrder ε)) ∧
      (∀ i : B, ∃ (γ : Gal(Ω/P.E s)) (ζ : intQpBar p),
        HasDivisibleSelmerLengthLe (placesAbovePrimes (P.E s) level.levelPrime)
          ξ.invAvatar (R₁ i) ξ.Q γ ζ
            (twistedSelmerLengthBudget p (Core.numInfPlaces (P.E s)) ranks.r groupOrder ε)) ∧
      ∀ (pair : CriticalPair (P.E s) allowed pointUpper weightUpper) (u : ℤˣ), pair.IsRamified →
        ‖(ιℓ (pair.ratio ξ.toTameChar u)⁻¹ : PadicAlgCl p)‖ ≤
          Real.exp (inverseRatioLogAtPrime p level.levelPrime ε) := by
  intro bad
  subst allowed
  have h_prod : a * star a = (level.levelPrime 0 * level.levelPrime 1 : ℕ) := by
    simpa only [Fin.prod_univ_two] using h_splitNorm.mul_star
  let _ (i : Fin 2) : Fact (level.levelPrime i).Prime := ⟨h_splitNorm.prime i⟩
  let : NeZero (level.levelPrime 0 * level.levelPrime 1) :=
    ⟨mul_ne_zero (h_splitNorm.prime 0).ne_zero (h_splitNorm.prime 1).ne_zero⟩
  have h_factors := h_splitNorm.mul_star_eq_prime_mul_coprime
  let w := offPrimeChosenPlace h_splitNorm.modEq_one h_factors p
  obtain ⟨hw, hw_off, hw_norm⟩ := offPrimeChosenPlace_spec h_splitNorm.modEq_one h_factors p
    (h_splitNorm.injective.ne Fin.zero_ne_one)
  have h_level : level.IsSplit := by
    cases level
    cases h_chosen
    exact liftLevel_isSplit_of_generator h_splitNorm.modEq_one h_factors h_splitNorm.injective
  have hw_chosen : w ∈ level.chosenPlaces := h_chosen.symm ▸ hw
  obtain ⟨τ, h_coprime, hτ⟩ := exists_mFoldTwist_for_two_families_at_splitLevel
    hm hε h₀ h₁ h_splitNorm h_order ht hw_chosen hw_off
    (fun _ h ↦ h_level.chosen_above_level h) hw_chosen h_level.chosen_conj_disjoint
    atLargerPoint h_measure
    (h_chosen.symm ▸ FinPlace.finite_divisors_of_mul_star_eq_natCast h_prod) h_aut h_level_dvd
  refine ⟨τ, h_coprime, fun j ↦ ⟨(hτ j).1, (hτ j).2.1, (hτ j).2.2.1, ?_⟩⟩
  have h_ratio := (hτ j).2.2.2
  have hw_q : w.q = level.levelPrime (offPrimeLevelIndex level.levelPrime p) := hw_norm
  rw [hw_q] at h_ratio
  exact h_ratio

end GoodTwists.Selmer
