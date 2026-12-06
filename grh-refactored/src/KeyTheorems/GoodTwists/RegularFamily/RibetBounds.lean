module

public import GaloisRepresentations.Selmer.Cyclotomic.Kolyvagin.OddSha
public import KeyTheorems.GoodTwists.Denominators.DenominatorBound
public import KeyTheorems.GoodTwists.Denominators.TaylorWilesPlaces
public import KeyTheorems.GoodTwists.LocalLoss.Basic
public import KeyTheorems.GoodTwists.LocalLoss.DefectBounds
public import KeyTheorems.GoodTwists.PrimeTriangles.EvenClasses
public import KeyTheorems.GoodTwists.RegularFamily.LevelGroupOrders

/-! # Odd classes and valuation allowances for the admissible level -/

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section

open GoodTwists

namespace GoodTwists.Selmer
open CyclotomicTower.Selmer MatrixAlgebra.Selmer NumberFields.Selmer PadicHodge.Selmer Selmer ThetaLift.Selmer

open Matrix Polynomial Fintype Module Filter ENNReal Finset CoeffRing
open IsDiscreteValuationRing (addVal)
open NeZero OddPart PadicInt Units

open scoped Classical in
/-- The least integer satisfying the odd-class bounds for a field embedded in the
cyclotomic field of the given conductor bounds the lengths in large coefficient
rings. Formerly `New.Selmer.eventually_length_shaOdd_le`. -/
lemma eventually_length_shaOdd_le {E : Type} [Field E] [NumberField E] [NumberField.IsCMField E]
    [Algebra E Ω] {conductor lengthBound : ℕ} [NeZero conductor] (p : ℕ) [ThePrime p]
    (h_cyclotomic : ∀ x : E, algebraMap E Ω x ∈ cycloField conductor) :
    ∀ᶠ O : CoeffRing p in atTop, ∀ e < lengthBound, ∀ ν : ℕ,
      length O (shaOdd p E O e ν) ≤
        addVal O (Nat.find (exists_length_shaOdd_le conductor lengthBound E h_cyclotomic)) := by
  obtain ⟨-, -, h_odd⟩ :=
    Nat.find_spec (exists_length_shaOdd_le conductor lengthBound E h_cyclotomic)
  exact (eventually_exists_isPrimitiveRoot _).mono fun O hO ↦ h_odd p O ⟨hO, inferInstance⟩

section LocalDefectSum

variable {E : Type} [Field E] [CMFieldWithRoot5040 E] {p : ℕ} [ThePrime p] [PadicIso p]
  {r : Type} [Fintype r] [DecidableEq r] {t lengthBound : ℕ}

omit [DecidableEq r] in
open NumberField in
/-- Sum the local degrees times the defect allowances for the main summand and
the characters. Formerly `New.Selmer.sum_index_mul_defectBound_le`. -/
lemma sum_index_mul_defectBound_le (defect : NNReal)
    (h_length : 0 < lengthBound) (hr : 1 ≤ card r) (ht : t ≤ lengthBound) :
    ∑ i : Option (Fin t), ∑ v : placesDividing E p,
      ((localChart p E v).toGp.range.index : ℝ≥0∞) *
        (card (SummandCoordIndex r i) * (defect / (if i = none then 1 else lengthBound : ℕ)) :
          NNReal) ≤
      card r * localDefectPerRankBound (Core.numInfPlaces E) defect := by
  classical
  -- The local degree at `v` counts the embeddings of `E` that belong to `v`, out of `2 f`.
  have h_degrees : ∑ v : placesDividing E p, (localChart p E v).toGp.range.index ≤ 2 * Core.numInfPlaces E :=
    calc
      _ = ∑ v : placesDividing E p, ∑ σ : E →+* ℂ with
            ∃ g : Gp p, complexEmbeddingOf ((localChart p E v).e.comp (algebraMap E Ω)) g = σ,
              1 := by
        simp [(localChart p E _).inducesPlace.2.index_eq_card_range, Fintype.card_subtype]
      _ ≤ 2 * Core.numInfPlaces E := by
        simpa [Embeddings.card, finrank_eq_two_mul_card_infinitePlace] using
          sum_complexEmbeddingOf_le fun _ : E →+* ℂ ↦ 1
  -- The characters together cost at most as much as the main summand.
  have h_blocks : ∑ i : Option (Fin t),
      (card (SummandCoordIndex r i) * (defect / (if i = none then 1 else lengthBound : ℕ)) :
        NNReal) ≤
      2 * card r * defect :=
    calc
      _ = card r * defect + t * (defect / lengthBound) := by simp [SummandCoordIndex]
      _ ≤ card r * defect + (card r * lengthBound : ℕ) * (defect / lengthBound) := by
        grw [ht, ← Nat.le_mul_of_pos_left lengthBound hr]
      _ = 2 * card r * defect := by
        push_cast
        field [Nat.cast_ne_zero.2 h_length.ne']
  calc
    _ = ((∑ v : placesDividing E p, (localChart p E v).toGp.range.index : ℕ) : ℝ≥0∞) *
          (∑ i : Option (Fin t), card (SummandCoordIndex r i) *
            (defect / (if i = none then 1 else lengthBound : ℕ)) : NNReal) := by
      rw [Nat.cast_sum, ENNReal.ofNNReal_finsetSum, Finset.sum_mul_sum, sum_comm]
    _ ≤ ((2 * Core.numInfPlaces E : ℕ) : ℝ≥0∞) * (2 * card r * defect : NNReal) := by gcongr
    _ = card r * localDefectPerRankBound (Core.numInfPlaces E) defect := by
      rw [localDefectPerRankBound]
      push_cast
      ring

end LocalDefectSum

/-- A larger string length and a larger common valuation bound the Ribet error.
Formerly `New.Selmer.ribetError_le_denominatorError`. -/
lemma ribetError_le_of_bounds {length stringLength levelPlaces oddVal groupVal halfGap h : ℕ}
    (ht : stringLength ≤ length) (hh : h ≤ groupVal) :
    ribetError stringLength levelPlaces oddVal groupVal (halfGap * h) (halfGap ^ 22 * h) ≤
      ribetError length levelPlaces oddVal groupVal (halfGap * groupVal) (halfGap ^ 22 * groupVal) := by
  unfold ribetError
  gcongr

open scoped NumberField in
/-- A generator of the cyclotomic image has bounded power differences.
For a small coefficient prime, use a Frobenius at the other level prime
and the given divisibility of its power differences. -/
lemma exists_cyclotomicGenerator_pow_sub_one_dvd_of_prime_powers
    {E : Type} [Field E] [CMFieldWithRoot5040 E]
    {conductor p length halfGap groupOrder : ℕ} [ThePrime p] [NeZero conductor]
    (h_cyclotomic : ∀ x : E, algebraMap E Ω x ∈ cycloField conductor)
    {q : Fin 2 → ℕ} (h_prime : ∀ i, (q i).Prime) (h_distinct : q 0 ≠ q 1)
    (h_norm : ∀ (w : FinPlace E) i, (q i : 𝓞 E) ∈ w.asIdeal → w.q = q i)
    (h_group : 0 < groupOrder)
    (h_power : ∀ i d, d ∈ Set.Ioo 0 length → q i ^ d - 1 ∣ groupOrder)
    (h_cond : conductor ≤ halfGap ^ 2) (h_length : length ≤ halfGap ^ 2) :
    ∃ γ : Gal(Ω/E), (cyclotomicChar Ω p).IsGeneratorModKer γ ∧
      ∀ d ∈ Set.Ioo 0 length,
        (cyclotomicChar Ω p γ ^ d).val - 1 ∣ p ^ cyclotomicLossExponent p (halfGap ^ 2) groupOrder := by
  have h_four : (2 ^ 2 : ℤ_[p]) = 4 := by norm_num
  obtain ⟨γ, hγ⟩ : ∃ γ : Gal(Ω/E), (cyclotomicChar Ω p).IsGeneratorModKer γ :=
    exists_isGeneratorModKer (continuous_cyclotomicChar (Γ := Gal(Ω/E)) p) fun g ↦ by
      simpa only [h_four] using four_dvd_cyclotomicChar_sub_one (E := E) (p := p) g
  refine ⟨γ, hγ, fun d hd ↦ cyclotomicChar_generator_pow_sub_one_dvd hγ ?_⟩
  by_cases hℓ : p ≤ halfGap ^ 2
  · let i := offPrimeLevelIndex q p
    let _ : Fact (q i).Prime := ⟨h_prime i⟩
    obtain ⟨v, hv⟩ := FinPlace.exists_natCast_mem E (q i)
    have h_off : (p : 𝓞 E) ∉ v.asIdeal := fun hp ↦
      offPrimeLevelIndex_ne h_distinct p ((FinPlace.charP_quotient v hv).eq _
        (FinPlace.charP_quotient v hp))
    obtain ⟨φ, hφ⟩ : ∃ φ : Gal(Ω/E), IsFrob (placeOver v) v.q φ :=
      v.isPlaceOver_placeOver.exists_isFrob (Gal(Ω/E))
    have h_cyc : (cyclotomicChar Ω p φ).val = q i := by
      rw [hφ.cyclotomicChar_eq p (v.isPlaceOver_placeOver.valuation_natCast_eq_one_iff.2 h_off),
        h_norm v i hv]
    simpa only [cyclotomicLossExponent, ite_eq_left hℓ] using
      pow_padicValNat_mem_cyclotomicPowerDifferenceIdeal φ (h_prime i).pos h_group h_cyc (h_power i d hd)
  · have h_coprime : p.Coprime conductor :=
      Nat.coprime_of_lt_prime (NeZero.ne _) (h_cond.trans_lt (lt_of_not_ge hℓ)) Fact.out
    have hd_lt : d < length := hd.2
    simpa only [cyclotomicLossExponent, ite_eq_right hℓ, pow_zero] using
      one_mem_cyclotomicPowerDifferenceIdeal h_cyclotomic h_coprime hd.1
        (by omega : d < p - 1)

/-! ## Standard data -/

/-- The cyclotomic image has a generator whose powers satisfy the loss bound.
Formerly `New.Selmer.exists_cyclotomicGenerator_pow_sub_one_dvd`. -/
lemma exists_cyclotomicGenerator_pow_sub_one_dvd {P : Parameters} {stage p : ℕ} [ThePrime p]
    [CMFieldWithRoot5040 (P.E stage)] {a : NumberField.RingOfIntegers (P.E stage)}
    {q : Fin 2 → ℕ} [∀ i, Fact (q i).Prime] {length rank halfGap : ℕ}
    (h_cyclotomic : ∀ x : P.E stage, algebraMap (P.E stage) Ω x ∈ cycloField (P.q₁ stage * P.d))
    (h_split : ∀ i, q i ≡ 1 [MOD P.q₁ stage * P.d])
    (h_norm : ∀ i, a * star a = q i * q i.rev ∧ (q i).Coprime (q i.rev))
    (h_distinct : q 0 ≠ q 1) (h_rank : length ≤ rank)
    (h_cond : P.q₁ stage * P.d ≤ halfGap ^ 2) (h_length : length ≤ halfGap ^ 2) :
    ∃ γ : Gal(Ω/P.E stage), (cyclotomicChar Ω p).IsGeneratorModKer γ ∧
      ∀ d ∈ Set.Ioo 0 length,
        (cyclotomicChar Ω p γ ^ d).val - 1 ∣
          p ^ cyclotomicLossExponent p (halfGap ^ 2)
            (residueLinearGroupOrder (FinPlace.ofAbovePrimeDividing a q) rank) := by
  exact exists_cyclotomicGenerator_pow_sub_one_dvd_of_prime_powers h_cyclotomic
    (fun i ↦ Fact.out) h_distinct (fun _ i hv ↦
      CyclotomicTower.Parameters.q_eq_of_modEq_one (h_split i) hv)
    (Nat.pos_of_ne_zero (NeZero.ne _))
    (fun _ _ hd ↦ levelPrime_pow_sub_one_dvd_residueLinearGroupOrder h_split h_norm
      ⟨hd.1, hd.2.le.trans h_rank⟩) h_cond h_length

end GoodTwists.Selmer
