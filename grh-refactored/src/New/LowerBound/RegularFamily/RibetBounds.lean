module

public import New.GoodTwists.Denominators.DenominatorBound
public import New.GoodTwists.LocalExponents
public import New.LowerBound.RegularFamily.CrystallineDefectData

/-! # Odd classes and valuation allowances for the admissible level -/

@[expose] public section

namespace New.Selmer

open Matrix Polynomial Fintype Module Filter ENNReal Finset CoeffRing
open IsDiscreteValuationRing (addVal)
open NeZero OddPart PadicInt Units

section Constants

variable {P : Parameters} (D : Data P) (ℓ : ℕ)

open scoped Classical in
/-- For every sufficiently large coefficient ring `O`, the valuation of `oddClassBound D` bounds
the length of the odd classes `shaOdd` in `(O/ℓ^ν)(-e)`, for all `e < t` and all `ν`. -/
lemma eventually_length_shaOdd_le [ThePrime ℓ] : ∀ᶠ O : CoeffRing ℓ in atTop, ∀ e < D.t, ∀ ν : ℕ,
    length O (shaOdd ℓ D.E O e ν) ≤ addVal O (oddClassBound D) := by
  obtain ⟨-, -, h_odd⟩ :=
    (Nat.find_spec (exists_length_shaOdd_le D.cyclotomicConductor D.t D.E D.algebraMap_mem_cycloField))
  exact (eventually_exists_isPrimitiveRoot _).mono fun O hO ↦ h_odd ℓ O ⟨hO, inferInstance⟩

variable {D ℓ}

/-- Let `1 ≤ r' ≤ D.r` and `t' ≤ D.t`. Let `sel` and `ram` be at most the allowance
`e'_ℓ = twistError ℓ D`. Then `sel + 2 t' ram + r' loc_ℓ + e_ℓ + v_ℓ(N) ≤ r' β_ℓ`. Here
`N = D.chosenGroupOrder` is a product of orders of general linear groups over residue fields,
`loc_ℓ = localDefectBound D ℓ` bounds the local defect above `ℓ` per unit of rank,
`e_ℓ = denominatorError D ℓ` is an error term, and `β_ℓ = clearingBound D ℓ` is by definition
`loc_ℓ + (1 + 2 D.t) e'_ℓ + e_ℓ + v_ℓ(N)`. -/
lemma add_denominatorError_le_mul_clearingBound {r' t' : ℕ} (hr' : r' ∈ Set.Icc 1 D.r)
    (ht' : t' ≤ D.t) {sel ram : ℝ≥0∞} (h_sel : sel ≤ twistError ℓ D)
    (h_ram : ram ≤ twistError ℓ D) :
    sel + 2 * t' * ram + r' * localDefectBound D ℓ + denominatorError D ℓ +
      padicValNat ℓ D.chosenGroupOrder ≤ r' * clearingBound D ℓ := by
  set err : ℝ≥0∞ := ↑(twistError ℓ D)
  set loc : ℝ≥0∞ := ↑(localDefectBound D ℓ)
  set v : ℝ≥0∞ := ↑(padicValNat ℓ D.chosenGroupOrder)
  have h_one : (1 : ℝ≥0∞) ≤ r' := Nat.one_le_cast.2 hr'.1
  calc
    _ ≤ err + 2 * D.t * err + r' * loc + denominatorError D ℓ + v := by gcongr
    _ = r' * loc + 1 * ((1 + 2 * D.t) * err + denominatorError D ℓ + v) := by ring
    _ ≤ r' * loc + r' * ((1 + 2 * D.t) * err + denominatorError D ℓ + v) := by gcongr
    _ = r' * clearingBound D ℓ := by
      simp [clearingBound, err, loc, v, mul_add,
        add_assoc]

end Constants

section LocalDefectSum

variable {P : Parameters} {D : Data P} {ℓ : ℕ} [ThePrime ℓ] [PadicIso ℓ]
  {r : Type} [Fintype r] [DecidableEq r] {t : ℕ}

omit [DecidableEq r] in
open NumberField in
/-- At each place `v` above `ℓ`, a summand costs the local degree (the index of the decomposition
group in the absolute Galois group of `ℚ_ℓ`) times its rank times the explicit number
`defectBound D ℓ`, divided by `D.t` for a character. For a main summand of rank `r' = card r ≥ 1`
and `t ≤ D.t` characters the total is at most `r' · localDefectBound D ℓ`. -/
lemma sum_index_mul_defectBound_le (hr : 1 ≤ card r) (ht : t ≤ D.t) :
    ∑ i : Option (Fin t), ∑ v : placesDividing D.E ℓ,
      ((localChart ℓ D.E v).toGp.range.index : ℝ≥0∞) *
        (card (SummandCoordIndex r i) * (defectBound D ℓ / (if i = none then 1 else D.t : ℕ)) :
          NNReal) ≤
      card r * localDefectBound D ℓ := by
  classical
  -- The local degree at `v` counts the embeddings of `E` that belong to `v`, out of `2 f`.
  have h_degrees : ∑ v : placesDividing D.E ℓ, (localChart ℓ D.E v).toGp.range.index ≤ 2 * D.f :=
    calc
      _ = ∑ v : placesDividing D.E ℓ, ∑ σ : D.E →+* ℂ with
            ∃ g : Gp ℓ, complexEmbeddingOf ((localChart ℓ D.E v).e.comp (algebraMap D.E Ω)) g = σ,
              1 := by
        simp [(localChart ℓ D.E _).inducesPlace.2.index_eq_card_range, Fintype.card_subtype]
      _ ≤ 2 * D.f := by
        simpa [Embeddings.card, finrank_eq_two_mul_card_infinitePlace] using
          sum_complexEmbeddingOf_le fun _ : D.E →+* ℂ ↦ 1
  -- The main summand costs `r' defectBound`, and the characters together cost at most as much.
  have h_blocks : ∑ i : Option (Fin t),
      (card (SummandCoordIndex r i) * (defectBound D ℓ / (if i = none then 1 else D.t : ℕ)) :
        NNReal) ≤
      2 * card r * defectBound D ℓ :=
    calc
      _ = card r * defectBound D ℓ + t * (defectBound D ℓ / D.t) := by simp [SummandCoordIndex]
      _ ≤ card r * defectBound D ℓ + (card r * D.t : ℕ) * (defectBound D ℓ / D.t) := by
        grw [ht, ← Nat.le_mul_of_pos_left D.t hr]
      _ = 2 * card r * defectBound D ℓ := by
        push_cast
        field [Nat.cast_ne_zero.2 D.t_odd.pos.ne']
  calc
    _ = ((∑ v : placesDividing D.E ℓ, (localChart ℓ D.E v).toGp.range.index : ℕ) : ℝ≥0∞) *
          (∑ i : Option (Fin t), card (SummandCoordIndex r i) *
            (defectBound D ℓ / (if i = none then 1 else D.t : ℕ)) : NNReal) := by
      rw [Nat.cast_sum, ENNReal.ofNNReal_finsetSum, Finset.sum_mul_sum, sum_comm]
    _ ≤ ((2 * D.f : ℕ) : ℝ≥0∞) * (2 * card r * defectBound D ℓ : NNReal) := by gcongr
    _ = card r * localDefectBound D ℓ := by
      rw [localDefectBound]
      push_cast
      ring

end LocalDefectSum

section Comparison

variable {P : Parameters} {D : Data P} {ℓ : ℕ} [ThePrime ℓ]

omit [ThePrime ℓ] in
/-- The valuation costs of the standard triangle fit the denominator allowance. -/
lemma ribetError_le_denominatorError {stringLength h : ℕ} (ht : stringLength ≤ D.t)
    (hh : h ≤ padicValNat ℓ D.chosenGroupOrder) :
    ribetError stringLength (4 * D.f) (padicValNat ℓ (oddClassBound D))
      (padicValNat ℓ D.chosenGroupOrder) (D.halfGap * h) (D.halfGap ^ 22 * h) ≤ denominatorError D ℓ := by
  unfold ribetError denominatorError
  calc
    _ ≤ D.t * padicValNat ℓ (oddClassBound D) + 2 * (4 * D.f) * D.t * padicValNat ℓ D.chosenGroupOrder +
          2 * padicValNat ℓ D.chosenGroupOrder +
          ((4 * D.t + 1) * (D.halfGap ^ 22 * padicValNat ℓ D.chosenGroupOrder) +
            D.halfGap * padicValNat ℓ D.chosenGroupOrder) := by gcongr
    _ = _ := by ring

end Comparison

/-- A generator of the cyclotomic image exists and satisfies the explicit loss bound. -/
lemma exists_cyclotomicGenerator_pow_sub_one_dvd {P : Parameters} (D : Data P) (ℓ : ℕ)
    [ThePrime ℓ] :
    ∃ γ : AbsGal D, (cyclotomicChar Ω ℓ).IsGeneratorModKer γ ∧
      ∀ a ∈ Set.Ioo 0 D.t,
        (cyclotomicChar Ω ℓ γ ^ a).val - 1 ∣
          ℓ ^ cyclotomicLossExponent ℓ (D.halfGap ^ 2) D.chosenGroupOrder := by
  have h_four : (2 ^ 2 : ℤ_[ℓ]) = 4 := by norm_num
  obtain ⟨γ, hγ⟩ : ∃ γ : AbsGal D, (cyclotomicChar Ω ℓ).IsGeneratorModKer γ :=
    exists_isGeneratorModKer (continuous_cyclotomicChar ℓ) fun g ↦ by
      simpa [h_four] using four_dvd_cyclotomicChar_sub_one g
  refine ⟨γ, hγ, fun a ha ↦ cyclotomicChar_generator_pow_sub_one_dvd hγ ?_⟩
  by_cases hℓ : ℓ ≤ D.halfGap ^ 2
  · let v := offPrimeChosenPlace D ℓ
    let i := offPrimeLevelIndex D ℓ
    obtain ⟨-, ⟨-, hv⟩, hq⟩ := offPrimeChosenPlace_spec D ℓ
    obtain ⟨φ, hφ⟩ : ∃ φ : AbsGal D, IsFrob (placeOver v) v.q φ :=
      v.isPlaceOver_placeOver.exists_isFrob (AbsGal D)
    have h_cyc : (cyclotomicChar Ω ℓ φ).val = D.levelPrime i := by
      rw [hφ.cyclotomicChar_eq ℓ (v.isPlaceOver_placeOver.valuation_natCast_eq_one_iff.2 hv), hq]
    have h_dvd : D.levelPrime i ^ a - 1 ∣ D.chosenGroupOrder :=
      levelPrime_pow_sub_one_dvd_chosenGroupOrder D ⟨ha.1, ha.2.le.trans D.nat_le_of_hasLogBound⟩
    simpa only [cyclotomicLossExponent, ite_eq_left hℓ] using
      pow_padicValNat_mem_cyclotomicPowerDifferenceIdeal φ
        (D.levelPrime_prime i).pos (Nat.pos_of_ne_zero (NeZero.ne _)) h_cyc h_dvd
  · have h_cond : D.cyclotomicConductor ≤ D.halfGap ^ 2 := D.nat_le_of_hasLogBound
    have h_coprime : ℓ.Coprime D.cyclotomicConductor :=
      Nat.coprime_of_lt_prime (NeZero.ne _) (h_cond.trans_lt (lt_of_not_ge hℓ)) Fact.out
    have ht : D.t ≤ D.halfGap ^ 2 := D.nat_le_of_hasLogBound
    have ha_lt : a < D.t := ha.2
    simpa only [cyclotomicLossExponent, ite_eq_right hℓ, pow_zero] using
      one_mem_cyclotomicPowerDifferenceIdeal D.algebraMap_mem_cycloField h_coprime ha.1
        (by omega : a < ℓ - 1)

end New.Selmer
