module

public import New.LowerBound.RegularFamily.LevelGroupOrders
public import KeyTheorems.GoodTwists.Denominators.DenominatorBound
public import New.LowerBound.RegularFamily.LocalExponents
public import New.LowerBound.RegularFamily.CrystallineDefectData

/-! # Odd classes and valuation allowances for the admissible level -/

open New Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section

open GoodTwists

namespace New.Selmer
open ClassField.Selmer CyclotomicTower.Selmer MatrixAlgebra.Selmer NumberFields.Selmer PadicHodge.Selmer Selmer ThetaLift.Selmer
open GoodTwists.Selmer

open Matrix Polynomial Fintype Module Filter ENNReal Finset CoeffRing
open IsDiscreteValuationRing (addVal)
open NeZero OddPart PadicInt Units

section Constants

variable {P : Parameters} (D : Data P) (p : ℕ)

open scoped Classical in
/-- For every sufficiently large coefficient ring `O`, the valuation of `oddClassLengthBoundingInteger D` bounds
the length of the odd classes `shaOdd` in `(O/p^ν)(-e)`, for all `e < t` and all `ν`. -/
lemma eventually_length_shaOdd_le [ThePrime p] : ∀ᶠ O : CoeffRing p in atTop, ∀ e < D.t, ∀ ν : ℕ,
    length O (shaOdd p D.E O e ν) ≤ addVal O (oddClassLengthBoundingInteger D) := by
  obtain ⟨-, -, h_odd⟩ :=
    (Nat.find_spec (exists_length_shaOdd_le D.cyclotomicConductor D.t D.E D.algebraMap_mem_cycloField))
  exact (eventually_exists_isPrimitiveRoot _).mono fun O hO ↦ h_odd p O ⟨hO, inferInstance⟩

variable {D p}

/-- Each valuation contribution is bounded separately before normalising by the actual
rank `r'`: the Selmer length, the ramification with coefficient `2 t'`, the local defect
with coefficient `r'`, the Ribet error and the stabiliser order. -/
lemma add_denominatorError_le_mul_projectionDenominatorValuationBound {r' t' : ℕ} (hr' : 1 ≤ r')
    (ht' : t' ≤ D.t) {sel ram : ℝ≥0∞} (h_sel : sel ≤ twistedSelmerLengthBound p D)
    (h_ram : ram ≤ twistRamificationAllowance p) :
    sel + 2 * t' * ram + r' * localDefectBound D p + denominatorError D p +
      padicValNat p D.chosenGroupOrder ≤ r' * projectionDenominatorValuationBound D p := by
  set selBound : ℝ≥0∞ := ↑(twistedSelmerLengthBound p D)
  set ramBound : ℝ≥0∞ := ↑(twistRamificationAllowance p)
  set loc : ℝ≥0∞ := ↑(localDefectBound D p)
  set v : ℝ≥0∞ := ↑(padicValNat p D.chosenGroupOrder)
  have h_one : (1 : ℝ≥0∞) ≤ r' := Nat.one_le_cast.2 hr'
  calc
    _ ≤ selBound + 2 * D.t * ramBound + r' * loc + denominatorError D p + v := by gcongr
    _ = r' * loc + 1 * (selBound + 2 * D.t * ramBound + denominatorError D p + v) := by ring
    _ ≤ r' * loc + r' * (selBound + 2 * D.t * ramBound + denominatorError D p + v) := by gcongr
    _ = r' * projectionDenominatorValuationBound D p := by
      simp [projectionDenominatorValuationBound, selBound, ramBound, loc, v, mul_add, add_assoc]

end Constants

section LocalDefectSum

variable {P : Parameters} {D : Data P} {p : ℕ} [ThePrime p] [PadicIso p]
  {r : Type} [Fintype r] [DecidableEq r] {t : ℕ}

omit [DecidableEq r] in
open NumberField in
/-- At each place `v` above `p`, a summand costs the local degree (the index of the decomposition
group in the absolute Galois group of `ℚ_p`) times its rank times the explicit number
`defectBound D p`, divided by `D.t` for a character. For a main summand of rank `r' = card r ≥ 1`
and `t ≤ D.t` characters the total is at most `r' · localDefectBound D p`. -/
lemma sum_index_mul_defectBound_le (hr : 1 ≤ card r) (ht : t ≤ D.t) :
    ∑ i : Option (Fin t), ∑ v : placesDividing D.E p,
      ((localChart p D.E v).toGp.range.index : ℝ≥0∞) *
        (card (SummandCoordIndex r i) * (defectBound D p / (if i = none then 1 else D.t : ℕ)) :
          NNReal) ≤
      card r * localDefectBound D p := by
  classical
  -- The local degree at `v` counts the embeddings of `E` that belong to `v`, out of `2 f`.
  have h_degrees : ∑ v : placesDividing D.E p, (localChart p D.E v).toGp.range.index ≤ 2 * D.f :=
    calc
      _ = ∑ v : placesDividing D.E p, ∑ σ : D.E →+* ℂ with
            ∃ g : Gp p, complexEmbeddingOf ((localChart p D.E v).e.comp (algebraMap D.E Ω)) g = σ,
              1 := by
        simp [(localChart p D.E _).inducesPlace.2.index_eq_card_range, Fintype.card_subtype]
      _ ≤ 2 * D.f := by
        simpa [Embeddings.card, finrank_eq_two_mul_card_infinitePlace] using
          sum_complexEmbeddingOf_le fun _ : D.E →+* ℂ ↦ 1
  -- The main summand costs `r' defectBound`, and the characters together cost at most as much.
  have h_blocks : ∑ i : Option (Fin t),
      (card (SummandCoordIndex r i) * (defectBound D p / (if i = none then 1 else D.t : ℕ)) :
        NNReal) ≤
      2 * card r * defectBound D p :=
    calc
      _ = card r * defectBound D p + t * (defectBound D p / D.t) := by simp [SummandCoordIndex]
      _ ≤ card r * defectBound D p + (card r * D.t : ℕ) * (defectBound D p / D.t) := by
        grw [ht, ← Nat.le_mul_of_pos_left D.t hr]
      _ = 2 * card r * defectBound D p := by
        push_cast
        field [Nat.cast_ne_zero.2 D.t_odd.pos.ne']
  calc
    _ = ((∑ v : placesDividing D.E p, (localChart p D.E v).toGp.range.index : ℕ) : ℝ≥0∞) *
          (∑ i : Option (Fin t), card (SummandCoordIndex r i) *
            (defectBound D p / (if i = none then 1 else D.t : ℕ)) : NNReal) := by
      rw [Nat.cast_sum, ENNReal.ofNNReal_finsetSum, Finset.sum_mul_sum, sum_comm]
    _ ≤ ((2 * D.f : ℕ) : ℝ≥0∞) * (2 * card r * defectBound D p : NNReal) := by gcongr
    _ = card r * localDefectBound D p := by
      rw [localDefectBound]
      push_cast
      ring

end LocalDefectSum

section Comparison

variable {P : Parameters} {D : Data P} {p : ℕ} [ThePrime p]

omit [ThePrime p] in
/-- The valuation costs of the standard triangle fit the denominator allowance. -/
lemma ribetError_le_denominatorError {stringLength h : ℕ} (ht : stringLength ≤ D.t)
    (hh : h ≤ padicValNat p D.chosenGroupOrder) :
    ribetError stringLength (4 * D.f) (padicValNat p (oddClassLengthBoundingInteger D))
      (padicValNat p D.chosenGroupOrder) (D.halfGap * h) (D.halfGap ^ 22 * h) ≤ denominatorError D p := by
  unfold ribetError denominatorError
  calc
    _ ≤ D.t * padicValNat p (oddClassLengthBoundingInteger D) + 2 * (4 * D.f) * D.t * padicValNat p D.chosenGroupOrder +
          2 * padicValNat p D.chosenGroupOrder +
          ((4 * D.t + 1) * (D.halfGap ^ 22 * padicValNat p D.chosenGroupOrder) +
            D.halfGap * padicValNat p D.chosenGroupOrder) := by gcongr
    _ = _ := by ring

end Comparison

/-- A generator of the cyclotomic image exists and satisfies the explicit loss bound. -/
lemma exists_cyclotomicGenerator_pow_sub_one_dvd {P : Parameters} (D : Data P) (p : ℕ)
    [ThePrime p] :
    ∃ γ : AbsGal D, (cyclotomicChar Ω p).IsGeneratorModKer γ ∧
      ∀ a ∈ Set.Ioo 0 D.t,
        (cyclotomicChar Ω p γ ^ a).val - 1 ∣
          p ^ cyclotomicLossExponent p (D.halfGap ^ 2) D.chosenGroupOrder := by
  have h_four : (2 ^ 2 : ℤ_[p]) = 4 := by norm_num
  obtain ⟨γ, hγ⟩ : ∃ γ : AbsGal D, (cyclotomicChar Ω p).IsGeneratorModKer γ :=
    exists_isGeneratorModKer (continuous_cyclotomicChar p) fun g ↦ by
      simpa [h_four] using four_dvd_cyclotomicChar_sub_one g
  refine ⟨γ, hγ, fun a ha ↦ cyclotomicChar_generator_pow_sub_one_dvd hγ ?_⟩
  by_cases hℓ : p ≤ D.halfGap ^ 2
  · let v := offPrimeChosenPlace D p
    let i := offPrimeLevelIndex D p
    obtain ⟨-, ⟨-, hv⟩, hq⟩ := offPrimeChosenPlace_spec D p
    obtain ⟨φ, hφ⟩ : ∃ φ : AbsGal D, IsFrob (placeOver v) v.q φ :=
      v.isPlaceOver_placeOver.exists_isFrob (AbsGal D)
    have h_cyc : (cyclotomicChar Ω p φ).val = D.levelPrime i := by
      rw [hφ.cyclotomicChar_eq p (v.isPlaceOver_placeOver.valuation_natCast_eq_one_iff.2 hv), hq]
    have h_dvd : D.levelPrime i ^ a - 1 ∣ D.chosenGroupOrder :=
      levelPrime_pow_sub_one_dvd_chosenGroupOrder D ⟨ha.1, ha.2.le.trans D.nat_le_of_hasLogBound⟩
    simpa only [cyclotomicLossExponent, ite_eq_left hℓ] using
      pow_padicValNat_mem_cyclotomicPowerDifferenceIdeal φ
        (D.levelPrime_prime i).pos (Nat.pos_of_ne_zero (NeZero.ne _)) h_cyc h_dvd
  · have h_cond : D.cyclotomicConductor ≤ D.halfGap ^ 2 := D.nat_le_of_hasLogBound
    have h_coprime : p.Coprime D.cyclotomicConductor :=
      Nat.coprime_of_lt_prime (NeZero.ne _) (h_cond.trans_lt (lt_of_not_ge hℓ)) Fact.out
    have ht : D.t ≤ D.halfGap ^ 2 := D.nat_le_of_hasLogBound
    have ha_lt : a < D.t := ha.2
    simpa only [cyclotomicLossExponent, ite_eq_right hℓ, pow_zero] using
      one_mem_cyclotomicPowerDifferenceIdeal D.algebraMap_mem_cycloField h_coprime ha.1
        (by omega : a < p - 1)

end New.Selmer
