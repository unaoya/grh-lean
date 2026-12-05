module

public import New.LowerBound.HeckeValues.TestFormPairings
public import New.LowerBound.HeckeValues.HeckeValueFactors
public import New.LowerBound.RegularFamily
public import AutomorphicTheory.ThetaLift.DescentPair.TestFormReciprocal

/-!
# Normalized reciprocals of main-pair Hecke ratios

A test form from four blocks bounds the squared norm of a main-pair lift at a finite
place. The normalized reciprocal multiplies the inverse squared norm by the modulus factor,
an untwisted empty-row value and the test-form coefficient. The projection pairing bounds its
finite-place norm, and the untwisted lift and coefficient control all archimedean conjugates.

Notions from other files:
* `New.Data.CriticalPair`: An integer 1 ≤ z ≤ t and a character ν of U(1)(𝔸) of weight −c,
  z ≤ c(v) ≤ 4b, with tame part supported on the chosen places.
* `New.Data.CriticalPair.integralAlgebraicPart`: The product of
  `n_L = chosenGroupOrder * denomBound ^ 2` and the algebraic part `‖φ‖² / N(Q) ^ (2 z - 1)`
  (`New.Data.CriticalPair.algPart`); the first factor of `n_L` clears the orders of automorphism
  groups, the second the denominators of `φ`.
* `New.Data.CriticalPair.ratio`: The ratio |L(z, (νϑ^s)⁻¹)| / |L(z, ν⁻¹)| for a sign s (by default
  1), without the Euler factors at the level.

The data `D` over the parameters `P` supply the CM field `D.E`, with `f` infinite places and
`D.towerExp` its index in the tower over `K = ℚ(i√d)`, the natural numbers `m`, `k`, `r`, `t`, `M`
and `a`, and the reals `b`, `x`, `x₁` of the bounds. Here `M ^ f` is the norm of the product of the
chosen places, `x` the length of the prime sum, `projectionDenominatorLogBudget = f a log³ b / (m k)` and
`directionAmount` the sum over the infinite places `σ` of `jetSize (κ σ) - primeSum (κ σ) σ`, where
`κ = D.weight`, `jetSize` is the size of a derivative and `primeSum` measures its guaranteed
divisibility.

`P.vacuumScale D.towerExp` scales the vacuum of rank one to integral values, `P.jetScale D.towerExp`
scales Taylor series of theta functions, `modKernel` is the theta kernel given by a function on
matrices modulo an ideal and a polynomial, and `p.rowLengthSum` is `∑ τ, (p.negWeight τ - p.z)`.

## Relation to the literature

Norms of lifts of Hecke characters as L-values, their divisibility via congruences, and divisibility
at inert primes are known from the literature. Related work: Prasanna, Integrality of a ratio of
Petersson norms, 2006; Coates–Liang–Sujatha, Tate–Shafarevich group for elliptic curves with CM II,
2010 (after Katz, 1977); Y.-S. Lee, Hida family of theta lift from U(1) to definite U(2), 2024.
-/

open New Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section

open GoodTwists

open Exchange

open ProductFormula

noncomputable section

namespace New.Data

open Matrix Fintype Real Finset IsUltrametricDist Rows ThetaLift.LValueData Submodule CriticalPair Exchange
  AutChar

variable {P : Parameters} {D : Data P}

/-- The logarithmic errors for the untwisted norm, projection denominators, two auxiliary
ratios and the two conjugate test-form multipliers in the inverse ratio of one main pair. -/
def mainPairInverseRatioLogError (D : Data P) : ℝ :=
  (D.x ^ 33 + 8 * D.f) + D.projectionDenominatorLogBudget + 2 * D.x₁ +
    2 * (D.f * D.m / D.k * D.b + 3 * D.x ^ 34)

/-- Multiply the inverse squared main-pair norm by
`ϑ.normQ ^ (card (RankOneIndex p.z) - 1)`, the untwisted empty-row value,
and `c₀ * star c₀`. -/
noncomputable def normalizedMainPairReciprocal {j : D.LiftIndex} {p q : D.CriticalPair}
    (hp : p.IsMainPair j) (hq : q.HasEmptyRow (RankOneIndex p.z)) (c₀ : ℂ) (ϑ : (ClassField.Twist D.E (D.M * D.N))) : ℂ :=
  ThetaLift.testFormReciprocal (ϑ.normQ ^ (card (RankOneIndex p.z) - 1))
    (q.integralAlgebraicPart hq.hasLiftRank .one) c₀ (p.normalizedPairLift hp.hasLiftRank ϑ)

/-- Multiplying the reciprocal by the ratio of the normalized squared norms
cancels the twist modulus and the twisted norm. -/
lemma _root_.ThetaLift.testFormReciprocal_mul_normSqRatio
    {V W : Type} [NormedAddCommGroup V] [NormedAddCommGroup W]
    {Q : ℕ} (hQ : Q ≠ 0) (A c : ℂ) {φ : V} {φ₀ : W} (hφ : φ ≠ 0) :
    ThetaLift.testFormReciprocal Q A c φ *
        (((‖φ‖ : ℂ) ^ 2 / (Q : ℂ)) / (‖φ₀‖ : ℂ) ^ 2) =
      algebraicPartDivNormSq A φ₀ * (c * star c) := by
  have h_norm : (‖φ‖ : ℂ) ≠ 0 := by simp [hφ]
  have h_modulus : (Q : ℂ) ≠ 0 := by exact_mod_cast hQ
  simp only [ThetaLift.testFormReciprocal, algebraicPartDivNormSq, div_eq_mul_inv]
  calc
    _ = ((Q : ℂ) * (Q : ℂ)⁻¹) * ((‖φ‖ : ℂ) ^ 2 * ((‖φ‖ : ℂ) ^ 2)⁻¹) *
        ((A * (c * star c)) * ((‖φ₀‖ : ℂ) ^ 2)⁻¹) := by ac_rfl
    _ = _ := by
      simp only [mul_inv_cancel₀ h_modulus, mul_inv_cancel₀ (pow_ne_zero 2 h_norm), one_mul]
      ac_rfl

/-- The test forms available at every embedding into the completed algebraic
closure supply the two pairings in the reciprocal bound. At the conjugate
embedding the coefficient is conjugated and the two arguments of the pairing
are exchanged. -/
lemma _root_.ThetaLift.norm_padic_testFormReciprocal_le_of_local_tests
    {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (ι : PrimePadicIso) (Q : ℕ) (A c ζ : ℂ) (φ : V) (isTest : V → Prop) {β ρ x : ℝ}
    (hc : c ≠ 0) (hζ : ζ ≠ 0) (h_star : star ζ = ζ) (hA : ‖ι.iso A‖ ≤ 1)
    (h_test : ∀ e : ℂ →+* ℂ_[ι.prime], ∃ Ξ, isTest Ξ ∧
      ‖e (c * ζ)‖ * (ι.prime : ℝ) ^ (-x) ≤ ‖e (inner ℂ Ξ φ)‖)
    (h_pairing : ∀ {Ξ Ξ' : V}, isTest Ξ → isTest Ξ' →
      ‖ι.iso (inner ℂ ((ℂ ∙ φ).starProjection Ξ) ((ℂ ∙ φ).starProjection Ξ'))‖ ≤ exp β)
    (h_ratio : ‖ι.iso ζ⁻¹‖ ≤ exp ρ) :
    ‖ι.iso (ThetaLift.testFormReciprocal Q A c φ)‖ ≤ exp (β + 2 * ρ + 2 * (x * log ι.prime)) := by
  obtain ⟨Ξ, hΞ, h_left⟩ := h_test (complexToCp ι.iso)
  obtain ⟨Ξ', hΞ', h_right⟩ := h_test ((complexToCp ι.iso).comp starRingAut.toRingHom)
  exact ThetaLift.norm_padic_testFormReciprocal_le ι Q A c ζ φ Ξ Ξ' hc hζ hA
    (by simpa using h_left) (by simpa [h_star] using h_right) (h_pairing hΞ hΞ') h_ratio

/-- Bounding a coefficient at all conjugations also controls the two
factors contributed by that coefficient and its complex conjugate. -/
lemma _root_.ThetaLift.norm_map_mul_mul_star_le_exp
    (σ : ℂ ≃+* ℂ) {A c : ℂ} {α β : ℝ}
    (hA : ‖σ A‖ ≤ exp α) (hc : ∀ σ' : ℂ ≃+* ℂ, ‖σ' c‖ ≤ exp β) :
    ‖σ (A * (c * star c))‖ ≤ exp (α + 2 * β) := by
  have h_pair : ‖σ (c * star c)‖ ≤ exp (2 * β) := by
    rw [two_mul, exp_add, map_mul]
    exact norm_mul_le_of_le (hc σ) (hc (.trans starRingAut σ))
  rw [map_mul, norm_mul, exp_add]
  exact mul_le_mul hA h_pair (norm_nonneg _) (exp_nonneg _)

/-- At the trivial twist, the archimedean sizes of the untwisted norm multiplier
and of the two conjugate test coefficients give the bound for the reciprocal. -/
lemma _root_.ClassField.CriticalPair.norm_map_untwistedTestFormReciprocalAtLevel_le
    {P : Parameters} {s : ℕ} {n : Type} [Fintype n] [DecidableEq n]
    {allowed : Set (FinPlace (P.E s))} {pointUpper levelModulus : ℕ} {weightUpper : ℝ}
    {p q : ClassField.CriticalPair (P.E s) allowed pointUpper weightUpper}
    (hp : p.HasLiftRank n) (hq : q.HasEmptyRow n)
    (places : LevelPlaces (P.E s)) (h_no_twist : IsEmpty places.TwistIndex)
    (h_allowed : allowed ⊆ Set.range places.chosenPlace) (generator : NumberField.RingOfIntegers P.K)
    {M order : ℕ} [NeZero M] [NeZero order]
    (h_generator : generator * star generator = (M : NumberField.RingOfIntegers P.K))
    (weight : P.Φ s → ℕ) {bound : ℝ} (h_period : 1 ≤ (M : ℝ) / P.bigOmega s)
    (h_weight : ∀ τ, weight τ ≤ p.negWeight τ - p.z)
    (h_budget : log order + 8 * Core.numInfPlaces (P.E s) * q.z * log M ≤ bound)
    (σ : ℂ ≃+* ℂ) {c : ℂ} {β : ℝ} (hc : ∀ σ' : ℂ ≃+* ℂ, ‖σ' c‖ ≤ exp β) :
    let χ : TameChar (P.E s) levelModulus := TameChar.one
    let h_twist : (χ.Q : Set (FinPlace (P.E s))) ⊆ Set.range places.twistPlace := by simp [χ]
    let h_p := p.mul_tamePart_eq_one_of_subset χ places h_allowed h_twist
    let h_q := q.mul_tamePart_eq_one_of_subset χ places h_allowed h_twist
    ‖σ (ThetaLift.testFormReciprocal 1
      (q.integralAlgebraicPartAtLevel hq.hasLiftRank χ places h_q
        generator M (Core.numInfPlaces (P.E s)) order) c
      (p.normalizedPairLiftAtLevel hp χ places h_p generator))‖ ≤
      exp (bound + 8 * Core.numInfPlaces (P.E s) - ∑ τ : P.Φ s, P.jetLogSize s M (weight τ) + 2 * β) := by
  dsimp only
  rw [ThetaLift.testFormReciprocal_one]
  exact ThetaLift.norm_map_mul_mul_star_le_exp σ
    (ClassField.CriticalPair.norm_map_untwistedNormMultiplierAtLevel_le
      (levelModulus := levelModulus) hp hq places h_no_twist h_allowed generator h_generator
      weight h_period h_weight h_budget σ) hc

/-- At trivial twist, the reciprocal is nonzero for a nonzero coefficient and a
nonzero level generator. The two normalized lifts are nonzero at the chosen level. -/
lemma _root_.ClassField.CriticalPair.untwistedTestFormReciprocalAtLevel_ne_zero
    {P : Parameters} {s : ℕ} {n I : Type} [Fintype n] [DecidableEq n] [Fintype I]
    {allowed : Set (FinPlace (P.E s))} {pointUpper levelModulus : ℕ} {weightUpper : ℝ}
    {p q : ClassField.CriticalPair (P.E s) allowed pointUpper weightUpper}
    (hp : p.HasLiftRank n) (hq : q.HasLiftRank n) (chosen : I → FinPlace (P.E s))
    (h_apart : ∀ ϑ : TameChar (P.E s) levelModulus,
      IsConjApart (Sum.elim chosen (Subtype.val : ↥ϑ.Q → FinPlace (P.E s))))
    (h_chosen : Set.range chosen = allowed) (generator : ℂ) (h_generator : generator ≠ 0)
    (M f order : ℕ) [NeZero M] [NeZero order] {c : ℂ} (hc : c ≠ 0) :
    let χ : TameChar (P.E s) levelModulus := TameChar.one
    let places := LevelPlaces.ofFamilyAndFinset chosen χ.Q (h_apart χ)
    let h_allowed : allowed ⊆ Set.range places.chosenPlace := h_chosen.symm.subset
    let h_twist : (χ.Q : Set (FinPlace (P.E s))) ⊆ Set.range places.twistPlace := by simp [χ]
    let h_p := p.mul_tamePart_eq_one_of_subset χ places h_allowed h_twist
    let h_q := q.mul_tamePart_eq_one_of_subset χ places h_allowed h_twist
    ThetaLift.testFormReciprocal 1
      (q.integralAlgebraicPartAtLevel hq χ places h_q generator M f order) c
      (p.normalizedPairLiftAtLevel hp χ places h_p generator) ≠ 0 := by
  dsimp only
  have unramified (pair : ClassField.CriticalPair (P.E s) allowed pointUpper weightUpper)
      (ϑ : TameChar (P.E s) levelModulus) (w : FinPlace (P.E s))
      (hw : w ∉ Set.range chosen ∪ ↑ϑ.Q) : pair.tamePart w * ϑ.tamePart w = 1 := by
    let places := LevelPlaces.ofFamilyAndFinset chosen ϑ.Q (h_apart ϑ)
    exact pair.mul_tamePart_eq_one_of_subset ϑ places h_chosen.symm.subset
      (fun v hv ↦ ⟨⟨v, hv⟩, rfl⟩) w
      (by simpa [places, LevelPlaces.ofFamilyAndFinset] using hw)
  exact ThetaLift.testFormReciprocal_ne_zero one_ne_zero
    (ClassField.CriticalPair.integralAlgebraicPartAtLevel_ne_zero hq chosen h_apart (unramified q)
      generator (q.liftNormalization_ne_zero (s := s) h_generator (card n)) h_chosen .one M f order)
    hc (ClassField.CriticalPair.normalizedPairLiftAtLevel_ne_zero hp chosen h_apart (unramified p)
      generator (p.liftNormalization_ne_zero (s := s) h_generator (card n)) h_chosen .one)

/-- At a common chosen level, the ratio of partial L-values cancels the
change of test-form reciprocal between a tame twist and the trivial twist. -/
lemma _root_.ClassField.CriticalPair.testFormReciprocalAtLevel_mul_ratio
    {P : Parameters} {s : ℕ} {n I : Type} [Fintype n] [DecidableEq n] [Fintype I]
    {allowed : Set (FinPlace (P.E s))} {pointUpper levelModulus : ℕ} {weightUpper : ℝ}
    {p q : ClassField.CriticalPair (P.E s) allowed pointUpper weightUpper}
    (hp : p.HasLiftRank n) (hq : q.HasLiftRank n) (chosen : I → FinPlace (P.E s))
    (h_apart : ∀ ϑ : TameChar (P.E s) levelModulus,
      IsConjApart (Sum.elim chosen (Subtype.val : ↥ϑ.Q → FinPlace (P.E s))))
    (h_chosen : Set.range chosen = allowed) (generator : ℂ) (h_generator : generator ≠ 0)
    (M f order : ℕ) (c : ℂ) (ϑ : TameChar (P.E s) levelModulus) :
    let level (ψ : TameChar (P.E s) levelModulus) := LevelPlaces.ofFamilyAndFinset chosen ψ.Q (h_apart ψ)
    let unram (pair : ClassField.CriticalPair (P.E s) allowed pointUpper weightUpper)
        (ψ : TameChar (P.E s) levelModulus) :=
      pair.mul_tamePart_eq_one_of_subset ψ (level ψ) h_chosen.symm.subset
        (fun w hw ↦ ⟨⟨w, hw⟩, rfl⟩)
    let A := q.integralAlgebraicPartAtLevel hq .one (level .one) (unram q .one) generator M f order
    let lift (ψ : TameChar (P.E s) levelModulus) :=
      p.normalizedPairLiftAtLevel hp ψ (level ψ) (unram p ψ) generator
    let G (ψ : TameChar (P.E s) levelModulus) :=
      ThetaLift.testFormReciprocal (ψ.normQ ^ (card n - 1)) A c (lift ψ)
    G ϑ * p.ratio ϑ = G .one := by
  intro level unram A form G
  have h_unram (ψ : TameChar (P.E s) levelModulus) (w : FinPlace (P.E s))
      (hw : w ∉ Set.range chosen ∪ ↑ψ.Q) : p.tamePart w * ψ.tamePart w = 1 :=
    unram p ψ w (by simpa [level, LevelPlaces.ofFamilyAndFinset] using hw)
  have h_scale := p.liftNormalization_ne_zero (s := s) h_generator (card n)
  have h_form : form ϑ ≠ 0 :=
    ClassField.CriticalPair.normalizedPairLiftAtLevel_ne_zero hp chosen h_apart h_unram
      generator h_scale h_chosen ϑ
  have h_ratio : p.ratio ϑ = p.algPartAtLevel hp ϑ (level ϑ) (unram p ϑ) generator /
      p.algPartAtLevel hp .one (level .one) (unram p .one) generator :=
    ClassField.CriticalPair.ratio_eq_algPartAtLevel_div hp chosen h_apart h_unram
      generator h_scale h_chosen ϑ
  have h_one : (TameChar.one : TameChar (P.E s) levelModulus).normQ = 1 := by simp [TameChar.normQ]
  have h_Q : ϑ.normQ ≠ 0 := by simp [Finset.prod_eq_zero_iff]
  rw [ClassField.CriticalPair.algPartAtLevel_eq_norm_sq_div,
    ClassField.CriticalPair.algPartAtLevel_eq_norm_sq_div] at h_ratio
  rw [h_ratio]
  simp only [G, h_one, one_pow, Nat.cast_one, div_one, ThetaLift.testFormReciprocal_one]
  simpa only [form, Nat.cast_pow] using
    ThetaLift.testFormReciprocal_mul_normSqRatio (pow_ne_zero _ h_Q) A c h_form

/-! ## Standard data -/

/-- At the trivial twist, a nonzero test coefficient gives a nonzero main-pair reciprocal. -/
lemma normalizedMainPairReciprocal_one_ne_zero {j : D.LiftIndex} {p q : D.CriticalPair}
    (hp : p.IsMainPair j) (hq : q.HasEmptyRow (RankOneIndex p.z)) {c₀ : ℂ} (hc₀ : c₀ ≠ 0) :
    normalizedMainPairReciprocal hp hq c₀ 1 ≠ 0 := by
  rw [normalizedMainPairReciprocal, ClassField.Twist.normQ_one, one_pow]
  exact ClassField.CriticalPair.untwistedTestFormReciprocalAtLevel_ne_zero
    (levelModulus := D.M * D.N) hp.hasLiftRank hq.hasLiftRank
    (FinPlace.ofAbovePrimeDividing D.piM D.levelPrime) (fun χ ↦ (D.levelPlaces χ).apart)
    D.range_chosenPlace (D.piMBar : ℂ) (by simp) D.M D.f D.chosenGroupOrder hc₀

/-- The archimedean bound for the reciprocal at the trivial twist. -/
lemma norm_map_normalizedMainPairReciprocal_one_le
    {j : D.LiftIndex} {p q : D.CriticalPair}
    (hp : p.IsMainPair j) (hq : q.HasEmptyRow (RankOneIndex p.z)) {c₀ : ℂ}
    (h_arch : ∀ σ : ℂ ≃+* ℂ, ‖σ c₀‖ ≤ exp (D.f * D.m / D.k * D.b + 3 * D.x ^ 34))
    (σ : ℂ ≃+* ℂ) :
    ‖σ (normalizedMainPairReciprocal hp hq c₀ 1)‖ ≤
      exp (D.x ^ 33 + 8 * D.f - ∑ τ : D.Φ, D.jetSize (D.weight τ) +
        2 * (D.f * D.m / D.k * D.b + 3 * D.x ^ 34)) := by
  rw [normalizedMainPairReciprocal, ClassField.Twist.normQ_one, one_pow]
  exact ClassField.CriticalPair.norm_map_untwistedTestFormReciprocalAtLevel_le
    (levelModulus := D.M * D.N) hp.hasLiftRank hq (D.levelPlaces .one)
    ⟨nofun⟩ D.range_chosenPlace.symm.subset D.piMBar (M := D.M) (order := D.chosenGroupOrder)
    (by simpa [Data.M] using D.piMBar_mul_star) D.weight D.le_of_hasLogBound
    (fun τ ↦ by
      have h_lower : D.weight τ + D.t ≤ D.liftWeight j τ := by
        rw [D.liftWeight_eq j τ]
        have := D.k_add_t_add_one_le_halfGap
        omega
      exact_mod_cast (ClassField.CriticalPair.IsMainPair.rowLength_mem_Icc hp τ h_lower
        (D.liftWeight_le_weight_add (by linarith [hp.j_mem.2]) τ)).1)
    D.le_of_hasLogBound σ h_arch


/-- The product with the main-pair ratio equals the same product at the trivial twist. -/
lemma normalizedMainPairReciprocal_mul_ratio {j : D.LiftIndex} {p q : D.CriticalPair}
    (hp : p.IsMainPair j) (hq : q.HasEmptyRow (RankOneIndex p.z))
    (c₀ : ℂ) (ϑ : (ClassField.Twist D.E (D.M * D.N))) :
    normalizedMainPairReciprocal hp hq c₀ ϑ * p.ratio ϑ =
      normalizedMainPairReciprocal hp hq c₀ 1 := by
  exact ClassField.CriticalPair.testFormReciprocalAtLevel_mul_ratio
    (levelModulus := D.M * D.N) hp.hasLiftRank hq.hasLiftRank
    (FinPlace.ofAbovePrimeDividing D.piM D.levelPrime) (fun χ ↦ (D.levelPlaces χ).apart)
    D.range_chosenPlace (D.piMBar : ℂ) (by simp) D.M D.f D.chosenGroupOrder c₀ ϑ.toTameChar

/-- Use the test forms at `ι` and its conjugate, at the same twist, to bound
the normalized reciprocal at `ι`. The test forms are taken at the supplied vacuum point. -/
lemma norm_padic_normalizedMainPairReciprocal_le
    {j : D.LiftIndex} {p q q₂ : D.CriticalPair}
    (hp : p.IsMainPair j) (hq : q.HasEmptyRow (RankOneIndex p.z))
    (hq₂ : q₂.HasEmptyRow (Fin 4)) (y : Fin 12 × Unit → 𝔸f D.E)
    (hy : Parameters.intVacuum (ThetaFunction.V₁₂ P D.towerExp) (Weil.finVec y) ≠ 0)
    (ι : PrimePadicIso) (ϑ : (ClassField.Twist D.E (D.M * D.N))) (hϑ : (ι.prime : ℕ).Coprime ϑ.normQ)
    {β' ρ : ℝ}
    (h_pairing : ∀ {Ξ Ξ' : (lValueData hp.hasLiftRank ϑ).descentPair.FormV},
      (lValueData hp.hasLiftRank ϑ).descentPair.IsTestForm ι.prime Ξ →
      (lValueData hp.hasLiftRank ϑ).descentPair.IsTestForm ι.prime Ξ' →
      ‖ι.iso (inner ℂ ((ℂ ∙ p.normalizedPairLift hp.hasLiftRank ϑ).starProjection Ξ)
        ((ℂ ∙ p.normalizedPairLift hp.hasLiftRank ϑ).starProjection Ξ'))‖ ≤ exp β')
    (h_ratio : ‖ι.iso (q₂.ratio ϑ)⁻¹‖ ≤ exp ρ) :
    ‖ι.iso (normalizedMainPairReciprocal hp hq (mainPairTestCoefficient hp hq₂ y) ϑ)‖ ≤
      exp (β' + 2 * ρ + 2 * ((ThetaFunction.localPrimeSumTotal P.d ι.prime (fun e ↦ D.placeOfInt (-ι.prime ^ e)) D.weight) * log ι.prime)) := by
  obtain ⟨hc, -, h_test⟩ := mainPairTestCoefficient_spec hp hq₂ y hy
  refine ThetaLift.norm_padic_testFormReciprocal_le_of_local_tests ι _ _ _ (q₂.ratio ϑ) _ _ hc ?_ ?_ ?_
    (fun e ↦ @h_test ι.prime _ ⟨e⟩ ϑ hϑ) h_pairing h_ratio
  · exact ClassField.CriticalPair.ratio_ne_zero q₂ ϑ.toTameChar D.finite_isChosen 1
  · exact ClassField.CriticalPair.star_ratio q₂ ϑ.toTameChar 1
  · exact norm_integralAlgebraicPart_one_le_one hq.hasLiftRank ι.iso


end New.Data

end
