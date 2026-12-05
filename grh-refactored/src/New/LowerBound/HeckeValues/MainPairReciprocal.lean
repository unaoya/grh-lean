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

| Symbol | Meaning |
| --- | --- |
| `p`, `ι` | Prime and embedding at which the local norm is evaluated |
| `φ` | Normalized main-pair lift |
| `Q` | Norm of the twist modulus to the power `card n - 1` |
| `A` | Untwisted integral algebraic part of an empty-row pair |
| `c`, `ζ` | Test coefficient and ratio of the second block |
| `β`, `ρ` | Logarithmic projection pairing and inverse ratio bounds |
| `x₁` | Cutoff used in the standard bounds |

The reciprocal is `Q * A * (c * star c) / ‖φ‖ ^ 2`.
For a critical pair at point `z`, the integral algebraic part multiplies its normalized
squared norm by `order * liftDenominator ^ 2 / N(Q) ^ (2 * z - 1)`, where here `N(Q)`
is the norm of the conductor. The order clears the class stabilizers.
At trivial twist the archimedean bound has separate terms for the two Euler errors,
the jet sizes, the denominator and the test coefficient.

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

open Matrix Fintype Real Finset IsUltrametricDist Rows ThetaLift.LValueData Submodule AutChar

namespace ThetaLift

/-- Multiplying the reciprocal by the ratio of the normalized squared norms
cancels the twist modulus and the twisted norm. -/
lemma testFormReciprocal_mul_normSqRatio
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
lemma norm_padic_testFormReciprocal_le_of_local_tests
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

end ThetaLift

namespace ClassField.CriticalPair

/-- At trivial twist, the conjugate norm of the reciprocal is bounded by
`exp (log A + e_q + e_p - ∑ τ, jetSize (p.negWeight τ - p.z)) * B ^ 2`.
Here `e_q` and `e_p` are the Euler log bounds and `B` bounds the test coefficient. -/
lemma norm_map_untwistedTestFormReciprocalAtLevel_le
    {P : Parameters} {s : ℕ} {n : Type} [Fintype n] [DecidableEq n]
    {allowed : Set (FinPlace (P.E s))} {pointUpper levelModulus : ℕ} {weightUpper : ℝ}
    {p q : ClassField.CriticalPair (P.E s) allowed pointUpper weightUpper}
    (hp : p.HasLiftRank n) (hq : q.HasEmptyRow n)
    (places : LevelPlaces (P.E s)) (h_no_twist : IsEmpty places.TwistIndex)
    (h_allowed : allowed ⊆ Set.range places.chosenPlace) (generator : NumberField.RingOfIntegers P.K)
    {M order : ℕ} [NeZero M] [NeZero order]
    (h_generator : generator * star generator = (M : NumberField.RingOfIntegers P.K))
    (σ : ℂ ≃+* ℂ) {c : ℂ} {B : ℝ} (hc : ∀ σ' : ℂ ≃+* ℂ, ‖σ' c‖ ≤ B) :
    let χ : TameChar (P.E s) levelModulus := TameChar.one
    let h_twist : (χ.Q : Set (FinPlace (P.E s))) ⊆ Set.range places.twistPlace := by simp [χ]
    let h_p := p.mul_tamePart_eq_one_of_subset χ places h_allowed h_twist
    let h_q := q.mul_tamePart_eq_one_of_subset χ places h_allowed h_twist
    ‖σ (ThetaLift.testFormReciprocal 1
      (q.integralAlgebraicPartAtLevel hq.hasLiftRank χ places h_q
        generator M (Core.numInfPlaces (P.E s)) order) c
      (p.normalizedPairLiftAtLevel hp χ places h_p generator))‖ ≤
      exp (log order + 8 * Core.numInfPlaces (P.E s) * q.z * log M +
        pairLiftEulerLogBound (P.E s) q.z + pairLiftEulerLogBound (P.E s) p.z -
        (∑ τ : P.Φ s, P.jetLogSize s M (p.negWeight τ - p.z))) * B ^ 2 := by
  dsimp only
  have h_pair : ‖σ (c * star c)‖ ≤ B ^ 2 := by
    rw [pow_two, map_mul]
    exact norm_mul_le_of_le (hc σ) (hc (.trans starRingAut σ))
  rw [ThetaLift.testFormReciprocal_one, map_mul, norm_mul]
  exact mul_le_mul
    (ClassField.CriticalPair.norm_map_untwistedNormMultiplierAtLevel_le
      (levelModulus := levelModulus) hp hq places h_no_twist h_allowed generator h_generator σ)
    h_pair (norm_nonneg _) (exp_nonneg _)

/-- At trivial twist, the reciprocal is nonzero for a nonzero coefficient and a
nonzero level generator. The two normalized lifts are nonzero at the chosen level. -/
lemma untwistedTestFormReciprocalAtLevel_ne_zero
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
lemma testFormReciprocalAtLevel_mul_ratio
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

open NumberField LevelPlaces Ideal Nat in
/-- The untwisted integral algebraic part satisfies `‖ι A₀‖ ≤ 1`.
The integral scale and the residue matrix group clear the denominators.
The residue fields of a subfamily of the chosen places control the stabilizers. -/
lemma norm_map_untwistedIntegralAlgebraicPartAtLevel_le_one
    {P : Parameters} {s levelModulus pointUpper : ℕ} {weightUpper : ℝ}
    {n I J : Type} [Fintype n] [DecidableEq n] [Fintype I] [Fintype J]
    [Nontrivial (InfinitePlace (P.E s))] {allowed : Set (FinPlace (P.E s))}
    {q : ClassField.CriticalPair (P.E s) allowed pointUpper weightUpper}
    (H : q.HasLiftRank n) (chosen : I → FinPlace (P.E s)) (h_allowed : allowed ⊆ Set.range chosen)
    (h_apart : IsConjApart (Sum.elim chosen
      (Subtype.val : ↥(ClassField.TameChar.one : ClassField.TameChar (P.E s) levelModulus).Q → FinPlace (P.E s))))
    (subfamily : J → I) (h_inj : Function.Injective (chosen ∘ subfamily))
    (h_card : card J = Core.numInfPlaces (P.E s)) {residueCard rank ambientRank : ℕ}
    (h_q : ∀ i, (chosen (subfamily i)).q = residueCard)
    (h_size : (2 * rank) ^ 2 < residueCard) (hn : card n ≤ rank) (h_ambient : rank ≤ ambientRank)
    (generator : 𝓞 P.K) (M : ℕ) (hM : M ≠ 0) (h_M_mem : (↑M : 𝓞 (P.E s)) ∈ ∏ i, (chosen i).asIdeal)
    {p : ℕ} [Fact p.Prime] (ι : ℂ ≃+* PadicAlgCl p) :
    let u : ClassField.TameChar (P.E s) levelModulus := .one
    let places := LevelPlaces.ofFamilyAndFinset chosen u.Q h_apart
    let unram := q.mul_tamePart_eq_one_of_subset u places h_allowed (fun w hw ↦ ⟨⟨w, hw⟩, rfl⟩)
    let A := NumberFields.residueLinearGroupOrder chosen ambientRank
    ‖ι (q.integralAlgebraicPartAtLevel H u places unram (generator : ℂ) M (Core.numInfPlaces (P.E s)) A)‖ ≤ 1 := by
  classical
  intro u places unram A
  have h_free {m : Type} [Fintype m] [DecidableEq m] (hm : card m ≤ rank)
      (g : Gf (P.E s) m) :
      classAut stdRatPoints (levelOf (n := m) chosen ⊥) g = ⊥ := by
    refine AutomorphicForm.classAut_eq_bot_of_sq_lt_common_residueCard h_inj h_card h_q
      ((Nat.pow_le_pow_left (Nat.mul_le_mul_left 2 hm) 2).trans_lt h_size) ?_ g
    intro k hk
    obtain ⟨h_int, h_red⟩ := mem_levelOf.1 hk
    exact mem_levelOf.2 ⟨h_int, Subgroup.mem_bot.2
      (funext fun i ↦ congrFun (Subgroup.mem_bot.1 h_red) (subfamily i))⟩
  have h_unit : card Unit ≤ rank := by
    rw [Fintype.card_unit]
    have := H.1
    have := H.2
    omega
  have h_u : u.normQ = 1 := by simp [u, ClassField.TameChar.normQ]
  let : IsEmpty places.TwistIndex := ⟨nofun⟩
  have h_mod : ((u.normQ * M : ℕ) : 𝓞 (P.E s)) ∈ (places.levelModulus 1).ideal := by
    rw [h_u, one_mul]
    simpa only [LevelPlaces.levelModulus, pow_one,
      Fintype.prod_empty (ι := places.TwistIndex), ite_self, mul_one] using! h_M_mem
  have hp : p.Coprime u.normQ := h_u.symm ▸ Nat.coprime_one_right p
  refine ClassField.CriticalPair.norm_map_integralAlgebraicPartAtLevel_le_one H u places unram
    (generator : ℂ) M A hM h_mod (fun p _ _ ⟨j⟩ ↦ ?_) hp ι (h_free h_unit) (fun g ↦ ?_)
  · let : PadicPlace p := ⟨j⟩
    exact norm_padic_star_le_one_of_isIntegral generator.prop.algebraMap
  · exact (AutomorphicForm.card_classAut_dvd_card_reduceFamily_of_free chosen
      levelOf_le_stdLevel g (h_free hn g)).trans
      (NumberFields.card_GL_dvd_residueLinearGroupOrder chosen (hn.trans h_ambient))

open NumberField in
/-- At the trivial twist, the reciprocal is nonzero and its conjugates are bounded by
`exp normLog * coefficientBound ^ 2`. The test coefficient is formed from the
vacuum and the three empty-row blocks, and the jet term in `normLog` uses the actual degree. -/
lemma untwistedTestFormReciprocalAtLevel_spec_of_geometricMean
    {P : Parameters} {s M h levelModulus pointUpper : ℕ} [NeZero M]
    {I Γ n m : Type} [Fintype I] [Group Γ] [Fintype Γ]
    [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    {allowed : Set (FinPlace (P.E s))} {weightUpper : ℝ}
    {p q : ClassField.CriticalPair (P.E s) allowed pointUpper weightUpper}
    (hp : p.HasLiftRank m) (hq : q.HasEmptyRow m)
    (chosen : I → FinPlace (P.E s)) (h_chosen : Set.range chosen = allowed)
    (h_apart : ∀ ψ : TameChar (P.E s) levelModulus,
      IsConjApart (Sum.elim chosen (Subtype.val : ↥ψ.Q → FinPlace (P.E s))))
    (q₁ q₃ : Γ → ClassField.CriticalPair (P.E s) allowed pointUpper weightUpper)
    (q₂ : ClassField.CriticalPair (P.E s) allowed pointUpper weightUpper)
    (hq₁ : ∀ χ, (q₁ χ).HasEmptyRow n) (hq₂ : q₂.HasEmptyRow (Fin 4))
    (hq₃ : ∀ χ, (q₃ χ).HasEmptyRow (Fin 4))
    (generator : 𝓞 P.K) (h_generator : generator * star generator = (M : 𝓞 P.K))
    {rank ambientRank : ℕ} (hn : card n ≤ rank) (h_four : 4 ≤ rank)
    (G : ℕ) [NeZero G] (h_G : ∀ i, (↑G : 𝓞 (P.E s)) ∈ (chosen i).asIdeal)
    (y : Fin 12 × Unit → 𝔸f (P.E s)) (hy : P.intVacuum (V₁₂ P s) (finVec y) ≠ 0) :
    let u : TameChar (P.E s) levelModulus := .one
    let places := LevelPlaces.ofFamilyAndFinset chosen u.Q (h_apart u)
    let unram (a : ClassField.CriticalPair (P.E s) allowed pointUpper weightUpper) :=
      a.mul_tamePart_eq_one_of_subset u places h_chosen.symm.subset
        (fun w hw ↦ ⟨⟨w, hw⟩, rfl⟩)
    let f := Core.numInfPlaces (P.E s)
    let order := NumberFields.residueLinearGroupOrder chosen ambientRank
    let part {k : Type} [Fintype k] [DecidableEq k]
        (a : ClassField.CriticalPair (P.E s) allowed pointUpper weightUpper) (H : a.HasLiftRank k) :=
      a.integralAlgebraicPartAtLevel H u places (unram a) (generator : ℂ) M f order
    let part₁ := fun χ ↦ part (q₁ χ) (hq₁ χ).hasLiftRank
    let part₃ := fun χ ↦ part (q₃ χ) (hq₃ χ).hasLiftRank
    let mean := (∏ χ : Γ, part₃ χ * part₁ χ) ^ ((card Γ : ℂ)⁻¹)
    let degree := fun τ : P.Φ s ↦ p.negWeight τ - p.z
    let c := testFormMultiplier P s M h degree y (part q₂ hq₂.hasLiftRank) mean
    let R := ThetaLift.testFormReciprocal 1 (part q hq.hasLiftRank) c
      (p.normalizedPairLiftAtLevel hp u places (unram p) (generator : ℂ))
    let shortBasis : ℕ := 1 + 2 * (6 * (P.q₁ s * P.d) * (f * rank) ^ 2) ^ 3
    let size := exp ((4 * f * rank ^ 2 : ℕ) * log shortBasis + (2 * f * rank ^ 2 : ℕ) * log G)
    let flatBound (k : ℕ) :=
      let multiplier := log order + 8 * f * (k / 2 : ℕ) * log M
      let C := (∏ i, ((chosen i).q : ℝ)) ^ k *
        exp (P.vacuumConjugateExponent s k + (card (P.Φ s) * k : ℕ) * log 4)
      exp multiplier * (size * (size * C) ^ 2)
    let coefficientBound := sharpnessVacuumConjugateBound P s M h degree * flatBound 4 *
      (flatBound 4 * flatBound (card n))
    let normLog := log order + 8 * f * q.z * log M +
      pairLiftEulerLogBound (P.E s) q.z + pairLiftEulerLogBound (P.E s) p.z -
      ∑ τ : P.Φ s, P.jetLogSize s M (degree τ)
    R ≠ 0 ∧ ∀ σ : ℂ ≃+* ℂ, ‖σ R‖ ≤ exp normLog * coefficientBound ^ 2 := by
  intro u places unram f order part part₁ part₃ mean degree c R shortBasis size flatBound coefficientBound normLog
  have h_gen : generator ≠ 0 := by
    intro hz
    have hM : (M : 𝓞 P.K) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne M)
    exact hM (by simpa [hz] using h_generator.symm)
  obtain ⟨-, hc, h_bound, -⟩ := ThetaLift.testCoefficientGeometricMeanAtLevel_spec
    (M := M) (h := h) (rank := rank) (ambientRank := ambientRank) chosen h_chosen h_apart
    q₁ q₃ q₂ hq₁ hq₂ hq₃ generator h_gen hn h_four G h_G degree y hy
  have h_c : c ≠ 0 := hc
  have h_c_bound (σ : ℂ ≃+* ℂ) : ‖σ c‖ ≤ coefficientBound := h_bound σ
  refine ⟨?_, fun σ ↦ ?_⟩
  · exact ClassField.CriticalPair.untwistedTestFormReciprocalAtLevel_ne_zero
      hp hq.hasLiftRank chosen h_apart h_chosen (generator : ℂ) (by simp [h_gen]) M f order h_c
  · exact ClassField.CriticalPair.norm_map_untwistedTestFormReciprocalAtLevel_le
      (levelModulus := levelModulus) hp hq places ⟨nofun⟩ h_chosen.symm.subset generator
      h_generator σ h_c_bound

end ClassField.CriticalPair

namespace ThetaLift

open NumberField LevelPlaces in
/-- At the prime of the test embedding,
`‖ι R‖ ≤ exp (β + 2 * ρ + 2 * localPrimeSum * log p)`.
The reciprocal `R` uses the four-block test coefficient and the integral algebraic part at trivial
twist. The chosen-place integrality and Taylor frame provide the two inputs to the local bound. -/
theorem norm_padic_mainPairReciprocalAtLevel_le
    {P : Parameters} {s M k h R L levelModulus pointUpper : ℕ} [NeZero M]
    {I J : Type} [Fintype I] [Fintype J] [Nontrivial (InfinitePlace (P.E s))]
    {allowed : Set (FinPlace (P.E s))} {weightUpper : ℝ}
    {mainPair q q₂ : ClassField.CriticalPair (P.E s) allowed pointUpper weightUpper}
    (h_main : mainPair.HasLiftRank (RankOneIndex mainPair.z)) (hq : q.HasEmptyRow (RankOneIndex mainPair.z))
    (hq₂ : q₂.HasEmptyRow (Fin 4))
    (h_bound : (pointUpper : ℝ) ≤ weightUpper) (h_lastPoint : 2 * mainPair.z - 20 ≤ pointUpper)
    (chosen : I → FinPlace (P.E s)) (h_chosen : Set.range chosen = allowed)
    (h_apart : ∀ ψ : TameChar (P.E s) levelModulus,
      IsConjApart (Sum.elim chosen (Subtype.val : ↥ψ.Q → FinPlace (P.E s))))
    (h_tame : ∀ i, mainPair.tamePart (chosen i) ≠ 1) (h_large : 45 < 2 * mainPair.z)
    (subfamily : J → I) (h_inj : Function.Injective (chosen ∘ subfamily))
    (h_card : card J = Core.numInfPlaces (P.E s)) {residueCard rank ambientRank : ℕ}
    (h_q : ∀ i, (chosen (subfamily i)).q = residueCard)
    (h_rankSize : (2 * rank) ^ 2 < residueCard) (h_ambient : rank ≤ ambientRank)
    (h_mainRank : card (RankOneIndex mainPair.z) ≤ rank)
    (scaleGenerator : 𝓞 P.K)
    (hlevel : IsSharpnessLevel P s M scaleGenerator)
    (h_support : Set.range chosen = {w : FinPlace (P.E s) |
      star (algebraMap (𝓞 P.K) (𝓞 (P.E s)) scaleGenerator) ∈ w.asIdeal})
    (h_order : ∀ {w : FinPlace (P.E s)},
      star (algebraMap (𝓞 P.K) (𝓞 (P.E s)) scaleGenerator) ∈ w.asIdeal →
      w.intValuation (star (algebraMap (𝓞 P.K) (𝓞 (P.E s)) scaleGenerator)) = WithZero.exp (-1))
    {S : Finset (P.Φ s)} (weight : P.Φ s → ℕ) {logB off : ℝ}
    (h_frame : P.q₁ s * P.pairedOrbitLength s + R * (P.q₁ s + P.pairedOrbitLength s) ≤ M)
    (h_degree : 3 * (Finsupp.equivFunOnFinite.symm
      (fun x : P.Φ s × Unit ↦ mainPair.negWeight x.1 - mainPair.z)).degree ≤ R)
    (h_sparse : P.IsSparse s L S)
    (h_class : ∀ {u v}, u ∈ S → v ∈ S →
      P.placeClass (P.q₀.dvd_mul_right (towerDeg s)) u =
        P.placeClass (P.q₀.dvd_mul_right (towerDeg s)) v)
    (h_logB : 0 ≤ logB) (h_off : 0 ≤ off)
    (h_weight_off : ∀ τ ∉ S, (weight τ : ℝ) = off)
    (h_weight_le : ∀ τ, (weight τ : ℝ) ≤ exp logB)
    (h_weight_on : ∀ τ ∈ S, exp logB ≤ weight τ)
    (hk_pos : (0 : ℝ) < k) (hk_tower : (k : ℝ) ≤ 2 ^ s)
    (hd : P.d ≤ k) (hkL : k ≤ L) (h_cut : 2 * exp logB / k ≤ h)
    (h_degrees : SharpnessDegreeConditions weight k h (exp logB) logB off
      (Finsupp.equivFunOnFinite.symm (fun x : P.Φ s × Unit ↦ mainPair.negWeight x.1 - mainPair.z)))
    (y : Fin 12 × Unit → 𝔸f (P.E s)) (hy : P.intVacuum (V₁₂ P s) (finVec y) ≠ 0)
    (ι : PrimePadicIso) (ϑ : Twist (P.E s) levelModulus) (hp : (ι.prime : ℕ).Coprime ϑ.normQ)
    {β ρ : ℝ} :
    let hAllowed : allowed.Finite := h_chosen ▸ Set.finite_range chosen
    letI : Fintype (tameChars hAllowed.toFinset) := ofFinite _
    let degree := fun τ : P.Φ s ↦ mainPair.negWeight τ - mainPair.z
    let u : TameChar (P.E s) levelModulus := .one
    let level (ψ : TameChar (P.E s) levelModulus) := LevelPlaces.ofFamilyAndFinset chosen ψ.Q (h_apart ψ)
    let unram (pair : ClassField.CriticalPair (P.E s) allowed pointUpper weightUpper)
        (ψ : TameChar (P.E s) levelModulus) :=
      pair.mul_tamePart_eq_one_of_subset ψ (level ψ) h_chosen.symm.subset
        (fun w hw ↦ ⟨⟨w, hw⟩, rfl⟩)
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
    let mean := (∏ χ : tameChars hAllowed.toFinset, part₃ χ * part₁ χ) ^
      ((card (tameChars hAllowed.toFinset) : ℂ)⁻¹)
    let c₀ := testFormMultiplier P s M h degree y (part q₂ hq₂.hasLiftRank u) mean
    let θ := ϑ.toTameChar
    let X := ClassField.CriticalPair.lValueData h_main θ (level θ) (unram mainPair θ)
    let φ := mainPair.normalizedPairLiftAtLevel h_main θ X.toLevelPlaces X.unramified (scaleGenerator : ℂ)
    ∀ (_h_pairing : ∀ {Ξ Ξ' : X.descentPair.FormV},
          X.descentPair.IsTestForm ι.prime Ξ → X.descentPair.IsTestForm ι.prime Ξ' →
          ‖ι.iso (inner ℂ ((ℂ ∙ φ).starProjection Ξ) ((ℂ ∙ φ).starProjection Ξ'))‖ ≤ exp β)
      (_h_ratio : ‖ι.iso (q₂.ratio θ)⁻¹‖ ≤ exp ρ),
      ‖ι.iso (ThetaLift.testFormReciprocal (ϑ.normQ ^ (card (RankOneIndex mainPair.z) - 1))
        (part q hq.hasLiftRank u) c₀ φ)‖ ≤
        exp (β + 2 * ρ + 2 * ((ThetaFunction.localPrimeSumTotal P.d ι.prime
          (fun e ↦ P.placeOfInt s (-ι.prime ^ e)) weight) * log ι.prime)) := by
  classical
  intro hAllowed degree u level unram part h_last h_fourPoint q₁ q₃ part₁ part₃ mean c₀ θ X φ h_pairing h_ratio
  have h_lastRank : 2 * mainPair.z - 20 ≤ rank := (Nat.sub_le _ _).trans (h_main.1.symm.le.trans h_mainRank)
  have h_M_mem := hlevel.natCast_mem_prod_asIdeal_of_star_generator chosen
    ((h_apart u).injective.comp Sum.inl_injective) h_support h_order
  obtain ⟨hc, -, h_local⟩ := ThetaLift.mainPairTestCoefficientAtLevel_spec
    h_main hq₂ h_bound h_lastPoint chosen h_chosen h_apart h_tame h_large
    subfamily h_inj h_card h_q h_rankSize h_ambient h_lastRank
    scaleGenerator hlevel h_support h_order weight h_frame h_degree
    h_sparse h_class h_logB h_off h_weight_off h_weight_le h_weight_on hk_pos hk_tower hd hkL
    h_cut h_degrees y hy
  have hA : ‖ι.iso (part q hq.hasLiftRank u)‖ ≤ 1 :=
    ClassField.CriticalPair.norm_map_untwistedIntegralAlgebraicPartAtLevel_le_one
      hq.hasLiftRank chosen h_chosen.symm.subset (h_apart u) subfamily h_inj h_card h_q
      h_rankSize h_mainRank h_ambient scaleGenerator M (NeZero.ne M) h_M_mem ι.iso
  exact ThetaLift.norm_padic_testFormReciprocal_le_of_local_tests ι _ _ c₀ (q₂.ratio θ) φ
    (X.descentPair.IsTestForm ι.prime) hc
    (ClassField.CriticalPair.ratio_ne_zero q₂ θ hAllowed 1)
    (ClassField.CriticalPair.star_ratio q₂ θ 1) hA
    (fun e ↦ @h_local ι.prime _ ⟨e⟩ ϑ hp) h_pairing h_ratio

end ThetaLift

/-! ## Standard data -/

namespace New.Data

open CriticalPair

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
  have h_untwisted := ClassField.CriticalPair.norm_map_untwistedTestFormReciprocalAtLevel_le
    (levelModulus := D.M * D.N) hp.hasLiftRank hq (D.levelPlaces .one)
    ⟨nofun⟩ D.range_chosenPlace.symm.subset D.piMBar (M := D.M) (order := D.chosenGroupOrder)
    (by simpa [Data.M] using D.piMBar_mul_star) σ h_arch
  have h_period : 1 ≤ (D.M : ℝ) / P.bigOmega D.towerExp := D.le_of_hasLogBound
  have h_jet : (∑ τ : D.Φ, D.jetSize (D.weight τ)) ≤
      ∑ τ : D.Φ, P.jetLogSize D.towerExp D.M (p.negWeight τ - p.z) := by
    refine Finset.sum_le_sum fun τ _ ↦ ?_
    have h_lower : D.weight τ + D.t ≤ D.liftWeight j τ := by
      rw [D.liftWeight_eq j τ]
      have := D.k_add_t_add_one_le_halfGap
      omega
    have h_weight := hp.le_negWeight τ
    have h_point := hp.z_mem.2
    simpa [ThetaLift.jetRowSize, Data.jetSize, Parameters.jetLogSize] using
      ThetaLift.jetRowSize_le_add h_period (e := 0) (by omega : D.weight τ ≤ p.negWeight τ - p.z)
  have h_denom : log D.chosenGroupOrder + 8 * D.f * q.z * log D.M ≤ D.x ^ 33 := D.le_of_hasLogBound
  have h_euler (k : ℕ) (hk : 2 ≤ k) : pairLiftEulerLogBound D.E k ≤ 4 * D.f := by
    have h_power : (2 : ℝ) ^ (2 - (k : ℝ)) ≤ 1 :=
      rpow_le_one_of_one_le_of_nonpos (by norm_num) (sub_nonpos.2 (by exact_mod_cast hk))
    calc
      _ ≤ 2 * (Module.finrank ℚ D.E : ℝ) * 1 := mul_le_mul_of_nonneg_left h_power (by positivity)
      _ = _ := by norm_num [NumberFields.finrank_eq_two_mul_card_infinitePlace, ← mul_assoc]
  have h_sum : log D.chosenGroupOrder + 8 * D.f * q.z * log D.M +
      pairLiftEulerLogBound D.E q.z + pairLiftEulerLogBound D.E p.z ≤ D.x ^ 33 + 8 * D.f := by
    linarith [h_denom, h_euler q.z hq.hasLiftRank.2, h_euler p.z hp.hasLiftRank.2]
  refine h_untwisted.trans ?_
  rw [← exp_nat_mul, ← exp_add, Nat.cast_ofNat]
  exact exp_le_exp.2 (add_le_add (sub_le_sub h_sum h_jet) le_rfl)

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

open NumberField in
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
  have h_bound : (D.t : ℝ) ≤ 4 * D.b := D.le_of_hasLogBound
  have h_last := hp.lastBlockRank_bounds (by have := D.ten_thousand_le_m; omega)
    (Nat.mul_le_mul_right D.r (by decide : 2 ≤ 5))
  let degree := fun τ : D.Φ ↦ p.negWeight τ - p.z
  have h_degree (τ : D.Φ) : (degree τ : ℝ) ∈ Set.Icc (D.weight τ : ℝ) (D.weight τ + D.x ^ 42) := by
    have h_lower : D.weight τ + D.t ≤ D.liftWeight j τ := by
      rw [D.liftWeight_eq j τ]
      have := D.k_add_t_add_one_le_halfGap
      omega
    exact ClassField.CriticalPair.IsMainPair.rowLength_mem_Icc hp τ h_lower
      (D.liftWeight_le_weight_add (by linarith [hp.j_mem.2]) τ)
  let ν : D.Φ × Unit →₀ ℕ := Finsupp.equivFunOnFinite.symm fun x ↦ degree x.1
  have h_near : IsDegreeInWeightInterval D.weight (D.x ^ 42) ν :=
    ⟨fun τ ↦ (Set.mem_Icc.1 (h_degree τ)).1, fun τ ↦ (Set.mem_Icc.1 (h_degree τ)).2⟩
  have h_conditions : SharpnessDegreeConditions D.weight D.k D.lossFactorCount D.b D.logB (D.a / D.x₁) ν :=
    h_near.toSharpnessDegreeConditions D.weight_add_x_pow_le_two_mul_b
      (D.le_of_hasLogBound : D.x ^ 42 ≤ (⌈6 * D.b / D.k⌉₊ : ℝ))
      (fun p _ hp τ ↦
        New.add_partnerErrors_le_padicValNat_ascFactorial D.towerExp D.k (ν (τ, ()))
          D.towerExp_ne_zero D.k_pos hp (Real.exp_pos D.logB).le
          D.le_of_hasLogBound D.le_of_hasLogBound D.le_of_hasLogBound)
  let R := ⌈6 * D.f * D.b⌉₊
  let period := P.pairedOrbitLength D.towerExp
  have h_frame : D.q₁ * period + R * (D.q₁ + period) ≤ D.M := by
    have h_pow : D.HasLogUpper ((P.d : ℝ) ^ P.ceilLogQ₁ D.towerExp) (D.logB / 100) := by
      rw [hasLogUpper_iff, abs_of_nonneg (by positivity)]
      exact P.pow_ceilLogQ₁_le_exp D.towerExp D.le_of_hasLogBound
    have h_short : (period : ℝ) ≤ D.b :=
      pairedOrbitLength_le_of_dualBasis_bound P D.towerExp
        (fun τ ↦ one_le_norm_phi_relDifferentGen τ D.le_of_hasLogBound) (by
          dsimp only
          exact D.le_of_hasLogBound)
    have h_log : D.HasLogUpper period D.logB := ⟨by rwa [ite_eq_left rfl, Nat.abs_cast]⟩
    exact D.nat_le_of_hasLogBound
  have h_frameDegree : 3 * ν.degree ≤ R := by
    refine Finsupp.mul_degree_le_of_forall_le (b := 2 * D.b) ν 3 (fun x ↦ h_conditions.2.1 x.1) ?_
    convert Nat.le_ceil (6 * D.f * D.b) using 1
    simp only [Fintype.card_prod, Fintype.card_unit, Nat.mul_one]
    ring
  have h_level : IsSharpnessLevel P D.towerExp D.M D.piMBar :=
    IsSharpnessLevel.of_split_levelPrimes D.levelPrime D.levelPrime_prime
      D.levelPrime_modEq_one D.piMBar_mul_star
  have h_cut : 2 * D.b / D.k ≤ D.lossFactorCount := by
    calc
      _ ≤ 6 * D.b / D.k := by
        gcongr
        norm_num
      _ ≤ _ := Nat.le_ceil _
  let chosen := FinPlace.ofAbovePrimeDividing D.piM D.levelPrime
  let rank := 2 * D.n D.m
  let ambientRank := D.r * D.t
  obtain ⟨hj_pos, hj_le⟩ : 1 ≤ j.val ∧ j.val ≤ D.m := hp.j_mem
  have h_ramified := ClassField.CriticalPair.IsMainPair.isRamified hp
    (NumberFields.residueChar_zpow_ne_one_iff D.chiMLocal D.IsChosen
      (fun hw ↦ FinPlace.orderOf_residueCharOnDivisors hw)
      (fun _ ↦ D.chiMLocal_eq_one_of_not_isChosen)
      (Parameters.q₁_mul_d_dvd_q₂ (P := P) (s := D.towerExp))
      (D.nat_lt_of_hasLogBound : 8 * D.m < P.q₁ D.towerExp * P.d)
      j (by omega) (by omega))
  have h_tame (i : (k : Fin 2) × D.ChosenPlace k) : p.tamePart (chosen i) ≠ 1 :=
    (h_ramified _).2 i.2.2.1
  have h_large : 45 < 2 * p.z := by
    have := hp.z_mem.1
    have := D.ten_thousand_le_m
    omega
  have h_size : (2 * rank) ^ 2 < D.levelPrime 0 :=
    (Nat.pow_le_pow_left (Nat.mul_le_mul_left 2 (by dsimp [rank]; omega : rank ≤ 4 * D.n D.m)) 2).trans_lt
      D.nat_lt_of_hasLogBound
  have h_mainRank : card (RankOneIndex p.z) ≤ rank :=
    hq.hasLiftRank.1.le.trans (Nat.mul_le_mul_left 2
      (q.z_mem.2.trans (D.nat_le_of_hasLogBound : D.t ≤ D.n D.m)))
  exact ThetaLift.norm_padic_mainPairReciprocalAtLevel_le (P := P) (s := D.towerExp)
    (M := D.M) (k := D.k) (h := D.lossFactorCount) (R := R) (levelModulus := D.M * D.N)
    hp.hasLiftRank hq hq₂ h_bound h_last.2 chosen D.range_chosenPlace
    (fun χ ↦ (D.levelPlaces χ).apart) h_tame h_large
    (fun w : D.ChosenPlace 0 ↦ ⟨0, w⟩) Subtype.val_injective (D.card_chosenPlace 0)
    (residueCard := D.levelPrime 0) (rank := rank) (ambientRank := ambientRank)
    (fun w ↦ D.q_eq_levelPrime w.property.right) h_size D.nat_le_of_hasLogBound
    h_mainRank
    D.piMBar h_level D.range_chosenPlace D.intValuation_piM D.weight
    h_frame h_frameDegree D.sparse
    (fun {u v} hu hv ↦ (D.placeClass_of_mem_bPlaces u hu).trans (D.placeClass_of_mem_bPlaces v hv).symm)
    (HasLogBound.pos D).le (by positivity) (fun τ hτ ↦ by rw [D.cast_weight, ite_eq_right hτ])
    D.weight_le_b (fun τ hτ ↦ by rw [D.weight_eq_ite, ite_eq_left hτ, D.cast_natB])
    (by exact_mod_cast D.k_pos) (D.le_of_hasLogBound : (D.k : ℝ) ≤ 2 ^ D.towerExp)
    (D.nat_le_of_hasLogBound : P.d ≤ D.k) (Nat.le_mul_of_pos_right _ D.t_odd.pos)
    h_cut h_conditions y hy ι ϑ hϑ h_pairing h_ratio

end New.Data

end
