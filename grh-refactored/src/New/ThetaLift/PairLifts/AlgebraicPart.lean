module

public import New.NumberTheory.Twists.TrivialTwist
public import New.NumberTheory.Twists.LValues.CriticalPairRatio
public import New.ThetaLift.PairLifts.CharacterLiftNorm
public import New.NumberTheory.Twists.LValues.LValueRatios

/-!
# Algebraic part of the pair lift

The normalized pair lift and its relation to the algebraic part of the critical value.
-/

open New Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section

open PoincareMap

section AlgebraicPartFactors

open Fintype

variable {E n : Type} [Field E] [CMType E] [WeilData E] [Fintype n] [DecidableEq n]

/-- The squared norm of a lift scale times the norm factor of the unscaled lift. -/
noncomputable def ThetaLift.LValueData.normalizedLiftNormFactor
    (X : LValueData E n) (scale : ℂ) : ℂ :=
  ‖scale‖ ^ 2 * X.pairLiftNormFactor

/-- The norm factor of the scaled lift multiplied by the integral denominator-clearing factor. -/
noncomputable def ThetaLift.LValueData.integralLiftNormFactor
    (X : LValueData E n) (scale : ℂ) (A b : ℕ) : ℂ :=
  (A * b ^ 2 : ℕ) * X.normalizedLiftNormFactor scale

end AlgebraicPartFactors

/-- The integer that clears a critical lift's denominator and stabilizer orders is nonzero. -/
lemma ClassField.CriticalPair.cast_groupOrder_mul_liftDenominator_sq_ne_zero
    {E : Type} [Field E] [CMType E] {allowed : Set (FinPlace E)}
    {pointUpper : ℕ} {weightUpper : ℝ} (p : CriticalPair E allowed pointUpper weightUpper)
    (M f d A : ℕ) [NeZero M] [NeZero d] [NeZero A] :
    ((A * p.liftDenominator M f d ^ 2 : ℕ) : ℂ) ≠ 0 := by
  simp [ClassField.CriticalPair.liftDenominator, NeZero.ne]

open scoped ComplexOrder in
/-- The squared norm of a nonzero form divided by a power of the norm of the tame modulus
is positive. -/
lemma ClassField.TameChar.norm_sq_div_normQ_pow_pos
    {E V : Type} [Field E] [CMType E] [NormedAddCommGroup V] {levelModulus : ℕ}
    (ϑ : ClassField.TameChar E levelModulus) {φ : V} (hφ : φ ≠ 0) (k : ℕ) :
    0 < (‖φ‖ : ℂ) ^ 2 / ϑ.normQ ^ k := by
  have h_norm : 0 < ‖φ‖ := norm_pos_iff.2 hφ
  have h_Q : 0 < ϑ.normQ := Nat.pos_of_ne_zero (by simp [Finset.prod_eq_zero_iff])
  have h_pos : (0 : ℝ) < ‖φ‖ ^ 2 / ϑ.normQ ^ k := by positivity
  exact_mod_cast h_pos

namespace ClassField.CriticalPair

open Fintype

/-- The normalization of a critical-pair lift is nonzero when its level generator is nonzero. -/
lemma liftNormalization_ne_zero
    {P : Parameters} {s pointUpper : ℕ} {weightUpper : ℝ}
    {allowed : Set (FinPlace (P.E s))} (p : CriticalPair (P.E s) allowed pointUpper weightUpper)
    {π : ℂ} (hπ : π ≠ 0) (k : ℕ) : p.liftNormalization (s := s) π k ≠ 0 := by
  simp [ClassField.CriticalPair.liftNormalization, hπ]

section ChosenPlaces

variable {E n I : Type} [Field E] [CMType E] [WeilData E]
  [Fintype n] [DecidableEq n] [Fintype I]
  {levelModulus pointUpper : ℕ} {weightUpper : ℝ}
  {allowed : Set (FinPlace E)} {p : CriticalPair E allowed pointUpper weightUpper}
  (H : p.HasLiftRank n) (chosen : I → FinPlace E)
  (h_apart : ∀ ϑ : ClassField.TameChar E levelModulus,
    IsConjApart (Sum.elim chosen (Subtype.val : ↥ϑ.Q → FinPlace E)))
  (h_unram : ∀ (ϑ : ClassField.TameChar E levelModulus) (w : FinPlace E),
    w ∉ Set.range chosen ∪ ↑ϑ.Q → p.tamePart w * ϑ.tamePart w = 1)

/-- Twists of a critical pair with common chosen places have the same nonzero norm factor.
Their unscaled squared norms are this factor times the partial L-value of the inverse
character and a power of the norm of the twist modulus. -/
lemma pairLiftNormFactorAt_spec :
    let X (ϑ : ClassField.TameChar E levelModulus) :=
      ClassField.CriticalPair.lValueData H ϑ
        (LevelPlaces.ofFamilyAndFinset chosen ϑ.Q (h_apart ϑ))
        (fun w hw ↦ h_unram ϑ w (by simpa [LevelPlaces.ofFamilyAndFinset] using hw))
    let C := (X .one).pairLiftNormFactor
    C ≠ 0 ∧ ∀ ϑ, (‖(X ϑ).pairLift‖ : ℂ) ^ 2 =
      C * (p.character * ϑ.toAutChar)⁻¹.L (Set.range chosen ∪ ↑ϑ.Q) p.z *
        ϑ.normQ ^ (card n - 1) := by
  intro X C
  have h_volume : pairLiftVolumeFactor E n ≠ 0 :=
    ((X .one).inner_pairLift_self_eq_L H.1.symm H.2).1
  have hC : (X .one).pairLiftNormFactor ≠ 0 := by
    simp [LValueData.pairLiftNormFactor, h_volume, ne_of_gt, -card_pi,
      Finset.prod_eq_zero_iff, sub_eq_zero]
  refine ⟨hC, fun ϑ ↦ ?_⟩
  have h_inner : inner ℂ (X ϑ).pairLift (X ϑ).pairLift =
      (X .one).pairLiftNormFactor * (p.character * ϑ.toAutChar)⁻¹.L (X ϑ).places p.z *
        (∏ w : ϑ.Q, FinPlace.q w.val : ℕ) ^ (card n - 1) :=
    ((X ϑ).inner_pairLift_self_eq_L H.1.symm H.2).2
  have h_places : (X ϑ).places = Set.range chosen ∪ ↑ϑ.Q := by
    simp [X, LevelPlaces.ofFamilyAndFinset]
  rw [← h_places]
  simp only [ClassField.TameChar.normQ_eq_prod_places]
  exact (inner_self_eq_norm_sq_to_K _).symm.trans h_inner

end ChosenPlaces

section Normalization

variable {P : Parameters} {s levelModulus pointUpper : ℕ} {weightUpper : ℝ}
  {n I : Type} [Fintype n] [DecidableEq n] [Fintype I]
  {allowed : Set (FinPlace (P.E s))} {p : CriticalPair (P.E s) allowed pointUpper weightUpper}
  (H : p.HasLiftRank n) (chosen : I → FinPlace (P.E s))
  (h_apart : ∀ ϑ : ClassField.TameChar (P.E s) levelModulus,
    IsConjApart (Sum.elim chosen (Subtype.val : ↥ϑ.Q → FinPlace (P.E s))))
  (h_unram : ∀ (ϑ : ClassField.TameChar (P.E s) levelModulus) (w : FinPlace (P.E s)),
    w ∉ Set.range chosen ∪ ↑ϑ.Q → p.tamePart w * ϑ.tamePart w = 1)

/-- For twists of a critical pair with common chosen places, the algebraic part is the
partial L-value times a single nonzero factor when the lift normalization is nonzero. -/
theorem normalizedLiftNormFactorAt_spec (πM : ℂ)
    (h_scale : p.liftNormalization (s := s) πM (card n) ≠ 0) :
    let X (ϑ : ClassField.TameChar (P.E s) levelModulus) :=
      ClassField.CriticalPair.lValueData H ϑ
        (LevelPlaces.ofFamilyAndFinset chosen ϑ.Q (h_apart ϑ))
        (fun w hw ↦ h_unram ϑ w (by simpa [LevelPlaces.ofFamilyAndFinset] using hw))
    let A := (X .one).normalizedLiftNormFactor (p.liftNormalization (s := s) πM (card n))
    A ≠ 0 ∧ ∀ ϑ,
      p.algPartAtLevel H ϑ (X ϑ).toLevelPlaces (X ϑ).unramified πM =
        A * (p.character * ϑ.toAutChar).L (Set.range chosen ∪ ↑ϑ.Q) p.z := by
  intro X A
  let scale := p.liftNormalization (s := s) πM (card n)
  obtain ⟨hC, h_norm_sq⟩ := pairLiftNormFactorAt_spec H chosen h_apart h_unram
  have h_norm : (‖scale‖ : ℂ) ≠ 0 := by
    exact_mod_cast norm_ne_zero_iff.mpr h_scale
  refine ⟨mul_ne_zero (pow_ne_zero _ h_norm) hC, fun ϑ ↦ ?_⟩
  have h_level : (ϑ.normQ : ℂ) ≠ 0 := by simp [Finset.prod_eq_zero_iff]
  calc p.algPartAtLevel H ϑ (X ϑ).toLevelPlaces (X ϑ).unramified πM
      = ‖scale‖ ^ 2 * (‖(X ϑ).pairLift‖ ^ 2 / ϑ.normQ ^ (card n - 1)) := by
        rw [ClassField.CriticalPair.algPartAtLevel_eq_norm_sq_div,
          ClassField.CriticalPair.normalizedPairLiftAtLevel_eq_scale_smul, norm_smul,
          Complex.ofReal_mul, mul_pow, mul_div_assoc]
    _ = ‖scale‖ ^ 2 * (X .one).pairLiftNormFactor *
        (p.character * ϑ.toAutChar).L (Set.range chosen ∪ ↑ϑ.Q) p.z := by
        rw [h_norm_sq, (p.hasWeight.mul ϑ.hasWeight).L_inv (h_unram ϑ),
          mul_div_cancel_right₀ _ (pow_ne_zero _ h_level), ← mul_assoc]

/-- At a common chosen level equal to the allowed set of places, the normalized lift of
the twisted critical character is nonzero if its scale is nonzero. -/
theorem normalizedPairLiftAtLevel_ne_zero (πM : ℂ)
    (h_scale : p.liftNormalization (s := s) πM (card n) ≠ 0) (h_chosen : Set.range chosen = allowed)
    (ϑ : ClassField.TameChar (P.E s) levelModulus) :
    let X := ClassField.CriticalPair.lValueData H ϑ
      (LevelPlaces.ofFamilyAndFinset chosen ϑ.Q (h_apart ϑ))
      (fun w hw ↦ h_unram ϑ w (by simpa [LevelPlaces.ofFamilyAndFinset] using hw))
    p.normalizedPairLiftAtLevel H ϑ X.toLevelPlaces X.unramified πM ≠ 0 := by
  intro X h_zero
  obtain ⟨hA_ne, hA⟩ := normalizedLiftNormFactorAt_spec H chosen h_apart h_unram πM h_scale
  have h_value := hA ϑ
  rw [ClassField.CriticalPair.algPartAtLevel, h_zero, norm_zero, Complex.ofReal_zero, zero_pow (by decide : 2 ≠ 0),
    zero_div, h_chosen] at h_value
  have h_allowed : allowed.Finite := h_chosen ▸ Set.finite_range chosen
  exact mul_ne_zero hA_ne (p.L_mul_ne_zero ϑ h_allowed) h_value.symm

open scoped ComplexOrder in
/-- The integral algebraic part at the chosen level is nonzero when the normalization and
the denominator-clearing multiplier are nonzero. -/
lemma integralAlgebraicPartAtLevel_ne_zero
    (πM : ℂ) (h_scale : p.liftNormalization (s := s) πM (card n) ≠ 0)
    (h_chosen : Set.range chosen = allowed) (ϑ : ClassField.TameChar (P.E s) levelModulus)
    (M f A : ℕ) [NeZero M] [NeZero P.d] [NeZero A] :
    let X := ClassField.CriticalPair.lValueData H ϑ
      (LevelPlaces.ofFamilyAndFinset chosen ϑ.Q (h_apart ϑ))
      (fun w hw ↦ h_unram ϑ w (by simpa [LevelPlaces.ofFamilyAndFinset] using hw))
    p.integralAlgebraicPartAtLevel H ϑ X.toLevelPlaces X.unramified πM M f A ≠ 0 := by
  intro X
  rw [ClassField.CriticalPair.integralAlgebraicPartAtLevel,
    ClassField.CriticalPair.algPartAtLevel_eq_norm_sq_div]
  exact mul_ne_zero (p.cast_groupOrder_mul_liftDenominator_sq_ne_zero M f P.d A)
    (ϑ.norm_sq_div_normQ_pow_pos
      (normalizedPairLiftAtLevel_ne_zero H chosen h_apart h_unram πM h_scale h_chosen ϑ)
      (card n - 1)).ne'

open scoped ComplexOrder in
/-- The ratio of partial L-value norms equals the ratio of algebraic parts at a common level
when the chosen places are exactly the allowed places of the pair. -/
theorem ratio_eq_algPartAtLevel_div (πM : ℂ)
    (h_scale : p.liftNormalization (s := s) πM (card n) ≠ 0) (h_chosen : Set.range chosen = allowed)
    (ϑ : ClassField.TameChar (P.E s) levelModulus) :
    let X (χ : ClassField.TameChar (P.E s) levelModulus) :=
      ClassField.CriticalPair.lValueData H χ
        (LevelPlaces.ofFamilyAndFinset chosen χ.Q (h_apart χ))
        (fun w hw ↦ h_unram χ w (by simpa [LevelPlaces.ofFamilyAndFinset] using hw))
    let F (χ : ClassField.TameChar (P.E s) levelModulus) :=
      p.algPartAtLevel H χ (X χ).toLevelPlaces (X χ).unramified πM
    p.ratio ϑ = F ϑ / F .one := by
  intro X F
  obtain ⟨hA_ne, hA⟩ := normalizedLiftNormFactorAt_spec H chosen h_apart h_unram πM h_scale
  have h_pos (χ : ClassField.TameChar (P.E s) levelModulus) : 0 < F χ := by
    have h_lift := normalizedPairLiftAtLevel_ne_zero H chosen h_apart h_unram πM h_scale h_chosen χ
    exact χ.norm_sq_div_normQ_pow_pos h_lift (card n - 1)
  have h_div : F ϑ / F .one =
      (p.character * ϑ.toAutChar)⁻¹.L (allowed ∪ ↑ϑ.Q) p.z / p.character⁻¹.L allowed p.z := by
    dsimp only [F]
    rw [hA ϑ, hA ClassField.TameChar.one, mul_div_mul_left _ _ hA_ne,
      h_chosen, ← ClassField.CriticalPair.L_inv_mul, ← ClassField.CriticalPair.L_inv_mul]
    have h_char_one : (ClassField.TameChar.one : ClassField.TameChar (P.E s) levelModulus).toAutChar = 1 := rfl
    simp [h_char_one]
  calc p.ratio ϑ = ‖F ϑ / F .one‖ := by
        rw [h_div]
        simp [ClassField.CriticalPair.ratio, AutChar.lValueNormRatio]
    _ = F ϑ / F .one :=
        Complex.norm_of_nonneg' (div_pos (h_pos ϑ) (h_pos ClassField.TameChar.one)).le

/-- The integral multiple of the algebraic part at a common chosen level is the partial
L-value of the inverse character times one nonzero factor, independent of the twist. -/
theorem integralLiftNormFactorAt_spec (πM : ℂ) (M f A : ℕ)
    (h_scale : p.liftNormalization (s := s) πM (card n) ≠ 0)
    (h_clear : ((A * p.liftDenominator M f P.d ^ 2 : ℕ) : ℂ) ≠ 0) :
    let X (ϑ : ClassField.TameChar (P.E s) levelModulus) :=
      ClassField.CriticalPair.lValueData H ϑ
        (LevelPlaces.ofFamilyAndFinset chosen ϑ.Q (h_apart ϑ))
        (fun w hw ↦ h_unram ϑ w (by simpa [LevelPlaces.ofFamilyAndFinset] using hw))
    let C := (X .one).integralLiftNormFactor (p.liftNormalization (s := s) πM (card n))
      A (p.liftDenominator M f P.d)
    C ≠ 0 ∧ ∀ ϑ,
      p.integralAlgebraicPartAtLevel H ϑ (X ϑ).toLevelPlaces (X ϑ).unramified πM M f A =
        C * (p.character * ϑ.toAutChar)⁻¹.L (Set.range chosen ∪ ↑ϑ.Q) p.z := by
  intro X C
  obtain ⟨h_norm_ne, h_norm⟩ := normalizedLiftNormFactorAt_spec H chosen h_apart h_unram πM h_scale
  refine ⟨mul_ne_zero h_clear h_norm_ne, fun ϑ ↦ ?_⟩
  dsimp only [C, LValueData.integralLiftNormFactor]
  rw [ClassField.CriticalPair.integralAlgebraicPartAtLevel, h_norm ϑ,
    (p.hasWeight.mul ϑ.hasWeight).L_inv (h_unram ϑ), mul_assoc]

end Normalization

end ClassField.CriticalPair

/-! ## Standard data -/

namespace New.Data.CriticalPair

open Fintype

variable {P : Parameters} {D : Data P}
  {p : ClassField.CriticalPair D.E {w | D.IsChosen w} D.t (4 * D.b)} {n : Type} [Fintype n] [DecidableEq n]

/-- Let `p = (ν, z)` be a critical pair with `z ≥ 2` and `ϑ` a tame character. The lift
`normalizedPairLift H ϑ` of the character `ν ϑ`, from U(1) to the definite `U(2 z)`, is nonzero. -/
@[simp]
lemma normalizedPairLift_ne_zero (H : ClassField.CriticalPair.HasLiftRank p n)
    (ϑ : ClassField.TameChar D.E (D.M * D.N)) : normalizedPairLift H ϑ ≠ 0 := by
  exact ClassField.CriticalPair.normalizedPairLiftAtLevel_ne_zero (P := P) (s := D.towerExp)
    (levelModulus := D.M * D.N) H (FinPlace.ofAbovePrimeDividing D.piM D.levelPrime)
    (fun χ ↦ (D.levelPlaces χ).apart)
    (fun χ w hw ↦ by
      have h := ClassField.CriticalPair.mul_tamePart_eq_one_of_subset (p := p) χ (D.levelPlaces χ)
        D.range_chosenPlace.symm.subset
      exact h w (by simpa [levelPlaces, LevelPlaces.ofFamilyAndFinset] using hw))
    (D.piMBar : ℂ) (p.liftNormalization_ne_zero (s := D.towerExp) (π := (D.piMBar : ℂ)) (by simp) (card n)) D.range_chosenPlace ϑ

open scoped ComplexOrder in
/-- With its default sign `1`, `ClassField.CriticalPair.ratio p ϑ` is the ratio of the absolute
values of the `L`-values at `z` of `(ν ϑ)⁻¹` and of `ν⁻¹`. It is equal to the algebraic part `algPart H
ϑ = ‖normalizedPairLift H ϑ‖ ^ 2 / N(Q) ^ (card n - 1)`, the normalised squared norm of the lift of `ν ϑ`,
divided by the same number for the trivial character. -/
theorem ratio_eq_algPart_div (H : ClassField.CriticalPair.HasLiftRank p n)
    (ϑ : ClassField.TameChar D.E (D.M * D.N)) :
    New.Data.CriticalPair.ratio p ϑ = algPart H ϑ / algPart H ClassField.TameChar.one := by
  exact ClassField.CriticalPair.ratio_eq_algPartAtLevel_div (P := P) (s := D.towerExp)
    (levelModulus := D.M * D.N) H (FinPlace.ofAbovePrimeDividing D.piM D.levelPrime)
    (fun χ ↦ (D.levelPlaces χ).apart)
    (fun χ w hw ↦ by
      have h := ClassField.CriticalPair.mul_tamePart_eq_one_of_subset (p := p) χ (D.levelPlaces χ)
        D.range_chosenPlace.symm.subset
      exact h w (by simpa [levelPlaces, LevelPlaces.ofFamilyAndFinset] using hw))
    (D.piMBar : ℂ) (p.liftNormalization_ne_zero (s := D.towerExp) (π := (D.piMBar : ℂ)) (by simp) (card n)) D.range_chosenPlace ϑ

open scoped ComplexOrder in
/-- Let `p = (ν, z)` be a critical pair with `z ≥ 2` and `ϑ` a tame character. The number
`integralAlgebraicPart H ϑ`, a natural multiple of the normalised squared norm of the lift of `ν ϑ`,
is nonzero. -/
@[simp]
lemma integralAlgebraicPart_ne_zero (H : ClassField.CriticalPair.HasLiftRank p n)
    (ϑ : ClassField.TameChar D.E (D.M * D.N)) :
    integralAlgebraicPart H ϑ ≠ 0 := by
  exact ClassField.CriticalPair.integralAlgebraicPartAtLevel_ne_zero (P := P) (s := D.towerExp)
    (levelModulus := D.M * D.N) H (FinPlace.ofAbovePrimeDividing D.piM D.levelPrime)
    (fun χ ↦ (D.levelPlaces χ).apart)
    (fun χ w hw ↦ by
      have h := ClassField.CriticalPair.mul_tamePart_eq_one_of_subset (p := p)
        χ (D.levelPlaces χ) D.range_chosenPlace.symm.subset
      exact h w (by simpa [levelPlaces, LevelPlaces.ofFamilyAndFinset] using hw))
    (D.piMBar : ℂ) (p.liftNormalization_ne_zero (s := D.towerExp) (π := (D.piMBar : ℂ)) (by simp) (card n))
    D.range_chosenPlace ϑ D.M D.f D.chosenGroupOrder

/-- There is a constant `A ≠ 0` such that, for every tame character `ϑ`, `integralAlgebraicPart H ϑ`
is `A` times the `L`-function of `(ν ϑ)⁻¹` at `z`, without the Euler factors at the chosen places
(`FinPlace.Divides`), the places of the modulus `ϑ.Q` and their conjugates. -/
lemma integralAlgPartMultiplier_spec (H : ClassField.CriticalPair.HasLiftRank p n) :
    let A := (lValueData H .one).integralLiftNormFactor
      (ClassField.CriticalPair.liftNormalization (s := D.towerExp) p (D.piMBar : ℂ) (card n))
      D.chosenGroupOrder (p.liftDenominator D.M D.f P.d)
    A ≠ 0 ∧ ∀ ϑ : (ClassField.TameChar D.E (D.M * D.N)),
      integralAlgebraicPart H ϑ =
        A * (p.character * ϑ.toAutChar)⁻¹.L
          ({w : FinPlace D.E | FinPlace.Divides w D.piM} ∪ ϑ.Q) p.z := by
  intro A
  have h := ClassField.CriticalPair.integralLiftNormFactorAt_spec (P := P) (s := D.towerExp)
    (levelModulus := D.M * D.N) H (FinPlace.ofAbovePrimeDividing D.piM D.levelPrime)
    (fun χ ↦ (D.levelPlaces χ).apart)
    (fun χ w hw ↦ by
      have h := ClassField.CriticalPair.mul_tamePart_eq_one_of_subset (p := p) χ (D.levelPlaces χ)
        D.range_chosenPlace.symm.subset
      exact h w (by simpa [levelPlaces, LevelPlaces.ofFamilyAndFinset] using hw))
    (D.piMBar : ℂ) D.M D.f D.chosenGroupOrder
    (p.liftNormalization_ne_zero (s := D.towerExp) (π := (D.piMBar : ℂ)) (by simp) (card n))
    (p.cast_groupOrder_mul_liftDenominator_sq_ne_zero D.M D.f P.d D.chosenGroupOrder)
  refine ⟨h.1, fun ϑ ↦ ?_⟩
  have h_places := congrArg (fun S : Set (FinPlace D.E) ↦
    (p.character * ϑ.toAutChar)⁻¹.L (S ∪ ↑ϑ.Q) p.z) D.range_chosenPlace
  exact (h.2 ϑ).trans (congrArg (A * ·) h_places)

/-- Let `p = (ν, z)` be a critical pair, `H : p.HasLiftRank n` and `ϑ` a tame character. The ratio
`ClassField.CriticalPair.ratio p ϑ` of the absolute values of the `L`-values at `z` of `(ν ϑ)⁻¹` and of `ν⁻¹` equals
`integralAlgebraicPart H ϑ / integralAlgebraicPart H ClassField.TameChar.one`. -/
lemma ratio_eq_integralAlgebraicPart_div (H : ClassField.CriticalPair.HasLiftRank p n)
    (ϑ : ClassField.TameChar D.E (D.M * D.N)) :
    New.Data.CriticalPair.ratio p ϑ = integralAlgebraicPart H ϑ / integralAlgebraicPart H ClassField.TameChar.one := by
  have h_multiplier : ((D.chosenGroupOrder * (p.liftDenominator D.M D.f P.d) ^ 2 : ℕ) : ℂ) ≠ 0 :=
    p.cast_groupOrder_mul_liftDenominator_sq_ne_zero D.M D.f P.d D.chosenGroupOrder
  have h_denom : denomBound (D := D) p = p.liftDenominator D.M D.f P.d := rfl
  rw [ratio_eq_algPart_div H, integralAlgebraicPart, integralAlgebraicPart, h_denom,
    mul_div_mul_left _ _ h_multiplier]

end New.Data.CriticalPair

namespace New

open Fintype Finset Matrix Complex Space SiegelWeil Rows WeilData

section

variable {E m : Type} [Field E] [CMType E] [WeilData E] [Fintype m] [DecidableEq m]
  (X : LValueData E m)

/-- Let `X` be data for the lift from U(1) to the definite unitary group on `m`, with descent pair
`X.descentPair` (the line, the group on `m` and the character of `X`). The product `ChosenGL Unit`
of the groups `GL₁` over the residue fields at the chosen places, which acts on algebraic forms by
`formAction`, fixes `X.pairLift`, a multiple of the theta lift of the constant function `1`. -/
lemma _root_.ThetaLift.LValueData.formAction_pairLift (s : X.descentPair.ChosenGL Unit) :
    X.descentPair.formAction s X.pairLift = X.pairLift := by
  -- The group fixes the constant `1` and commutes with the theta lift.
  have h_fix : X.descentPair.W.formRep (typeKernel 0 X.descentPair.signs)
    (liftResidue s : stdLevel E Unit)
      X.constForm = X.constForm := rfl
  rw [X.pairLift_eq_smul_thetaLiftOfOne, X.thetaLiftOfOne_eq, map_smul,
    ← X.descentPair.thetaLift_formRep X.fitsParams_descentPair _ (reduceFamily_liftResidue s),
      h_fix]

end

end New
