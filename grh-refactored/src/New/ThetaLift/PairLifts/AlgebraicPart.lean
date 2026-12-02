module

public import New.NumberTheory.Twist.TrivialTwist
public import New.NumberTheory.LValues.TwistRatio.CriticalPairRatio
public import New.ThetaLift.HeckeValues.CharacterLiftNorm
public import New.NumberTheory.LValues.TwistRatio.LValueRatios

/-!
# Algebraic part of the pair lift

The normalized pair lift and its relation to the algebraic part of the critical value.
-/

@[expose] public section

namespace New.Data.CriticalPair

open Fintype

variable {P : Parameters} {D : Data P} {p : D.CriticalPair} {n : Type} [Fintype n] [DecidableEq n]

/-- The twist-independent factor in the squared norm of the unscaled pair lift. It is the product
of the quotient volumes of U(1) and U(n), divided by the Euler product of `placeSign` at
`card n / 2`, times the product of `q - 1` at the chosen places, the hook number, and the Weyl
dimension of the weight of the pair. -/
noncomputable def pairLiftNormFactor (H : p.HasLiftRank n) : ℂ :=
  let κ : NumberField.InfinitePlace D.E → ℕ → ℕ := (lValueData H .one).descentPair.columnCount
  let mass : ℂ := (stdSpace D.E n).quotMeasure.real ⊤ * (stdSpace D.E Unit).quotMeasure.real ⊤ /
    eulerProd (K := D.E) placeSign (card n / 2 : ℕ)
  mass * (∏ i : (j : Fin 2) × D.ChosenPlace j, ((D.chosenPlace i).q - 1) : ℕ) *
    hookNumber κ (rankAt fun _ ↦ n) * card (WeylIndex n κ)

/-- The nonzero factor relates the squared norm of the pair lift to a Hecke L-value and the
twist norm. -/
lemma pairLiftNormFactor_spec (H : p.HasLiftRank n) :
    let C := pairLiftNormFactor H
    C ≠ 0 ∧ ∀ ϑ : D.TameChar,
      (‖(lValueData H ϑ).pairLift‖ : ℂ) ^ 2 =
        C * (p.character * ϑ.toAutChar)⁻¹.L ({w : FinPlace D.E | D.IsChosen w} ∪ ϑ.Q) p.z *
          ϑ.normQ ^ (card n - 1) := by
  -- In `LValueData.inner_pairLift_self_eq_L` the masses, the chosen places and the weight `κ`
  -- do not depend on `ϑ`.
  have h_card : 2 * p.z = card n := H.left.symm
  have hz : 1 < p.z := H.right
  let κ : NumberField.InfinitePlace D.E → ℕ → ℕ := (lValueData H .one).descentPair.columnCount
  let mass : ℂ := (stdSpace D.E n).quotMeasure.real ⊤ * (stdSpace D.E Unit).quotMeasure.real ⊤ /
    eulerProd (K := D.E) placeSign (card n / 2 : ℕ)
  let C : ℂ := mass * (∏ i : (j : Fin 2) × D.ChosenPlace j, ((D.chosenPlace i).q - 1) : ℕ) *
    hookNumber κ (rankAt fun _ ↦ n) * card (WeylIndex n κ)
  have h_mass : mass ≠ 0 := ((lValueData H .one).inner_pairLift_self_eq_L h_card hz).left
  have hC : C ≠ 0 := by
    -- `card_pi` would split the positive number `card (WeylIndex n κ)` into a product.
    simp [C, h_mass, ne_of_gt, -card_pi, Finset.prod_eq_zero_iff, sub_eq_zero]
  change C ≠ 0 ∧ ∀ ϑ : D.TameChar,
      (‖(lValueData H ϑ).pairLift‖ : ℂ) ^ 2 =
        C * (p.character * ϑ.toAutChar)⁻¹.L ({w : FinPlace D.E | D.IsChosen w} ∪ ϑ.Q) p.z *
          ϑ.normQ ^ (card n - 1)
  refine ⟨hC, fun ϑ ↦ ?_⟩
  have h_inner : inner ℂ (lValueData H ϑ).pairLift (lValueData H ϑ).pairLift =
      C * (p.character * ϑ.toAutChar)⁻¹.L (lValueData H ϑ).places p.z *
        (∏ w : ϑ.Q, FinPlace.q w.val : ℕ) ^ (card n - 1) :=
    ((lValueData H ϑ).inner_pairLift_self_eq_L h_card hz).right
  have h_places : (lValueData H ϑ).places = {w | D.IsChosen w} ∪ ϑ.Q := by
    simp [levelPlaces, range_chosenPlace]
  rw [← h_places, TameChar.normQ, ← ϑ.Q.prod_coe_sort]
  exact (inner_self_eq_norm_sq_to_K _).symm.trans h_inner

/-- The factor `D.chosenGroupOrder * p.denomBound ^ 2` by which `integralAlgebraicPart` is a
multiple of `algPart` is nonzero in `ℂ`. Here `D.chosenGroupOrder` is the product of the orders of
the groups `GL (r t)` over the residue fields at the chosen places, and `p.denomBound` is a
denominator for the values of the lift. -/
lemma cast_chosenGroupOrder_mul_denomBound_sq_ne_zero (p : D.CriticalPair) :
    ((D.chosenGroupOrder * p.denomBound ^ 2 : ℕ) : ℂ) ≠ 0 := by
  simp [denomBound, NeZero.ne]

/-- The scalar `P.vacuumScale D.towerExp ^ k * (star D.piMBar * P.jetScale D.towerExp) ^
p.rowLengthSum` is nonzero. It is the scalar by which `normalizedPairLift` is a multiple of the unscaled
lift, for an index set with `k` elements. -/
lemma vacuumScale_pow_mul_pow_rowLengthSum_ne_zero (p : D.CriticalPair) (k : ℕ) :
    P.vacuumScale D.towerExp ^ k * (star (D.piMBar : ℂ) * P.jetScale D.towerExp) ^ p.rowLengthSum ≠
      0 := by
  simp

/-- Let `p = (ν, z)` be a critical pair with `z ≥ 2` and `ϑ` a tame character. The lift
`normalizedPairLift H ϑ` of the character `ν ϑ`, from U(1) to the definite `U(2 z)`, is nonzero. -/
@[simp]
lemma normalizedPairLift_ne_zero (H : p.HasLiftRank n) (ϑ : D.TameChar) : normalizedPairLift H ϑ ≠ 0 := by
  have specification := pairLiftNormFactor_spec H
  set C := pairLiftNormFactor H
  obtain ⟨hC, h_norm_sq⟩ := specification
  change C ≠ 0 at hC
  -- The squared norm of the unscaled lift is a product of nonzero numbers.
  have h_ne : (‖(lValueData H ϑ).pairLift‖ : ℂ) ^ 2 ≠ 0 := by
    rw [h_norm_sq, L_inv_mul]
    simp [hC, p.L_mul_ne_zero ϑ, Finset.prod_eq_zero_iff]
  rw [normalizedPairLift]
  exact smul_ne_zero (p.vacuumScale_pow_mul_pow_rowLengthSum_ne_zero (card n)) (by simpa using h_ne)

open scoped ComplexOrder in
/-- Let `p = (ν, z)` be a critical pair and `H` the hypothesis that the index set `n` has `2 z`
elements, with `z ≥ 2`, and let `ϑ` be a tame character. The algebraic part `algPart H
ϑ = ‖normalizedPairLift H ϑ‖ ^ 2 / N(Q) ^ (card n - 1)` is a positive real number. -/
lemma algPart_pos (H : p.HasLiftRank n) (ϑ : D.TameChar) : 0 < algPart H ϑ := by
  have h_norm : 0 < ‖normalizedPairLift H ϑ‖ := norm_pos_iff.2 (normalizedPairLift_ne_zero H ϑ)
  have h_level : 0 < ϑ.normQ := Nat.pos_of_ne_zero (by simp [Finset.prod_eq_zero_iff])
  rw [algPart_eq_norm_sq_div]
  exact_mod_cast (show (0 : ℝ) < ‖normalizedPairLift H ϑ‖ ^ 2 / ϑ.normQ ^ (card n - 1) by positivity)

/-- Scale of a critical lift at the given rank. -/
noncomputable def algPartLiftScale (p : D.CriticalPair) (rank : ℕ) : ℂ :=
  P.vacuumScale D.towerExp ^ rank * (star (D.piMBar : ℂ) * P.jetScale D.towerExp) ^ p.rowLengthSum

/-- The multiplier of the algebraic part. -/
noncomputable def algPartMultiplier (H : p.HasLiftRank n) : ℂ :=
  ‖p.algPartLiftScale (card n)‖ ^ 2 * pairLiftNormFactor H

/-- Let `p = (ν, z)` be a critical pair and `H : p.HasLiftRank n` the hypothesis that the index set
`n` has `2 z` elements, with `z ≥ 2`. For a tame character `ϑ` of modulus `Q`, `algPart H ϑ` is the
algebraic part of the `L`-value of `ν ϑ` at `z`, defined as `‖φ‖ ^ 2 / N(Q) ^ (card n - 1)`. Here
`φ = normalizedPairLift H ϑ` is the scaled lift of `ν ϑ` to `U(n)`, and `N(Q)` is the product of the norms
of the places of `Q`. There is a constant `A ≠ 0` such that, for every `ϑ`, this number is `A` times
the `L`-value of `ν ϑ` at `z`, without the Euler factors at the chosen places, the modulus `Q` and
their conjugates.
The proof uses `pairLiftNormFactor`. -/
theorem algPartMultiplier_spec (H : p.HasLiftRank n) :
    let A := algPartMultiplier H
    A ≠ 0 ∧ ∀ ϑ : D.TameChar,
      algPart H ϑ = algPartMultiplier H * (p.character * ϑ.toAutChar).L ({w : FinPlace D.E | D.IsChosen w} ∪ ϑ.Q)
        p.z := by
  -- The constant is that of the unscaled lift times the squared absolute value of the scale.
  have specification := pairLiftNormFactor_spec H
  set C := pairLiftNormFactor H
  obtain ⟨hC, h_norm_sq⟩ := specification
  change C ≠ 0 at hC
  let scale := p.algPartLiftScale (card n)
  have h_scale : scale ≠ 0 := p.vacuumScale_pow_mul_pow_rowLengthSum_ne_zero (card n)
  refine ⟨mul_ne_zero (by simpa using h_scale) hC, fun ϑ ↦ ?_⟩
  have h_level : (ϑ.normQ : ℂ) ≠ 0 := by simp [Finset.prod_eq_zero_iff]
  calc algPart H ϑ
      = ‖scale‖ ^ 2 * (‖(lValueData H ϑ).pairLift‖ ^ 2 / ϑ.normQ ^ (card n - 1)) := by
        dsimp only [scale, algPartLiftScale]
        rw [algPart_eq_norm_sq_div, normalizedPairLift, norm_smul, Complex.ofReal_mul]
        ring
    _ = ‖scale‖ ^ 2 * C * (p.character * ϑ.toAutChar).L ({w | D.IsChosen w} ∪ ϑ.Q) p.z := by
        rw [h_norm_sq, L_inv_mul, mul_div_cancel_right₀ _ (pow_ne_zero _ h_level), ← mul_assoc]

open scoped ComplexOrder in
/-- For every tame character `ϑ` of modulus `Q`, the algebraic part `algPart H ϑ = ‖normalizedPairLift H ϑ‖
^ 2 / N(Q) ^ (card n - 1)`, the normalised squared norm of the lift of `ν ϑ`, is positive. It is the
`L`-value of `ν ϑ` at `z`, without the factors at the chosen places, the modulus and their
conjugates, times a number `A` that depends neither on `ϑ` nor on its modulus. -/
theorem algPartMultiplier_pos_spec (H : p.HasLiftRank n) :
    ∀ ϑ : D.TameChar,
      algPart H ϑ = algPartMultiplier H * (p.character * ϑ.toAutChar).L ({w : FinPlace D.E | D.IsChosen w} ∪ ϑ.Q) p.z
        ∧
      0 < algPart H ϑ := by
  exact fun ϑ ↦ ⟨(algPartMultiplier_spec H).2 ϑ, algPart_pos H ϑ⟩

open scoped ComplexOrder in
/-- The sign in `p.ratio ϑ` is the default `1`, so this is the ratio of the absolute values of the
`L`-values at `z` of `(ν ϑ)⁻¹` and of `ν⁻¹`. It is equal to the algebraic part `algPart H
ϑ = ‖normalizedPairLift H ϑ‖ ^ 2 / N(Q) ^ (card n - 1)`, the normalised squared norm of the lift of `ν ϑ`,
divided by the same number for the trivial character. -/
theorem ratio_eq_algPart_div (H : p.HasLiftRank n) (ϑ : D.TameChar) :
    p.ratio ϑ = algPart H ϑ / algPart H TameChar.one := by
  let A := algPartMultiplier H
  have hA := algPartMultiplier_pos_spec H
  obtain ⟨h_value, h_pos⟩ := hA ϑ
  obtain ⟨h_value_one, h_pos_one⟩ := hA TameChar.one
  -- The constant `A` is a factor of a positive number, so it cancels in the quotient.
  have hA_ne : A ≠ 0 := left_ne_zero_of_mul (h_value.symm.trans_ne h_pos.ne')
  have h_div : algPart H ϑ / algPart H TameChar.one =
      (p.character * ϑ.toAutChar)⁻¹.L ({w | D.IsChosen w} ∪ ϑ.Q) p.z / p.character⁻¹.L
        {w | D.IsChosen w} p.z := by
    rw [h_value, h_value_one, mul_div_mul_left _ _ hA_ne, ← L_inv_mul, ← L_inv_mul]
    simp [toAutChar_one_and_toTwist_one_and_Q_one]
  -- The quotient is a positive real number, so it is equal to its norm.
  calc p.ratio ϑ = ‖algPart H ϑ / algPart H TameChar.one‖ := by
        rw [h_div]
        simp [ratio, AutChar.lValueNormRatio]
    _ = algPart H ϑ / algPart H TameChar.one :=
        Complex.norm_of_nonneg' (div_pos h_pos h_pos_one).le

open scoped ComplexOrder in
/-- Let `p = (ν, z)` be a critical pair with `z ≥ 2` and `ϑ` a tame character. The number
`integralAlgebraicPart H ϑ`, a natural multiple of the normalised squared norm of the lift of `ν ϑ`,
is nonzero. -/
@[simp]
lemma integralAlgebraicPart_ne_zero (H : p.HasLiftRank n) (ϑ : D.TameChar) :
    integralAlgebraicPart H ϑ ≠ 0 := by
  rw [integralAlgebraicPart]
  exact mul_ne_zero p.cast_chosenGroupOrder_mul_denomBound_sq_ne_zero (algPart_pos H ϑ).ne'

/-- The multiplier after clearing the denominator. -/
noncomputable def integralAlgPartMultiplier (H : p.HasLiftRank n) : ℂ :=
  (D.chosenGroupOrder * p.denomBound ^ 2 : ℕ) * algPartMultiplier H

/-- There is a constant `A ≠ 0` such that, for every tame character `ϑ`, `integralAlgebraicPart H ϑ`
is `A` times the `L`-function of `(ν ϑ)⁻¹` at `z`, without the Euler factors at the chosen places
(`New.Data.IsChosen`), the places of the modulus `ϑ.Q` and their conjugates. -/
lemma integralAlgPartMultiplier_spec (H : p.HasLiftRank n) :
    let A := integralAlgPartMultiplier H
    A ≠ 0 ∧ ∀ ϑ : D.TameChar,
      integralAlgebraicPart H ϑ =
        A * (p.character * ϑ.toAutChar)⁻¹.L ({w : FinPlace D.E | D.IsChosen w} ∪ ϑ.Q) p.z := by
  obtain ⟨hA, h_value⟩ := algPartMultiplier_spec H
  refine ⟨mul_ne_zero p.cast_chosenGroupOrder_mul_denomBound_sq_ne_zero hA, fun ϑ ↦ ?_⟩
  rw [integralAlgPartMultiplier, integralAlgebraicPart, h_value ϑ, L_inv_mul, mul_assoc]

/-- Let `p = (ν, z)` be a critical pair, `H : p.HasLiftRank n` and `ϑ` a tame character. The ratio
`p.ratio ϑ` of the absolute values of the `L`-values at `z` of `(ν ϑ)⁻¹` and of `ν⁻¹` equals
`integralAlgebraicPart H ϑ / integralAlgebraicPart H TameChar.one`. -/
lemma ratio_eq_integralAlgebraicPart_div (H : p.HasLiftRank n) (ϑ : D.TameChar) :
    p.ratio ϑ = integralAlgebraicPart H ϑ / integralAlgebraicPart H TameChar.one := by
  rw [ratio_eq_algPart_div H, integralAlgebraicPart, integralAlgebraicPart,
    mul_div_mul_left _ _ p.cast_chosenGroupOrder_mul_denomBound_sq_ne_zero]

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
lemma LValueData.formAction_pairLift (s : X.descentPair.ChosenGL Unit) :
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
