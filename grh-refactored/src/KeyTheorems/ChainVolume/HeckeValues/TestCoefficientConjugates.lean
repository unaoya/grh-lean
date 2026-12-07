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

/-! # Conjugate bounds for the geometric mean of test coefficients -/

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil ThetaLift Weil

@[expose] public section


open Exchange

open Exchange

open ThetaLift.Rows

open ThetaLift.Rows

open Exchange

open PoincareMap

noncomputable section

namespace ThetaLift

open Fintype AutChar

variable {E : Type} [Field E] [CMType E] [WeilData E] {allowed : Set (FinPlace E)}
  {pointUpper : ℕ} {weightUpper : ℝ}

/-- The empty-row pair for the last block of the rank-one index at `z`. -/
def emptyRowPairAtLastBlock (hAllowed : allowed.Finite) (h_bound : (pointUpper : ℝ) ≤ weightUpper)
    (z : ℕ) (hz : 12 ≤ z) (h_rank : 2 * z - 20 ≤ pointUpper) :
    tameChars hAllowed.toFinset → CriticalPair E allowed pointUpper weightUpper :=
  emptyRowPair hAllowed h_bound (Fin (2 * z - 20)) (by simp only [card_fin]; omega)
    (by simpa only [card_fin] using h_rank)

/-- The last block has the prescribed character and has empty rows. Its rank is twice `z - 10`. -/
lemma emptyRowPairAtLastBlock_spec (hAllowed : allowed.Finite)
    (h_bound : (pointUpper : ℝ) ≤ weightUpper) {z : ℕ}
    (hz : 12 ≤ z) (h_rank : 2 * z - 20 ≤ pointUpper) (χ : tameChars hAllowed.toFinset) :
    let q := emptyRowPairAtLastBlock hAllowed h_bound z hz h_rank χ
    (rankTwist q.character (Fin (2 * z - 20)) = χ.val.1 ∧ q.tamePart = χ.val.2) ∧
      q.HasEmptyRow (Fin (2 * z - 20)) := by
  have h_even : 2 ∣ card (Fin (2 * z - 20)) := by
    simp only [card_fin]
    exact ⟨z - 10, by omega⟩
  exact emptyRowPair_spec hAllowed h_bound _ _ _ h_even χ

end ThetaLift

open Matrix Fintype Real Finset IsUltrametricDist Rows ThetaLift.LValueData Submodule AutChar

namespace ThetaLift

/-- The principal geometric mean `(∏ i, f i * g i) ^ (card G)⁻¹` of the pairwise products. -/
noncomputable abbrev finiteProductGeometricMean
    {G : Type*} [Fintype G] (f g : G → ℂ) : ℂ :=
  (∏ i, f i * g i) ^ ((Fintype.card G : ℂ)⁻¹)

/-- The geometric mean of pairwise products of two nonzero families on a finite
group is nonzero, recovers the product by taking a power, and has a conjugate
norm bounded by the product of the two family bounds. -/
private theorem finiteProductGeometricMean_spec {G : Type*} [Group G] [Fintype G]
    (f g : G → ℂ) {B₁ B₂ : ℝ}
    (hf : ∀ i, f i ≠ 0) (hg : ∀ i, g i ≠ 0)
    (hf_bound : ∀ (σ : ℂ ≃+* ℂ) i, ‖σ (f i)‖ ≤ B₁)
    (hg_bound : ∀ (σ : ℂ ≃+* ℂ) i, ‖σ (g i)‖ ≤ B₂) :
    let L := finiteProductGeometricMean f g
    L ≠ 0 ∧ L ^ card G = (∏ i : G, f i * g i) ∧ ∀ σ : ℂ ≃+* ℂ, ‖σ L‖ ≤ B₁ * B₂ := by
  let L := finiteProductGeometricMean f g
  have h_pow : L ^ card G = ∏ i : G, f i * g i := Complex.cpow_nat_inv_pow _ card_ne_zero
  have h_pow_ne : L ^ card G ≠ 0 := by
    rw [h_pow]
    exact Finset.prod_ne_zero_iff.2 fun i _ ↦ mul_ne_zero (hf i) (hg i)
  refine ⟨ne_zero_pow card_ne_zero h_pow_ne, h_pow, fun σ ↦ ?_⟩
  obtain ⟨i, j, -, h_norm⟩ := exists_mul_eq_le_map_mul_of_pow_eq_prod
    (nnnormHom.toMonoidHom.comp σ.toMonoidHom) h_pow 1
  calc
    ‖σ L‖ ≤ ‖σ (f i * g j)‖ := NNReal.coe_le_coe.2 h_norm
    _ = ‖σ (f i)‖ * ‖σ (g j)‖ := by rw [map_mul, norm_mul]
    _ ≤ B₁ * B₂ :=
      mul_le_mul (hf_bound σ i) (hg_bound σ j) (norm_nonneg _)
        ((norm_nonneg _).trans (hf_bound σ 1))

/-- The test coefficient combines the vacuum and the central block value
with the geometric mean of the values in the other two blocks. The same
mean gives an archimedean bound and the power identity for local selection. -/
private theorem testCoefficientGeometricMean_spec {G : Type} [Group G] [Fintype G]
    (part₁ part₃ : G → ℂ) (t L₂ : ℂ) (ht : t ≠ 0) (h₂ : L₂ ≠ 0)
    (h₁ : ∀ χ, part₁ χ ≠ 0) (h₃ : ∀ χ, part₃ χ ≠ 0)
    {A B C₁ C₃ : ℝ}
    (h_t : ∀ σ : ℂ ≃+* ℂ, ‖σ t‖ ≤ A)
    (h₂_bound : ∀ σ : ℂ ≃+* ℂ, ‖σ L₂‖ ≤ B)
    (h₁_bound : ∀ (σ : ℂ ≃+* ℂ) χ, ‖σ (part₁ χ)‖ ≤ C₁)
    (h₃_bound : ∀ (σ : ℂ ≃+* ℂ) χ, ‖σ (part₃ χ)‖ ≤ C₃) :
    let L := finiteProductGeometricMean part₃ part₁
    t * L₂ * L ≠ 0 ∧
      (∀ σ : ℂ ≃+* ℂ, ‖σ (t * L₂ * L)‖ ≤ A * B * (C₃ * C₁)) ∧
      L ^ card G = ∏ χ, part₃ χ * part₁ χ := by
  intro L
  obtain ⟨hL_ne, hL_pow, hL_bound⟩ :=
    ThetaLift.finiteProductGeometricMean_spec part₃ part₁ h₃ h₁ h₃_bound h₁_bound
  refine ⟨mul_ne_zero (mul_ne_zero ht h₂) hL_ne, fun σ ↦ ?_, hL_pow⟩
  calc
    ‖σ (t * L₂ * L)‖ = ‖σ t‖ * ‖σ L₂‖ * ‖σ L‖ := by simp only [map_mul, norm_mul]
    _ ≤ A * B * (C₃ * C₁) := by
      have hA : 0 ≤ A := (norm_nonneg _).trans (h_t σ)
      have hB : 0 ≤ B := (norm_nonneg _).trans (h₂_bound σ)
      exact mul_le_mul (mul_le_mul (h_t σ) (h₂_bound σ) (norm_nonneg _) hA)
        (hL_bound σ) (norm_nonneg _) (mul_nonneg hA hB)

end ThetaLift

namespace ThetaFunction

open NumberField in
/-- The level norm `M` belongs to `∏ i, (chosen i).asIdeal` when the chosen places
are the simple ideal factors of the conjugate of the level generator. -/
private lemma IsSharpnessLevel.natCast_mem_prod_asIdeal_of_star_generator
    {P : Parameters} {s M : ℕ} {generator : 𝓞 P.K}
    (hlevel : IsSharpnessLevel P s M generator) {I : Type} [Fintype I]
    (chosen : I → FinPlace (P.E s)) (h_inj : Function.Injective chosen)
    (h_support : Set.range chosen = {w : FinPlace (P.E s) |
      star (algebraMap (𝓞 P.K) (𝓞 (P.E s)) generator) ∈ w.asIdeal})
    (h_order : ∀ {w : FinPlace (P.E s)},
      star (algebraMap (𝓞 P.K) (𝓞 (P.E s)) generator) ∈ w.asIdeal →
      w.intValuation (star (algebraMap (𝓞 P.K) (𝓞 (P.E s)) generator)) = WithZero.exp (-1)) :
    (↑M : 𝓞 (P.E s)) ∈ ∏ i, (chosen i).asIdeal := by
  let a := star (algebraMap (𝓞 P.K) (𝓞 (P.E s)) generator)
  have h_norm : a * algebraMap (𝓞 P.K) (𝓞 (P.E s)) generator = M :=
    NumberFields.star_algebraMap_mul_algebraMap_eq_natCast hlevel.1
  have ha : a ≠ 0 := left_ne_zero_of_mul (h_norm.trans_ne (Nat.cast_ne_zero.2 hlevel.2.1))
  rw [← NumberFields.span_singleton_eq_prod_asIdeal chosen ha h_support h_inj h_order, Ideal.mem_span_singleton]
  exact ⟨_, h_norm.symm⟩

/-- If the integral vacuum at `y` is nonzero, then its scaled value `t` is nonzero
and `‖σ t‖ ≤ sharpnessVacuumConjugateBound P s M h l` for each complex conjugation. -/
private lemma sharpnessVacuumScale_ne_zero_and_norm_map_le
    {P : Parameters} {s M h : ℕ} [NeZero M] (l : P.Φ s → ℕ)
    (y : Fin 12 × Unit → 𝔸f (P.E s)) (hy : P.intVacuum (V₁₂ P s) (finVec y) ≠ 0) :
    let t := sharpnessVacuumScale P s M h l y
    t ≠ 0 ∧ ∀ σ : ℂ ≃+* ℂ, ‖σ t‖ ≤ sharpnessVacuumConjugateBound P s M h l := by
  refine ⟨?_, fun σ ↦ ?_⟩
  · simp [sharpnessVacuumScale, NeZero.ne M, hy, Finset.prod_eq_zero_iff, lossProductAt_ne_zero]
  · simp only [sharpnessVacuumScale, sharpnessVacuumConjugateBound,
      map_mul, norm_mul, map_natCast, Complex.norm_natCast]
    exact mul_le_mul_of_nonneg_left
      (Parameters.norm_ringEquiv_intVacuum_le (P := P) (V := V₁₂ P s) (x := y) σ) (Nat.cast_nonneg _)

end ThetaFunction

namespace ThetaLift

/-- The class-count factor for an empty-row block. At modulus zero the level factor is one,
preserving the convention in the logarithmic bound. -/
noncomputable def emptyRowClassCountFactor (P : Parameters) (s G rank : ℕ) : ℝ :=
  let f := Core.numInfPlaces (P.E s)
  let c : ℕ := 1 + 2 * (6 * (P.q₁ s * P.d) * (f * rank) ^ 2) ^ 3
  (c : ℝ) ^ (4 * f * rank ^ 2) * ((max 1 G : ℕ) : ℝ) ^ (2 * f * rank ^ 2)

/-- The logarithmic form of the class-count factor. -/
lemma emptyRowClassCountFactor_eq_exp (P : Parameters) (s G rank : ℕ) :
    emptyRowClassCountFactor P s G rank =
      exp ((4 * Core.numInfPlaces (P.E s) * rank ^ 2 : ℕ) *
        log (1 + 2 * (6 * (P.q₁ s * P.d) * (Core.numInfPlaces (P.E s) * rank) ^ 2) ^ 3 : ℕ) +
        (2 * Core.numInfPlaces (P.E s) * rank ^ 2 : ℕ) * log G) := by
  have h_basis : (0 : ℝ) <
      ((1 + 2 * (6 * (P.q₁ s * P.d) * (Core.numInfPlaces (P.E s) * rank) ^ 2) ^ 3 : ℕ) : ℝ) := by
    positivity
  have h_level : (0 : ℝ) < ((max 1 G : ℕ) : ℝ) :=
    Nat.cast_pos.2 (lt_of_lt_of_le Nat.one_pos (le_max_left 1 G))
  have h_log : log ((max 1 G : ℕ) : ℝ) = log G := by
    cases G with
    | zero => norm_num
    | succ G => rw [max_eq_right (Nat.succ_le_succ (Nat.zero_le G))]
  rw [emptyRowClassCountFactor, ← h_log, exp_add]
  simp only [exp_nat_mul, exp_log h_basis, exp_log h_level]

end ThetaLift

namespace ClassField.CriticalPair

open NumberField in
/-- The untwisted empty-row algebraic part satisfies
`‖σ A₀‖ ≤ exp multiplier * (size * (size * C) ^ 2)`.
The common principal level bounds both class counts by `size`.
The term `C` counts the residues and includes the vacuum bound. -/
private lemma norm_map_flatIntegralAlgebraicPartAtLevel_le
    {P : Parameters} {s levelModulus pointUpper : ℕ} {weightUpper : ℝ}
    {n : Type} [Fintype n] [DecidableEq n]
    {allowed : Set (FinPlace (P.E s))} {q : ClassField.CriticalPair (P.E s) allowed pointUpper weightUpper}
    (hq : q.HasEmptyRow n) (places : LevelPlaces (P.E s)) [IsEmpty places.TwistIndex]
    (h_allowed : allowed ⊆ Set.range places.chosenPlace) (generator : ℂ)
    (M order G r : ℕ) [NeZero M] [NeZero order] [NeZero G] (hr : card n ≤ r)
    (h_level : ∀ i, (G : RingOfIntegers (P.E s)) ∈ (places.placeAt i).asIdeal)
    (σ : ℂ ≃+* ℂ) :
    let ψ : ClassField.TameChar (P.E s) levelModulus := .one
    let h_unram := q.mul_tamePart_eq_one_of_subset ψ places h_allowed (by simp [ψ])
    let X := ClassField.CriticalPair.lValueData hq.hasLiftRank ψ places h_unram
    let C := card (n × Unit → (X.descentPair.levelModulus 1).ResidueRing) *
      exp (P.vacuumConjugateExponent s (card n) + card (P.Φ s × n × Unit) * log 4)
    let f := Core.numInfPlaces (P.E s)
    let multiplier := log order + 8 * f * q.z * log M
    ‖σ (q.integralAlgebraicPartAtLevel hq.hasLiftRank ψ places h_unram
        generator M (Core.numInfPlaces (P.E s)) order)‖ ≤
      exp multiplier * (ThetaLift.emptyRowClassCountFactor P s G r *
        (ThetaLift.emptyRowClassCountFactor P s G r * C) ^ 2) := by
  intro ψ h_unram X C f multiplier
  let size := ThetaLift.emptyRowClassCountFactor P s G r
  let c : ℕ := 1 + 2 * (6 * (P.q₁ s * P.d) * (f * r) ^ 2) ^ 3
  have h_rank_one : card Unit ≤ r := by
    rw [Fintype.card_unit]
    have h_card := hq.hasLiftRank.1
    have h_z := hq.hasLiftRank.2
    omega
  have h_count {m : Type} [Fintype m] [DecidableEq m] {K : Subgroup (Gf (P.E s) m)}
      (hm : card m ≤ r) (hK : principalLevel m (G : 𝓞 (P.E s)) ≤ K) :
      Nat.card (StdClasses K) ≤ size := by
    dsimp only [size]
    rw [ThetaLift.emptyRowClassCountFactor_eq_exp]
    exact Space.card_stdClasses_le_exp_add_log_of_shortBasis P.conductor_mem_differentIdeal G r hm hK
      (B₀ := (4 * f * r ^ 2 : ℕ) * log c) (B₁ := (2 * f * r ^ 2 : ℕ)) le_rfl le_rfl
  have hK : Nat.card (StdClasses X.chosenLevel) ≤ size :=
    h_count h_rank_one (principalLevel_le_levelOf fun i ↦ h_level (.inl i))
  have hJ : Nat.card (StdClasses X.descentPair.levelGroup) ≤ size :=
    h_count hr (principalLevel_le_levelOf h_level)
  have hM : (order * q.liftDenominator M (Core.numInfPlaces (P.E s)) P.d ^ 2 : ℝ) ≤
      exp multiplier := by
    exact le_exp_of_log_le (q.log_groupOrder_mul_liftDenominator_sq hq M f P.d order).le
  rw [q.integralAlgebraicPartAtLevel_one_eq_flatLift hq places h_unram generator M
    (Core.numInfPlaces (P.E s)) order]
  exact ThetaLift.norm_map_integralAlgebraicPartOfFlatLift_le X
    (fun τ ↦ by simpa [X] using Nat.sub_eq_zero_of_le (hq.1 τ).le)
    order (q.liftDenominator M (Core.numInfPlaces (P.E s)) P.d) σ le_rfl hK hJ hM

/-- The ratio at a common chosen level is unchanged by clearing the same denominator
in the two algebraic parts. -/
private lemma ratio_eq_integralAlgebraicPartAtLevel_div
    {P : Parameters} {s levelModulus pointUpper : ℕ} {weightUpper : ℝ}
    {n I : Type} [Fintype n] [DecidableEq n] [Fintype I]
    {allowed : Set (FinPlace (P.E s))} {q : ClassField.CriticalPair (P.E s) allowed pointUpper weightUpper}
    (H : q.HasLiftRank n) (chosen : I → FinPlace (P.E s))
    (h_apart : ∀ ψ : TameChar (P.E s) levelModulus,
      IsConjApart (Sum.elim chosen (Subtype.val : ↥ψ.Q → FinPlace (P.E s))))
    (h_chosen : Set.range chosen = allowed) (generator : ℂ) (h_generator : generator ≠ 0)
    (M f order : ℕ) [NeZero M] [NeZero order] (ϑ : TameChar (P.E s) levelModulus) :
    let level (ψ : TameChar (P.E s) levelModulus) := LevelPlaces.ofFamilyAndFinset chosen ψ.Q (h_apart ψ)
    let unram (ψ : TameChar (P.E s) levelModulus) :=
      q.mul_tamePart_eq_one_of_subset ψ (level ψ) h_chosen.symm.subset
    let part (ψ : TameChar (P.E s) levelModulus) :=
      q.integralAlgebraicPartAtLevel H ψ (level ψ) (unram ψ) generator M f order
    q.ratio ϑ = part ϑ / part .one := by
  intro level unram part
  have h_unram (ψ : TameChar (P.E s) levelModulus) (w : FinPlace (P.E s))
      (hw : w ∉ Set.range chosen ∪ ↑ψ.Q) : q.tamePart w * ψ.tamePart w = 1 :=
    unram ψ w (by simpa [level, LevelPlaces.ofFamilyAndFinset] using hw)
  have h_ratio : q.ratio ϑ = q.algPartAtLevel H ϑ (level ϑ) (unram ϑ) generator /
      q.algPartAtLevel H .one (level .one) (unram .one) generator :=
    ClassField.CriticalPair.ratio_eq_algPartAtLevel_div H chosen h_apart h_unram
      generator (q.liftNormalization_ne_zero (s := s) h_generator (card n)) h_chosen ϑ
  have h_multiplier := q.cast_groupOrder_mul_liftDenominator_sq_ne_zero M f P.d order
  simpa only [part, ClassField.CriticalPair.integralAlgebraicPartAtLevel,
    mul_div_mul_left _ _ h_multiplier] using h_ratio

end ClassField.CriticalPair

namespace ThetaLift

open NumberField in
/-- The conjugate norm bound for an empty-row block is
`exp multiplier * (classSize * (classSize * residueBound) ^ 2)`. -/
noncomputable def emptyRowConjugateNormBound
    (P : Parameters) (s M G rank ambientRank m : ℕ)
    {I : Type} [Fintype I] (chosen : I → FinPlace (P.E s)) : ℝ :=
  let f := Core.numInfPlaces (P.E s)
  let multiplier := log (NumberFields.residueLinearGroupOrder chosen ambientRank) +
    8 * f * (m / 2 : ℕ) * log M
  let classSize := emptyRowClassCountFactor P s G rank
  let residueBound := (∏ i, ((chosen i).q : ℝ)) ^ m *
    exp (P.vacuumConjugateExponent s m + (Fintype.card (P.Φ s) * m : ℕ) * log 4)
  exp multiplier * (classSize * (classSize * residueBound) ^ 2)

open NumberField in
/-- The four factors bound the conjugates by `vacuumBound * emptyRowBound 4 * (emptyRowBound 4 * emptyRowBound (card n))`.
The vacuum value and the product with the three empty-row factors are nonzero.
The geometric mean also recovers the product over the characters when raised to their number. -/
private theorem testCoefficientGeometricMeanAtLevel_spec
    {P : Parameters} {s M h levelModulus pointUpper : ℕ} [NeZero M]
    {I Γ n : Type} [Fintype I] [Group Γ] [Fintype Γ] [Fintype n] [DecidableEq n]
    {allowed : Set (FinPlace (P.E s))} {weightUpper : ℝ}
    (chosen : I → FinPlace (P.E s)) (h_chosen : Set.range chosen = allowed)
    (h_apart : ∀ ψ : TameChar (P.E s) levelModulus,
      IsConjApart (Sum.elim chosen (Subtype.val : ↥ψ.Q → FinPlace (P.E s))))
    (q₁ q₃ : Γ → ClassField.CriticalPair (P.E s) allowed pointUpper weightUpper)
    (q₂ : ClassField.CriticalPair (P.E s) allowed pointUpper weightUpper)
    (hq₁ : ∀ χ, (q₁ χ).HasEmptyRow n) (hq₂ : q₂.HasEmptyRow (Fin 4))
    (hq₃ : ∀ χ, (q₃ χ).HasEmptyRow (Fin 4))
    (generator : 𝓞 P.K) (h_generator : generator ≠ 0)
    {rank ambientRank : ℕ} (hn : card n ≤ rank) (h_four : 4 ≤ rank)
    (G : ℕ) [NeZero G] (h_G : ∀ i, (↑G : 𝓞 (P.E s)) ∈ (chosen i).asIdeal)
    (degree : P.Φ s → ℕ) (y : Fin 12 × Unit → 𝔸f (P.E s))
    (hy : P.intVacuum (V₁₂ P s) (finVec y) ≠ 0) :
    let u : TameChar (P.E s) levelModulus := .one
    let level (ψ : TameChar (P.E s) levelModulus) := LevelPlaces.ofFamilyAndFinset chosen ψ.Q (h_apart ψ)
    let unram (pair : ClassField.CriticalPair (P.E s) allowed pointUpper weightUpper)
        (ψ : TameChar (P.E s) levelModulus) :=
      pair.mul_tamePart_eq_one_of_subset ψ (level ψ) h_chosen.symm.subset
    let f := Core.numInfPlaces (P.E s)
    let order := NumberFields.residueLinearGroupOrder chosen ambientRank
    let part {m : Type} [Fintype m] [DecidableEq m]
        (pair : ClassField.CriticalPair (P.E s) allowed pointUpper weightUpper) (H : pair.HasLiftRank m) :=
      pair.integralAlgebraicPartAtLevel H u (level u) (unram pair u) (generator : ℂ) M f order
    let part₁ := fun χ ↦ part (q₁ χ) (hq₁ χ).hasLiftRank
    let part₃ := fun χ ↦ part (q₃ χ) (hq₃ χ).hasLiftRank
    let mean := finiteProductGeometricMean part₃ part₁
    let t := sharpnessVacuumScale P s M h degree y
    let c₀ := t * part q₂ hq₂.hasLiftRank * mean
    let vacuumBound := sharpnessVacuumConjugateBound P s M h degree
    let emptyRowBound (m : ℕ) := emptyRowConjugateNormBound P s M G rank ambientRank m chosen
    t ≠ 0 ∧ c₀ ≠ 0 ∧
      (∀ σ : ℂ ≃+* ℂ, ‖σ c₀‖ ≤ vacuumBound * emptyRowBound 4 * (emptyRowBound 4 * emptyRowBound (card n))) ∧
      mean ^ card Γ = ∏ χ, part₃ χ * part₁ χ := by
  classical
  intro u level unram f order part part₁ part₃ mean t c₀ vacuumBound emptyRowBound
  -- Every integral algebraic part is nonzero at the untwisted character.
  have h_genC : (generator : ℂ) ≠ 0 := by simp [h_generator]
  have h_unram (pair : ClassField.CriticalPair (P.E s) allowed pointUpper weightUpper)
      (ψ : TameChar (P.E s) levelModulus) (w : FinPlace (P.E s))
      (hw : w ∉ Set.range chosen ∪ ↑ψ.Q) : pair.tamePart w * ψ.tamePart w = 1 :=
    unram pair ψ w (by simpa [level, LevelPlaces.ofFamilyAndFinset] using hw)
  have h_part_ne {m : Type} [Fintype m] [DecidableEq m]
      {q : ClassField.CriticalPair (P.E s) allowed pointUpper weightUpper} (H : q.HasLiftRank m) :
      part q H ≠ 0 :=
    ClassField.CriticalPair.integralAlgebraicPartAtLevel_ne_zero H chosen h_apart (h_unram q)
      (generator : ℂ) (q.liftNormalization_ne_zero (s := s) h_genC (card m)) h_chosen u M f order
  -- For conjugate bounds the untwisted residue order is the product over the chosen places.
  let : IsEmpty (level u).TwistIndex := ⟨nofun⟩
  have h_G_mem (i : (level u).ChosenIndex ⊕ (level u).TwistIndex) :
      (↑G : 𝓞 (P.E s)) ∈ ((level u).placeAt i).asIdeal := by
    cases i with
    | inl i => exact h_G i
    | inr i => exact nomatch i
  have h_residue : card ((level u).levelModulus 1).ResidueRing = ∏ i, (chosen i).q := by
    rw [LevelPlaces.card_levelModulus_residueRing, pow_one,
      Fintype.prod_empty (ι := (level u).TwistIndex), mul_one]
    rfl
  have h_part_bound {m : Type} [Fintype m] [DecidableEq m]
      {q : ClassField.CriticalPair (P.E s) allowed pointUpper weightUpper}
      (H : q.HasEmptyRow m) (hm : card m ≤ rank) (σ : ℂ ≃+* ℂ) :
      ‖σ (part q H.hasLiftRank)‖ ≤ emptyRowBound (card m) := by
    have hz : q.z = card m / 2 := by
      rw [H.hasLiftRank.1]
      omega
    simpa only [emptyRowBound, emptyRowConjugateNormBound, h_residue, Fintype.card_fun, Fintype.card_prod, Fintype.card_unit,
      mul_one, Nat.cast_pow, Nat.cast_prod, hz] using
      (ClassField.CriticalPair.norm_map_flatIntegralAlgebraicPartAtLevel_le
        (levelModulus := levelModulus) H (level u) h_chosen.symm.subset (generator : ℂ)
        M order G rank hm h_G_mem σ)
  -- Combine the vacuum bound and the three block bounds by taking the geometric mean.
  have h_four' : card (Fin 4) ≤ rank := (Fintype.card_fin 4).le.trans h_four
  obtain ⟨ht_ne, ht_bound⟩ :=
    ThetaFunction.sharpnessVacuumScale_ne_zero_and_norm_map_le (M := M) (h := h) degree y hy
  obtain ⟨hc_ne, hc_bound, h_mean⟩ := testCoefficientGeometricMean_spec part₁ part₃ t (part q₂ hq₂.hasLiftRank)
    ht_ne (h_part_ne hq₂.hasLiftRank) (fun χ ↦ h_part_ne (hq₁ χ).hasLiftRank)
    (fun χ ↦ h_part_ne (hq₃ χ).hasLiftRank) ht_bound (h_part_bound hq₂ h_four')
    (fun σ χ ↦ h_part_bound (hq₁ χ) hn σ) (fun σ χ ↦ h_part_bound (hq₃ χ) h_four' σ)
  exact ⟨ht_ne, hc_ne, fun σ ↦ by simpa only [Fintype.card_fin] using hc_bound σ, h_mean⟩

end ThetaLift

end
