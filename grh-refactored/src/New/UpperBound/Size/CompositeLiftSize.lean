module

public import New.ThetaLift.UpperRow.ChainDatumExpansion
public import New.UpperBound.Size.ChainSize
public import New.UpperBound.Seesaw.EdgePairEvaluation
public import New.NumberTheory.PrimeSums.PrimeLossBounds
public import New.NumberTheory.PrimeSums.PrimeSumRemainder
public import AutomorphicTheory.AutomorphicForm.General.ExponentialSupremum

/-!
# Archimedean bounds for restricted chains and composite lifts

The prime sums bound the archimedean size of the chain after restriction to `Y_m`.
Expanding the glued tensor as a chain datum yields the bound for the composite lift.
-/

open New Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section

section SizeBound

open Finset Matrix Real

namespace New

open NumberField

/-- Suppose the integral branching matrix has squared-norm bound `exp L` and
`z * star z = N`. Multiplying its output by `∏ τ, Φ τ (star z) ^ (-β τ)` changes the
conjugated squared-norm bound to `exp (L - (∑ τ, β τ) * log N)` times the squared norm of
the conjugated input. -/
lemma weylNormSq_smul_mulVec_le_of_mul_star {E : Type} [Field E] [CMType E]
    {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
    {κ κ' : InfinitePlace E → ℕ → ℕ} (σ : ℂ →+* ℂ)
    (z : E) (N : ℕ) [NeZero N] (hz : z * star z = N)
    (β : InfinitePlace E → ℤ) (br : Matrix (WeylIndex n' κ') (WeylIndex n κ) ℤ)
    (L : ℝ) (hbr : ∀ ξ, weylNormSq (br.map (↑) *ᵥ ξ) ≤ exp L * weylNormSq ξ)
    (ξ : WeylIndex n κ → ℂ) :
    weylNormSq (σ ∘ ((∏ τ : InfinitePlace E, Φ τ (star z) ^ (-β τ)) • (br.map (↑) *ᵥ ξ))) ≤
      exp (L - (∑ τ : InfinitePlace E, β τ : ℝ) * log N) * weylNormSq (σ ∘ ξ) := by
  let c : ℂ := ∏ τ : InfinitePlace E, Φ τ (star z) ^ (-β τ)
  have hz_ne : z ≠ 0 :=
    left_ne_zero_of_mul (hz.trans_ne (Nat.cast_ne_zero.mpr (NeZero.ne N)))
  have log_z (τ : InfinitePlace E) : 2 * log ‖weightEmbedding σ τ z‖ = log N := by
    have h_mul : ‖weightEmbedding σ τ (z * star z)‖ = (N : ℝ) := by
      rw [hz, map_natCast, Complex.norm_natCast]
    have h_sq : ‖weightEmbedding σ τ z‖ ^ 2 = (N : ℝ) := by
      simpa [← sq, -RingHom.coe_comp] using h_mul
    simpa [log_pow] using congrArg log h_sq
  have h_vec : σ ∘ (br.map (↑) *ᵥ ξ) = br.map (↑) *ᵥ (σ ∘ ξ) := by
    funext i
    simp [Function.comp_def, σ.map_mulVec]
  have log_c : log (‖σ c‖ ^ 2) = -((∑ τ, β τ : ℝ) * log N) := by
    have h_norm_c : ‖σ c‖ = ∏ τ : InfinitePlace E, ‖weightEmbedding σ τ z‖ ^ (-β τ) := by
      simp [c, starRingEnd_apply (R := E)]
    have h_norm_ne (τ : InfinitePlace E) : ‖weightEmbedding σ τ z‖ ≠ 0 :=
      norm_ne_zero_iff.mpr ((map_ne_zero (weightEmbedding σ τ)).2 hz_ne)
    rw [h_norm_c, log_pow, log_prod fun τ _ ↦ zpow_ne_zero _ (h_norm_ne τ), mul_sum,
      sum_mul, ← sum_neg_distrib]
    refine sum_congr rfl fun τ _ ↦ ?_
    rw [log_zpow, mul_left_comm, Nat.cast_ofNat, log_z τ, Int.cast_neg, neg_mul]
  calc
    _ = ‖σ c‖ ^ 2 * weylNormSq (br.map (↑) *ᵥ (σ ∘ ξ)) := by
      rw [weylNormSq_comp_smul, h_vec]
    _ ≤ ‖σ c‖ ^ 2 * (exp L * weylNormSq (σ ∘ ξ)) :=
      mul_le_mul_of_nonneg_left (hbr _) (sq_nonneg _)
    _ ≤ _ := by
      grw [← mul_assoc, le_exp_of_log_le log_c.le, ← exp_add, neg_add_eq_sub]
      exact weylNormSq_nonneg _

end New

namespace New.Data

open Parameters Stirling

section

variable {P : Parameters} (D : Data P)

/-- At each finite adelic point, restriction applies the branching matrix and the scalar from
`D.piN`, whose product with its conjugate is `D.N`. -/
lemma weylNormSq_restrictToY_le (σ : ℂ →+* ℂ) (φ : D.FormX D.m) (h : Gf D.E (D.Y D.m)) :
    weylNormSq (σ ∘ (D.restrictToY φ).val h) ≤
      exp (D.branchingLogNormSqBound - (∑ τ : D.Φ, D.branchExponent τ : ℝ) * log D.N) *
        weylNormSq (σ ∘ φ.val (D.borderU h)) := by
  exact weylNormSq_smul_mulVec_le_of_mul_star σ (D.piN : D.E) D.N
    (by exact_mod_cast D.piN_mul_star) D.branchExponent D.branching D.branchingLogNormSqBound
    D.isBranchingMap_branching.weylNormSq_le (φ.val (D.borderU h))


end

/-! ### The terms and the restriction -/

/-- The restriction costs the logarithm of the squared branching bound and
`f * m * halfGap * log N` for the difference in weights. -/
noncomputable def restrictionLogError {P : Parameters} (D : Data P) : ℝ :=
  D.branchingLogNormSqBound + D.f * (D.m * D.halfGap) * log D.N

/-- At the `a`-places, the long-row size left after removing the expected prime sum and
the contribution of the level is `#aPlaces * (m * (jetSize a - mainPrimeSum) - a * log N)`. -/
noncomputable def stirlingLevelExcess {P : Parameters} (D : Data P) : ℝ :=
  #D.aPlaces * (D.m * (D.jetSize D.a - D.mainPrimeSum) - D.a * log D.N)

/-- The logarithm of the seesaw coefficient bound times the gluing expansion factor
`N ^ (f * m * n_m)`. -/
noncomputable def expandedTranslationLogBound {P : Parameters} (D : Data P) : ℝ :=
  log (D.seesawChainCoeffBound * (D.N : ℝ) ^ (D.f * D.m * D.n D.m))

/-- The four terms of the squared-norm exponent of the composite lift beyond its main term:
row slack, chain expansion, restriction, and the excess of the long-row size. -/
noncomputable def compositeLiftLogError {P : Parameters} (D : Data P) : ℝ :=
  D.rowSizeSlack + D.chainCombinationLogError D.expandedTranslationLogBound +
    D.restrictionLogError + D.stirlingLevelExcess

/-- For a weak chain datum with coefficient norm sum at most `exp C`, the squared norm of the
restricted chain grows from `exp B` by the main exponent and its four explicit error terms. -/
lemma weylNormSq_restrictedChain_le {P : Parameters} {D : Data P} {Ψ : D.Translations →₀ ℂ}
    {B C : ℝ} (hΨ : D.IsWeakChainDatum .one Ψ (exp C)) {σ : ℂ ≃+* ℂ} {φ : D.SourceForm}
    (hB : ∀ g : Gf D.E (D.X 0), weylNormSq (σ ∘ (φ : D.FormX 0).val g) ≤ exp B)
    (y : Gf D.E (D.Y D.m)) :
    weylNormSq (σ ∘ (restrictedChain TameChar.one Ψ φ).val y) ≤
      exp (B + (D.mainAmount - D.m * D.totalRemainder +
        2 * (∑ p ∈ D.smallNonsplitPrimes, D.gain p * log p)) +
        (D.rowSizeSlack + D.chainCombinationLogError C + D.restrictionLogError +
          D.stirlingLevelExcess)) := by
  let ψ := chainCombination (TameChar.one : D.TameChar) Ψ D.translateDatum D.m φ
  have h_chain := weylNormSq_chainCombination_le hΨ hB (D.borderU y)
  have h_main :
      D.chainSize - #D.aPlaces * D.a * log D.N =
        D.mainAmount - D.m * D.totalRemainder +
          2 * (∑ p ∈ D.smallNonsplitPrimes, D.gain p * log p) + D.stirlingLevelExcess := by
    rw [D.mainAmount_sub_add_two_mul_sum_gain, chainSize, stirlingLevelExcess]
    ring
  calc weylNormSq (σ ∘ (restrictedChain TameChar.one Ψ φ).val y)
    _ ≤ exp (D.branchingLogNormSqBound -
          (∑ τ : D.Φ, D.branchExponent τ : ℝ) * log D.N) *
        weylNormSq (σ ∘ ψ.val (D.borderU y)) :=
      D.weylNormSq_restrictToY_le σ ψ y
    _ ≤ exp (D.branchingLogNormSqBound -
          (#D.aPlaces * D.a - D.f * (D.m * D.halfGap)) * log D.N) *
        exp (B + (∑ j ∈ range D.m, D.rowSizeSum j) + D.chainCombinationLogError C) := by
      grw [sum_branchExponent, h_chain]
    _ ≤ _ := by
      rw [← exp_add]
      apply exp_le_exp.2
      unfold restrictionLogError
      linarith only [D.sum_rowSizeSum_le, h_main]

/-- The squared norm of the composite lift at a finite adelic point is at most
`exp (B + mainAmount - m * totalRemainder + 2 * ∑ p, gain p * log p + compositeLiftLogError)`. -/
theorem weylNormSq_compositeLift_le {P : Parameters} {D : Data P}
    {Ψ : D.Translations →₀ ℂ} (hΨ : D.IsChainDatum .one Ψ D.seesawChainCoeffBound)
    {σ : ℂ ≃+* ℂ} {φ : D.SourceForm} {B : ℝ}
    (hB : ∀ g : Gf D.E (D.X 0), weylNormSq (σ ∘ (φ : D.FormX 0).val g) ≤ exp B)
    (y : Gf D.E (D.Y D.m)) :
    weylNormSq (σ ∘ (compositeLift TameChar.one Ψ φ).val y) ≤
      exp (B + (D.mainAmount - D.m * D.totalRemainder +
        2 * (∑ p ∈ D.smallNonsplitPrimes, D.gain p * log p)) + D.compositeLiftLogError) := by
  obtain ⟨h_weak, h_eq⟩ := hΨ.expandedChainDatum_isWeakChainDatum_and_compositeLift_eq
  rw [h_eq φ]
  have h_pos : 0 < D.seesawChainCoeffBound * (D.N : ℝ) ^ (D.f * D.m * D.n D.m) := by
    have hM : (0 : ℕ) < D.M := NeZero.pos D.M
    have hR : 0 < D.residueMatrixCardBound := pow_pos hM _
    have hN : 0 < D.N := D.N_prime.pos
    unfold seesawChainCoeffBound
    positivity
  exact weylNormSq_restrictedChain_le (C := D.expandedTranslationLogBound)
    (by rwa [expandedTranslationLogBound, exp_log h_pos]) hB y

/-- The expanded seesaw coefficients fit the archimedean budget for the chain. -/
lemma expandedTranslationLogBound_le {P : Parameters} (D : Data P) :
    D.expandedTranslationLogBound ≤ D.x ^ 60 := by
  have h_size : D.seesawChainCoeffBound = (D.M : ℝ) ^ (3 * D.f * D.m * D.n D.m ^ 2) := by
    rw [seesawChainCoeffBound, residueMatrixCardBound, ← D.m_eq_two_mul_varrho_add_two]
    push_cast
    ring
  rw [expandedTranslationLogBound, h_size]
  exact D.le_of_hasLogBound

/-- The four errors of the squared-norm exponent together are at most `errorUnit`. -/
lemma compositeLiftLogError_le_errorUnit {P : Parameters} (D : Data P) :
    D.compositeLiftLogError ≤ D.errorUnit := by
  have h_branch : D.branchingLogNormSqBound ≤ D.x ^ 70 := by
    simp only [branchingLogNormSqBound, tallColumnBoxBound, sum_const, card_univ, nsmul_eq_mul]
    push_cast
    exact D.le_of_hasLogBound
  have h_chain := D.chainCombinationLogError_le D.expandedTranslationLogBound_le
  have h_stirling : D.stirlingLevelExcess ≤ 32 * (D.f * D.a * D.logB) :=
    D.card_aPlaces_mul_excess_le
  have h_rest : D.x ^ 70 + D.f * (D.m * D.halfGap) * log D.N +
      2 * (D.m * D.x ^ 30 + D.x ^ 60 + D.m * D.x ^ 50) +
      32 * (D.f * D.a * D.logB) ≤ D.errorUnit / 2 := by
    have hx (k : ℕ) : D.x ^ k = exp (k * D.logX) := (exp_nat_mul _ _).symm
    simp only [hx]
    exact D.le_of_hasLogBound
  unfold compositeLiftLogError restrictionLogError
  linarith only [D.rowSizeSlack_le_errorUnit_div_two, h_chain, h_branch, h_stirling, h_rest]

end New.Data

end SizeBound
