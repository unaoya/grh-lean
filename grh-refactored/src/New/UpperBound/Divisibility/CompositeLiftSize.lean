module

public import New.UpperBound.Divisibility.ChainDatumExpansion
public import New.ThetaLift.GoodProjectionLifts
public import New.UpperBound.Size.ArchimedeanSize
public import New.AutomorphicForm.GoodProjection
public import New.ThetaLift.RowChain
public import New.NumberTheory.Fields.ChosenPlaces.SizeChosenPlaces
public import New.NumberTheory.Fields.FieldSizes.SizeFieldSizes
public import New.NumberTheory.Size.PrimeSumBounds
public import New.AutomorphicForm.ClassCounts.SizeClassCounts
public import New.UpperBound.Size.Estimates
public import New.AutomorphicForm.ClassCounts.ClassCount
public import New.NumberTheory.Size.SizePrimeSums

/-!
# Archimedean bounds for restricted chains and composite lifts

The bounds for individual lifts give a bound for a restricted chain. Expanding
the glued tensor of a chain datum then gives the bound for the composite lift.
-/

@[expose] public section

section SizeBound

open Finset Real

namespace New.Data

open Parameters Stirling

/-! ### The terms and the restriction -/

/-- Let `X_j`, `Y_m` be the hermitian spaces over the CM field `E = D.E` of the chain of `m = D.m`
theta lifts; `Gf` denotes finite adelic points of their unitary groups and `D.FormX j` the forms on
`X_j`. Let `Ψ` be a weak chain datum for the trivial twist: coefficients of translates of the vacuum
function whose sum is invariant, with `∑ t, |σ (Ψ t)| ≤ exp (D.x ^ 60)` among the conditions.
`restrictedChain TameChar.one Ψ φ` lifts the form `φ` from `X_0` to `X_m` with these translates,
combines the results by `Ψ` and restricts to `Y_m`. If the values of `σ φ` have squared norm at most
`exp B`, then those of the `σ`-conjugate of the lift have squared norm at most `exp (B + β)`, where
`β = h_main - m rem + 2 ∑ gain_p log p + f a log³ b`. Here `h_main = D.mainAmount` is a difference
of archimedean sizes and prime sums, and `rem = D.totalRemainder` one of prime sums and their
expected mean `D.mainPrimeSum`, `gain_p` is the divisibility asked at a prime `p < D.x₁` that does
not split in `ℚ(√-d)`, `f` is the number of infinite places of `E`, and `a = x b` for the scales
`x`, `b`. -/
lemma weylNormSq_restrictedChain_le {P : Parameters} {D : Data P} {Ψ : D.Translations →₀ ℂ}
    (hΨ : D.IsWeakChainDatum 1 Ψ) {σ : ℂ ≃+* ℂ} {φ : D.SourceForm} {B : ℝ}
    (hB : ∀ g : Gf D.E (D.X 0), weylNormSq (σ ∘ (φ : D.FormX 0).val g) ≤ exp B)
    (y : Gf D.E (D.Y D.m)) :
    weylNormSq (σ ∘ (restrictedChain TameChar.one Ψ φ).val y) ≤
      exp (B + (D.mainAmount - D.m * D.totalRemainder +
        2 * ∑ p ∈ D.smallNonsplitPrimes, D.gain p * log p + D.errorUnit)) := by
  -- A value of the chain is a sum, over tuples of classes and over `t`, of `Ψ t` times products
  -- of `m` kernels. Bound each product by `R`, count the terms, and restrict to `Y_m`.
  let size (j : ℕ) (ξ : WeylIndex (D.X j) D.columnCount → ℂ) : ℝ := √(weylNormSq (σ ∘ ξ))
  let R : ℝ := (∏ j ∈ range D.m, exp (D.x ^ 50 + D.rowSizeSum j / 2)) * √(exp B)
  let ψ : D.FormX D.m := chainCombination (1 : D.Twist).toTameChar Ψ D.translateDatum D.m φ
  let g : ∀ j : ℕ, Gf D.E (D.X j) := Pi.mulSingle D.m (D.borderU y)
  have hg : g D.m = D.borderU y := Pi.mulSingle_eq_same ..
  have h_term (t : D.Translations) (p : ∀ j : ℕ, Gf D.E (D.X j)) :
      size D.m (kernelProduct (D.liftKernel (1 : D.Twist).toTameChar) (D.translateDatum t)
        φ.val p D.m) ≤ R :=
    apply_kernelProduct_le_prod_mul _ (fun j _ ↦ size j) (fun _ ↦ exp_nonneg _)
      (fun _ ↦ D.sqrt_weylNormSq_jetMap_le σ t) (fun g ↦ sqrt_le_sqrt (hB g)) p
  have h_coeff : ∑ t ∈ Ψ.support, ‖σ (Ψ t)‖ ≤ exp (D.x ^ 60) := hΨ.sum_norm_le rfl σ
  have h_count : (Fintype.card (∀ j : Fin D.m, StdClasses (D.levelX j)) : ℝ) ≤
      exp (D.x ^ 30) ^ D.m := by
    have h_classes (j : Fin D.m) :
        (Fintype.card (StdClasses (D.levelX j)) : ℝ) ≤ exp (D.x ^ 30) := by
      rw [← Nat.card_eq_fintype_card]
      exact D.card_stdClasses_le_exp (principalLevel_le_levelX ..)
        (by grw [card_X, D.n_mono j.isLt.le])
    grw [Fintype.card_pi, Nat.cast_prod, h_classes, prod_const, card_univ, Fintype.card_fin]
  -- The value of the chain at `diag (y, 1)` is a sum over classes and translations.
  have h_chain :
      size D.m (ψ.val (D.borderU y)) ≤ exp (D.x ^ 30) ^ D.m * (exp (D.x ^ 60) * R) := by
    unfold size at h_term ⊢
    rw [← hg, chainCombination_eq_sum hΨ.isJointlyInvariant]
    calc
      _ ≤ ∑ c : ∀ j : Fin D.m, StdClasses (D.levelX j), ∑ t ∈ Ψ.support, ‖σ (Ψ t)‖ *
          √(weylNormSq (σ ∘ kernelProduct (D.liftKernel (1 : D.Twist).toTameChar)
            (D.translateDatum t) φ.val (classPoints c g) D.m)) := by
        grw [sqrt_weylNormSq_sum_le, sqrt_weylNormSq_sum_le]
        simp
      _ ≤ exp (D.x ^ 30) ^ D.m * (exp (D.x ^ 60) * R) := by
        grw [h_term]
        simp only [← sum_mul, sum_const, card_univ, nsmul_eq_mul]
        grw [h_count, h_coeff, mul_assoc]
  have h_rest : exp (70 * D.logX) + D.f * (D.m * D.halfGap) * log D.N +
      2 * (D.m * exp (30 * D.logX) + exp (60 * D.logX) + D.m * exp (50 * D.logX)) +
      32 * (D.f * D.a * D.logB) ≤ D.errorUnit / 2 :=
    D.le_of_hasLogBound
  have hx (k : ℕ) : D.x ^ k = exp (k * D.logX) := (exp_nat_mul _ _).symm
  calc weylNormSq (σ ∘ (restrictedChain TameChar.one Ψ φ).val y)
    _ ≤ exp (D.x ^ 70 - (∑ τ : D.Φ, D.branchExponent τ : ℝ) * log D.N) *
        size D.m (ψ.val (D.borderU y)) ^ 2 := by
      rw [sq_sqrt (weylNormSq_nonneg _)]
      exact D.weylNormSq_restrictToY_le σ ψ y
    _ ≤ exp (D.x ^ 70 - (#D.aPlaces * D.a - D.f * (D.m * D.halfGap)) * log D.N) *
        (exp (D.x ^ 30) ^ D.m * (exp (D.x ^ 60) * R)) ^ 2 := by
      grw [sum_branchExponent, h_chain]
    _ = exp (D.x ^ 70 - (#D.aPlaces * D.a - D.f * (D.m * D.halfGap)) * log D.N +
        2 * (D.m * D.x ^ 30 + (D.x ^ 60 +
          (D.m * D.x ^ 50 + (∑ j ∈ range D.m, D.rowSizeSum j) / 2 + B / 2)))) := by
      simp [R, ← exp_nat_mul, ← exp_sum, sum_add_distrib, ← sum_div, ← exp_half, ← exp_add]
    _ ≤ exp (B + (D.mainAmount - D.m * D.totalRemainder +
        2 * ∑ p ∈ D.smallNonsplitPrimes, D.gain p * log p + D.errorUnit)) := by
      refine exp_le_exp.2 ?_
      simp only [hx]
      push_cast
      linarith [D.sum_rowSizeSum_le, D.chainSize_sub_le]

/-- **Size of the composite lift.** Let `Ψ` be a chain datum for the trivial twist and `σ` an
automorphism of `ℂ`. `compositeLift TameChar.one Ψ φ` lifts the form `φ` from the hermitian space
`X_0` over `E = D.E` to `X_m` by `m = D.m` theta lifts, with the glued tensor as Schwartz data, and
restricts to `Y_m`; `Gf` denotes finite adelic points. If the values of `σ φ` have squared norm at
most `exp B`, then those of the `σ`-conjugate of the lift have squared norm at most `exp (B + β)`,
where `β = h_main - m rem + 2 ∑ gain_p log p + f a log³ b`. Here `h_main = D.mainAmount` is a
difference of archimedean sizes and prime sums, and `rem = D.totalRemainder` one of prime sums and
their expected mean `D.mainPrimeSum`, `gain_p` is the divisibility asked at a prime `p < D.x₁` that
does not split in `ℚ(√-d)`, `f` is the number of infinite places of `E`, and `a = x b` for the
scales `x`, `b`. -/
theorem weylNormSq_compositeLift_le {P : Parameters} {D : Data P}
    {Ψ : D.Translations →₀ ℂ} (hΨ : D.IsChainDatum 1 Ψ) {σ : ℂ ≃+* ℂ} {φ : D.SourceForm} {B : ℝ}
    (hB : ∀ g : Gf D.E (D.X 0), weylNormSq (σ ∘ (φ : D.FormX 0).val g) ≤ exp B)
    (y : Gf D.E (D.Y D.m)) :
    weylNormSq (σ ∘ (compositeLift TameChar.one Ψ φ).val y) ≤
      exp (B + (D.mainAmount - D.m * D.totalRemainder +
        2 * ∑ p ∈ D.smallNonsplitPrimes, D.gain p * log p + D.errorUnit)) := by
  obtain ⟨h_weak, h_eq⟩ := hΨ.expandedChainDatum_spec
  rw [h_eq φ]
  exact weylNormSq_restrictedChain_le h_weak hB y

end New.Data

end SizeBound
