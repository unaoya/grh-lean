module

public import New.ThetaLift.ChainDatumExpansion
public import New.ThetaLift.GoodProjectionLifts
public import New.UpperBound.Size.ChainSize
public import New.AutomorphicForm.GoodProjection
public import New.ThetaLift.RowChain
public import New.NumberTheory.Fields.ChosenPlaces.ArchimedeanGeneratorNorm
public import New.NumberTheory.Fields.FieldSizes.JetSizeBound
public import New.NumberTheory.Size.PrimeSumBounds
public import New.AutomorphicForm.ClassCounts.ClassNumberBounds
public import New.NumberTheory.Size.PrimeLossBounds
public import New.AutomorphicForm.ClassCounts.ClassCount
public import New.NumberTheory.Size.PrimeSumRemainder
public import New.JetEstimates.Kernels.GaloisJetBounds
public import New.AutomorphicForm.ExponentialSupremum

/-!
# Archimedean bounds for restricted chains and composite lifts

The prime sums bound the archimedean size of the chain after restriction to `Y_m`.
Expanding the glued tensor as a chain datum yields the bound for the composite lift.
-/

@[expose] public section

section SizeBound

open Finset Matrix Real

namespace New.Data

open Parameters Stirling

section

variable {P : Parameters} (D : Data P)

/-- For every embedding `σ` of `ℂ`, the squared norm of `σ` of the value at `h` of the restriction
of `φ` to `Y_m` is at most `exp (x ^ 70) N ^ (-∑ τ, n_τ)` times that of `σ` of the value of `φ` at
`D.borderU h = diag (h, 1)`. Here `weylNormSq` is the squared norm for the Gram matrix of the Weyl
module, `x = D.x` is the large integer `D.natX` that sets the scale of the data `D`, and
`n_τ = D.branchExponent τ` is the sum of the entries of the weight on `X_m` at `τ` minus that of the
weight on `Y_m`. -/
lemma weylNormSq_restrictToY_le (σ : ℂ →+* ℂ) (φ : D.FormX D.m) (h : Gf D.E (D.Y D.m)) :
    weylNormSq (σ ∘ (D.restrictToY φ).val h) ≤
      Real.exp (D.x ^ 70 - (∑ τ : D.Φ, D.branchExponent τ : ℝ) * Real.log D.N) *
        weylNormSq (σ ∘ φ.val (D.borderU h)) := by
  -- As `|σ τ π̄|² = N`, the scalar `c` in `restrictToY` has squared modulus `N ^ (-∑ τ, n_τ)`.
  -- The matrix `branching` has integer entries, so it commutes with `σ`, and it multiplies
  -- `weylNormSq` by at most `exp (x ^ 70)`.
  let c : ℂ := ∏ τ : D.Φ, Φ τ (star (D.piN : D.E)) ^ (-D.branchExponent τ)
  have log_π (τ : D.Φ) : 2 * Real.log ‖weightEmbedding σ τ D.piN‖ = Real.log D.N := by
    have h_pi : (D.piN : D.E) * star (D.piN : D.E) = D.N := by exact_mod_cast D.piN_mul_star
    have h_mul : ‖weightEmbedding σ τ ((D.piN : D.E) * star (D.piN : D.E))‖ = (D.N : ℝ) := by
      rw [h_pi, map_natCast, Complex.norm_natCast]
    -- the embeddings commute with conjugation, so the left side is `‖π‖ ^ 2`
    have h_sq : ‖weightEmbedding σ τ D.piN‖ ^ 2 = (D.N : ℝ) := by
      simpa [← sq, -RingHom.coe_comp] using h_mul
    simpa [Real.log_pow] using congrArg Real.log h_sq
  have res_eq : weylNormSq (σ ∘ (D.restrictToY φ).val h) =
      ‖σ c‖ ^ 2 * weylNormSq (D.branching.map (↑) *ᵥ σ ∘ φ.val (D.borderU h)) :=
    (weylNormSq_comp_smul _ σ c).trans (by simp [c, Function.comp_def, σ.map_mulVec])
  have log_c : Real.log (‖σ c‖ ^ 2) = -((∑ τ, D.branchExponent τ : ℝ) * Real.log D.N) := by
    have h_norm_c : ‖σ c‖ = ∏ τ : D.Φ, ‖weightEmbedding σ τ D.piN‖ ^ (-D.branchExponent τ) := by
      simp [c, starRingEnd_apply (R := D.E)]
    rw [h_norm_c, Real.log_pow, Real.log_prod fun τ _ ↦ zpow_ne_zero _ (by simp), mul_sum,
      sum_mul, ← sum_neg_distrib]
    refine sum_congr rfl fun τ _ ↦ ?_
    rw [Real.log_zpow, mul_left_comm, Nat.cast_ofNat, log_π τ, Int.cast_neg, neg_mul]
  calc
    _ = ‖σ c‖ ^ 2 * weylNormSq (D.branching.map (↑) *ᵥ σ ∘ φ.val (D.borderU h)) := res_eq
    _ ≤ ‖σ c‖ ^ 2 * (Real.exp (D.x ^ 70) * weylNormSq (σ ∘ φ.val (D.borderU h))) := by
      grw [D.isBranchingMap_branching.weylNormSq_le]
    _ ≤ _ := by
      grw [← mul_assoc, Real.le_exp_of_log_le log_c.le, ← Real.exp_add, neg_add_eq_sub]
      exact weylNormSq_nonneg _
/-- The supremum after restriction is bounded by the branching factor times the input supremum. -/
lemma iSup_weylNormSq_restrictToY_le (σ : ℂ →+* ℂ) (φ : D.FormX D.m) :
    (⨆ h : Gf D.E (D.Y D.m), ENNReal.ofReal (weylNormSq (σ ∘ (D.restrictToY φ).val h))) ≤
      ENNReal.ofReal (exp (D.x ^ 70 - (∑ τ : D.Φ, D.branchExponent τ : ℝ) * log D.N)) *
        (⨆ g : Gf D.E (D.X D.m), ENNReal.ofReal (weylNormSq (σ ∘ φ.val g))) := by
  refine iSup_le fun h ↦ ?_
  have h_res := ENNReal.ofReal_le_ofReal (D.weylNormSq_restrictToY_le σ φ h)
  rw [ENNReal.ofReal_mul (exp_nonneg _)] at h_res
  exact h_res.trans (mul_le_mul_right
    (le_iSup (fun g ↦ ENNReal.ofReal (weylNormSq (σ ∘ φ.val g))) (D.borderU h)) _)


end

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
    (hΨ : D.IsWeakChainDatum .one Ψ) {σ : ℂ ≃+* ℂ} {φ : D.SourceForm} {B : ℝ}
    (hB : ∀ g : Gf D.E (D.X 0), weylNormSq (σ ∘ (φ : D.FormX 0).val g) ≤ exp B)
    (y : Gf D.E (D.Y D.m)) :
    weylNormSq (σ ∘ (restrictedChain TameChar.one Ψ φ).val y) ≤
      exp (B + (D.mainAmount - D.m * D.totalRemainder +
        2 * ∑ p ∈ D.smallNonsplitPrimes, D.gain p * log p + D.errorUnit)) := by
  let ψ : D.FormX D.m := chainCombination (TameChar.one : D.TameChar) Ψ D.translateDatum D.m φ
  have h_chain : weylNormSq (σ ∘ ψ.val (D.borderU y)) ≤
      exp (B + (∑ j ∈ range D.m, D.rowSizeSum j) +
        2 * (D.m * D.x ^ 30 + D.x ^ 60 + D.m * D.x ^ 50)) :=
    weylNormSq_chainCombination_le hΨ hB (D.borderU y)
  have h_rest : exp (70 * D.logX) + D.f * (D.m * D.halfGap) * log D.N +
      2 * (D.m * exp (30 * D.logX) + exp (60 * D.logX) + D.m * exp (50 * D.logX)) +
      32 * (D.f * D.a * D.logB) ≤ D.errorUnit / 2 :=
    D.le_of_hasLogBound
  have hx (k : ℕ) : D.x ^ k = exp (k * D.logX) := (exp_nat_mul _ _).symm
  calc weylNormSq (σ ∘ (restrictedChain TameChar.one Ψ φ).val y)
    _ ≤ exp (D.x ^ 70 - (∑ τ : D.Φ, D.branchExponent τ : ℝ) * log D.N) *
        weylNormSq (σ ∘ ψ.val (D.borderU y)) :=
      D.weylNormSq_restrictToY_le σ ψ y
    _ ≤ exp (D.x ^ 70 - (#D.aPlaces * D.a - D.f * (D.m * D.halfGap)) * log D.N) *
        exp (B + (∑ j ∈ range D.m, D.rowSizeSum j) +
          2 * (D.m * D.x ^ 30 + D.x ^ 60 + D.m * D.x ^ 50)) := by
      grw [sum_branchExponent, h_chain]
    _ ≤ exp (B + (D.mainAmount - D.m * D.totalRemainder +
        2 * ∑ p ∈ D.smallNonsplitPrimes, D.gain p * log p + D.errorUnit)) := by
      rw [← exp_add]
      refine exp_le_exp.2 ?_
      simp only [hx]
      push_cast
      linarith [D.sum_rowSizeSum_le, D.chainSize_sub_le]

/-- The supremum bound after combining the restricted chains for a weak chain datum. -/
lemma iSup_weylNormSq_restrictedChain_le {P : Parameters} {D : Data P} {Ψ : D.Translations →₀ ℂ}
    (hΨ : D.IsWeakChainDatum .one Ψ) (σ : ℂ ≃+* ℂ) (φ : D.SourceForm) :
    (⨆ g : Gf D.E (D.Y D.m),
      ENNReal.ofReal (weylNormSq (σ ∘ (restrictedChain TameChar.one Ψ φ).val g))) ≤
      ENNReal.ofReal (exp (D.mainAmount - D.m * D.totalRemainder +
        2 * ∑ p ∈ D.smallNonsplitPrimes, D.gain p * log p + D.errorUnit)) *
      (⨆ g : Gf D.E (D.X 0), ENNReal.ofReal (weylNormSq (σ ∘ (φ : D.FormX 0).val g))) :=
  (forall_le_exp_add_iff_iSup_ofReal_le _ _ _).mp fun _ hB g ↦
    weylNormSq_restrictedChain_le hΨ hB g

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
    {Ψ : D.Translations →₀ ℂ} (hΨ : D.IsChainDatum .one Ψ) {σ : ℂ ≃+* ℂ} {φ : D.SourceForm} {B : ℝ}
    (hB : ∀ g : Gf D.E (D.X 0), weylNormSq (σ ∘ (φ : D.FormX 0).val g) ≤ exp B)
    (y : Gf D.E (D.Y D.m)) :
    weylNormSq (σ ∘ (compositeLift TameChar.one Ψ φ).val y) ≤
      exp (B + (D.mainAmount - D.m * D.totalRemainder +
        2 * ∑ p ∈ D.smallNonsplitPrimes, D.gain p * log p + D.errorUnit)) := by
  obtain ⟨h_weak, h_eq⟩ := hΨ.expandedChainDatum_spec
  rw [h_eq φ]
  exact weylNormSq_restrictedChain_le h_weak hB y
/-- The supremum bound for the composite lift with a chain datum for the trivial twist. -/
lemma iSup_weylNormSq_compositeLift_le {P : Parameters} {D : Data P} {Ψ : D.Translations →₀ ℂ}
    (hΨ : D.IsChainDatum .one Ψ) (σ : ℂ ≃+* ℂ) (φ : D.SourceForm) :
    (⨆ g : Gf D.E (D.Y D.m),
      ENNReal.ofReal (weylNormSq (σ ∘ (compositeLift TameChar.one Ψ φ).val g))) ≤
      ENNReal.ofReal (exp (D.mainAmount - D.m * D.totalRemainder +
        2 * ∑ p ∈ D.smallNonsplitPrimes, D.gain p * log p + D.errorUnit)) *
      (⨆ g : Gf D.E (D.X 0), ENNReal.ofReal (weylNormSq (σ ∘ (φ : D.FormX 0).val g))) :=
  (forall_le_exp_add_iff_iSup_ofReal_le _ _ _).mp fun _ hB g ↦
    weylNormSq_compositeLift_le hΨ hB g


end New.Data

end SizeBound
