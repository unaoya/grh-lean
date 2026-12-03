module

public import New.ThetaLift.SingleLifts.DescentPairOfData
public import New.LowerBound.RegularFamily.DenominatorForLifts
public import KeyTheorems.GoodTwists.LiftRepresentations.RowsFromEigensystems
public import New.LowerBound.RegularFamily.LiftSettings
public import New.ThetaLift.SingleLifts.ChainGoodLifts
public import New.AutomorphicForm.FormSpaces.GoodFormMultiplicities
public import New.ThetaLift.SingleLifts.LiftHeckePolynomials
public import New.ThetaLift.PairLifts.AlgebraicPart

/-!
# Projection denominators for the good lifts

Apply the operator estimate to the full space of good lifts and to the line of
the lifted form of a main pair.
-/

open New Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section

open GoodTwists

open FiniteGL

open New Selmer Submodule Data GaloisRep Polynomial Multiset Finset Real

open ClassField.Selmer CyclotomicTower.Selmer MatrixAlgebra.Selmer NumberFields.Selmer PadicHodge.Selmer ThetaLift.Selmer in
/-- Multiplying a pair lift by the nonzero vacuum and derivative scales preserves its line. -/
lemma New.Selmer.span_normalizedPairLift_eq_span_pairLift {P : Parameters} {D : Data P}
    {pair : D.CriticalPair} {n : Type} [Fintype n] [DecidableEq n]
    (H : pair.HasLiftRank n) (ϑ : D.TameChar) :
    (ℂ ∙ CriticalPair.normalizedPairLift H ϑ) = ℂ ∙ (pair.lValueData H ϑ).pairLift := by
  rw [CriticalPair.normalizedPairLift_eq_scale_smul]
  exact span_singleton_smul_eq
    (pair.vacuumScale_pow_mul_pow_rowLengthSum_ne_zero (Fintype.card n)).isUnit _

open ClassField.Selmer CyclotomicTower.Selmer MatrixAlgebra.Selmer NumberFields.Selmer PadicHodge.Selmer ThetaLift.Selmer in
/-- **Splitting, pairs of rank `r`.** Let `ϑ` be a twist and `1 ≤ j ≤ m`. The map `D.goodLift ϑ j`
is the theta lift, for the data `D.descentPair ϑ j`, of the good forms on the rank `r` space
`W_j = D.spaceW j`; good forms have principal level at the chosen places and lie in the image of the
idempotent `D.e₀`. Its range, the space of lifts, is spanned by its forms `y` with two properties.
* There is a tuple `c` of labels, one polynomial over the residue field at each chosen place, that
  satisfies `IsLiftSetting`: each label has degree `r`, some label over each level prime is
  primitive, and no twisted label has the root `1`. The form `y` lies in the image of the idempotent
  of `c` (`typeProjection`), which is contained in that of `D.e₀`.
* There is a system `q (w, i)` of Hecke eigenvalues, one for each finite place `w` and number `i` of
  the Hecke operator, that occurs in a good form on `W_m`, such that at the split places outside the
  level the Hecke polynomial of `y` is that of a lift of `q`. -/
theorem New.Selmer.range_goodLift_le_span_hasLiftHeckePolynomial {P : Parameters} {D : Data P}
    (j : D.LiftIndex) (ϑ : D.Twist) :
    (D.goodLift ϑ j).range ≤ span ℂ {y ∈ (D.goodLift ϑ j).range |
      (∃ c : ∀ i : (D.descentPair ϑ j).ChosenIndex,
        (ResField ((D.descentPair ϑ j).chosenPlace i))[X],
        y ∈ (typeProjection (D.descentPair ϑ j) c).range ∧
        AdmissibleLiftSetting (D.descentPair ϑ j) c ϑ ∧
        (typeProjection (D.descentPair ϑ j) c).range ≤
          ((D.descentPair ϑ j).groupAlgAction D.e₀).range) ∧
      ∃ q : FinPlace D.E × ℕ → ℂ,
        D.GoodForm (D.spaceW D.m) ⊓ D.eigenPart (D.spaceW D.m) q ≠ ⊥ ∧
        (D.descentPair ϑ j).HasLiftHeckePolynomial y fun (w : FinPlace D.E) (i : ℕ) ↦
          q (w, i)} := by
  -- the space of lifts is spanned by the lifts of good eigenforms `y` on `W_j`
  refine D.range_goodLift_le fun q y hy c hc hy_c ↦ ?_
  obtain rfl | hy_ne := eq_or_ne y 0
  · simp
  -- the eigensystem `q` of `y` also occurs on `W_m`
  let jmax : D.LiftIndex := ⟨D.m, D.nat_le_of_hasLogBound, le_rfl⟩
  have hq : D.GoodForm (D.spaceW D.m) ⊓ D.eigenPart (D.spaceW D.m) q ≠ ⊥ := fun h_bot ↦
    hy_ne ((D.goodForm_inf_eigenPart_eq_bot_of_eq_bot (D.spaceW j) (D.spaceW jmax) h_bot).le hy)
  obtain ⟨hy_good : y ∈ D.GoodForm (D.spaceW j), hy_eigen : y ∈ D.eigenPart (D.spaceW j) q⟩ := hy
  have h_range : D.singleLift ϑ j y ∈ (D.goodLift ϑ j).range := ⟨⟨y, hy_good⟩, rfl⟩
  have h_lifts : (D.descentPair ϑ j).HasLiftHeckePolynomial (D.singleLift ϑ j y) fun w i ↦
    q (w, i) :=
    D.hasLiftHeckePolynomial_singleLift _ hy_eigen
  exact subset_span ⟨h_range, ⟨c, hy_c, isLiftSetting_descentPair D ϑ j hc,
    D.range_tupleIdem_le hc⟩,
    q, hq, h_lifts⟩

open ClassField.Selmer CyclotomicTower.Selmer MatrixAlgebra.Selmer NumberFields.Selmer PadicHodge.Selmer ThetaLift.Selmer in
/-- **Denominator for the space of lifts.** Let the modulus of the twist `ϑ` be auxiliary and its
ramification at most `twistRamificationAllowance p` (`IsAuxTwist`). Suppose that every Hecke eigensystem `q` of
good forms on `W_m = D.spaceW D.m` has a main summand for the `j`-th descent pair of the trivial
twist `TameChar.one`. That is, there is a Galois representation `R` giving the traces attached to
all twisted lifts of `q` (`IsConjSelfDualLiftTraceSummand`), and the twist of `R` by `ϑ⁻¹` has a short Selmer group
with divisible coefficients. Let `Z = (D.goodLift ϑ j).range` be the space of lifts for `ϑ` and `j`,
and let `r` be the size of `D.RowIndex`, the rank of `W_m`. Then some operator with determinant of
norm at least `p ^ (-(dim Z · r · projectionDenominatorValuationBound D p))` clears the denominators of the projection to
`Z` on integral forms orthogonal to the false lifts for the idempotent `D.e₀` of the good forms
(`DenominatorLe`). -/
lemma New.Selmer.denominatorLe_range_goodLift {P : Parameters} {D : Data P} {p : ℕ} [ThePrime p]
    (ι : PadicIso p) {ϑ : D.Twist} (j : D.LiftIndex)
    (h_aux : IsAuxTwist (admissibleBadPlaces D p) ϑ.Q ϑ.invAvatar (twistRamificationAllowance p))
    (h_summand : ∀ q : FinPlace D.E × ℕ → ℂ,
      D.GoodForm (D.spaceW D.m) ⊓ D.eigenPart (D.spaceW D.m) q ≠ ⊥ →
      ∃ R : GalRep p D.E D.RowIndex,
        AdmissibleMainSummand (D.descentPair TameChar.one j) (fun (w : FinPlace D.E) (i : ℕ) ↦ q (w, i)) R ∧
        ∃ (γ : AbsGal D) (ζ : intQpBar p),
          HasDivisibleSelmerLengthLe (placesAboveM D) ϑ.invAvatar R ϑ.Q γ ζ (twistedSelmerLengthBound p D)) :
    DenominatorLe ι.ιℓ (D.descentPair ϑ j) D.e₀ (D.goodLift ϑ j).range
      (projectionDenominatorValuationBound D p * log p) := by
  have h_char : (D.descentPair ϑ j).u1Char = (D.descentPair TameChar.one j).u1Char *
    ϑ.toAutChar := by
    simp [descentPair, liftChar, toAutChar_one_and_toTwist_one_and_Q_one]
  refine denominatorLe_projectionDenominatorValuationBound_of_admissibleData ι ϑ h_aux
    ((range_goodLift_le_span_hasLiftHeckePolynomial j ϑ).trans (span_mono ?_))
  rintro y ⟨h_mem, h_labels, q, hq, h_lifts⟩
  obtain ⟨R, hR, h_selmer⟩ := h_summand q hq
  -- `y` is a lift generator, with the system `q` and the main summand `R`
  obtain ⟨c, hc⟩ := h_labels
  obtain ⟨γ, ζ, h_length⟩ := h_selmer
  exact ⟨⟨c, (fun w i ↦ q (w, i)), R, D.descentPair TameChar.one j, γ, ζ⟩,
    h_mem, hc, h_lifts, hR, h_char, h_length⟩

open ClassField.Selmer CyclotomicTower.Selmer MatrixAlgebra.Selmer NumberFields.Selmer PadicHodge.Selmer ThetaLift.Selmer in
/-- **Denominator for the line of a main pair.** Let the modulus of the twist `ϑ` be auxiliary and
its ramification at most `twistRamificationAllowance p` (`IsAuxTwist`). Let `pair = (ν, z)` be a main pair for `j`
(`IsMainPair`), with `lValueData` the data of the theta lift of `ν ϑ` from `U(1)` to `U(2 z)` and
`pairLift` the lifted form. Let `R` be a main summand for the untwisted lift and the trivial
eigensystem whose twist by `ϑ⁻¹` has a short Selmer group with divisible coefficients. Then an
operator with determinant of norm at least `p ^ (-projectionDenominatorValuationBound D p)` clears the denominators of the
projection to the line of `normalizedPairLift` on integral forms orthogonal to the false lifts for the
idempotent of the labels `X - 1` at the chosen places (`DenominatorLe`). The former name
`denominatorLe_span_pairLift` referred to the same line through the unscaled lift. -/
lemma New.Selmer.denominatorLe_span_normalizedPairLift {P : Parameters} {D : Data P} {p : ℕ} [ThePrime p]
    (ι : PadicIso p) {ϑ : D.Twist} {pair : D.CriticalPair} {j : ℕ} (hp : pair.IsMainPair j)
    (h_aux : IsAuxTwist (admissibleBadPlaces D p) ϑ.Q ϑ.invAvatar (twistRamificationAllowance p)) {R : GalRep p D.E Unit}
    (hR : AdmissibleMainSummand (pair.lValueData hp.hasLiftRank (1 : D.Twist)).descentPair 1 R)
    (h_selmer : ∃ (γ : AbsGal D) (ζ : intQpBar p),
      HasDivisibleSelmerLengthLe (placesAboveM D) ϑ.invAvatar R ϑ.Q γ ζ (twistedSelmerLengthBound p D)) :
    open scoped Classical in
    DenominatorLe ι.ιℓ (pair.lValueData hp.hasLiftRank ϑ).descentPair
      (tupleIdem Unit fun _ : (pair.lValueData hp.hasLiftRank ϑ).descentPair.ChosenIndex ↦
        Polynomial.X - 1)
      (ℂ ∙ CriticalPair.normalizedPairLift hp.hasLiftRank ϑ) (projectionDenominatorValuationBound D p * log p) := by
  rw [span_normalizedPairLift_eq_span_pairLift hp.hasLiftRank ϑ]
  have h_char : (pair.lValueData hp.hasLiftRank ϑ).descentPair.u1Char =
      (pair.lValueData hp.hasLiftRank (1 : D.Twist)).descentPair.u1Char * ϑ.toAutChar := by
    simp [toAutChar_one_and_toTwist_one_and_Q_one]
  refine denominatorLe_projectionDenominatorValuationBound_of_admissibleData ι ϑ h_aux (span_mono (Set.singleton_subset_iff.2 ?_))
  -- `pairLift` has the labels `X - 1` and lifts the eigensystem `1`
  obtain ⟨γ, ζ, h_length⟩ := h_selmer
  refine ⟨⟨(fun _ ↦ Polynomial.X - 1), 1, R, _, γ, ζ⟩,
    mem_span_singleton_self _, ⟨?_, isLiftSetting_mainPair ϑ hp, le_rfl⟩,
    LValueData.hasLiftHeckePolynomial_pairLift _, hR, h_char, h_length⟩
  -- `convert`, as the two `DecidableEq` instances on the index type agree only propositionally
  convert pairLift_mem_range_typeProjection ϑ hp
