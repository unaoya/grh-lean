module

public import New.UpperBound.ProjectedPoincare
public import New.UpperBound.Size.CompositeLiftSize
public import New.ThetaLift.GoodProjectionLifts
public import New.NumberTheory.Size.PrimeLossBounds
public import New.NumberTheory.Size.PrimeSumRemainder
public import New.AutomorphicForm.ExponentialSupremum

/-!
# Squared norm of the projected Poincaré lift

The seesaw and the size of the upper chain bound the squared norm of the projected lift.
The exponent includes the gains from the small non-split primes.
-/

@[expose] public section

noncomputable section

namespace New.Data

open Real Finset LevelPlaces.LevelForm Parameters

variable {P : Parameters} (D : Data P)

/-- A pointwise bound on the squared Gram norm gives a bound on the class sum. -/
private lemma normSqAt_lowerChainAtLevel_le_card_mul {z : D.PrincipalForm (D.spaceY 0)}
    (σ : ℂ ≃+* ℂ) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ g : Gf D.E (D.Y D.m), weylNormSq (σ ∘ (D.lowerChain .one z).val g) ≤ c) :
    (D.lowerChainAtLevel TameChar.one z).normSqAt σ ≤
      (Nat.card (StdClasses (lastLevel (D := D) TameChar.one)) : ℝ) * c :=
  classSum_le_card_mul hc h

/-- For a ramified source form bounded pointwise by `exp D.errorUnit` after applying `σ`,
the squared norm of its projected lift is bounded by the main term, the prime gains,
and the errors from the source, chain, and projection. -/
lemma normSqAt_projectedPoincare_le (s : D.chosenGL) (σ : ℂ ≃+* ℂ) {φ : D.RamifiedSourceForm}
    (h_size : ∀ g : Gf D.E (D.X 0),
      weylNormSq (σ ∘ ((φ : D.SourceForm) : D.FormX 0).val g) ≤ exp D.errorUnit) :
    (D.Θ 1 (D.projectedPoincare s φ)).normSqAt σ ≤
      exp (D.mainAmount - D.m * D.totalRemainder +
        2 * ∑ p ∈ D.smallNonsplitPrimes, D.gain p * log p + (D.x ^ 99 + 2 * D.errorUnit)) := by
  obtain ⟨Ψ, hΨ, h_seesaw⟩ : ∃ Ψ : D.Translations →₀ ℂ,
      IsChainDatum (1 : D.MFoldTwist).toTameChar Ψ ∧ ∀ φ : D.RamifiedSourceForm,
        D.lowerChain .one (D.poincare (D.scaledInclusion φ)) = compositeLift .one Ψ φ :=
    D.exists_lowerChain_poincare_eq .one
  set β : ℝ := D.mainAmount - D.m * D.totalRemainder +
    2 * ∑ p ∈ D.smallNonsplitPrimes, D.gain p * log p + D.errorUnit with β_def
  -- The values of `ι₁ z = B₁ φ`, for `z = c_ss⁻¹ 𝒫 φ`, are bounded by the sizes of `φ` and the
  -- chain.
  have h_chain (g : Gf D.E (D.Y D.m)) :
      weylNormSq (σ ∘ (D.lowerChain .one (D.poincare (D.scaledInclusion φ))).val g) ≤
        exp (D.errorUnit + β) := by
    rw [h_seesaw φ]
    exact weylNormSq_compositeLift_le hΨ h_size g
  -- The last level contains the principal level at `D.piM * D.piN`.
  have h_mem (i) : D.piM * D.piN ∈ ((D.levelPlaces TameChar.one).placeAt i).asIdeal := by
    obtain ⟨i, v, h_above, hv⟩ | ⟨v, hv⟩ := i
    exacts [Ideal.mul_mem_right _ _ h_above, nomatch hv]
  have h_level : principalLevel (D.Y D.m) (D.piM * D.piN) ≤
      lastLevel (D := D) TameChar.one := principalLevel_le_levelOf h_mem
  have h_classes := D.card_stdClasses_le_exp h_level (D.card_Y_le le_rfl)
  let z := D.poincare (D.scaledInclusion φ)
  have h_source : (D.lowerChainAtLevel TameChar.one z).normSqAt σ ≤
      exp (D.x ^ 30) * exp (D.errorUnit + β) :=
    (normSqAt_lowerChainAtLevel_le_card_mul D σ (exp_nonneg _) h_chain).trans
      (mul_le_mul_of_nonneg_right h_classes (exp_nonneg _))
  -- The order of the chosen group divides `D.chosenGroupOrder`.
  have h_group : exp (D.x ^ 30) * (Nat.card D.chosenGL : ℝ) ^ 4 ≤ exp (D.x ^ 99) := by
    grw [Nat.le_of_dvd Fin.pos' (D.card_GL_dvd_chosenGroupOrder D.nat_le_of_hasLogBound),
      le_exp_log D.chosenGroupOrder]
    exact D.le_of_hasLogBound D.lt_of_hasLogBound
  have h_target :
      (D.Θ 1 (D.projectedPoincare s φ)).normSqAt σ ≤ exp (D.x ^ 99 + (D.errorUnit + β)) :=
    calc
      _ ≤ (Nat.card D.chosenGL : ℝ) ^ 4 * (D.lowerChainAtLevel TameChar.one z).normSqAt σ :=
        normSqAt_lowerChainAtLevel_goodProjTranslate_le D s σ z
      _ ≤ (Nat.card D.chosenGL : ℝ) ^ 4 * (exp (D.x ^ 30) * exp (D.errorUnit + β)) :=
        mul_le_mul_of_nonneg_left h_source (by positivity)
      _ ≤ _ := by
        rw [← mul_assoc, mul_comm ((Nat.card D.chosenGL : ℝ) ^ 4), exp_add (D.x ^ 99)]
        exact mul_le_mul_of_nonneg_right h_group (exp_nonneg _)
  exact h_target.trans (exp_le_exp.2 (by rw [β_def]; linarith))

/-- The projected lift bound with the size assumption stated as an extended supremum. -/
lemma normSqAt_projectedPoincare_le_of_iSup_le (s : D.chosenGL) (σ : ℂ ≃+* ℂ)
    {φ : D.RamifiedSourceForm}
    (h_size : (⨆ g : Gf D.E (D.X 0),
      ENNReal.ofReal (weylNormSq (σ ∘ ((φ : D.SourceForm) : D.FormX 0).val g))) ≤
        ENNReal.ofReal (exp D.errorUnit)) :
    (D.Θ 1 (D.projectedPoincare s φ)).normSqAt σ ≤
      exp (D.mainAmount - D.m * D.totalRemainder +
        2 * ∑ p ∈ D.smallNonsplitPrimes, D.gain p * log p + (D.x ^ 99 + 2 * D.errorUnit)) :=
  D.normSqAt_projectedPoincare_le s σ fun g ↦
    (ENNReal.ofReal_le_ofReal_iff (exp_nonneg _)).1 ((le_iSup (fun g : Gf D.E (D.X 0) ↦
      ENNReal.ofReal (weylNormSq (σ ∘ ((φ : D.SourceForm) : D.FormX 0).val g))) g).trans h_size)


end New.Data

end
