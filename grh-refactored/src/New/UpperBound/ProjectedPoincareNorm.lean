module

public import New.UpperBound.ProjectedPoincare
public import New.UpperBound.Size.CompositeLiftSize
public import New.ThetaLift.LowerRow.GoodProjectionLifts
public import New.NumberTheory.PrimeSums.PrimeLossBounds
public import New.NumberTheory.PrimeSums.PrimeSumRemainder
public import New.AutomorphicForm.General.ExponentialSupremum

/-!
# Squared norm of the projected Poincaré lift

The seesaw and the size of the upper chain bound the squared norm of the projected lift.
The exponent includes the gains from the small non-split primes.
-/

@[expose] public section

noncomputable section

namespace New.Data

open Real Finset LevelPlaces.LevelForm Parameters

variable {P : Parameters} (D : Data P) {scale : ℂˣ}
variable {g₀ : GInf D.E (D.signsY 0)}
  {t₀ : (WeylIndex (D.X 0) D.columnCount → ℂ) →ₗ[ℂ] ℂ}
  (h_scale : IsSeesawScale t₀ g₀ scale)

/-- A pointwise bound on the squared Gram norm gives a bound on the class sum. -/
private lemma normSqAt_lowerChainAtLevel_le_card_mul {z : D.PrincipalForm (D.spaceY 0)}
    (σ : ℂ ≃+* ℂ) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ g : Gf D.E (D.Y D.m), weylNormSq (σ ∘ (D.lowerChain .one z).val g) ≤ c) :
    (D.lowerChainAtLevel TameChar.one z).normSqAt σ ≤
      (Nat.card (StdClasses (lastLevel (D := D) TameChar.one)) : ℝ) * c :=
  classSum_le_card_mul hc h

/-- The class count for the last level times the fourth power of the chosen group order. -/
def projectedPoincareClassFactor : ℝ :=
  (Nat.card (StdClasses (lastLevel (D := D) TameChar.one)) : ℝ) * (Nat.card D.chosenGL : ℝ) ^ 4

lemma projectedPoincareClassFactor_pos : 0 < D.projectedPoincareClassFactor :=
  mul_pos (Nat.cast_pos.2 Nat.card_pos) (pow_pos (Nat.cast_pos.2 Nat.card_pos) _)

include h_scale in
/-- For a ramified source form bounded pointwise by `exp B` after applying `σ`,
the squared norm of its projected lift is at most the exponential of the main term, prime gains,
`B`, `compositeLiftLogError` and `log projectedPoincareClassFactor`. The squared norm for
`normalizedPoincare` had the extra factor `c_B ^ 2` from the rational multiplier
`c_B = ∏ p ^ (-g_p)` used to make the local gains integral. -/
lemma normSqAt_projectedPoincare_le (s : D.chosenGL) (σ : ℂ ≃+* ℂ) {φ : D.RamifiedSourceForm}
    (B : ℝ)
    (h_size : ∀ g : Gf D.E (D.X 0),
      weylNormSq (σ ∘ ((φ : D.SourceForm) : D.FormX 0).val g) ≤ exp B) :
    (D.Θ 1 (D.projectedPoincareAt g₀ t₀ scale s φ)).normSqAt σ ≤
      exp (D.mainAmount - D.m * D.totalRemainder +
        2 * (∑ p ∈ D.smallNonsplitPrimes, D.gain p * log p) + B + D.compositeLiftLogError +
        log D.projectedPoincareClassFactor) := by
  obtain ⟨Ψ, hΨ, h_seesaw⟩ : ∃ Ψ : D.Translations →₀ ℂ,
      IsChainDatum (1 : D.MFoldTwist).toTameChar Ψ D.seesawChainCoeffBound ∧ ∀ φ : D.RamifiedSourceForm,
        D.lowerChain .one (D.poincareAt g₀ t₀ (D.scaledInclusion scale φ)) = compositeLift .one Ψ φ :=
    D.exists_lowerChain_poincare_eq scale h_scale .one
  set β : ℝ := D.mainAmount - D.m * D.totalRemainder +
    2 * (∑ p ∈ D.smallNonsplitPrimes, D.gain p * log p) + D.compositeLiftLogError with β_def
  -- The values of `ι₁ z = B₁ φ`, for `z = c_ss⁻¹ 𝒫 φ`, are bounded by the sizes of `φ` and the
  -- chain.
  have h_chain (g : Gf D.E (D.Y D.m)) :
      weylNormSq (σ ∘ (D.lowerChain .one (D.poincareAt g₀ t₀ (D.scaledInclusion scale φ))).val g) ≤
        exp (B + β) := by
    rw [h_seesaw φ]
    simpa only [β_def, add_assoc] using weylNormSq_compositeLift_le hΨ h_size g
  let z := D.poincareAt g₀ t₀ (D.scaledInclusion scale φ)
  have h_source := normSqAt_lowerChainAtLevel_le_card_mul D σ (exp_nonneg (B + β)) h_chain
  calc
    _ ≤ (Nat.card D.chosenGL : ℝ) ^ 4 * (D.lowerChainAtLevel TameChar.one z).normSqAt σ :=
      normSqAt_lowerChainAtLevel_goodProjTranslate_le D s σ z
    _ ≤ (Nat.card D.chosenGL : ℝ) ^ 4 *
        ((Nat.card (StdClasses (lastLevel (D := D) TameChar.one)) : ℝ) * exp (B + β)) :=
      mul_le_mul_of_nonneg_left h_source (by positivity)
    _ = exp (B + β + log D.projectedPoincareClassFactor) := by
      rw [exp_add (B + β), exp_log D.projectedPoincareClassFactor_pos, projectedPoincareClassFactor]
      ring
    _ = _ := by
      rw [β_def]
      congr 1
      ring

include h_scale in
/-- The projected lift bound with the size assumption stated as an extended supremum. -/
lemma normSqAt_projectedPoincare_le_of_iSup_le (s : D.chosenGL) (σ : ℂ ≃+* ℂ)
    {φ : D.RamifiedSourceForm} (B : ℝ)
    (h_size : (⨆ g : Gf D.E (D.X 0),
      ENNReal.ofReal (weylNormSq (σ ∘ ((φ : D.SourceForm) : D.FormX 0).val g))) ≤
        ENNReal.ofReal (exp B)) :
    (D.Θ 1 (D.projectedPoincareAt g₀ t₀ scale s φ)).normSqAt σ ≤
      exp (D.mainAmount - D.m * D.totalRemainder +
        2 * (∑ p ∈ D.smallNonsplitPrimes, D.gain p * log p) + B + D.compositeLiftLogError +
        log D.projectedPoincareClassFactor) :=
  D.normSqAt_projectedPoincare_le h_scale s σ B fun g ↦
    (ENNReal.ofReal_le_ofReal_iff (exp_nonneg _)).1 ((le_iSup (fun g : Gf D.E (D.X 0) ↦
      ENNReal.ofReal (weylNormSq (σ ∘ ((φ : D.SourceForm) : D.FormX 0).val g))) g).trans h_size)


/-- The class factor is at most the exponential of the numerical projection budget. -/
lemma projectedPoincareClassFactor_le_exp : D.projectedPoincareClassFactor ≤ exp (D.x ^ 99) := by
  -- The last level contains the principal level at `D.piM * D.piN`.
  have h_mem (i) : D.piM * D.piN ∈ ((D.levelPlaces TameChar.one).placeAt i).asIdeal := by
    obtain ⟨i, v, h_above, hv⟩ | ⟨v, hv⟩ := i
    exacts [Ideal.mul_mem_right _ _ h_above, nomatch hv]
  have h_level : principalLevel (D.Y D.m) (D.piM * D.piN) ≤
      lastLevel (D := D) TameChar.one := principalLevel_le_levelOf h_mem
  have h_classes := D.card_stdClasses_le_exp h_level (D.card_Y_le le_rfl)
  -- The order of the chosen group divides `D.chosenGroupOrder`.
  have h_group : exp (D.x ^ 30) * (Nat.card D.chosenGL : ℝ) ^ 4 ≤ exp (D.x ^ 99) := by
    grw [Nat.le_of_dvd Fin.pos' (D.card_GL_dvd_chosenGroupOrder D.nat_le_of_hasLogBound),
      le_exp_log D.chosenGroupOrder]
    exact D.le_of_hasLogBound D.lt_of_hasLogBound
  exact (mul_le_mul_of_nonneg_right h_classes (by positivity)).trans h_group


end New.Data

end
