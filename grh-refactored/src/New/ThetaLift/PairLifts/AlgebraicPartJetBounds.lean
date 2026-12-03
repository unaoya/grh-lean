module

public import New.ThetaLift.PairLifts.AlgebraicPartIntegrality
public import New.ThetaLift.PairLifts.PairLiftConjugateNorm
public import AutomorphicTheory.ThetaFunction.JetEstimates.Size

/-!
# Jet estimates for the algebraic part

Jet size estimates control the norm and denominators of the normalized pair lift.
-/

open New Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section

open Exchange

noncomputable section

/-! ## Archimedean bounds for the algebraic part of flat pairs -/

section AlgebraicPartSize

open New Fintype Finset Matrix Real LValueData Ideal LevelPlaces «GL» DescentPair Rows

/-- The actual residue count and the vacuum bound for a theta kernel with zero row length. -/
private noncomputable def flatKernelConjugateBound {P : Parameters} {s : ℕ}
    {n : Type} [Fintype n] [DecidableEq n] (X : LValueData (P.E s) n) : ℝ :=
  let 𝔪 := X.descentPair.levelModulus 1
  card (n × Unit → 𝔪.ResidueRing) *
    exp (P.vacuumConjugateExponent s (card n) + card (P.Φ s × n × Unit) * log 4)

private lemma sqrt_weylNormSq_flatKernel_le {P : Parameters} {s : ℕ}
    {n : Type} [Fintype n] [DecidableEq n] (X : LValueData (P.E s) n) [IsEmpty X.TwistIndex]
    (hflat : ∀ τ, X.rowLength τ = 0) (σ : ℂ ≃+* ℂ) (u : Gf (P.E s) Unit) (g : Gf (P.E s) n) :
    √(weylNormSq (σ ∘ ((P.vacuumScale s ^ card n) • X.kernelForm u) g)) ≤
      flatKernelConjugateBound X := by
  let 𝔪 := X.descentPair.levelModulus 1
  let φ := X.normalizedPointDatum
  have h_eval : ((P.vacuumScale s ^ card n) • X.kernelForm u) g =
      ∑ A : TwistGL X.toLevelPlaces Unit, X.kernelValue 1 φ (u * X.toLevelPlaces.twistResidueLift A) g := by
    rw [apply_eq_evalForm, map_smul, ← apply_eq_evalForm]
    simpa only [one_pow, mul_one] using X.smul_kernelForm_apply (1 : ℂ) u g
  have h_weight : X.descentPair.columnCount = 0 := by
    ext τ i
    simp [DescentPair.columnCount, mixedWeight, Pi.single_apply, hflat]
  have h_boxes : boxes X.descentPair.columnCount (card n) = 0 := by
    rw [h_weight]
    simp [boxes]
  have h_vec : weylNormSq (σ ∘ (1 : WeylIndexFamily (fun _ : P.Φ s ↦ Unit) 0 → ℂ)) = 1 := by
    refine (congrArg weylNormSq ?_).trans (weylNormSq_weylEval_permArray (rowEquivFin _))
    simp [funext_iff, weylEval, Exchange.nablaBasis_eq_one]
  have h_values (σ : ℂ ≃+* ℂ) (y : Matrix n Unit 𝔪.ResidueRing) :
      ‖σ (X.descentPair.identityBlockIndicator y)‖ ≤ 1 := by
    grind [identityBlockIndicator, norm_one, norm_zero]
  have h_kernel (x : Gf (P.E s) Unit) :
      √(weylNormSq (σ ∘ X.kernelValue 1 φ x g)) ≤ flatKernelConjugateBound X := by
    have h_comb := P.isAdmissibleCombination_vacuumDatum (𝔪 := 𝔪)
      (Ψ := X.descentPair.identityBlockIndicator) 1 h_values
    have h_vac := P.isVacuumCombination_of_isAdmissibleCombination h_comb
    have h_norm := P.sqrt_weylNormSq_schurJet_le_of_isVacuumCombination
      (a := X.descentPair.charW) (hb := X.charV_hasWeight) (σ := σ) (c := 1)
      h_vac x g 1 X.isLiftWeight (1 : WeylIndex Unit X.descentPair.columnCount → ℂ)
    have h_scale : X.kernelValue (1 * P.jetScale s) φ x g = X.kernelValue 1 φ x g := by
      unfold kernelValue
      rw [schurJet_jetSeries_eq_smul X.isLiftWeight, h_boxes, pow_zero, one_smul]
    change √(weylNormSq (σ ∘ X.kernelValue (1 * P.jetScale s) φ x g)) ≤ _ at h_norm
    rw [h_scale] at h_norm
    refine h_norm.trans_eq ?_
    rw [h_weight, h_vec]
    simp [flatKernelConjugateBound, 𝔪, Parameters.jetSizeBound, schurGrowthExponent, diagramWeight,
      show (2 + 2 : ℝ) = 4 by norm_num]
  grw [h_eval, sqrt_weylNormSq_sum_le, h_kernel]
  simp

/-- The algebraic part of the zero-row lift, with the explicit integer multiplier. -/
noncomputable def New.integralAlgebraicPartOfFlatLift
    {P : Parameters} {s : ℕ} {n : Type} [Fintype n] [DecidableEq n]
    (X : LValueData (P.E s) n) (A b : ℕ) : ℂ :=
  ((A * b ^ 2 : ℕ) : ℂ) *
    (‖(P.vacuumScale s ^ Fintype.card n) • X.pairLift‖ ^ 2 : ℝ)

/-- The conjugates of the algebraic part are bounded using the two actual class counts. -/
theorem New.norm_map_integralAlgebraicPart_le_of_flatLift
    {P : Parameters} {s : ℕ} {n : Type} [Fintype n] [DecidableEq n]
    (X : LValueData (P.E s) n) [IsEmpty X.TwistIndex]
    (hflat : ∀ τ, X.rowLength τ = 0) (A b : ℕ) (σ : ℂ ≃+* ℂ) :
    let 𝔪 := X.descentPair.levelModulus 1
    let C : ℝ := Fintype.card (n × Unit → 𝔪.ResidueRing) *
      Real.exp (P.vacuumConjugateExponent s (Fintype.card n) +
        Fintype.card (P.Φ s × n × Unit) * Real.log 4)
    ‖σ (integralAlgebraicPartOfFlatLift X A b)‖ ≤
      A * b ^ 2 * Nat.card (StdClasses X.descentPair.levelGroup) *
        (Nat.card (StdClasses X.chosenLevel) * C) ^ 2 := by
  dsimp only
  let φ : X.descentPair.FormV := (P.vacuumScale s ^ card n) • X.pairLift
  let C := flatKernelConjugateBound X
  let B : ℝ := Nat.card (StdClasses X.descentPair.levelGroup) *
    (Nat.card (StdClasses X.chosenLevel) * C) ^ 2
  have hB : 0 ≤ B := by unfold B; positivity
  have h_normSq (σ : ℂ ≃+* ℂ) : φ.normSqAt σ ≤ B := by
    apply classSum_le_card_mul_sq
    intro g
    have h_lift : X.pairLift = ∑ c : StdClasses X.chosenLevel,
        (Nat.card (classAut stdRatPoints X.chosenLevel c.out) : ℚ)⁻¹ • X.kernelForm c.out := by
      change classSum stdRatPoints X.chosenLevel X.kernelForm = _
      rw [classSum]
      exact finsum_eq_sum_of_fintype _
    have h_equiv : φ g = ∑ c : StdClasses X.chosenLevel,
        (Nat.card (classAut stdRatPoints X.chosenLevel c.out) : ℚ)⁻¹ •
          (((P.vacuumScale s ^ card n) • X.kernelForm c.out) g) := by
      simp [φ, h_lift, apply_eq_evalForm, smul_sum,
        smul_comm (P.vacuumScale s ^ card n)]
    have h_summand (c : StdClasses X.chosenLevel) :
        √(weylNormSq (σ ∘ ((Nat.card (classAut stdRatPoints X.chosenLevel c.out) : ℚ)⁻¹ •
          (((P.vacuumScale s ^ card n) • X.kernelForm c.out) g)))) ≤ C := by
      let a := Nat.card (classAut stdRatPoints X.chosenLevel c.out)
      have h_norm : ‖(a : ℂ)⁻¹‖ ≤ 1 := by
        rw [norm_inv, Complex.norm_natCast]
        by_cases ha : a = 0
        · simp [ha]
        · exact inv_le_one_of_one_le₀ (by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr ha))
      have h_map :
          (σ ∘ ((a : ℚ)⁻¹ • ((P.vacuumScale s ^ card n) • X.kernelForm c.out) g)) =
            (a : ℂ)⁻¹ • (σ ∘ ((P.vacuumScale s ^ card n) • X.kernelForm c.out) g) := by
        ext i
        simp [Function.comp_apply, Rat.smul_def, map_mul]
      rw [h_map, weylNormSq_smul, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]
      grw [h_norm, one_mul]
      exact sqrt_weylNormSq_flatKernel_le X hflat σ c.out g
    grw [h_equiv, sqrt_weylNormSq_sum_le, h_summand]
    simp [← Nat.card_eq_fintype_card]
  have h_inner : ‖σ (inner ℂ φ φ)‖ ≤ B := by
    grw [φ.norm_map_inner_le φ, h_normSq, h_normSq, mul_self_sqrt hB]
  calc
    ‖σ (integralAlgebraicPartOfFlatLift X A b)‖ = A * b ^ 2 * ‖σ (inner ℂ φ φ)‖ := by
      simp [integralAlgebraicPartOfFlatLift, φ]
    _ ≤ A * b ^ 2 * B := mul_le_mul_of_nonneg_left h_inner (by positivity)
    _ = _ := by dsimp [B, C, flatKernelConjugateBound]; ring

/-- The target class count times the square of the source class count times the kernel bound. -/
noncomputable def New.Data.CriticalPair.normSqAt_normalizedPairLiftClassBound {P : Parameters}
    {D : Data P} {p : D.CriticalPair} {n : Type} [Fintype n] [DecidableEq n]
    (h_rank : p.HasLiftRank n) (C : ℝ) : ℝ :=
  Nat.card (StdClasses (lValueData h_rank .one).descentPair.levelGroup) *
    (Nat.card (StdClasses (n := Unit) D.chosenLevel) * C) ^ 2

/-- Bounding the two class counts separately gives the numerical exponential estimate. -/
lemma New.Data.CriticalPair.normSqAt_normalizedPairLiftClassBound_le {P : Parameters} {D : Data P}
    {p : D.CriticalPair} {n : Type}
    [Fintype n] [DecidableEq n] (h_rank : p.HasLiftRank n) {C : ℝ}
    (hC : 0 ≤ C) :
    normSqAt_normalizedPairLiftClassBound h_rank C ≤ exp (D.x ^ 30) * (exp (D.x ^ 30) * C) ^ 2 := by
  -- Both class numbers, of `U(1)` and of `U(n)`, are at most `exp (x ^ 30)`.
  have h_classes_one : Nat.card (StdClasses (n := Unit) D.chosenLevel) ≤ exp (D.x ^ 30) :=
    D.card_stdClasses_le_exp (D.principalLevel_le_chosenLevel (dvd_mul_right ..))
      (by simpa using D.nat_le_of_hasLogBound)
  have h_level :
      principalLevel n (D.piM * D.piN) ≤ (lValueData h_rank .one).descentPair.levelGroup := by
    refine principalLevel_le_levelOf ?_
    rintro (⟨i, w, hw⟩ | w)
    exacts [mul_mem_right _ _ hw.1, nomatch w]
  have h_classes : Nat.card (StdClasses (lValueData h_rank .one).descentPair.levelGroup) ≤ exp
    (D.x ^ 30) :=
    D.card_stdClasses_le_exp h_level (h_rank.1.trans_le D.nat_le_of_hasLogBound)
  unfold normSqAt_normalizedPairLiftClassBound
  gcongr

/-- The logarithm of the integral multiplier for a flat pair, whose denominator is
`D.M ^ (4 * D.f * p.z)`. -/
lemma New.Data.CriticalPair.log_chosenGroupOrder_mul_denomBound_sq
    {P : Parameters} {D : Data P} {p : D.CriticalPair} {n : Type} [Fintype n]
    (hp : p.HasEmptyRow n) :
    log (D.chosenGroupOrder * p.denomBound ^ 2) =
      log D.chosenGroupOrder + 8 * D.f * p.z * log D.M := by
  simp [denomBound, hp, log_mul, NeZero.ne]
  ring

/-- For a flat pair `p = (ν, z)` (`HasEmptyRow`: `ν` has weight `-z` at every infinite place), the
integer `D.chosenGroupOrder * p.denomBound ^ 2`, by which `integralAlgebraicPart` multiplies the
algebraic part `algPart`, is at most `exp (x ^ 33)`, where `x = D.x` is the length of the prime sum.
-/
lemma New.Data.CriticalPair.chosenGroupOrder_mul_denomBound_sq_le {P : Parameters} {D : Data P}
    {p : D.CriticalPair} {n : Type} [Fintype n] (hp : p.HasEmptyRow n) :
    (D.chosenGroupOrder * p.denomBound ^ 2 : ℝ) ≤ exp (D.x ^ 33) := by
  exact le_exp_of_log_le ((log_chosenGroupOrder_mul_denomBound_sq hp).trans_le D.le_of_hasLogBound)

/-- The conjugate of the integral algebraic part is bounded by its integer multiplier and the
squared-norm bound with the actual class counts. -/
lemma New.Data.CriticalPair.norm_map_integralAlgebraicPart_le_classBound {P : Parameters} {D : Data P}
    {p : D.CriticalPair} {n : Type}
    [Fintype n] [DecidableEq n] (hp : p.HasEmptyRow n) (σ : ℂ ≃+* ℂ) :
    let C : ℝ := (D.M ^ D.f : ℝ) ^ card n *
      exp (P.vacuumConjugateExponent D.towerExp (card n) + D.f * card n * log 4)
    ‖σ (integralAlgebraicPart hp.2 TameChar.one)‖ ≤
      D.chosenGroupOrder * p.denomBound ^ 2 * normSqAt_normalizedPairLiftClassBound hp.2 C := by
  intro C
  let X := lValueData hp.2 TameChar.one
  have h_twist : IsEmpty X.TwistIndex := ⟨nofun⟩
  have hflat (τ : D.Φ) : X.rowLength τ = 0 := by
    simpa [X] using Nat.sub_eq_zero_of_le (hp.1 τ).le
  have h_eq : integralAlgebraicPart hp.2 TameChar.one =
      integralAlgebraicPartOfFlatLift X D.chosenGroupOrder p.denomBound := by
    simp [integralAlgebraicPart, algPart_eq_norm_sq_div, toAutChar_one_and_toTwist_one_and_Q_one,
      integralAlgebraicPartOfFlatLift, normalizedPairLift_eq_scale_smul, hp.1, X]
  have h_card : card (X.levelModulus 1).ResidueRing = D.M ^ D.f := by
    change card ((D.levelPlaces .one).levelModulus 1).ResidueRing = D.M ^ D.f
    rw [card_levelModulus_residueRing, pow_one, Fintype.prod_empty (ι := TwistIndex _), mul_one]
    exact prod_q_chosenPlace
  rw [h_eq]
  have h_general := norm_map_integralAlgebraicPart_le_of_flatLift X hflat D.chosenGroupOrder p.denomBound σ
  dsimp only at h_general
  have h_level : X.chosenLevel = D.chosenLevel := rfl
  have h_places : card (P.Φ D.towerExp) = D.f := rfl
  rw [h_level, card_fun, h_card, card_prod, card_prod, card_prod, card_unit, mul_one, h_places] at h_general
  simpa [C, normSqAt_normalizedPairLiftClassBound, X, mul_assoc] using h_general

/-- For a flat pair, `‖σ (integralAlgebraicPart hp.2 TameChar.one)‖ ≤ exp (D.x ^ 34)`.
The pair is `p = (ν, z)` with `ν` of weight `-z` at every infinite place, `n` has `2 z ≥ 4`
elements (`HasEmptyRow`), and `φ` is the normalised lift of `ν` to
`U(n)`. At the trivial twist `integralAlgebraicPart` is `‖φ‖²` times the integer
`chosenGroupOrder * denomBound ^ 2`, which clears the orders of stabilisers and the denominators of
`φ`. The scale `D.x` is the length of the prime sum. -/
lemma New.Data.CriticalPair.norm_map_integralAlgebraicPart_le {P : Parameters} {D : Data P}
    {p : D.CriticalPair} {n : Type}
    [Fintype n] [DecidableEq n] (hp : p.HasEmptyRow n) (σ : ℂ ≃+* ℂ) :
    ‖σ (integralAlgebraicPart hp.2 TameChar.one)‖ ≤ exp (D.x ^ 34) := by
  let C : ℝ := (D.M ^ D.f : ℝ) ^ card n *
    exp (P.vacuumConjugateExponent D.towerExp (card n) + D.f * card n * log 4)
  -- Every term of the logarithm is small against `x ^ 34`.
  have h_log : log (exp (D.x ^ 33) * (exp (D.x ^ 30) * (exp (D.x ^ 30) * C) ^ 2)) ≤ D.x ^ 34 := by
    simpa [C, Parameters.vacuumConjugateExponent, hp, log_mul, NeZero.ne] using
      D.le_of_hasLogBound
  have hC : 0 ≤ C := by positivity
  calc
    _ ≤ D.chosenGroupOrder * p.denomBound ^ 2 * normSqAt_normalizedPairLiftClassBound hp.2 C :=
      norm_map_integralAlgebraicPart_le_classBound hp σ
    _ ≤ exp (D.x ^ 33) * (exp (D.x ^ 30) * (exp (D.x ^ 30) * C) ^ 2) := by
        grw [normSqAt_normalizedPairLiftClassBound_le hp.2 hC, chosenGroupOrder_mul_denomBound_sq_le hp]
    _ ≤ exp (D.x ^ 34) := le_exp_of_log_le h_log

end AlgebraicPartSize

end
