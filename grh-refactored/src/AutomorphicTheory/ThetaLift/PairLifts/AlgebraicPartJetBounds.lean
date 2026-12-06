module

public import AutomorphicTheory.ThetaLift.PairLifts.AlgebraicPartIntegrality
public import AutomorphicTheory.ThetaLift.PairLifts.PairLiftConjugateNorm
public import AutomorphicTheory.AutomorphicForm.Adelic.AutomorphicForms.ConjugateClassNorm
public import AutomorphicTheory.ThetaFunction.JetEstimates.Size
public import NumberTheory.ClassField.NumberTheory.Twists.PairLiftDenominator

/-!
# Jet estimates for the algebraic part

Jet size estimates control the norm and denominators of the normalized pair lift.
-/

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section

open ThetaLift

open Exchange

open Exchange

noncomputable section

/-! ## Archimedean bounds for the algebraic part of flat pairs -/

section AlgebraicPartSize

open Fintype Finset Matrix Real ThetaLift.LValueData Ideal LevelPlaces «GL» DescentPair Rows

/-- The actual residue count and the vacuum bound for a theta kernel with zero row length. -/
private noncomputable def flatKernelConjugateBound {P : Parameters} {s : ℕ}
    {n : Type} [Fintype n] [DecidableEq n] (X : LValueData (P.E s) n) : ℝ :=
  let 𝔪 := X.descentPair.levelModulus 1
  card (n × Unit → 𝔪.ResidueRing) *
    exp (P.vacuumConjugateExponent s (card n) + card (P.Φ s × n × Unit) * log 4)

/-- For a flat weight and no twist places, the Weyl norm of
`σ ∘ ((P.vacuumScale s ^ card n) • X.kernelForm u) g` is at most
`flatKernelConjugateBound X`. The tower vacuum bound controls the norm of each
residue summand, and the flat weight makes the kernel independent of the jet scale. -/
private lemma sqrt_weylNormSq_flatKernel_le {P : Parameters} {s : ℕ}
    {n : Type} [Fintype n] [DecidableEq n] (X : LValueData (P.E s) n) [IsEmpty X.TwistIndex]
    (hflat : ∀ τ, X.rowLength τ = 0) (σ : ℂ ≃+* ℂ) (u : Gf (P.E s) Unit) (g : Gf (P.E s) n) :
    √(weylNormSq (σ ∘ ((P.vacuumScale s ^ card n) • X.kernelForm u) g)) ≤
      flatKernelConjugateBound X := by
  let 𝔪 := X.descentPair.levelModulus 1
  let φ := X.scaledPointDatum (P.vacuumScale s)
  have h_eval : ((P.vacuumScale s ^ card n) • X.kernelForm u) g =
      ∑ A : TwistGL X.toLevelPlaces Unit, X.kernelValue 1 φ (u * X.toLevelPlaces.twistResidueLift A) g := by
    rw [apply_eq_evalForm, map_smul, ← apply_eq_evalForm]
    simpa only [one_pow, mul_one, LValueData.scaledPointKernel, φ] using
      X.smul_kernelForm_apply_scaled (P.vacuumScale s) (1 : ℂ) u g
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
noncomputable def ThetaLift.integralAlgebraicPartOfFlatLift
    {P : Parameters} {s : ℕ} {n : Type} [Fintype n] [DecidableEq n]
    (X : LValueData (P.E s) n) (A b : ℕ) : ℂ :=
  ((A * b ^ 2 : ℕ) : ℂ) *
    (‖(P.vacuumScale s ^ Fintype.card n) • X.pairLift‖ ^ 2 : ℝ)

/-- The conjugates of the algebraic part are bounded using the two actual class counts. -/
private theorem ThetaLift.norm_map_integralAlgebraicPart_le_of_flatLift
    {P : Parameters} {s : ℕ} {n : Type} [Fintype n] [DecidableEq n]
    (X : LValueData (P.E s) n) [IsEmpty X.TwistIndex]
    (hflat : ∀ τ, X.rowLength τ = 0) (A b : ℕ) (σ : ℂ ≃+* ℂ) :
    let 𝔪 := X.descentPair.levelModulus 1
    let C : ℝ := Fintype.card (n × Unit → 𝔪.ResidueRing) *
      Real.exp (P.vacuumConjugateExponent s (Fintype.card n) +
        Fintype.card (P.Φ s × n × Unit) * Real.log 4)
    ‖σ (integralAlgebraicPartOfFlatLift X A b)‖ ≤
      A * b ^ 2 * classSumNormSqBound X.chosenLevel X.descentPair.levelGroup C := by
  dsimp only
  let φ : X.descentPair.FormV := (P.vacuumScale s ^ card n) • X.pairLift
  let C := flatKernelConjugateBound X
  let B := classSumNormSqBound X.chosenLevel X.descentPair.levelGroup C
  have hB : 0 ≤ B := by
    unfold B classSumNormSqBound
    positivity
  let coeff (c : StdClasses X.chosenLevel) : ℂ :=
    (Nat.card (classAut stdRatPoints X.chosenLevel c.out) : ℂ)⁻¹
  let kernel (c : StdClasses X.chosenLevel) (g : Gf (P.E s) n) :=
    ((P.vacuumScale s ^ card n) • X.kernelForm c.out) g
  have h_lift : X.pairLift = ∑ c : StdClasses X.chosenLevel,
      (Nat.card (classAut stdRatPoints X.chosenLevel c.out) : ℚ)⁻¹ • X.kernelForm c.out := by
    rw [LValueData.pairLift, stdClassSum, classSum, finsum_eq_sum_of_fintype]
  have h_eval (g : Gf (P.E s) n) : φ g = ∑ c, coeff c • kernel c g := by
    calc
      φ g = ∑ c, (Nat.card (classAut stdRatPoints X.chosenLevel c.out) : ℚ)⁻¹ • kernel c g := by
        simp [φ, h_lift, apply_eq_evalForm, smul_sum, smul_comm (P.vacuumScale s ^ card n), kernel]
      _ = _ := by
        refine sum_congr rfl fun c _ ↦ ?_
        funext i
        simp [coeff, Rat.smul_def]
  have h_normSq (σ : ℂ ≃+* ℂ) : φ.normSqAt σ ≤ B := by
    have h_coeff : ∑ c, ‖σ (coeff c)‖ ≤ Nat.card (StdClasses X.chosenLevel) := by
      calc
        _ ≤ ∑ _ : StdClasses X.chosenLevel, (1 : ℝ) := by
          refine sum_le_sum fun c _ ↦ ?_
          simp only [coeff, map_inv₀, map_natCast, norm_inv, Complex.norm_natCast]
          let count := Nat.card (classAut stdRatPoints X.chosenLevel c.out)
          by_cases h_zero : count = 0
          · simp [count] at h_zero
            simp [h_zero]
          · exact inv_le_one_of_one_le₀ (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h_zero)
        _ = _ := by simp [Nat.card_eq_fintype_card]
    have h_kernel (c : StdClasses X.chosenLevel) (g : Gf (P.E s) n) :
        weylNormSq (σ ∘ kernel c g) ≤ C ^ 2 := by
      rw [← Real.sq_sqrt (weylNormSq_nonneg _)]
      exact pow_le_pow_left₀ (sqrt_nonneg _) (sqrt_weylNormSq_flatKernel_le X hflat σ c.out g) 2
    calc
      φ.normSqAt σ ≤ Nat.card (StdClasses X.descentPair.levelGroup) *
          (∑ c, ‖σ (coeff c)‖) ^ 2 * C ^ 2 := by
        simpa only [LevelForm.normSqAt, h_eval] using
          classSum_weylNormSq_sum_smul_le X.descentPair.levelGroup σ coeff kernel (sq_nonneg C) h_kernel
      _ ≤ B := by
        unfold B classSumNormSqBound
        rw [mul_pow, ← mul_assoc]
        gcongr
  have h_inner : ‖σ (inner ℂ φ φ)‖ ≤ B := by
    grw [φ.norm_map_inner_le φ, h_normSq, h_normSq, mul_self_sqrt hB]
  calc
    ‖σ (integralAlgebraicPartOfFlatLift X A b)‖ = A * b ^ 2 * ‖σ (inner ℂ φ φ)‖ := by
      simp [integralAlgebraicPartOfFlatLift, φ]
    _ ≤ A * b ^ 2 * B := mul_le_mul_of_nonneg_left h_inner (by positivity)

/-- Bounds on the source and target class counts bound the class sum of vectors with
pointwise bound `C`. -/
private lemma classSumNormSqBound_le_of_classCounts {E U V : Type}
    [Field E] [CMType E] [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
    (K : Subgroup (Gf E U)) (J : Subgroup (Gf E V)) {C u v : ℝ} (hC : 0 ≤ C)
    (hK : Nat.card (StdClasses K) ≤ u) (hJ : Nat.card (StdClasses J) ≤ v) :
    classSumNormSqBound K J C ≤ v * (u * C) ^ 2 := by
  have hv : 0 ≤ v := (Nat.cast_nonneg _).trans hJ
  unfold classSumNormSqBound
  gcongr

/-- Upper bounds for the two class counts, the kernel norm and the integral multiplier
give a bound on every conjugate of the algebraic part of a flat lift. -/
theorem ThetaLift.norm_map_integralAlgebraicPartOfFlatLift_le
    {P : Parameters} {s : ℕ} {n : Type} [Fintype n] [DecidableEq n]
    (X : LValueData (P.E s) n) [IsEmpty X.TwistIndex]
    (h_flat : ∀ τ, X.rowLength τ = 0) (A b : ℕ) (σ : ℂ ≃+* ℂ)
    {C u v M : ℝ}
    (h_kernel : card (n × Unit → (X.descentPair.levelModulus 1).ResidueRing) *
      exp (P.vacuumConjugateExponent s (card n) + card (P.Φ s × n × Unit) * log 4) ≤ C)
    (h_source : Nat.card (StdClasses X.chosenLevel) ≤ u)
    (h_target : Nat.card (StdClasses X.descentPair.levelGroup) ≤ v)
    (h_multiplier : (A * b ^ 2 : ℝ) ≤ M) :
    ‖σ (integralAlgebraicPartOfFlatLift X A b)‖ ≤ M * (v * (u * C) ^ 2) := by
  have h_flat_bound : 0 ≤ flatKernelConjugateBound X := by
    unfold flatKernelConjugateBound
    positivity
  calc
    _ ≤ (A * b ^ 2 : ℝ) *
        classSumNormSqBound X.chosenLevel X.descentPair.levelGroup
          (flatKernelConjugateBound X) :=
      norm_map_integralAlgebraicPart_le_of_flatLift X h_flat A b σ
    _ ≤ (A * b ^ 2 : ℝ) * (v * (u * flatKernelConjugateBound X) ^ 2) := by
      gcongr
      exact classSumNormSqBound_le_of_classCounts _ _ h_flat_bound h_source h_target
    _ ≤ M * (v * (u * C) ^ 2) := by
      have hu := (Nat.cast_nonneg _).trans h_source
      have hv := (Nat.cast_nonneg _).trans h_target
      have hM := (by positivity : 0 ≤ (A * b ^ 2 : ℝ)).trans h_multiplier
      gcongr
      exact h_kernel

/-- For a critical pair with empty rows at the trivial twist, the integral algebraic part
is the squared norm of the vacuum-scaled lift times its integral multiplier. -/
lemma ClassField.CriticalPair.integralAlgebraicPartAtLevel_one_eq_flatLift
    {P : Parameters} {s levelModulus : ℕ} {n : Type} [Fintype n] [DecidableEq n]
    {allowed : Set (FinPlace (P.E s))} {pointUpper : ℕ} {weightUpper : ℝ}
    {p : CriticalPair (P.E s) allowed pointUpper weightUpper}
    (hp : p.HasEmptyRow n) (places : LevelPlaces (P.E s))
    (h_unram : ∀ w ∉ places.places, p.tamePart w *
      (ClassField.TameChar.one : ClassField.TameChar (P.E s) levelModulus).tamePart w = 1)
    (πM : ℂ) (M f A : ℕ) :
    ClassField.CriticalPair.integralAlgebraicPartAtLevel hp.2
      ClassField.TameChar.one places h_unram πM M f A =
      integralAlgebraicPartOfFlatLift
        (ClassField.CriticalPair.lValueData hp.2 ClassField.TameChar.one places h_unram)
        A (p.liftDenominator M f P.d) := by
  simp [ClassField.CriticalPair.integralAlgebraicPartAtLevel,
    ClassField.CriticalPair.algPartAtLevel_eq_norm_sq_div,
    ClassField.CriticalPair.normalizedPairLiftAtLevel_eq_scale_smul,
    integralAlgebraicPartOfFlatLift, hp.1]

end AlgebraicPartSize

end
