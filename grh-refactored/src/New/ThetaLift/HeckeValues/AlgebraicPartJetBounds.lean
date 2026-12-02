module

public import New.ThetaLift.HeckeValues.AlgebraicPartIntegrality
public import New.ThetaLift.HeckeValues.PairLiftConjugateNorm
public import New.JetEstimates.Size

/-!
# Jet estimates for the algebraic part

Jet size estimates control the norm and denominators of the normalized pair lift.
-/

@[expose] public section

noncomputable section

/-! ## Archimedean bounds for the algebraic part of flat pairs -/

section AlgebraicPartSize

open New Fintype Real LValueData Ideal LevelPlaces «GL» DescentPair

/-- Archimedean bound for one value of the theta kernel of a flat pair `p = (ν, z)`. For
`σ ∈ Aut ℂ`, the Gram norm of the conjugate under `σ` of `pointKernel` at the trivial twist and any
point of `U(1) × U(n)` has a bound that depends on `D` and `card n` only. -/
lemma New.Data.CriticalPair.sqrt_weylNormSq_pointKernel_le {P : Parameters} {D : Data P}
    {p : D.CriticalPair}
    {n : Type} [Fintype n] [DecidableEq n] (hp : p.HasEmptyRow n) (σ : ℂ ≃+* ℂ) (u : Gf D.E Unit)
    (g : Gf D.E n) :
    √(weylNormSq (σ ∘ pointKernel hp.2 TameChar.one u g)) ≤
      (D.M ^ D.f : ℝ) ^ card n *
        exp (P.vacuumConjugateExponent D.towerExp (card n) + D.f * card n * log 4) := by
  -- The weight is `0`, the test vector has norm `1`, and the datum is that of
  -- `identityBlockIndicator`, a function modulo an ideal of norm `M ^ f` with values `0` and `1`.
  let L : LValueData D.E n := lValueData hp.2 .one
  have h_weight : L.descentPair.columnCount = 0 := by aesop
  have h_vec : weylNormSq (σ ∘ (1 : WeylIndexFamily (fun _ : D.Φ ↦ Unit) 0 → ℂ)) = 1 := by
    refine (congrArg weylNormSq ?_).trans (weylNormSq_weylEval_permArray (rowEquivFin _))
    simp [funext_iff, weylEval, Exchange.nablaBasis_eq_one]
  have h_card : card ((D.levelPlaces .one).levelModulus 1).ResidueRing = D.M ^ D.f := by
    have h_twist : IsEmpty (D.levelPlaces .one).TwistIndex := ⟨nofun⟩
    rw [card_levelModulus_residueRing, pow_one, prod_empty (ι := TwistIndex _), mul_one]
    exact prod_q_chosenPlace
  have h_values (σ : ℂ ≃+* ℂ) (y : Matrix n Unit (L.descentPair.levelModulus 1).ResidueRing) :
      ‖σ (L.descentPair.identityBlockIndicator y)‖ ≤ 1 := by
    grind [identityBlockIndicator, norm_one, norm_zero]
  grw (transparency := default) [P.sqrt_weylNormSq_schurJet_le_of_isVacuumCombination
      (hb := L.charV_hasWeight)
      (P.isVacuumCombination_of_isAdmissibleCombination
        (P.isAdmissibleCombination_vacuumDatum 1 h_values)) u g 1
      L.isLiftWeight,
    card_fun, h_card, h_weight, h_vec]
  simp [Parameters.jetSizeBound, schurGrowthExponent, diagramWeight,
    show (2 + 2 : ℝ) = 4 by norm_num]

/-- The target class count times the square of the source class count times the kernel bound. -/
noncomputable def New.Data.CriticalPair.normSqAt_normalizedPairLiftClassBound {P : Parameters}
    {D : Data P} {p : D.CriticalPair} {n : Type} [Fintype n] [DecidableEq n]
    (h_rank : p.HasLiftRank n) (C : ℝ) : ℝ :=
  Nat.card (StdClasses (lValueData h_rank .one).descentPair.levelGroup) *
    (Nat.card (StdClasses (n := Unit) D.chosenLevel) * C) ^ 2

/-- The squared norm after conjugation is controlled by the two actual class counts. -/
lemma New.Data.CriticalPair.normSqAt_normalizedPairLift_le_classBound {P : Parameters} {D : Data P}
    {p : D.CriticalPair} {n : Type}
    [Fintype n] [DecidableEq n] (h_rank : p.HasLiftRank n) (σ : ℂ ≃+* ℂ) {C : ℝ}
    (h_ker : ∀ (u : Gf D.E Unit) (g : Gf D.E n),
      √(weylNormSq (σ ∘ pointKernel h_rank TameChar.one u g)) ≤ C) :
    (normalizedPairLift h_rank TameChar.one).normSqAt σ ≤ normSqAt_normalizedPairLiftClassBound h_rank C := by
  -- A value of `φ` is a sum of kernel values over the classes of `U(1)` and the units at the
  -- twist places, of which there are none.
  have h_twist : IsEmpty (D.levelPlaces .one).TwistIndex := ⟨nofun⟩
  have h_value (g : Gf D.E n) : √(weylNormSq (σ ∘ normalizedPairLift h_rank .one g)) ≤
      Nat.card (StdClasses (n := Unit) D.chosenLevel) * C := by
    grw (transparency := default) [normalizedPairLift_apply, sqrt_weylNormSq_sum_le, h_ker]
    simp [← Nat.card_eq_fintype_card, Nat.card_prod,
      (Nat.card_unique : Nat.card (TwistGL (D.levelPlaces .one) Unit) = 1)]
  exact classSum_le_card_mul_sq h_value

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

/-- For a flat pair `p = (ν, z)` (`HasEmptyRow`: `ν` has weight `-z` at every infinite place), the
integer `D.chosenGroupOrder * p.denomBound ^ 2`, by which `integralAlgebraicPart` multiplies the
algebraic part `algPart`, is at most `exp (x ^ 33)`, where `x = D.x` is the length of the prime sum.
-/
lemma New.Data.CriticalPair.chosenGroupOrder_mul_denomBound_sq_le {P : Parameters} {D : Data P}
    {p : D.CriticalPair} {n : Type} [Fintype n] (hp : p.HasEmptyRow n) :
    (D.chosenGroupOrder * p.denomBound ^ 2 : ℝ) ≤ exp (D.x ^ 33) := by
  -- The rows are empty, so `p.denomBound = D.M ^ (4 f z)`.
  have h_log : log (D.chosenGroupOrder * p.denomBound ^ 2) =
      log D.chosenGroupOrder + 8 * D.f * p.z * log D.M := by
    simp [denomBound, hp, log_mul, NeZero.ne]
    ring
  exact le_exp_of_log_le (h_log.trans_le D.le_of_hasLogBound)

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
  -- Cauchy–Schwarz bounds the conjugates of `‖φ‖²` by the class sums `φ.normSqAt`, and these are
  -- bounded through the bound `C` for one kernel value.
  let φ : (lValueData hp.2 .one).descentPair.FormV := normalizedPairLift hp.2 .one
  have h_normSq (σ : ℂ ≃+* ℂ) : φ.normSqAt σ ≤ normSqAt_normalizedPairLiftClassBound hp.2 C :=
    normSqAt_normalizedPairLift_le_classBound hp.2 σ (sqrt_weylNormSq_pointKernel_le hp σ)
  have h_nonneg : 0 ≤ normSqAt_normalizedPairLiftClassBound hp.2 C := by
    unfold normSqAt_normalizedPairLiftClassBound
    positivity
  have h_inner : ‖σ (inner ℂ φ φ)‖ ≤ normSqAt_normalizedPairLiftClassBound hp.2 C := by
    grw [φ.norm_map_inner_le φ, h_normSq, h_normSq, mul_self_sqrt h_nonneg]
  calc ‖σ (integralAlgebraicPart hp.2 .one)‖
      = D.chosenGroupOrder * p.denomBound ^ 2 * ‖σ (inner ℂ φ φ)‖ := by
        simp [integralAlgebraicPart, algPart_eq_norm_sq_div, toAutChar_one_and_toTwist_one_and_Q_one, φ]
    _ ≤ _ := mul_le_mul_of_nonneg_left h_inner (by positivity)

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
