module

public import GaloisRepresentations.PadicHodge.Lifting.CupOrthogonalityBounds
public import NumberTheory.ClassField.NumberTheory.PrimeSums.PrimeValuationSums
public import NumberTheory.ProductFormula.RationalProductFormula
public import GaloisRepresentations.Selmer.Cyclotomic.Kolyvagin.OddSha -- shake: keep
public import New.LowerBound.RegularFamily.SelmerHypothesesData
public import New.LowerBound.RegularFamily.LevelGroupOrders
public import New.LowerBound.RegularFamily.Statement
public import New.AutomorphicForm.FormSpaces.ClassNumberBounds

/-!
# Primewise exponents and their sums for the good twists

Each prime has an allowance for inverse L-value ratios, an allowance for
clearing projections to lifted forms, and an allowance for main-pair line
pairings. The finite sums are estimated before comparison with the global budgets.
-/

open New Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section

open GoodTwists

open New Selmer Submodule Data GaloisRep Polynomial Multiset Finset Real

namespace New.Selmer
open ClassField.Selmer CyclotomicTower.Selmer MatrixAlgebra.Selmer NumberFields.Selmer Selmer ThetaLift.Selmer
open GoodTwists.Selmer

variable {P : Parameters}

/-- The geometric tolerance for the ramification of a twist at `p`. -/
noncomputable def twistRamificationAllowance (p : ℕ) : NNReal := (1 / 2) ^ p

/-- The length allowance for the Selmer groups of the twisted representations. Its arithmetic
term is `(4 f + 3) r v_p(N)`, with `N = D.chosenGroupOrder`; the geometric term is the
tolerance in passing from the untwisted to the twisted Selmer groups. The former name
`twistError` used this sum for several estimates of the twist. -/
noncomputable def twistedSelmerLengthBound (p : ℕ) (D : Data P) : NNReal :=
  (4 * D.f + 3) * D.r * padicValNat p D.chosenGroupOrder + twistRamificationAllowance p

/-- The valuation allowance for an inverse ratio is `4 v_p(q - 1) + 2⁻ᵖ`, where `q` is
the level prime used for the period comparison, chosen away from `p`. -/
noncomputable def inverseRatioValuationBound (p : ℕ) (D : Data P) : NNReal :=
  4 * padicValNat p (D.levelPrime (offPrimeLevelIndex D p) - 1) + twistRamificationAllowance p

variable (D : Data P) (p : ℕ)

/-- The coefficient of `v_p(M)` in the local loss. The factor `D.t` allows the same bound
to be divided by `D.t` for each rank-one character summand. -/
def tameDefectCoefficient : ℕ :=
  D.t * (2 * PadicHodge.Lift.tameCupExponent D.r ((D.r + D.t) * D.r)
    (D.halfGap ^ 2 + 1) (4 * D.t))

/-- The sum of the tame loss at the level and the crystalline loss at `p`, before
multiplying by the local-degree allowance. -/
noncomputable def defectBound (p : ℕ) : NNReal :=
  tameDefectCoefficient D * padicValNat p D.M +
    3 * 10 ^ 5 * (D.m / D.k) * crystallineLoss D.halfGap D.natB p

open scoped Classical in
/-- A positive integer, at most `2 ^ (4 (N + t + 3) ^ 27) h_E` for the conductor `N` and the class
number `h_E`, whose valuation in large coefficient rings bounds, for each `0 < e < t`, the length of
the odd classes (`shaOdd`) in `(O/p^ν)(-e)`, and for `e = 0` the length of the unramified
homomorphisms.
The former name `oddClassBound` referred to the integer whose valuations control the lengths of
the odd class groups. -/
noncomputable def oddClassLengthBoundingInteger : ℕ :=
  Nat.find (exists_length_shaOdd_le D.cyclotomicConductor D.t D.E D.algebraMap_mem_cycloField)

/-- The number `loc_p = 4 f defect_p`: a bound, per unit of rank, for the local defect above `p`.
Here `f = D.f` is the number of infinite places of `E`, and `defect_p = defectBound D p` is an
explicit number that depends only on `D` and `p`. -/
noncomputable def localDefectBound : NNReal := 4 * D.f * defectBound D p

/-- The error term `e_p`, with crude constants. Its four terms pay for the class group and the odd
classes, the places above `p₀ p₁` (the principal level `D.M`), the idempotent and the automorphisms,
and the congruences between the characters `O(-e)`. Here `D.f` is the number of infinite places of
`E`, `D.halfGap = D.r ^ 8`, and `D.chosenGroupOrder` is the product of the orders of
`GL (D.r * D.t)` over the residue fields at the chosen places above `p₀` and `p₁`.
The exponent `22` bounds the cost of assembling a prime triangle: the multiplicity
`#J + testPoints.card + 1` in `IsPrimeTriangle` is bounded by `halfGap ^ 21`, and the
cost at one place is bounded by `halfGap` times the cyclotomic valuation allowance. -/
noncomputable def denominatorError : ℕ :=
  D.t * padicValNat p (oddClassLengthBoundingInteger D) + 8 * D.f * D.t * padicValNat p D.chosenGroupOrder +
    2 * padicValNat p D.chosenGroupOrder +
    ((4 * D.t + 1) * D.halfGap ^ 22 + D.halfGap) * padicValNat p D.chosenGroupOrder

/-- The local-defect, twisted Selmer length, ramification, Ribet, and stabiliser allowances
for a projection, per unit rank. The ramification allowance has coefficient `2 t`, one
for each occurrence counted by the rank difference in the Ribet estimate.
The former name `clearingBound` referred to clearing the projection denominators with an
endomorphism. -/
noncomputable def projectionDenominatorValuationBound : NNReal :=
  localDefectBound D p + twistedSelmerLengthBound p D + 2 * D.t * twistRamificationAllowance p +
    denominatorError D p + padicValNat p D.chosenGroupOrder

open scoped Classical in
/-- The odd-class bound `oddClassLengthBoundingInteger D` satisfies `oddClassLengthBoundingInteger D ≠ 0`. -/
lemma oddClassLengthBoundingInteger_ne_zero : oddClassLengthBoundingInteger D ≠ 0 :=
  (Nat.find_spec (exists_length_shaOdd_le D.cyclotomicConductor D.t D.E D.algebraMap_mem_cycloField)).1

open scoped Classical in
/-- The least bound for the odd classes is at most `2 ^ (4 (N + t + 3) ^ 27)` times the class
number of `E`, where `N` is the conductor of the cyclotomic field that contains `E`. -/
lemma oddClassLengthBoundingInteger_le : oddClassLengthBoundingInteger D ≤
    2 ^ (4 * (D.cyclotomicConductor + D.t + 3) ^ 27) * NumberField.classNumber D.E := by
  obtain ⟨-, h_size, -⟩ :=
    (Nat.find_spec (exists_length_shaOdd_le D.cyclotomicConductor D.t D.E D.algebraMap_mem_cycloField))
  exact h_size

end New.Selmer

namespace New.Data

variable {P : Parameters} (D : Data P)

/-- The logarithmic allowance for an inverse ratio at the prime `p`. -/
noncomputable def regularRatioLogBound (p : ℕ) : ℝ := inverseRatioValuationBound p D * log p

/-- The logarithmic allowance for clearing a projection at the prime `p`. -/
noncomputable def regularProjectionLogBound (p : ℕ) : ℝ := projectionDenominatorValuationBound D p * log p

/-- The allowance for a main-pair projection pairing includes the valuation of the rank-one
class number.
The former name `regularDenominatorBound` referred to the bound for the rank-one line in the
family of twists. -/
noncomputable def mainPairProjectionPairingLogBound (p : ℕ) : ℝ :=
  ((projectionDenominatorValuationBound D p : ℝ) +
    padicValNat p (Nat.card (StdClasses (n := Unit) D.chosenLevel))) * log p

lemma mainPairProjectionPairingLogBound_eq_add (p : ℕ) :
    D.mainPairProjectionPairingLogBound p = D.regularProjectionLogBound p +
      padicValNat p (Nat.card (StdClasses (n := Unit) D.chosenLevel)) * log p :=
  add_mul _ _ _

/-- The inverse ratio at each prime uses one of the two level primes; summing the
valuation allowances is bounded by four times the sum of their logarithms, plus the
geometric contribution. -/
noncomputable def regularRatioLogSumBound : ℝ :=
  4 * (log (D.levelPrime 0 - 1 : ℕ) + log (D.levelPrime 1 - 1 : ℕ)) + 2

/-- The logarithms of the level and crystalline-loss integers, weighted by the
coefficients in `defectBound`. -/
noncomputable def localDefectLogSum : ℝ :=
  tameDefectCoefficient D * log D.M +
    3 * 10 ^ 5 * ((D.m : ℝ) / D.k) * log (crystallineLossInteger D.halfGap D.natB)

/-- The coefficient of the logarithm of the chosen level group order in the projection
allowance. It accounts for the twist, the primes above the level, and the Ribet operator. -/
noncomputable def projectionGroupOrderLogCoefficient : ℝ :=
  (4 * D.f + 3) * D.r + 8 * D.f * D.t + 3 +
    (4 * D.t + 1) * D.halfGap ^ 22 + D.halfGap

/-- The logarithmic bound for the odd class groups, including the class number of the CM field. -/
noncomputable def oddClassLogBound : ℝ :=
  4 * (D.cyclotomicConductor + D.t + 3) ^ 27 * log 2 + log (NumberField.classNumber D.E)

/-- The sum of the local-defect, group-order, odd-class and geometric allowances. -/
noncomputable def regularProjectionLogSumBound : ℝ :=
  4 * D.f * D.localDefectLogSum +
    D.projectionGroupOrderLogCoefficient * log D.chosenGroupOrder +
    D.t * D.oddClassLogBound + (1 + 2 * D.t) * 2

/-- The sum of the main-pair allowances includes the logarithm of the rank-one class number. -/
noncomputable def regularDenominatorLogSumBound : ℝ :=
  D.regularProjectionLogSumBound + log (Nat.card (StdClasses (n := Unit) D.chosenLevel))

end New.Data

open ClassField.Selmer CyclotomicTower.Selmer MatrixAlgebra.Selmer NumberFields.Selmer ThetaLift.Selmer in
/-- Let `natB` be the weight `b` of the data `D` as a natural number, and `halfGap = r ^ 8`. The
product of the natural numbers `k` with `natB - 30 halfGap³ < k ≤ natB + 30 halfGap³` (truncated
subtraction), which enters the crystalline loss `crystallineLoss`, is at most
`(natB + 30 halfGap³) ^ (60 halfGap³)`. -/
lemma New.Selmer.prod_Ioc_natB_le_pow {P : Parameters} (D : Data P) :
    ∏ k ∈ Finset.Ioc (D.natB - 30 * D.halfGap ^ 3) (D.natB + 30 * D.halfGap ^ 3), k ≤
      (D.natB + 30 * D.halfGap ^ 3) ^ (60 * D.halfGap ^ 3) := by
  have h_pos : 0 < D.halfGap := Nat.zero_lt_of_lt D.k_add_t_add_one_le_halfGap
  set hCube : ℕ := D.halfGap ^ 3
  have h_card : #(Finset.Ioc (D.natB - 30 * hCube) (D.natB + 30 * hCube)) ≤ 60 * hCube := by
    rw [Nat.card_Ioc]
    omega
  calc _ ≤ (D.natB + 30 * hCube) ^ #(Finset.Ioc (D.natB - 30 * hCube) (D.natB + 30 * hCube)) :=
      prod_le_pow_card _ _ _ fun k hk ↦ (Finset.mem_Ioc.1 hk).2
    _ ≤ (D.natB + 30 * hCube) ^ (60 * hCube) := Nat.pow_le_pow_right (by positivity) h_card

open ClassField.Selmer CyclotomicTower.Selmer MatrixAlgebra.Selmer NumberFields.Selmer ThetaLift.Selmer in
/-- The weighted sum of the local loss is bounded by the sum of the logarithms of the
integers whose valuations define it, with the same coefficients. -/
lemma New.Selmer.sum_defectBound_mul_log_le {P : Parameters} (D : Data P) (T : Finset ℕ)
    (hT : ∀ p ∈ T, p.Prime) :
    ∑ p ∈ T, (defectBound D p : ℝ) * log p ≤ D.localDefectLogSum := by
  simpa only [Data.localDefectLogSum, defectBound, NNReal.coe_add, NNReal.coe_mul,
    NNReal.coe_div, NNReal.coe_pow, NNReal.coe_natCast, NNReal.coe_ofNat, crystallineLoss] using
    sum_mul_log_le_of_weighted_add T
      (ProductFormula.sum_padicValNat_mul_log_le T hT (a := D.M) le_rfl)
      (ProductFormula.sum_padicValNat_mul_log_le T hT (a := crystallineLossInteger D.halfGap D.natB) le_rfl)
      (c := tameDefectCoefficient D) (d := 3 * 10 ^ 5 * ((D.m : ℝ) / D.k))
      (by positivity) (by positivity)

/-- The weighted local-defect allowance includes the factor `4 f` for the local degrees. -/
private lemma sum_localDefectBound_mul_log_le_explicit {P : Parameters} (D : Data P)
    (T : Finset ℕ) (hT : ∀ p ∈ T, p.Prime) :
    ∑ p ∈ T, (localDefectBound D p : ℝ) * log p ≤ 4 * D.f * D.localDefectLogSum := by
  calc
    _ = 4 * D.f * (∑ p ∈ T, (defectBound D p : ℝ) * log p) := by
      simp [localDefectBound, mul_sum, mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_left (sum_defectBound_mul_log_le D T hT) (by positivity)

/-- The former common budget uses `b log M` for the level and the logarithm of the
crystalline-loss integer. -/
private lemma log_level_and_crystallineLossInteger_le {P : Parameters} (D : Data P) :
    (D.natB : ℝ) * log D.M + log (crystallineLossInteger D.halfGap D.natB) ≤
      27 * D.b * D.logB := by
  let h := D.halfGap
  let b := D.natB
  let K : ℕ := (2 * b).factorial * ((b + 30 * h ^ 3) ^ (60 * h ^ 3)) ^ h ^ 3
  have h_prod_pos : 0 < ∏ k ∈ Finset.Ioc (b - 30 * h ^ 3) (b + 30 * h ^ 3), k :=
    Finset.prod_pos fun k hk ↦ (Nat.zero_le _).trans_lt (Finset.mem_Ioc.mp hk).1
  have h_loss_pos : 0 < crystallineLossInteger h b := by
    unfold crystallineLossInteger
    exact Nat.mul_pos (Nat.factorial_pos _) (pow_pos h_prod_pos _)
  have h_loss : crystallineLossInteger h b ≤ K :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (prod_Ioc_natB_le_pow D) _)
  calc
    _ ≤ D.natB * log D.M + log K := by
      exact add_le_add_right (log_le_log (Nat.cast_pos.mpr h_loss_pos) (Nat.cast_le.mpr h_loss)) _
    _ ≤ 27 * D.b * D.logB := ?_
  dsimp only [K, h, b]
  have h_two : (2 : ℝ) ≤ D.b := D.le_of_hasLogBound
  have h_b : 0 < D.b := exp_pos _
  have h_natB : 0 < D.natB := Nat.cast_pos.1 (D.cast_natB.symm ▸ h_b)
  have h_logb : log D.b = D.logB := Real.log_exp _
  have h_log_nonneg : 0 ≤ D.logB := by
    rw [← h_logb]
    exact log_nonneg (by linarith)
  have h_width : (30 : ℝ) * D.halfGap ^ 3 ≤ D.b := D.le_of_hasLogBound
  have h_window : (D.natB : ℝ) + 30 * D.halfGap ^ 3 ≤ 2 * D.b := by
    rw [D.cast_natB]
    linarith
  have h_count : (120 : ℝ) * D.halfGap ^ 6 ≤ D.b := D.le_of_hasLogBound
  have h_log_two : log (2 * D.b) ≤ 2 * D.logB := by
    rw [log_mul (by norm_num) h_b.ne', h_logb]
    linarith [(log_le_log (by norm_num) h_two).trans_eq h_logb]
  have h_M : log D.M ≤ 22 * D.logB := by
    have hm : 0 < (D.M : ℝ) := (pow_pos h_b 20).trans_le D.M_mem_Icc.1
    simpa only [log_pow, h_logb, Nat.cast_ofNat] using log_le_log hm D.M_mem_Icc.2
  have h_fact : log ((2 * D.natB).factorial : ℕ) ≤ 4 * D.b * D.logB := by
    have hfac := log_le_log (Nat.cast_pos.2 (Nat.factorial_pos (2 * D.natB)))
      (Nat.cast_le.2 (Nat.factorial_le_pow (2 * D.natB)) : (_ : ℝ) ≤ _)
    push_cast at hfac
    rw [log_pow] at hfac
    push_cast at hfac
    rw [D.cast_natB] at hfac
    have h_mul := mul_le_mul_of_nonneg_left h_log_two (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) h_b.le)
    exact hfac.trans (by linarith only [h_mul])
  have h_prod : log ((((D.natB + 30 * D.halfGap ^ 3) ^ (60 * D.halfGap ^ 3)) ^
      D.halfGap ^ 3 : ℕ) : ℝ) ≤ D.b * D.logB := by
    have h_log := (log_le_log (by positivity) h_window).trans h_log_two
    push_cast
    rw [log_pow, log_pow]
    push_cast
    calc
      _ ≤ (D.halfGap : ℝ) ^ 3 * (60 * D.halfGap ^ 3 * (2 * D.logB)) := by gcongr
      _ = (120 * D.halfGap ^ 6) * D.logB := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h_count h_log_nonneg
  rw [Nat.cast_mul, log_mul (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _))
    (Nat.cast_ne_zero.2 (by positivity)), D.cast_natB]
  nlinarith [mul_le_mul_of_nonneg_left h_M h_b.le]

/-- Compare the exact local loss sum with the numerical allowance used by the global budget. -/
private lemma log_defectProduct_le {P : Parameters} (D : Data P) :
    D.localDefectLogSum ≤ 10 ^ 6 * ((D.m : ℝ) / D.k) * (27 * D.b * D.logB) := by
  have ht : (0 : ℝ) < D.t := Nat.cast_pos.2 D.t_odd.pos
  have h_exponent :
      2 * (PadicHodge.Lift.tameCupExponent D.r ((D.r + D.t) * D.r)
        (D.halfGap ^ 2 + 1) (4 * D.t) : ℝ) ≤ 10 ^ 6 * ((D.m : ℝ) / D.k) * D.natB / D.t := by
    push_cast [PadicHodge.Lift.tameCupExponent]
    exact D.le_of_hasLogBound
  have h_tame : (tameDefectCoefficient D : ℝ) ≤ 10 ^ 6 * ((D.m : ℝ) / D.k) * D.natB := by
    rw [tameDefectCoefficient]
    push_cast
    rw [mul_comm (D.t : ℝ)]
    exact (le_div_iff₀ ht).1 h_exponent
  calc
    _ ≤ (10 ^ 6 * ((D.m : ℝ) / D.k) * D.natB) * log D.M +
        (10 ^ 6 * ((D.m : ℝ) / D.k)) * log (crystallineLossInteger D.halfGap D.natB) := by
      unfold Data.localDefectLogSum
      have h_level := log_natCast_nonneg D.M
      have h_crystalline := log_natCast_nonneg (crystallineLossInteger D.halfGap D.natB)
      gcongr
      norm_num
    _ = (10 ^ 6 * ((D.m : ℝ) / D.k)) *
        (D.natB * log D.M + log (crystallineLossInteger D.halfGap D.natB)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (log_level_and_crystallineLossInteger_le D) (by positivity)

/-- The odd-class bound has logarithm at most `4 (N + t + 3)²⁷ log 2 + log h_E`. -/
private lemma log_oddClassLengthBoundingInteger_le {P : Parameters} (D : Data P) :
    log (oddClassLengthBoundingInteger D) ≤ D.oddClassLogBound :=
  calc
    _ ≤ log (2 ^ (4 * (D.cyclotomicConductor + D.t + 3) ^ 27) * NumberField.classNumber D.E : ℕ) := by
      rw [← log_of_nat_eq_posLog, ← log_of_nat_eq_posLog]
      exact posLog_le_posLog (by linarith [Nat.cast_nonneg (α := ℝ) (oddClassLengthBoundingInteger D)])
        (Nat.cast_le.2 (oddClassLengthBoundingInteger_le D))
    _ = D.oddClassLogBound := by
      unfold Data.oddClassLogBound
      push_cast
      rw [log_mul (by positivity) (mod_cast NumberField.classNumber_ne_zero D.E), log_pow]
      push_cast
      ring

/-- The sum of the logarithmic inverse-ratio bounds over any finite set of primes. -/
lemma New.Data.sum_regularRatioLogBound_le {P : Parameters} (D : Data P) (T : Finset ℕ)
    (hT : ∀ p ∈ T, p.Prime) : ∑ p ∈ T, D.regularRatioLogBound p ≤ D.regularRatioLogSumBound := by
  let v₀ (p : ℕ) : ℝ := padicValNat p (D.levelPrime 0 - 1)
  let v₁ (p : ℕ) : ℝ := padicValNat p (D.levelPrime 1 - 1)
  have h_val (p : ℕ) :
      (padicValNat p (D.levelPrime (offPrimeLevelIndex D p) - 1) : ℝ) ≤ v₀ p + v₁ p := by
    generalize offPrimeLevelIndex D p = i
    fin_cases i
    · exact le_add_of_nonneg_right (by unfold v₁; positivity)
    · exact le_add_of_nonneg_left (by unfold v₀; positivity)
  have h_pair : ∑ p ∈ T, (v₀ p + v₁ p) * log p ≤
      log (D.levelPrime 0 - 1 : ℕ) + log (D.levelPrime 1 - 1 : ℕ) := by
    simpa only [v₀, v₁, one_mul] using sum_mul_log_le_of_weighted_add T
      (ProductFormula.sum_padicValNat_mul_log_le T hT (a := D.levelPrime 0 - 1) le_rfl)
      (ProductFormula.sum_padicValNat_mul_log_le T hT (a := D.levelPrime 1 - 1) le_rfl)
      (c := 1) (d := 1) zero_le_one zero_le_one
  calc
    _ ≤ ∑ p ∈ T, (4 * (v₀ p + v₁ p) + (1 / 2 : ℝ) ^ p) * log p := by
      refine sum_le_sum fun p hp ↦ ?_
      have h_log : 0 ≤ log (p : ℝ) := log_nonneg (Nat.one_le_cast.2 (hT p hp).pos)
      unfold Data.regularRatioLogBound
      push_cast [inverseRatioValuationBound, twistRamificationAllowance]
      gcongr
      exact h_val p
    _ ≤ D.regularRatioLogSumBound := by
      simpa only [Data.regularRatioLogSumBound, one_mul] using
        sum_mul_log_le_of_weighted_add T h_pair
          (sum_half_pow_mul_log_le T) (c := 4) (d := 1) (by norm_num) zero_le_one

/-- The two level-prime contributions fit within the numerical inverse-ratio budget `x₁`. -/
lemma New.Data.regularRatioLogSumBound_le_x₁ {P : Parameters} (D : Data P) :
    D.regularRatioLogSumBound ≤ D.x₁ := by
  have h_order (i : Fin 2) :
      log (D.levelPrime i - 1 : ℕ) ≤ log D.chosenGroupOrder := by
    have h_dvd : D.levelPrime i - 1 ∣ D.chosenGroupOrder := by
      simpa using levelPrime_pow_sub_one_dvd_chosenGroupOrder D (i := i) (d := 1)
        ⟨le_rfl, D.nat_le_of_hasLogBound⟩
    exact log_le_log (Nat.cast_pos.2 (Nat.sub_pos_of_lt (D.levelPrime_prime i).one_lt))
      (Nat.cast_le.2 (Nat.le_of_dvd (NeZero.pos _) h_dvd))
  have h_log : 0 ≤ log (D.chosenGroupOrder : ℝ) :=
    log_nonneg (Nat.one_le_cast.2 (Nat.one_le_iff_ne_zero.2 (NeZero.ne D.chosenGroupOrder)))
  have h_coeff : (8 : ℝ) ≤ (4 * D.f + 3) * D.r := by
    exact_mod_cast (D.nat_le_of_hasLogBound : 8 ≤ (4 * D.f + 3) * D.r)
  calc
    _ ≤ 8 * log D.chosenGroupOrder + 2 := by
      unfold Data.regularRatioLogSumBound
      linarith [h_order 0, h_order 1]
    _ ≤ (4 * D.f + 3) * D.r * log D.chosenGroupOrder + 2 := by gcongr
    _ ≤ D.x₁ := D.le_of_hasLogBound

/-- The rank-one class number satisfies `log (Nat.card (StdClasses _)) ≤ D.x ^ 30`. -/
private lemma log_card_stdClasses_le {P : Parameters} (D : Data P) :
    log (Nat.card (StdClasses (n := Unit) D.chosenLevel)) ≤ D.x ^ 30 :=
  (log_le_iff_le_exp (Nat.cast_pos.2 Nat.card_pos)).2
    (D.card_stdClasses_le_exp (D.principalLevel_le_chosenLevel (dvd_mul_right ..))
      (Fintype.card_unit.trans_le D.nat_le_of_hasLogBound))

/-- The logarithmic projection allowances sum to the bound without the rank-one class number. -/
lemma New.Data.sum_regularProjectionLogBound_le {P : Parameters} (D : Data P) (T : Finset ℕ)
    (hT : ∀ p ∈ T, p.Prime) :
    ∑ p ∈ T, D.regularProjectionLogBound p ≤ D.regularProjectionLogSumBound := by
  let a := D.projectionGroupOrderLogCoefficient
  have ha : 0 ≤ a := by
    unfold a Data.projectionGroupOrderLogCoefficient
    positivity
  have h_group := ProductFormula.sum_padicValNat_mul_log_le T hT (a := D.chosenGroupOrder) le_rfl
  have h_odd := (ProductFormula.sum_padicValNat_mul_log_le T hT (a := oddClassLengthBoundingInteger D) le_rfl).trans
    (log_oddClassLengthBoundingInteger_le D)
  calc
    _ = (∑ p ∈ T, (localDefectBound D p : ℝ) * log p) +
        a * (∑ p ∈ T, (padicValNat p D.chosenGroupOrder : ℝ) * log p) +
        D.t * (∑ p ∈ T, (padicValNat p (oddClassLengthBoundingInteger D) : ℝ) * log p) +
        (1 + 2 * D.t) * (∑ p ∈ T, (1 / 2 : ℝ) ^ p * log p) := by
      simp only [mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun p _ ↦ ?_
      push_cast [Data.regularProjectionLogBound, projectionDenominatorValuationBound, denominatorError,
        twistedSelmerLengthBound, twistRamificationAllowance,
        a, Data.projectionGroupOrderLogCoefficient]
      ring
    _ ≤ 4 * D.f * D.localDefectLogSum +
        a * log D.chosenGroupOrder + D.t * D.oddClassLogBound + (1 + 2 * D.t) * 2 := by
      grw [sum_localDefectBound_mul_log_le_explicit D T hT, h_group, h_odd, sum_half_pow_mul_log_le T]
    _ = D.regularProjectionLogSumBound := rfl

/-- The main-pair allowances add the logarithmic valuations of the rank-one class number. -/
lemma New.Data.sum_mainPairProjectionPairingLogBound_le {P : Parameters} (D : Data P) (T : Finset ℕ)
    (hT : ∀ p ∈ T, p.Prime) :
    ∑ p ∈ T, D.mainPairProjectionPairingLogBound p ≤ D.regularDenominatorLogSumBound := by
  let h₁ := Nat.card (StdClasses (n := Unit) D.chosenLevel)
  have h_classes := ProductFormula.sum_padicValNat_mul_log_le T hT (a := h₁) le_rfl
  rw [Data.regularDenominatorLogSumBound]
  simp only [Data.mainPairProjectionPairingLogBound_eq_add, sum_add_distrib]
  exact add_le_add (D.sum_regularProjectionLogBound_le T hT) h_classes

/-- The numerical denominator budget bounds the sum allowed at the main pairs. -/
lemma New.Data.regularDenominatorLogSumBound_le_projectionDenominatorLogBudget {P : Parameters} (D : Data P) :
    D.regularDenominatorLogSumBound ≤ D.projectionDenominatorLogBudget := by
  let a : ℝ := (1 + 2 * D.t) * (4 * D.f + 3) * D.r + 8 * D.f * D.t + 3 +
    (4 * D.t + 1) * D.halfGap ^ 22 + D.halfGap
  have h_log : 0 ≤ log (D.chosenGroupOrder : ℝ) :=
    log_nonneg (Nat.one_le_cast.2 (Nat.one_le_iff_ne_zero.2 (NeZero.ne D.chosenGroupOrder)))
  have h_a : D.projectionGroupOrderLogCoefficient ≤ a := by
    unfold Data.projectionGroupOrderLogCoefficient a
    have h_t : (0 : ℝ) ≤ D.t := by positivity
    have h_base : (0 : ℝ) ≤ (4 * D.f + 3) * D.r := by positivity
    have h_factor : (1 : ℝ) ≤ 1 + 2 * D.t := by linarith
    nlinarith only [mul_le_mul_of_nonneg_right h_factor h_base]
  calc
    _ ≤ 4 * D.f * (10 ^ 6 * ((D.m : ℝ) / D.k) * (27 * D.b * D.logB)) +
        a * log D.chosenGroupOrder +
        D.t * (4 * (D.cyclotomicConductor + D.t + 3) ^ 27 * log 2 + D.x ^ 30) +
        (1 + 2 * D.t) * 2 + D.x ^ 30 := by
      unfold Data.regularDenominatorLogSumBound Data.regularProjectionLogSumBound Data.oddClassLogBound
      grw [log_defectProduct_le D, h_a, D.log_classNumber_le, log_card_stdClasses_le D]
    _ = 4 * 10 ^ 6 * 27 * (D.f * ((D.m : ℝ) / D.k) * D.b * D.logB) +
        a * log D.chosenGroupOrder +
        D.t * (4 * (D.cyclotomicConductor + D.t + 3) ^ 27 * log 2 + D.x ^ 30) +
        D.x ^ 30 + (1 + 2 * D.t) * 2 := by ring
    _ ≤ D.projectionDenominatorLogBudget := by
      dsimp only [a, Data.projectionGroupOrderLogCoefficient]
      exact D.le_of_hasLogBound

/-- The numerical denominator budget also bounds the projection allowance. -/
lemma New.Data.regularProjectionLogSumBound_le_projectionDenominatorLogBudget {P : Parameters} (D : Data P) :
    D.regularProjectionLogSumBound ≤ D.projectionDenominatorLogBudget :=
  (le_add_of_nonneg_right
    (log_nonneg (Nat.one_le_cast.mpr Nat.card_pos) :
      0 ≤ log (Nat.card (StdClasses (n := Unit) D.chosenLevel)))).trans
    D.regularDenominatorLogSumBound_le_projectionDenominatorLogBudget
