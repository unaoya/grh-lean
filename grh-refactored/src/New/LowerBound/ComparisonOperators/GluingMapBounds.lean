module

public import New.ThetaLift.SingleLifts.DescentPairOfData
public import Foundations.Analysis.General.Analysis.LogEstimates
public import NumberTheory.NumberFields.Adelic.Hecke.DoubleCosetCardinality
public import AutomorphicTheory.ThetaLift.DescentPair.Gluing.ProductFormNorm
public import AutomorphicTheory.ThetaLift.DescentPair.Gluing.ProductFormIntegrality
public import New.LowerBound.ComparisonOperators.GluingMap

/-!
# Norm bounds for gluing maps

Archimedean bounds for class sums of glued product forms.
-/

open New Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section

open _root_.Exchange (CarrierIndex FlatIndex FirstFactorIndex)

noncomputable section

namespace ThetaLift.DescentPair

open AutomorphicForm.Rows Fintype Finset LevelPlaces LinearMap New.Rows NumberField Real
  SchurModule.Rows UnitaryGroups.Rows

open scoped NumberFields.HasFiniteType in
/-- The classes of the target level of a descent pair are covered by the classes of a
principal level with nonzero generator in the ideal of `O.levelModulus 2`. -/
lemma card_stdClasses_levelGroup_le_of_mem_levelModulus
    {E r n : Type} [Field E] [CMType E]
    [Fintype r] [DecidableEq r] [Fintype n] [DecidableEq n]
    (O : DescentPair E r n) {generator : RingOfIntegers E} [Fact (generator ≠ 0)]
    (hπ : generator ∈ (O.levelModulus 2).ideal) :
    Nat.card (StdClasses O.levelGroup) ≤ Nat.card (StdClasses (principalLevel n generator)) := by
  refine card_doubleCosets_le_of_le stdRatPoints (principalLevel_le_levelOf fun i ↦ ?_)
  have hw : O.placeAt i ∈ (O.levelModulus 2).places :=
    Weil.Rows.places_levelModulus.ge ⟨i, rfl⟩
  exact hw hπ

open scoped NumberFields.HasFiniteType in
/-- The classes at the level fixing the rows of the gluing matrix are covered by the
classes at a principal level with nonzero generator in the ideal of `O.levelModulus 2`. -/
lemma card_stdClasses_rowFixingLevel_le_of_mem_levelModulus
    {E r n N m a : Type} [Field E] [CMType E]
    [Fintype r] [DecidableEq r] [Fintype n] [DecidableEq n]
    [Fintype N] [DecidableEq N] [Fintype m]
    {O : DescentPair E r n} {z : r ↪ m} (V : DividedSplitting N m a O z)
    (s : Matrix a N O.chosenModulusSq.ResidueRing)
    {generator : RingOfIntegers E} [Fact (generator ≠ 0)] (hπ : generator ∈ (O.levelModulus 2).ideal) :
    Nat.card (StdClasses (rowFixingLevel O.toLevelPlaces (V.stackOverGenScalar s) V.fixedEmb)) ≤
      Nat.card (StdClasses (principalLevel N generator)) :=
  card_doubleCosets_le_of_le stdRatPoints (Modulus.principalLevel_le_levelOfSubgroup hπ)

/-- Bound a sum of glued product forms using the two class counts, the stabilizer orders,
and a uniform bound on the first factor. The second factor is controlled by the
squared norm of the entire tuple. -/
lemma normSqAt_scaledSumOfProductForms_le
    {E r n N m a I : Type} [Field E] [CMType E]
    [Fintype r] [DecidableEq r] [Fintype n] [DecidableEq n]
    [Fintype N] [DecidableEq N] [Fintype m] [DecidableEq m] [Fintype I]
    {O : DescentPair E r n} {z : r ↪ m} (V : DividedSplitting N m a O z)
    (J : I → Subgroup (Gf E N)) [∀ i, IsLevel (J i)]
    (L : I → DividedLattice O) (q : I → Gf E m) (c : ℂ)
    (y : I → Gf E N → WeylValueSpace N O.colsPlus)
    (ζ : PiLp 2 fun _ : I ↦ WeylValueSpace m O.colsMinus) (σ : ℂ ≃+* ℂ)
    {b T : ℝ} {A : ℕ}
    (h_outer : (Nat.card (StdClasses O.levelGroup) : ℝ) ≤ exp b)
    (h_inner : ∀ i, (Nat.card (StdClasses (J i)) : ℝ) ≤ exp b)
    (h_aut : ∀ g, Nat.card (classAut stdEmbFin.range O.levelGroup g) ≤ A)
    (h_y : ∀ i h, weylNormSq (σ ∘ y i h) ≤ exp T)
    (h_scale : ‖σ c‖ ^ 2 * (exp b * ((card I : ℝ) * (exp b * A)) ^ 2) ≤ exp T) :
    let F (i : I) (h : Gf E N) :=
      V.productForm (L i) (h, q i) (y i h) ∘ₗ
        PiLp.projₗ (𝕜 := ℂ) 2 (fun _ ↦ WeylValueSpace m O.colsMinus) i
    (scaledSumOfClassMaps J c F ζ).normSqAt σ ≤
      exp (2 * T) * WeylValueSpace.mappedNormSqSum σ ζ := by
  intro F
  rw [two_mul, exp_add, mul_assoc]
  set S := exp T * WeylValueSpace.mappedNormSqSum σ ζ
  have hS : 0 ≤ S := by simp [S, WeylValueSpace.mappedNormSqSum, exp_pos, Finset.sum_nonneg]
  have h_term (i : I) (h : Gf E N) (g : Gf E n) :
      weylNormSq (σ ∘ evalForm g (F i h ζ)) ≤ (A : ℝ) ^ 2 * S := by
    have h_second : weylNormSq (σ ∘ ζ i) ≤ WeylValueSpace.mappedNormSqSum σ ζ :=
      single_le_sum (fun j _ ↦ weylNormSq_nonneg (σ ∘ ζ j)) (mem_univ i)
    have h_stabilizer : Nat.card (classAut stdEmbFin.range O.levelGroup (U.block V.ε (h, q i) * (L i).point)) ≤ A :=
      h_aut _
    exact (weylNormSq_evalForm_productForm_le V (L i) (h, q i) (y i h) (ζ i) σ g).trans
      (mul_le_mul (by gcongr) (mul_le_mul (h_y i h) h_second (weylNormSq_nonneg _) (exp_pos _).le)
        (mul_nonneg (weylNormSq_nonneg _) (weylNormSq_nonneg _)) (sq_nonneg _))
  calc
    _ ≤ ‖σ c‖ ^ 2 * (Nat.card (StdClasses O.levelGroup) *
          ((card I : ℝ) * exp b) ^ 2 * ((A : ℝ) ^ 2 * S)) :=
      normSqAt_scaledSumOfClassMaps_le J c F ζ σ (mul_nonneg (sq_nonneg _) hS) h_inner h_term
    _ ≤ ‖σ c‖ ^ 2 * (exp b * ((card I : ℝ) * exp b) ^ 2 * ((A : ℝ) ^ 2 * S)) := by gcongr
    _ = (‖σ c‖ ^ 2 * (exp b * ((card I : ℝ) * (exp b * A)) ^ 2)) * S := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h_scale hS

end ThetaLift.DescentPair

namespace SchurModule

/-- The negative columns obtained by cutting the target parameter at the lift
weight have multiplicity at most one full gap. -/
lemma negativeColumnCount_targetParameterAt_le
    {k : ℕ} (hk : 0 < k) (weight halfGap t : ℕ)
    {j : ℕ} (hj : 1 ≤ j) (p : ℕ) :
    ((targetParameterAt k weight halfGap (p - 1) ⊓
      (-(liftWeightAt weight halfGap j : ℤ) - (t : ℤ) / 2)) -
      targetParameterAt k weight halfGap p - 1).toNat ≤ 2 * halfGap := by
  rw [targetParameterAt_eq k weight halfGap (p - 1), targetParameterAt_eq k weight halfGap p]
  split_ifs with h_previous h_current
  · omega
  · have h_index : p + 2 - k = 1 := by omega
    have h_lift := liftWeightAt_add_mul_gap_le weight halfGap (a := 1) (b := j) (c := 0)
      (by simpa using hj)
    rw [h_index]
    simp only [zero_mul, add_zero] at h_lift
    omega
  · omega
  · by_cases hp : p = 0
    · simp only [hp, Nat.zero_sub]
      omega
    · have h_index : p + 2 - k = (p - 1 + 2 - k) + 1 := by omega
      have h_step : liftWeightAt weight halfGap ((p - 1 + 2 - k) + 1) =
          liftWeightAt weight halfGap (p - 1 + 2 - k) + 2 * halfGap := by
        simp only [liftWeightAt, shiftedWeightAt]
        ring
      rw [h_index, h_step]
      omega

end SchurModule

namespace New.Rows
open AutomorphicForm.Rows MatrixAlgebra.Rows SchurModule.Rows ThetaLift.Rows UnitaryGroups.Rows Weil.Rows

open Finset Real ComplexConjugate Data WeilData Submodule Function.Embedding MeasureTheory

open LinearMap Fintype LevelPlaces DescentPair

variable {P : Parameters} {D : Data P} (j : D.LiftIndex)

private lemma card_stdClasses_principal_piM_sq_le_exp {n : Type} [Fintype n] [DecidableEq n]
    (hn : card n ≤ 2 * D.n D.m) :
    Nat.card (StdClasses (principalLevel n (D.piM ^ 2))) ≤ exp D.b := by
  have hK : principalLevel n ((D.M ^ 2 : ℕ) : NumberField.RingOfIntegers D.E) ≤
      principalLevel n (D.piM ^ 2) := principalLevel_le_of_dvd (by simp [← piM_mul_star])
  exact (D.card_stdClasses_le_exp_mul_log _ hn hK).trans (exp_le_exp.2 D.le_of_hasLogBound)

open scoped NumberFields.HasFiniteType in
/-- If the index type `n` has at most `2 * D.n D.m` elements, a level `K` containing
`principalLevel n (D.piM ^ 2)` has at most `exp D.b` classes. -/
lemma card_stdClasses_le_exp_of_le {n : Type} [Fintype n] [DecidableEq n] {K : Subgroup (Gf D.E n)}
    (hK : principalLevel n (D.piM ^ 2) ≤ K) (hn : card n ≤ 2 * D.n D.m) :
    Nat.card (StdClasses K) ≤ exp D.b :=
  (Nat.cast_le.2 (card_doubleCosets_le_of_le stdRatPoints hK)).trans
    (card_stdClasses_principal_piM_sq_le_exp hn)

/-- At the trivial twist the level `J_Λ` (`gluingLevel`) of a choice, whose matrix `Λ` is its
first component, contains `J (ϖ²)`. -/
lemma principalLevel_le_gluingLevel (i : (Exchange.ChoiceIndex D.RowIndex D.m j D.reducedHalfGap D.piM (D.untwistedModulus 2))) :
    principalLevel (FirstFactorIndex D.RowIndex D.m j) (D.piM ^ 2) ≤ gluingLevel j 1 i.1 := by
  -- At the trivial twist the modulus of the level unfolds to `ϖ²`.
  with_unfolding_all
    exact Modulus.principalLevel_le_levelOfSubgroup (D.ideal_untwistedModulus_eq_span.ge (by simp))

open scoped NumberFields.HasFiniteType in
/-- Count the residue matrices, classes and row selections in the gluing sum, and combine
that count with the denominator bound. Formerly
`New.Rows.M_pow_denominatorExponent_sq_mul_le_exp` did the count for the standard splitting. -/
lemma _root_.Exchange.pow_denominator_sq_mul_le_exp_of_choice_counts
    {E R : Type} [Field E] [CMType E] [Fintype R] [DecidableEq R]
    {m j t r extra halfGap M G l e k : ℕ} {b H : ℝ} {piLevel : NumberField.RingOfIntegers E}
    {modulus : Modulus E}
    (hM : (1 : ℝ) ≤ M) (hG : 0 < G) (h_exponent : l ≤ e)
    (h_ring : Nat.card modulus.ResidueRing ≤ (M ^ 2) ^ k)
    (h_flat : Nat.card (StdClasses (principalLevel (FlatIndex m) (piLevel ^ 2))) ≤ exp b)
    (h_second : Nat.card (Exchange.SecondFactorClasses R m t r piLevel) ≤ exp b)
    (h_extra : extra ≤ halfGap)
    (h_size :
      let a : ℝ := card (CarrierIndex m) * (card (FirstFactorIndex R m j) * (k * (2 * log M)))
      let c : ℝ := card (NumberField.InfinitePlace E) * (halfGap * ((2 * m : ℕ) * (card (FlatIndex m) : ℝ)))
      2 * (e * log M) + (b + 2 * (a + (b + c) + b + (b + log G))) ≤ H) :
    ((M : ℝ) ^ l) ^ 2 * (exp b *
      (Nat.card (Exchange.ChoiceIndex R m j extra piLevel modulus × Exchange.SecondFactorClasses R m t r piLevel) *
        (exp b * G)) ^ 2) ≤ exp H := by
  have h_card :
      (Nat.card (Exchange.ChoiceIndex R m j extra piLevel modulus × Exchange.SecondFactorClasses R m t r piLevel) : ℝ) ≤
        (Nat.card modulus.ResidueRing ^ card (FirstFactorIndex R m j)) ^ card (CarrierIndex m) *
          (exp b * ((card (FlatIndex m) ^ (2 * m)) ^ extra) ^ card (NumberField.InfinitePlace E)) *
          exp b := by
    nth_grw 1 [← h_flat]
    grw [← h_second]
    simp [↓Nat.card_prod, Matrix, mul_assoc]
  set a : ℝ := card (CarrierIndex m) * (card (FirstFactorIndex R m j) * (k * (2 * log M))) with ha
  set c : ℝ := card (NumberField.InfinitePlace E) *
    (halfGap * ((2 * m : ℕ) * (card (FlatIndex m) : ℝ))) with hc
  have h_rows : card (NumberField.InfinitePlace E) * (extra * ((2 * m : ℕ) * log (card (FlatIndex m)))) ≤ c := by
    grw [hc, log_le_self (Nat.cast_nonneg _), h_extra]
  have h_flat_pos : 0 < card (FlatIndex m) := Fintype.card_pos
  have h_choices :
      (Nat.card (Exchange.ChoiceIndex R m j extra piLevel modulus × Exchange.SecondFactorClasses R m t r piLevel) : ℝ) ≤
        exp (a + (b + c) + b) := by
    grw [h_card, h_ring]
    refine le_exp_of_log_le ?_
    grw [← h_rows]
    simp (disch := positivity) only [ha, log_mul, log_pow, log_exp, Nat.cast_pow, Nat.cast_ofNat,
      le_refl]
  exact (Analysis.natCast_pow_sq_mul_exp_mul_sq_le_exp hM hG h_exponent h_choices).trans
    (exp_le_exp.2 h_size)

/-- At the trivial twist `1`, every place `placeAt i` of the level of `V_j` (the places of
`descentPair 1 j`) contains `piM ^ 2`. -/
lemma piM_sq_mem_placeAt_descentPair_one
    (i : (D.descentPair (1 : (ClassField.Twist D.E (D.M * D.N))) j).ChosenIndex ⊕ (D.descentPair (1 : (ClassField.Twist D.E (D.M * D.N))) j).TwistIndex) :
    D.piM ^ 2 ∈ ((D.descentPair (1 : (ClassField.Twist D.E (D.M * D.N))) j).placeAt i).asIdeal := by
  obtain ⟨w, -, h_mem, -⟩ | i := i
  · exact Ideal.pow_mem_of_mem _ h_mem 2 two_pos
  · exact nomatch i

/-- A uniform bound on the Gram norm of each summand bounds the sum by the number of terms
times that bound. -/
lemma _root_.New.sqrt_weylNormSq_sum_le_card_nsmul
    {T n : Type} [Fintype T] [DecidableEq T] [Fintype n] [DecidableEq n]
    {κ : T → ℕ → ℕ} (σ : ℂ ≃+* ℂ) {α : Type*} (s : Finset α)
    (f : α → WeylIndex n κ → ℂ) {C : ℝ}
    (h : ∀ a ∈ s, √(weylNormSq (σ ∘ f a)) ≤ C) :
    √(weylNormSq (σ ∘ ∑ a ∈ s, f a)) ≤ s.card • C :=
  (sqrt_weylNormSq_sum_le σ s f).trans (sum_le_card_nsmul s _ C h)

/-! ## Standard data -/

/-- The bound `(M ^ l₁)² · exp b · (n · exp b · G)² ≤ exp (f m b log² b)`. Here `M = D.M` is the
principal level, `l₁ = DividedSplitting.denominatorExponent` the exponent of `M` in the denominator
for the splitting `V_j = V″ ⊕ V°`, `exp b` bounds the numbers of classes of `U(V_j)` and `U(V″)`,
`n` the number of pairs of a choice and a class of `U(V°)`, `G = D.chosenGroupOrder` the bound on
the orders of the stabilisers, `f = D.f` the number of infinite places, `m = D.m` the number of
lifts and `b = D.b` the weight at the `b`-places, with `log b = D.logB`. -/
lemma M_pow_denominatorExponent_sq_mul_le_exp :
    (D.M ^ (splittingV j 1).denominatorExponent) ^ 2 * (exp D.b *
      (card ((Exchange.ChoiceIndex D.RowIndex D.m j D.reducedHalfGap D.piM (D.untwistedModulus 2)) × (Exchange.SecondFactorClasses D.RowIndex D.m D.t D.r D.piM)) * (exp D.b * D.chosenGroupOrder)) ^ 2) ≤
      exp (D.f * D.m * D.b * D.logB ^ 2) := by
  set L : ℕ := card D.Φ * (D.t * (D.t * D.gap)) with hL
  have h_det (τ : NumberField.InfinitePlace D.E) :
      ∑ i ∈ range (card (FirstFactorIndex D.RowIndex D.m j)), (untwistedDescentPair j).colsPlus τ i ≤
        D.natB + D.offWeight + D.gap + D.m * D.gap :=
    (card_detIndex_eq_sum j τ) ▸ card_detIndex_le j τ
  set e : ℕ := card D.Φ * (3 * D.m * (D.natB + D.offWeight + D.gap + D.m * D.gap)) + L with he
  have h_minus (τ : NumberField.InfinitePlace D.E) :
      ∑ i ∈ range (card (Exchange.SecondFactorIndex D.RowIndex D.m D.t D.r)), (untwistedDescentPair j).colsMinus τ i ≤
        card (Exchange.SecondFactorIndex D.RowIndex D.m D.t D.r) * D.gap := by
    simpa only [Finset.card_range, smul_eq_mul] using
      (sum_le_card_nsmul (range (card (Exchange.SecondFactorIndex D.RowIndex D.m D.t D.r))) ((untwistedDescentPair j).colsMinus τ) D.gap
        (fun i _ ↦ SchurModule.negativeColumnCount_targetParameterAt_le D.k_pos
          (D.weight τ) D.halfGap D.t j.property.1 (D.r - i)))
  have h_second : card (Exchange.SecondFactorIndex D.RowIndex D.m D.t D.r) ≤ D.t :=
    Exchange.card_secondFactorIndex_le D.card_rowIndex.le (by
      rw [D.card_rowIndex, D.t_eq_five_mul_r]
      omega)
  have h_exponent : (splittingV j 1).denominatorExponent ≤ e := by
    refine (ThetaLift.DescentPair.denominatorExponent_le_of_column_counts (splittingV j 1) h_det h_minus).trans ?_
    grw [h_second]
    simp [he, hL, mul_add, ← Nat.succ_mul]
  have h_ring : Nat.card (D.untwistedModulus 2).ResidueRing ≤
      (D.M ^ 2) ^ (2 * Core.numInfPlaces (P.E D.towerExp)) :=
    Modulus.card_residueRing_le (D.ideal_untwistedModulus_eq_span.ge
      (by simp [← piM_mul_star, Ideal.mem_span_singleton])) (NeZero.pos _)
  have h_flat : Nat.card (StdClasses (principalLevel (FlatIndex D.m) (D.piM ^ 2))) ≤ exp D.b :=
    card_stdClasses_principal_piM_sq_le_exp (by
      grind [Fintype.card_fin, (D.nat_le_of_hasLogBound : 6 * D.r ≤ D.n D.m), (D.nat_lt_of_hasLogBound : 100 * D.m + 9 < D.k), D.r_add_one])
  have h_second :
      Nat.card (StdClasses (principalLevel (Exchange.SecondFactorIndex D.RowIndex D.m D.t D.r) (D.piM ^ 2))) ≤ exp D.b :=
    card_stdClasses_principal_piM_sq_le_exp (by
      grind [(D.nat_le_of_hasLogBound : 6 * D.r ≤ D.n D.m), D.t_eq_five_mul_r])
  rw [← Nat.card_eq_fintype_card]
  refine Exchange.pow_denominator_sq_mul_le_exp_of_choice_counts
    (halfGap := D.halfGap) (k := 2 * Core.numInfPlaces (P.E D.towerExp))
    (mod_cast NeZero.one_le) (NeZero.pos _) h_exponent h_ring h_flat h_second (Nat.sub_le ..) ?_
  simpa [he, hL, D.t_eq_five_mul_r, Exchange.card_firstFactorIndex (R := D.RowIndex) j.2.2,
    D.card_rowIndex, add_assoc] using D.le_of_hasLogBound

end New.Rows

end
