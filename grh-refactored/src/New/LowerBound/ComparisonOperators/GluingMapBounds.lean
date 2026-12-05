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

The logarithmic scale bound uses the following notation.

| Symbol | Meaning |
| --- | --- |
| `m`, `j` | Chain length and stage |
| `extra` | Number of extra rows selected at each infinite place |
| `M`, `e` | Denominator base and upper bound for its exponent |
| `k` | Exponent in the residue ring bound `(M ^ 2) ^ k` |
| `b`, `G` | Logarithmic class count bound and stabilizer order bound |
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

/-- The squared norm of a scaled sum of glued product forms is at most
`exp (S + T) * mappedNormSqSum σ ζ`, with logarithmic bounds `S` for the squared
gluing scale and `T` for the first-factor squared norm. -/
lemma normSqAt_scaledSumOfProductForms_le
    {E r n N m a I : Type} [Field E] [CMType E]
    [Fintype r] [DecidableEq r] [Fintype n] [DecidableEq n]
    [Fintype N] [DecidableEq N] [Fintype m] [DecidableEq m] [Fintype I]
    {O : DescentPair E r n} {z : r ↪ m} (V : DividedSplitting N m a O z)
    (J : I → Subgroup (Gf E N)) [∀ i, IsLevel (J i)]
    (L : I → DividedLattice O) (q : I → Gf E m) (c : ℂ)
    (y : I → Gf E N → WeylValueSpace N O.colsPlus)
    (ζ : PiLp 2 fun _ : I ↦ WeylValueSpace m O.colsMinus) (σ : ℂ ≃+* ℂ)
    {b S T : ℝ} {A : ℕ}
    (h_outer : (Nat.card (StdClasses O.levelGroup) : ℝ) ≤ exp b)
    (h_inner : ∀ i, (Nat.card (StdClasses (J i)) : ℝ) ≤ exp b)
    (h_aut : ∀ g, Nat.card (classAut stdEmbFin.range O.levelGroup g) ≤ A)
    (h_y : ∀ i h, weylNormSq (σ ∘ y i h) ≤ exp T)
    (h_scale : ‖σ c‖ ^ 2 * (exp b * ((card I : ℝ) * (exp b * A)) ^ 2) ≤ exp S) :
    let F (i : I) (h : Gf E N) :=
      V.productForm (L i) (h, q i) (y i h) ∘ₗ
        PiLp.projₗ (𝕜 := ℂ) 2 (fun _ ↦ WeylValueSpace m O.colsMinus) i
    (scaledSumOfClassMaps J c F ζ).normSqAt σ ≤
      exp (S + T) * WeylValueSpace.mappedNormSqSum σ ζ := by
  intro F
  rw [exp_add, mul_assoc]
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

namespace Exchange

open Fintype NumberField Real

/-- The logarithmic bound `2 * e * log M + (b + 2 * (a + (b + c) + b + (b + log G)))`
for the squared gluing scale. Here `a` counts residue matrices, `c` counts row selections,
`b` bounds the class counts on a logarithmic scale, and `G` bounds stabilizer orders. -/
def gluingScaleLogBound (E R : Type) [Field E] [CMType E] [Fintype R]
    (m j extra M G e k : ℕ) (b : ℝ) : ℝ :=
  let a : ℝ := card (CarrierIndex m) * (card (FirstFactorIndex R m j) * (k * (2 * log M)))
  let c : ℝ := card (InfinitePlace E) * (extra * ((2 * m : ℕ) * log (card (FlatIndex m))))
  2 * (e * log M) + (b + 2 * (a + (b + c) + b + (b + log G)))

end Exchange

namespace New.Rows

open AutomorphicForm.Rows Finset Fintype Real NumberField

open scoped NumberFields.HasFiniteType in
/-- The squared gluing scale is at most `exp (gluingScaleLogBound E R m j extra M G e k b)`.
The two class factors are bounded by `exp b`, the residue ring has cardinality at most
`(M ^ 2) ^ k`, and `e` bounds the denominator exponent. -/
lemma _root_.Exchange.pow_denominator_sq_mul_le_exp_of_choice_counts
    {E R : Type} [Field E] [CMType E] [Fintype R] [DecidableEq R]
    {m j t r extra M G l e k : ℕ} {b : ℝ} {piLevel : NumberField.RingOfIntegers E}
    {modulus : Modulus E}
    (hM : (1 : ℝ) ≤ M) (hG : 0 < G) (h_exponent : l ≤ e)
    (h_ring : Nat.card modulus.ResidueRing ≤ (M ^ 2) ^ k)
    (h_flat : Nat.card (StdClasses (principalLevel (FlatIndex m) (piLevel ^ 2))) ≤ exp b)
    (h_second : Nat.card (Exchange.SecondFactorClasses R m t r piLevel) ≤ exp b) :
    ((M : ℝ) ^ l) ^ 2 * (exp b *
      (Nat.card (Exchange.ChoiceIndex R m j extra piLevel modulus ×
        Exchange.SecondFactorClasses R m t r piLevel) * (exp b * G)) ^ 2) ≤
      exp (Exchange.gluingScaleLogBound E R m j extra M G e k b) := by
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
    (extra * ((2 * m : ℕ) * log (card (FlatIndex m)))) with hc
  have h_flat_pos : 0 < card (FlatIndex m) := Fintype.card_pos
  have h_choices :
      (Nat.card (Exchange.ChoiceIndex R m j extra piLevel modulus × Exchange.SecondFactorClasses R m t r piLevel) : ℝ) ≤
        exp (a + (b + c) + b) := by
    grw [h_card, h_ring]
    refine le_exp_of_log_le ?_
    simp (disch := positivity) only [ha, hc, log_mul, log_pow, log_exp,
      Nat.cast_pow, Nat.cast_ofNat]
    ring_nf
    exact le_rfl
  exact Analysis.natCast_pow_sq_mul_exp_mul_sq_le_exp hM hG h_exponent h_choices

open scoped NumberFields.HasFiniteType in
open NumberField in
/-- The column counts bound the denominator, giving the squared gluing scale bound
`exp (gluingScaleLogBound E R m j extra M G e k b)`.
Here `e` is obtained from the first- and second-factor column bounds, and `k` from the
absolute norm of `(M²)` when `M²` lies in the modulus ideal. -/
lemma _root_.Exchange.pow_denominatorExponent_sq_mul_le_exp_of_column_bounds
    {E R n : Type} [Field E] [CMType E] [Fintype R] [DecidableEq R]
    [Fintype n] [DecidableEq n]
    {m j t r extra M G Cplus gap : ℕ} {b : ℝ}
    {O : DescentPair E R n} {z : R ↪ Exchange.SecondFactorIndex R m t r}
    (V : DividedSplitting (FirstFactorIndex R m j) (Exchange.SecondFactorIndex R m t r)
      (CarrierIndex m) O z)
    {piLevel : RingOfIntegers E} {modulus : Modulus E}
    (hM : (1 : ℝ) ≤ M) (hG : 0 < G)
    (h_modulus : ((M ^ 2 : ℕ) : RingOfIntegers E) ∈ modulus.ideal)
    (h_plus : ∀ τ, ∑ i ∈ range (card (FirstFactorIndex R m j)), O.colsPlus τ i ≤ Cplus)
    (h_minus : ∀ τ i, O.colsMinus τ i ≤ gap)
    (h_rank : card (Exchange.SecondFactorIndex R m t r) ≤ t)
    (h_flat : Nat.card (StdClasses (principalLevel (FlatIndex m) (piLevel ^ 2))) ≤ exp b)
    (h_second : Nat.card (Exchange.SecondFactorClasses R m t r piLevel) ≤ exp b) :
    let e := card (InfinitePlace E) * (3 * m * Cplus + t * (t * gap))
    ((M : ℝ) ^ V.denominatorExponent) ^ 2 * (exp b *
      (Nat.card (Exchange.ChoiceIndex R m j extra piLevel modulus ×
        Exchange.SecondFactorClasses R m t r piLevel) * (exp b * G)) ^ 2) ≤
      exp (Exchange.gluingScaleLogBound E R m j extra M G e (2 * Core.numInfPlaces E) b) := by
  intro e
  have h_columns (τ : InfinitePlace E) :
      ∑ i ∈ range (card (Exchange.SecondFactorIndex R m t r)), O.colsMinus τ i ≤
        card (Exchange.SecondFactorIndex R m t r) * gap := by
    simpa only [Finset.card_range, smul_eq_mul] using sum_le_card_nsmul
      (range (card (Exchange.SecondFactorIndex R m t r))) (O.colsMinus τ) gap
      (fun i _ ↦ h_minus τ i)
  have h_exponent : V.denominatorExponent ≤ card (InfinitePlace E) *
      (3 * m * Cplus + t * (t * gap)) := by
    refine (ThetaLift.DescentPair.denominatorExponent_le_of_column_counts V h_plus h_columns).trans ?_
    grw [h_rank]
    simp [Exchange.CarrierIndex, mul_add, ← Nat.succ_mul]
  have h_ring : Nat.card modulus.ResidueRing ≤ (M ^ 2) ^ (2 * Core.numInfPlaces E) := by
    have h_pos : 0 < M := Nat.one_le_cast.1 hM
    have h_dvd : Ideal.absNorm modulus.ideal ∣
        Ideal.absNorm (Ideal.span {((M ^ 2 : ℕ) : RingOfIntegers E)}) :=
      map_dvd Ideal.absNorm (Ideal.dvd_span_singleton.2 h_modulus)
    rw [Ideal.absNorm_span_natCast, RingOfIntegers.rank, finrank_eq_two_mul_card_infinitePlace] at h_dvd
    exact Nat.le_of_dvd (by positivity) h_dvd
  exact Exchange.pow_denominator_sq_mul_le_exp_of_choice_counts
    (R := R) (m := m) (j := j) (t := t) (r := r) (modulus := modulus)
    (k := 2 * Core.numInfPlaces E) hM hG h_exponent h_ring
    h_flat h_second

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

end New.Rows

end
