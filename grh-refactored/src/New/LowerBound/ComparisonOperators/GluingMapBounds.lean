module

public import New.ThetaLift.SingleLifts.DescentPairOfData
public import New.LowerBound.ComparisonOperators.GluingMap

/-!
# Integrality and norm bounds for gluing maps

The integral and archimedean bounds for the gluing map and its product forms.
-/

open New Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section

noncomputable section

namespace New.Rows
open AutomorphicForm.Rows MatrixAlgebra.Rows SchurModule.Rows ThetaLift.Rows UnitaryGroups.Rows Weil.Rows

open Finset Real ComplexConjugate Data WeilData Submodule Function.Embedding MeasureTheory

open LinearMap Fintype LevelPlaces DescentPair

variable {P : Parameters} {D : Data P} (j : D.LiftIndex)

variable (ϑ : D.Twist)
variable (L : GluingLattices j)
variable (hL : ∀ s, (splittingV j 1).IsGlued s (L s))

/-! ### Integrality and size of the gluing map -/

include hL in
/-- The gluing map `glue j ϑ L`, from tuples of forms on `V°` to forms on `V_j`, keeps integrality.
Let `p` be a prime coprime to `ϑ.1.normQ`, the product of the norms of the places in the set Q of
the twist `ϑ`. Let `φ` be an embedding of `ℂ` in `ℂ_p` (`PadicPlace p`). If all values of the tuple
`ζ` are integral at `φ`, so are all values of `glue j ϑ L ζ`. -/
lemma glue_mem_integralForm (bases : D.ShortRowBases)
    (h_bases : bases.IsShort) {p : ℕ} [Fact p.Prime] (φ : PadicPlace p)
    (hp : p.Coprime ϑ.1.normQ) {ζ : FormTuple j} (hζ : IsIntegralFormTuple φ ζ) :
    glue (bases := bases) j ϑ L ζ ∈ LevelForm.IntegralForm φ := by
  -- All stabilisers are trivial, so `glue ζ` is `M ^ l₁` times a plain sum of forms supported on
  -- one class, and it is enough to bound the gauge of each term.
  simp_rw [glue_apply, classSum, finsum_eq_sum_of_fintype, smul_sum]
  refine sum_mem fun b _ ↦ sum_mem fun h _ g ↦ ?_
  simp only [classAut_gluingLevel_eq_bot j ϑ b.1.1, Subgroup.card_bot, Nat.cast_one, inv_one,
    one_smul]
  have h_M_mem : ↑D.M ∈ ((D.descentPair ϑ j).levelModulus 1 false).ideal :=
    D.ideal_untwistedModulus_eq_span.ge (by simp [← piM_mul_star, Ideal.mul_mem_right])
  -- The gauge of such a form is at most that of its vector `φ″ (h) · ζ (h°)`, and this is at most
  -- `‖M‖⁻¹ ^ l₁` times the gauges of the two integral factors. Default transparency is needed to
  -- recognise that product vector inside the form.
  grw (transparency := default) [weylGauge_smul, weylGauge_deltaForm_le isOfFinOrder_level_char,
    (splittingV j ϑ).weylGauge_cartanProduct_le h_M_mem (isGlued_glueLattice j ϑ hL b.1),
    weylGauge_firstFactor_le_one (bases := bases) (h_bases := h_bases) j ϑ _ _ p hp, hζ b]
  · simp [mul_inv_le_one]
  · simp [weylGauge]

/-- For the untwisted descent pair `untwistedDescentPair j`, at each infinite place `τ` and height
`i`, the number `colsMinus τ i` of columns of the diagram `μ⁻` is at most `D.gap`. -/
lemma colsMinus_le (τ : NumberField.InfinitePlace D.E) (i : ℕ) :
    (untwistedDescentPair j).colsMinus τ i ≤ D.gap := by
      grind [add_mul, descentPair, targetParameter_eq]

/-- The diagram `μ⁻` has few boxes: at each place it has at most `D.gap` columns of each height, and
the heights are below the rank of `V°`, which is at most `t`. -/
lemma sum_mul_colsMinus_le :
    ∑ τ : D.Φ, ∑ i ∈ range (card D.SecondFactorIndex), i * (untwistedDescentPair j).colsMinus τ i ≤
      card D.Φ * (D.t * (D.t * D.gap)) := by
  have h_rank : card D.SecondFactorIndex ≤ D.t := card_secondFactorIndex_le D
  have h_term (τ : NumberField.InfinitePlace D.E) (i : ℕ)
    (hi : i ∈ range (card D.SecondFactorIndex)) :
      i * (untwistedDescentPair j).colsMinus τ i ≤ D.t * D.gap :=
    Nat.mul_le_mul ((mem_range_le hi).trans h_rank) (colsMinus_le j τ i)
  grw [sum_le_sum fun τ _ ↦ sum_le_card_nsmul _ _ _ (h_term τ), h_rank]
  simp

/-- The number of column fillings of `μ⁻` times the square of its hook number contributes at
most `f m b (log b)² / 4` to the logarithm of the comparison operator's frame bound. -/
lemma card_columnFilling_mul_hookNumberMinus_sq_le :
    (Nat.card (ColumnFilling (fun _ : NumberField.InfinitePlace D.E ↦ D.SecondFactorIndex)
      (untwistedDescentPair j).colsMinus) : ℝ) * (hookNumberMinus j : ℝ) ^ 2 ≤
        exp (D.f * D.m * D.b * D.logB ^ 2 / 4) := by
  set L : ℕ := card D.Φ * (D.t * (D.t * D.gap)) with hL
  have h_hook : hookNumberMinus j ≤ ((L : ℤ) ^ L) ^ 3 := hookNumber_le (sum_mul_colsMinus_le j)
  have h_hook_exp : (hookNumberMinus j : ℝ) ≤ exp (3 * (L * L)) := calc
    _ ≤ ((L : ℝ) ^ L) ^ 3 := mod_cast h_hook
    _ ≤ _ := by
      refine le_exp_of_log_le ?_
      grw [log_pow, log_pow, log_le_self (Nat.cast_nonneg L), Nat.cast_ofNat]
  have h_card : Nat.card (ColumnFilling (fun _ ↦ D.SecondFactorIndex)
      (untwistedDescentPair j).colsMinus) ≤ (D.t + 1) ^ L :=
    GL.card_columnFilling_le (by omega)
      (fun _ ↦ (card_secondFactorIndex_le D).trans D.t.le_succ) (sum_mul_colsMinus_le j)
  have h_card_exp : (Nat.card (ColumnFilling (fun _ ↦ D.SecondFactorIndex)
      (untwistedDescentPair j).colsMinus) : ℝ) ≤ exp (L * ((D.t : ℝ) + 1)) := by
    grw [h_card]
    refine le_exp_of_log_le ?_
    grw [Nat.cast_pow, log_pow, log_le_self (Nat.cast_nonneg _), Nat.cast_add, Nat.cast_one]
  have h_hook_pos : (0 : ℝ) < hookNumberMinus j := Int.cast_pos.2 hookNumber_pos
  have h_budget : (L : ℝ) * (D.t + 1) + 6 * (L * L) ≤ D.f * D.m * D.b * D.logB ^ 2 / 4 := by
    simpa [hL] using D.le_of_hasLogBound
  calc
    _ ≤ exp (L * ((D.t : ℝ) + 1)) * exp (3 * (L * L)) ^ 2 := by
      gcongr
    _ = exp (L * ((D.t : ℝ) + 1) + 6 * (L * L)) := by
      rw [← exp_nat_mul, ← exp_add]
      congr 1
      ring
    _ ≤ _ := exp_le_exp.2 h_budget

variable {j} in
/-- If the index type `n` has at most `2 * D.n D.m` elements, a level `K` that contains `J (ϖ²)`
(`principalLevel n (D.piM ^ 2)`) has at most `exp D.b` classes (`StdClasses K`). -/
lemma card_stdClasses_le_exp_of_le {n : Type} [Fintype n] [DecidableEq n] {K : Subgroup (Gf D.E n)}
    (hK : principalLevel n (D.piM ^ 2) ≤ K) (hn : card n ≤ 2 * D.n D.m) :
    Nat.card (StdClasses K) ≤ exp D.b := by
  have hK' : principalLevel n ((D.M ^ 2 : ℕ) : NumberField.RingOfIntegers D.E) ≤ K :=
    (principalLevel_le_of_dvd (by simp [← piM_mul_star])).trans hK
  exact (D.card_stdClasses_le_exp_mul_log _ hn hK').trans (exp_le_exp.2 D.le_of_hasLogBound)

/-- At the trivial twist the level `J_Λ` (`gluingLevel`) of a choice, whose matrix `Λ` is its
first component, contains `J (ϖ²)`. -/
lemma principalLevel_le_gluingLevel (i : ChoiceIndex j) :
    principalLevel (FirstFactorIndex j) (D.piM ^ 2) ≤ gluingLevel j 1 i.1 := by
  -- At the trivial twist the modulus of the level unfolds to `ϖ²`.
  with_unfolding_all
    exact Modulus.principalLevel_le_levelOfSubgroup (D.ideal_untwistedModulus_eq_span.ge (by simp))

/-- The bound `(M ^ l₁)² · exp b · (n · exp b · G)² ≤ exp (f m b log² b)`. Here `M = D.M` is the
principal level, `l₁ = DividedSplitting.denominatorExponent` the exponent of `M` in the denominator
for the splitting `V_j = V″ ⊕ V°`, `exp b` bounds the numbers of classes of `U(V_j)` and `U(V″)`,
`n` the number of pairs of a choice and a class of `U(V°)`, `G = D.chosenGroupOrder` the bound on
the orders of the stabilisers, `f = D.f` the number of infinite places, `m = D.m` the number of
lifts and `b = D.b` the weight at the `b`-places, with `log b = D.logB`. -/
lemma M_pow_denominatorExponent_sq_mul_le_exp :
    (D.M ^ (splittingV j 1).denominatorExponent) ^ 2 * (exp D.b *
      (card (ChoiceIndex j × D.SecondFactorClasses) * (exp D.b * D.chosenGroupOrder)) ^ 2) ≤
      exp (D.f * D.m * D.b * D.logB ^ 2) := by
  have hM : (1 : ℝ) ≤ D.M := mod_cast NeZero.one_le
  have h_aut : 0 < D.chosenGroupOrder := NeZero.pos _
  set L : ℕ := card D.Φ * (D.t * (D.t * D.gap)) with hL
  have h_det (τ : NumberField.InfinitePlace D.E) :
      ∑ i ∈ range (card (FirstFactorIndex j)), (untwistedDescentPair j).colsPlus τ i ≤
        D.natB + D.offWeight + D.gap + D.m * D.gap := by grind [card_detIndex j τ]
  set e : ℕ := card D.Φ * (3 * D.m * (D.natB + D.offWeight + D.gap + D.m * D.gap)) + L with he
  have h_exponent : (splittingV j 1).denominatorExponent ≤ e := by
    grw [DividedSplitting.denominatorExponent, h_det, colsMinus_le]
    simp only [sum_const, Finset.card_range, card_univ, smul_eq_mul]
    grw [card_secondFactorIndex_le D]
    simp [he, hL, mul_add, ← Nat.succ_mul]
  have h_ring : Nat.card (D.untwistedModulus 2).ResidueRing ≤
      (D.M ^ 2) ^ (2 * Core.numInfPlaces (P.E D.towerExp)) :=
    Modulus.card_residueRing_le (D.ideal_untwistedModulus_eq_span.ge
      (by simp [← piM_mul_star, Ideal.mem_span_singleton])) (NeZero.pos _)
  have h_card : card (ChoiceIndex j × D.SecondFactorClasses) ≤
      (Nat.card (D.untwistedModulus 2).ResidueRing ^ card (FirstFactorIndex j)) ^ card
        D.CarrierIndex *
        (exp D.b * ((card D.FlatIndex ^ (2 * D.m)) ^ D.reducedHalfGap) ^ card D.Φ) * exp D.b := by
    -- Each of the two sets of classes has at most `exp b` elements.
    have h_flat : Nat.card (StdClasses (principalLevel D.FlatIndex (D.piM ^ 2))) ≤ exp D.b :=
      card_stdClasses_le_exp_of_le le_rfl (by
        grind [Fintype.card_fin, D.six_mul_r_le_n, D.hundred_mul_m_add_nine_lt_k, D.r_add_one])
    have h_second :
        Nat.card (StdClasses (principalLevel D.SecondFactorIndex (D.piM ^ 2))) ≤ exp D.b :=
      card_stdClasses_le_exp_of_le le_rfl (by
        grind [card_secondFactorIndex_le D, D.six_mul_r_le_n, D.t_eq_five_mul_r])
    nth_grw 1 [← h_flat]
    grw [← h_second]
    -- What is left counts the matrices, the two sets of classes and the selections of rows.
    simp [↓Nat.card_prod, ↓card_eq_nat_card (α := _ × _), Matrix, mul_assoc]
  -- The logarithms of the bounds on the number of matrices and of selections of rows.
  set a : ℝ := card D.CarrierIndex * (card (FirstFactorIndex j) *
    ((2 * Core.numInfPlaces (P.E D.towerExp) : ℕ) * (2 * log D.M))) with ha
  have h_rows : card D.Φ * (D.reducedHalfGap * ((2 * D.m : ℕ) * log (card D.FlatIndex))) ≤
      card D.Φ * (D.halfGap * ((2 * D.m : ℕ) * (card D.FlatIndex : ℝ))) := by
    grw [log_le_self (Nat.cast_nonneg _), reducedHalfGap, Nat.sub_le]
  have h_size : 2 * (e * log D.M) + (D.b + 2 * (a + (D.b +
      card D.Φ * (D.halfGap * ((2 * D.m : ℕ) * (card D.FlatIndex : ℝ)))) + D.b +
      (D.b + log D.chosenGroupOrder))) ≤ D.f * D.m * D.b * D.logB ^ 2 := by
    simpa [ha, he, hL, D.t_eq_five_mul_r, card_firstFactorIndex j, add_assoc] using
      D.le_of_hasLogBound
  have h_denominator : ((D.M : ℝ) ^ (splittingV j 1).denominatorExponent) ^ 2 ≤
      exp (2 * (e * log D.M)) := by
    grw [h_exponent]
    refine le_exp_of_log_le ?_
    simp (disch := positivity) only [log_pow, Nat.cast_ofNat, le_refl]
  have h_flat_pos : 0 < card D.FlatIndex := Fintype.card_pos
  have h_choices : (card (ChoiceIndex j × D.SecondFactorClasses) : ℝ) ≤
      exp (a + (D.b + card D.Φ * (D.halfGap * ((2 * D.m : ℕ) * (card D.FlatIndex : ℝ)))) + D.b) := by
    grw [h_card, h_ring]
    refine le_exp_of_log_le ?_
    grw [← h_rows]
    simp (disch := positivity) only [ha, log_mul, log_pow, log_exp, Nat.cast_pow, Nat.cast_ofNat,
      le_refl]
  -- The two exponential bounds combine with the remaining class number and stabiliser factors.
  grw [h_denominator, h_choices]
  refine le_exp_of_log_le ?_
  grw [← h_size]
  simp (disch := positivity) only [log_mul, log_pow, log_exp, Nat.cast_ofNat, le_refl]

/-- One term of the gluing map at the trivial twist. Let `p = (i, c)` be a choice and a class of
`U(V°)`, `h` a finite point of `U(V″)` and `g` one of `U(V_j)`. Take the form on `V_j`
(`productForm`) supported on the class of `(h, c.out)` times the matrix of `glueLattice j 1 L i`, made
from the product of the vectors `firstFactor j 1 i h` and `ζ p`. Let `σ` be a field automorphism of
`ℂ`. The squared norm (`weylNormSq`) of the value of this form at `g`, moved by `σ`, is at most
`A² exp (f m b log² b) ‖ζ‖_σ²`. Here `‖ζ‖_σ² = formTupleNormSq σ ζ`, `A = D.chosenGroupOrder` bounds
the orders of the stabilisers, `f` is the number of infinite places, `m` the number of lifts and `b`
the weight `exp D.logB`. -/
lemma weylNormSq_evalForm_productForm_le (bases : D.ShortRowBases)
    (h_bases : bases.IsShort) (ζ : FormTuple j) (σ : ℂ ≃+* ℂ)
    (p : ChoiceIndex j × D.SecondFactorClasses) (h : Gf D.E (FirstFactorIndex j))
    (g : Gf D.E (D.RowIndex ⊕ Fin D.t)) :
    weylNormSq (σ ∘ evalForm g ((splittingV j 1).productForm (glueLattice j 1 L p.1) (h, p.2.out)
        (firstFactor (bases := bases) j 1 p.1 h) (ζ p))) ≤
      D.chosenGroupOrder ^ 2 * (exp (D.f * D.m * D.b * D.logB ^ 2) * formTupleNormSq σ ζ) := by
  obtain ⟨h_plus, h_minus⟩ := (splittingV j 1).hasColumnsBelow
  let V := splittingV j 1
  let x : Gf D.E (D.RowIndex ⊕ Fin D.t) := U.block V.ε (h, p.2.out) * (glueLattice j 1 L p.1).point
  let a : ℕ := Nat.card (classAut stdEmbFin.range (D.descentPair (1 : D.Twist) j).levelGroup x)
  have h_aut : a ≤ D.chosenGroupOrder :=
    Nat.le_of_dvd (NeZero.pos _) (D.card_classAut_dvd_chosenGroupOrder
      (card_rowIndex_sum_fin_le_two_mul_n D) levelOf_le_stdLevel x)
  have h_map : σ ∘ cartanProduct V.ε 1 (firstFactor (bases := bases) j 1 p.1 h) (ζ p) =
      cartanProduct V.ε 1 (σ ∘ firstFactor (bases := bases) j 1 p.1 h) (σ ∘ ζ p) :=
    map_cartanProduct h_plus h_minus V.ε (firstFactor (bases := bases) j 1 p.1 h) (ζ p) σ.toRingHom
  have h_first : weylNormSq (σ ∘ firstFactor (bases := bases) j 1 p.1 h) ≤ exp (D.f * D.m * D.b * D.logB ^ 2) :=
    weylNormSq_firstFactor_le (bases := bases) (h_bases := h_bases) j p.1 h σ
  have h_second : weylNormSq (σ ∘ ζ p) ≤ formTupleNormSq σ ζ :=
    single_le_sum (fun q _ ↦ weylNormSq_nonneg (σ ∘ ζ q)) (mem_univ p)
  -- A form supported on one class costs the order of a stabiliser, and the norm of the product
  -- vector is the product of the norms.
  calc _ ≤ a ^ 2 * weylNormSq (σ ∘ cartanProduct V.ε 1 (firstFactor (bases := bases) j 1 p.1 h) (ζ p)) :=
        weylNormSq_deltaForm_le isOfFinOrder_level_char σ x _ g
    _ = a ^ 2 * (weylNormSq (σ ∘ firstFactor (bases := bases) j 1 p.1 h) * weylNormSq (σ ∘ ζ p)) :=
        by rw [h_map, weylNormSq_cartanProduct h_plus h_minus]
    _ ≤ _ := mul_le_mul (by gcongr)
        (mul_le_mul h_first h_second (weylNormSq_nonneg _) (exp_pos _).le)
        (mul_nonneg (weylNormSq_nonneg _) (weylNormSq_nonneg _)) (sq_nonneg _)

/-- At the trivial twist `1`, every place `placeAt i` of the level of `V_j` (the places of
`descentPair 1 j`) contains `piM ^ 2`. -/
lemma piM_sq_mem_placeAt_descentPair_one
    (i : (D.descentPair (1 : D.Twist) j).ChosenIndex ⊕ (D.descentPair (1 : D.Twist) j).TwistIndex) :
    D.piM ^ 2 ∈ ((D.descentPair (1 : D.Twist) j).placeAt i).asIdeal := by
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

/-- Norm bound for the gluing map at the trivial twist: for a tuple `ζ` of forms on `V°` and an
automorphism `σ` of `ℂ`, the squared norm `normSqAt σ` of the form `glue j 1 L ζ` on `V_j` is at most
`exp (2 f m b log² b)` times `‖ζ‖_σ²` (`formTupleNormSq`). Here `f` is the number of infinite
places, `m` the number of lifts and `b` the weight `exp D.logB`. -/
lemma normSqAt_glue_le (bases : D.ShortRowBases)
    (h_bases : bases.IsShort) (ζ : FormTuple j) (σ : ℂ ≃+* ℂ) :
    (glue (bases := bases) j (1 : D.Twist) L ζ).normSqAt σ ≤
      exp (2 * (D.f * D.m * D.b * D.logB ^ 2)) * formTupleNormSq σ ζ := by
  -- The uniform pointwise bound is summed over the inner and outer class sets.
  rw [two_mul, exp_add, mul_assoc]
  set S : ℝ := exp (D.f * D.m * D.b * D.logB ^ 2) * formTupleNormSq σ ζ
  have hS : 0 ≤ S := by simp [S, formTupleNormSq, exp_pos, Finset.sum_nonneg]
  let v (p : ChoiceIndex j × D.SecondFactorClasses) (h : Gf D.E (FirstFactorIndex j))
      (g : Gf D.E (D.RowIndex ⊕ Fin D.t)) :=
    evalForm g ((splittingV j 1).productForm
      (glueLattice j 1 L p.1) (h, p.2.out) (firstFactor (bases := bases) j 1 p.1 h) (ζ p))
  set N : ℕ := card (ChoiceIndex j × D.SecondFactorClasses)
  set c : ℝ := (D.M ^ (splittingV j 1).denominatorExponent) ^ 2 with hc
  let K : Subgroup (Gf D.E (D.RowIndex ⊕ Fin D.t)) := (D.descentPair (1 : D.Twist) j).levelGroup
  let J (p : ChoiceIndex j × D.SecondFactorClasses) := gluingLevel j 1 p.1.1
  have h_classes : Nat.card (DoubleCosets stdRatPoints K) ≤ exp D.b :=
    card_stdClasses_le_exp_of_le (principalLevel_le_levelOf (piM_sq_mem_placeAt_descentPair_one j))
      (card_rowIndex_sum_fin_le_two_mul_n D)
  have h_combination := classSum_weylNormSq_sum_classSum_le K J σ v
    (mul_nonneg (sq_nonneg (D.chosenGroupOrder : ℝ)) hS)
    (fun p ↦ card_stdClasses_le_exp_of_le (principalLevel_le_gluingLevel j p.1)
      (card_firstFactorIndex_le_two_mul_n j))
    (fun p h g ↦ weylNormSq_evalForm_productForm_le (bases := bases) (h_bases := h_bases) j L ζ σ p h g)
  calc (glue (bases := bases) j (1 : D.Twist) L ζ).normSqAt σ
      = c * classSum stdRatPoints K (fun g ↦ weylNormSq (σ ∘ ∑ p, stdClassSum (J p) (v p · g))) := by
        simp only [glue_apply, LevelForm.normSqAt, apply_eq_evalForm]
        simp [hc, v, K, J, ← mul_classSum, map_classSum]
    _ ≤ c * (exp D.b * (((N : ℝ) * exp D.b) ^ 2) * (D.chosenGroupOrder ^ 2 * S)) := by
        have h_outer := mul_le_mul_of_nonneg_right h_classes (sq_nonneg ((N : ℝ) * exp D.b))
        have h_scale := mul_le_mul_of_nonneg_right h_outer (mul_nonneg (sq_nonneg (D.chosenGroupOrder : ℝ)) hS)
        exact mul_le_mul_of_nonneg_left (h_combination.trans h_scale) (sq_nonneg _)
    _ = c * (exp D.b * (N * (exp D.b * D.chosenGroupOrder)) ^ 2) * S := by ring
    _ ≤ exp (D.f * D.m * D.b * D.logB ^ 2) * S := by
        grw [M_pow_denominatorExponent_sq_mul_le_exp j]

end New.Rows

end
