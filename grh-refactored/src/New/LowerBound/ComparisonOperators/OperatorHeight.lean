module

public import New.ThetaLift.SingleLifts.DescentPairOfData
public import Representations.SchurModule.General.LinearAlgebra.SchurModule.WeylFrameBounds
public import AutomorphicTheory.AutomorphicForm.GLn.SchurModule.MovedTightFrame
public import AutomorphicTheory.ThetaLift.DescentPair.DescentPairSplitPlaces
public import New.ThetaLift.SingleLifts.ChainGoodLifts
public import New.LowerBound.ComparisonOperators.GluingMaps
public import New.LowerBound.HeckeValues.MainPairReciprocal
public import Foundations.LinearAlgebra.General.MatrixMinors.CompressionDeterminant
public import AutomorphicTheory.ThetaLift.DescentPair.CompressionBounds
public import AutomorphicTheory.ThetaLift.DescentPair.ComparisonOperator
public import Foundations.LinearAlgebra.General.LinearAlgebra.ScaledAdjointPairing

/-!
# Compression of the comparison operator
-/

open New Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil

namespace AutomorphicForm.LevelPlaces
end AutomorphicForm.LevelPlaces
namespace AutomorphicForm.LevelPlaces.LevelForm
end AutomorphicForm.LevelPlaces.LevelForm
namespace ThetaLift.DescentPair
end ThetaLift.DescentPair

@[expose] public section

open GoodTwists

open ProductFormula

namespace LinearMap

/-- `period.IsScaledAdjointPeriod u G c` means that `period` is injective and equals
`c • G.adjoint ∘ₗ u`. Here `u` lifts the source into the target and `G` glues the
period space into that target. -/
structure IsScaledAdjointPeriod {S U V : Type}
    [AddCommGroup S] [Module ℂ S]
    [NormedAddCommGroup U] [InnerProductSpace ℂ U] [Module.Finite ℂ U]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [Module.Finite ℂ V]
    (period : S →ₗ[ℂ] U) (u : S →ₗ[ℂ] V) (G : U →ₗ[ℂ] V) (c : ℂ) : Prop where
  /-- The periods separate the source vectors. -/
  injective : Function.Injective period
  /-- The period map is the scaled adjoint of gluing composed with the lift. -/
  adjoint_comp_eq : c • G.adjoint ∘ₗ u = period

end LinearMap

namespace ThetaLift.DescentPair

open NumberField Real Space LinearMap LevelPlaces.LevelForm

/-- The squared norm of the comparison operator is at most
`exp (T + S / 2 + (boxes * (t + 1) + 6 * boxes²)) ^ 2 * φ.normSqAt σ`.
Here `exp T` bounds the squared norm of the tuple map, `exp S` bounds the square of
the tuple count times the stabilizer bound, and the boxes bound the Weyl frame. -/
lemma normSqAt_comparisonOperator_le_of_weyl_bounds
    {E r n u I : Type} [Field E] [CMType E] [WeilData E]
    [Fintype r] [DecidableEq r] [Fintype n] [DecidableEq n]
    [Fintype u] [DecidableEq u] [Fintype I]
    (O : DescentPair E r n) (κ : InfinitePlace E → ℕ → ℕ)
    (G : (PiLp 2 fun _ : I ↦ WeylValueSpace u κ) →ₗ[ℂ] O.FormV)
    {a t g : ℕ} {S T : ℝ}
    (h_rank : Fintype.card u ≤ t) (h_columns : ∀ τ i, κ τ i ≤ g)
    (h_classes : ((Fintype.card I : ℝ) * a) ^ 2 ≤ exp S)
    (h_map : ∀ v τ, (G v).normSqAt τ ≤ exp T * WeylValueSpace.mappedNormSqSum τ v)
    (φ : O.FormV) (σ : ℂ ≃+* ℂ) :
    let boxes := Fintype.card (InfinitePlace E) * (t * (t * g))
    let frame := (boxes : ℝ) * (↑(t + 1) : ℝ) + 6 * ((boxes : ℝ) * boxes)
    (O.comparisonOperator G a (hookNumber κ (rankAt fun _ ↦ u)) φ).normSqAt σ ≤
      exp (T + S / 2 + frame) ^ 2 * φ.normSqAt σ := by
  intro boxes frame
  let δ (_ : I) : U (stdSpace E u).J := 1
  let f := AutomorphicForm.tightFrameFormTuple κ 0 δ
  obtain ⟨h_frame, -, h_norm⟩ := AutomorphicForm.tightFrameFormTuple_spec (κ := κ) (e := 0) δ
  let J := I × ColumnFilling (fun _ ↦ u) κ
  let hk : ℤ := hookNumber κ (rankAt fun _ ↦ u)
  have h_image (i : J) (τ : ℂ ≃+* ℂ) :
      (G (f i)).normSqAt τ ≤ exp T * (hk : ℝ) ^ 2 :=
    (h_map (f i) τ).trans (mul_le_mul_of_nonneg_left (h_norm i τ) (exp_nonneg _))
  have h_general : (O.comparisonOperator G a hk φ).normSqAt σ ≤
      ((a : ℝ) * Fintype.card J * (exp T * (hk : ℝ) ^ 2)) ^ 2 * φ.normSqAt σ :=
    O.normSqAt_smul_comp_adjoint_apply_le_of_frame_bound
      G f a h_frame (by positivity) h_image σ φ
  have h_root : (Fintype.card I : ℝ) * a ≤ exp (S / 2) := by
    refine le_of_sq_le_sq ?_ (exp_pos _).le
    rwa [← exp_nat_mul, Nat.cast_two, mul_div_cancel₀ _ two_ne_zero]
  have h_degree := sum_mul_columns_le_of_rank_and_columns_le
    (n := fun _ ↦ u) (fun _ ↦ h_rank) h_columns
  have h_fill : (Fintype.card (ColumnFilling (fun _ ↦ u) κ) : ℝ) * (hk : ℝ) ^ 2 ≤ exp frame := by
    rw [← Nat.card_eq_fintype_card]
    exact card_columnFilling_mul_hookNumber_sq_le_exp
      (n := fun _ ↦ u) (t := t + 1) (Nat.succ_pos _)
      (fun _ ↦ h_rank.trans t.le_succ) h_degree
  have h_bound : (a : ℝ) * Fintype.card J * (exp T * (hk : ℝ) ^ 2) ≤
      exp (T + S / 2 + frame) := calc
    _ = exp T * ((Fintype.card I : ℝ) * a) *
        ((Fintype.card (ColumnFilling (fun _ ↦ u) κ) : ℝ) * (hk : ℝ) ^ 2) := by
      rw [Fintype.card_prod, Nat.cast_mul]
      ring
    _ ≤ exp T * exp (S / 2) * exp frame := by gcongr
    _ = _ := by simp only [← exp_add]
  exact h_general.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) h_bound 2) (normSqAt_nonneg φ σ))

open scoped NumberFields.HasFiniteType in
open AutomorphicForm.Rows New.Rows in
/-- The comparison operator of the scaled product forms increases the squared norm by at most
`exp (S + T + S / 2 + frame) ^ 2`, using the squared gluing scale bound `exp S`,
the first-factor squared norm bound `exp T` and the Weyl frame bound `exp frame`. -/
lemma normSqAt_comparisonOperator_le_of_productForms
    {E r n N m a I : Type} [Field E] [CMType E] [WeilData E]
    [Fintype r] [DecidableEq r] [Fintype n] [DecidableEq n]
    [Fintype N] [DecidableEq N] [Fintype m] [DecidableEq m]
    [Fintype a] [Fintype I]
    {O : DescentPair E r n} {z : r ↪ m} (V : DividedSplitting N m a O z)
    (K : I → Subgroup (Gf E N)) [∀ i, IsLevel (K i)]
    (L : I → DividedLattice O)
    (x : I → Gf E m) (y : I → Gf E N → WeylValueSpace N O.colsPlus)
    {M A t g : ℕ} [NeZero M]
    (h_rank : Fintype.card m ≤ t) (h_columns : ∀ τ i, O.colsMinus τ i ≤ g)
    {b S T : ℝ}
    (h_outer : (Nat.card (StdClasses O.levelGroup) : ℝ) ≤ exp b)
    (h_inner : ∀ i, (Nat.card (StdClasses (K i)) : ℝ) ≤ exp b)
    (h_aut : ∀ h, Nat.card (classAut stdEmbFin.range O.levelGroup h) ≤ A)
    (h_y : ∀ i h (τ : ℂ ≃+* ℂ), weylNormSq (τ ∘ y i h) ≤ exp T)
    (h_scale : (M ^ V.denominatorExponent : ℝ) ^ 2 *
      (exp b * ((Fintype.card I : ℝ) * (exp b * A)) ^ 2) ≤ exp S)
    (φ : O.FormV) (σ : ℂ ≃+* ℂ) :
    let F (i : I) (h : Gf E N) := V.productForm (L i) (h, x i) (y i h) ∘ₗ
      PiLp.projₗ (𝕜 := ℂ) 2 (fun _ ↦ WeylValueSpace m O.colsMinus) i
    let G := scaledSumOfClassMaps K (M ^ V.denominatorExponent : ℂ) F
    let boxes := Fintype.card (InfinitePlace E) * (t * (t * g))
    let frame := (boxes : ℝ) * (↑(t + 1) : ℝ) + 6 * ((boxes : ℝ) * boxes)
    (O.comparisonOperator G A (hookNumber O.colsMinus (rankAt fun _ ↦ m)) φ).normSqAt σ ≤
      exp (S + T + S / 2 + frame) ^ 2 * φ.normSqAt σ := by
  intro F G boxes frame
  have h_classes : 1 ≤ (Nat.card (StdClasses O.levelGroup) : ℝ) :=
    Nat.one_le_cast.mpr Nat.card_pos
  have h_exp : 1 ≤ exp b := h_classes.trans h_outer
  have h_M : 1 ≤ (M : ℝ) ^ V.denominatorExponent :=
    one_le_pow₀ (Nat.one_le_cast.2 (NeZero.one_le (n := M)))
  have h_count : ((Fintype.card I : ℝ) * A) ^ 2 ≤ exp S := calc
    _ = (1 : ℝ) ^ 2 * (1 * ((Fintype.card I : ℝ) * (1 * A)) ^ 2) := by simp
    _ ≤ (M ^ V.denominatorExponent : ℝ) ^ 2 *
        (exp b * ((Fintype.card I : ℝ) * (exp b * A)) ^ 2) := by gcongr
    _ ≤ _ := h_scale
  refine O.normSqAt_comparisonOperator_le_of_weyl_bounds O.colsMinus G h_rank h_columns
    h_count (fun ζ τ ↦ ?_) φ σ
  have hc : ‖τ (M ^ V.denominatorExponent : ℂ)‖ ^ 2 *
      (exp b * ((Fintype.card I : ℝ) * (exp b * A)) ^ 2) ≤ exp S := by
    simpa only [map_pow, map_natCast, norm_pow, Complex.norm_natCast] using h_scale
  exact normSqAt_scaledSumOfProductForms_le V K L x _ y ζ τ
    h_outer h_inner h_aut (fun i h ↦ h_y i h τ) hc

open scoped NumberFields.HasFiniteType in
open AutomorphicForm.Rows LevelPlaces New.Rows in
/-- The comparison operator increases the squared norm by at most
`exp (S + T + S / 2 + frame) ^ 2`. Here `S` is the logarithmic squared gluing
scale bound, `T` the first-factor squared norm exponent, and `frame` the contribution
of the columns of the Weyl frame. -/
lemma normSqAt_comparisonOperator_le_of_gluingChoices
    {E R n : Type} [Field E] [CMType E] [WeilData E]
    [Fintype R] [DecidableEq R] [Fintype n] [DecidableEq n]
    {m j t r extra M A Cplus gap : ℕ} [NeZero M] {b T : ℝ}
    {O : DescentPair E R n} {z : R ↪ Exchange.SecondFactorIndex R m t r}
    (V : DividedSplitting (Exchange.FirstFactorIndex R m j) (Exchange.SecondFactorIndex R m t r)
      (Exchange.CarrierIndex m) O z)
    {piLevel : RingOfIntegers E} [Fact (piLevel ^ 2 ≠ 0)]
    (L : Exchange.ChoiceIndex R m j extra piLevel O.chosenModulusSq → DividedLattice O)
    (y : Exchange.ChoiceIndex R m j extra piLevel O.chosenModulusSq →
      Gf E (Exchange.FirstFactorIndex R m j) → WeylValueSpace (Exchange.FirstFactorIndex R m j) O.colsPlus)
    (hA : 1 ≤ A)
    (h_modulus : ((M ^ 2 : ℕ) : RingOfIntegers E) ∈ O.chosenModulusSq.ideal)
    (h_level : piLevel ^ 2 ∈ (O.levelModulus 2).ideal)
    (h_plus : ∀ τ, ∑ i ∈ Finset.range (Fintype.card (Exchange.FirstFactorIndex R m j)),
      O.colsPlus τ i ≤ Cplus)
    (h_minus : ∀ τ i, O.colsMinus τ i ≤ gap)
    (h_rank : Fintype.card (Exchange.SecondFactorIndex R m t r) ≤ t)
    (h_outer : (Nat.card (StdClasses (principalLevel n (piLevel ^ 2))) : ℝ) ≤ exp b)
    (h_inner : (Nat.card (StdClasses (principalLevel (Exchange.FirstFactorIndex R m j)
      (piLevel ^ 2))) : ℝ) ≤ exp b)
    (h_flat : (Nat.card (StdClasses (principalLevel (Exchange.FlatIndex m) (piLevel ^ 2))) : ℝ) ≤ exp b)
    (h_second : (Nat.card (Exchange.SecondFactorClasses R m t r piLevel) : ℝ) ≤ exp b)
    (h_aut : ∀ h, Nat.card (classAut stdEmbFin.range O.levelGroup h) ≤ A)
    (h_y : ∀ i h (τ : ℂ ≃+* ℂ), weylNormSq (τ ∘ y i h) ≤ exp T)
    (φ : O.FormV) (σ : ℂ ≃+* ℂ) :
    let G := V.classProductMap (M ^ V.denominatorExponent : ℂ) (fun i ↦ i.1) L
      (fun c : Exchange.SecondFactorClasses R m t r piLevel ↦ c.out) y
    let e := Fintype.card (InfinitePlace E) * (3 * m * Cplus + t * (t * gap))
    let boxes := Fintype.card (InfinitePlace E) * (t * (t * gap))
    let S := Exchange.gluingScaleLogBound E R m j extra M A e (2 * Core.numInfPlaces E) b
    let frame := (boxes : ℝ) * (↑(t + 1) : ℝ) + 6 * ((boxes : ℝ) * boxes)
    (O.comparisonOperator G A
      (hookNumber O.colsMinus (rankAt fun _ ↦ Exchange.SecondFactorIndex R m t r)) φ).normSqAt σ ≤
      exp (S + T + S / 2 + frame) ^ 2 * φ.normSqAt σ := by
  intro G e boxes S frame
  let I := Exchange.ChoiceIndex R m j extra piLevel O.chosenModulusSq ×
    Exchange.SecondFactorClasses R m t r piLevel
  let K (i : I) := rowFixingLevel O.toLevelPlaces (V.stackOverGenScalar i.1.1) V.fixedEmb
  have h_scale : (M ^ V.denominatorExponent : ℝ) ^ 2 *
      (exp b * ((Fintype.card I : ℝ) * (exp b * A)) ^ 2) ≤ exp S := by
    rw [← Nat.card_eq_fintype_card]
    exact Exchange.pow_denominatorExponent_sq_mul_le_exp_of_column_bounds
      V (Nat.one_le_cast.2 (NeZero.one_le (n := M))) hA h_modulus
      h_plus h_minus h_rank h_flat h_second
  exact normSqAt_comparisonOperator_le_of_productForms V K
    (fun i ↦ L i.1) (fun i ↦ i.2.out) (fun i h ↦ y i.1 h)
    h_rank h_minus
    ((Nat.cast_le.2 (card_stdClasses_levelGroup_le_of_mem_levelModulus O h_level)).trans h_outer)
    (fun i ↦ (Nat.cast_le.2 (card_stdClasses_rowFixingLevel_le_of_mem_levelModulus
      V i.1.1 h_level)).trans h_inner) h_aut (fun i h τ ↦ h_y i.1 h τ)
    h_scale φ σ

open ComplexConjugate in
/-- A gluing map that takes integral conjugate Weyl tuples to integral forms
gives an integral comparison operator whenever its stabilizer multiplier is
divisible by the class stabilizer orders.
Formerly `New.Data.comparisonOp_mem_integralForm` supplied the standard gluing map. -/
lemma comparisonOperator_mem_integralForm_of_gluing
    {E r n u I : Type} [Field E] [CMType E] [WeilData E]
    [Fintype r] [DecidableEq r] [Fintype n] [DecidableEq n]
    [Fintype u] [DecidableEq u] [Fintype I]
    (O : DescentPair E r n) (κ : InfinitePlace E → ℕ → ℕ)
    (g : I → Gf E u) (G : (PiLp 2 fun _ : I ↦ WeylValueSpace u κ) →ₗ[ℂ] O.FormV)
    (a : ℕ) (h_stabilizer : ∀ y : Gf E n,
      Nat.card (classAut stdRatPoints O.levelGroup y) ∣ a)
    {p : ℕ} [Fact p.Prime] (ι : PadicPlace p)
    (h_glue : ∀ (ι' : PadicPlace p) {ζ}, IsIntegralConjugateWeylTuple ι' 0 g ζ →
      G ζ ∈ IntegralForm ι') {φ : O.FormV} (hφ : φ ∈ IntegralForm ι) :
    O.comparisonOperator G a (hookNumber κ (rankAt fun _ ↦ u)) φ ∈ IntegralForm ι := by
  have h_exists (i : I) : ∃ γ : U (stdSpace E u).J,
      (stdSpace E u).embFin γ * g i ∈ integralAbove u p :=
    (exists_mul_mem_integralAbove p (g i) 1).imp fun _ ↦ And.left
  choose δ hδ using h_exists
  let f := AutomorphicForm.tightFrameFormTuple κ 0 δ
  obtain ⟨h_frame, h_coord, -⟩ := AutomorphicForm.tightFrameFormTuple_spec (κ := κ) (e := 0) δ
  have h_int (ι' : PadicPlace p) (i : I × ColumnFilling (fun _ ↦ u) κ) :
      G (f i) ∈ IntegralForm ι' := by
    refine h_glue ι' fun b ↦ ?_
    have hz := h_coord i b
    rw [← weylGauge_embFin, weylGauge_le_one_iff (ι := ⟨ι'.ιₚ.comp conj⟩) _ (hδ b), hz]
    simp [IsUltrametricDist.norm_intCast_le_one]
  simpa only [comparisonOperator] using
    O.smul_comp_adjoint_apply_mem_integralForm G f a h_frame h_stabilizer
      ι (h_int ι) (h_int ⟨ι.ιₚ.comp conj⟩) hφ

open AutomorphicForm.Rows LevelPlaces New.Rows in
/-- The comparison operator of the scaled sum of product forms preserves
`IntegralForm ι` when the first factors have gauge at most one and the
row-fixing levels have trivial class stabilizers by the residue-cardinality bound.
The power of `M` clears the denominators of the product forms. -/
lemma comparisonOperator_mem_integralForm_of_productForms
    {E r n N m a I J : Type} [Field E] [CMType E] [WeilData E]
    [Nontrivial (InfinitePlace E)]
    [Fintype r] [DecidableEq r] [Fintype n] [DecidableEq n]
    [Fintype N] [DecidableEq N] [Fintype m] [DecidableEq m]
    [Fintype a] [Fintype I] [Fintype J]
    {O : DescentPair E r n} {z : r ↪ m} (V : DividedSplitting N m a O z)
    (s : I → Matrix a N O.chosenModulusSq.ResidueRing)
    (L : I → DividedLattice O) (hL : ∀ i, V.IsGlued (s i) (L i))
    (x : I → Gf E m) (y : I → Gf E N → WeylValueSpace N O.colsPlus)
    {f : J → O.ChosenIndex} {q : ℕ}
    (h_family : IsCommonResidueCardSubfamily O.chosenPlace f q)
    (h_size : (2 * Fintype.card N) ^ 2 < q)
    {M : ℕ} [NeZero M]
    (hM : (M : RingOfIntegers E) ∈ (O.levelModulus 1 false).ideal)
    (A : ℕ) (h_stabilizer : ∀ g : Gf E n, Nat.card (classAut stdRatPoints O.levelGroup g) ∣ A)
    {p : ℕ} [Fact p.Prime] (ι : PadicPlace p)
    (hy : ∀ (ι' : PadicPlace p) i h, weylGauge (ι := ι') O.colsPlus 0 h (y i h) ≤ 1)
    {φ : O.FormV} (hφ : φ ∈ IntegralForm ι) :
    let K (i : I) := rowFixingLevel O.toLevelPlaces (V.stackOverGenScalar (s i)) V.fixedEmb
    let F (i : I) (h : Gf E N) := V.productForm (L i) (h, x i) (y i h) ∘ₗ
      PiLp.projₗ (𝕜 := ℂ) 2 (fun _ ↦ WeylValueSpace m O.colsMinus) i
    O.comparisonOperator (scaledSumOfClassMaps K (M ^ V.denominatorExponent : ℂ) F)
      A (hookNumber O.colsMinus (rankAt fun _ ↦ m)) φ ∈ IntegralForm ι := by
  intro K F
  refine O.comparisonOperator_mem_integralForm_of_gluing O.colsMinus x _ A h_stabilizer
    ι (fun ι' ζ hζ ↦ ?_) hφ
  refine scaledSumOfClassMaps_mem_of_trivial_stabilizers K _ F ζ (IntegralForm ι').toAddSubmonoid
    (fun i h ↦ classAut_eq_bot_of_sq_lt_residueCard_on_subfamily h_family h_size
      (rowFixingLevel_le_levelOf V (s i)) h) ?_
  intro i h
  obtain ⟨B, hB⟩ := (hL i).exists_cols_eq_zero
  exact smul_productForm_mem_integralForm ι' V (L i) hM B hB h (x i) (y i h) (ζ i)
    (hy ι' i h) (hζ i)

open scoped ComplexOrder in
/-- The pulled-back pairing scales by `value t / value t₀` for a family with a common
injective scaled-adjoint period. At the reference parameter `t₀` it is positive on
nonzero source vectors. -/
theorem comparisonOperator_pairing_of_period
    {E r n S U T : Type} [Field E] [CMType E] [WeilData E]
    [Fintype r] [DecidableEq r] [Fintype n] [DecidableEq n]
    [NormedAddCommGroup S] [InnerProductSpace ℂ S] [Module.Finite ℂ S]
    [NormedAddCommGroup U] [InnerProductSpace ℂ U] [Module.Finite ℂ U]
    (O : T → DescentPair E r n) (u : ∀ t, S →ₗ[ℂ] (O t).FormV)
    (G : ∀ t, U →ₗ[ℂ] (O t).FormV) (period : S →ₗ[ℂ] U) (t₀ : T)
    (a : ℕ) (hk : ℤ) (ha : 0 < a) (hhk : hk ≠ 0)
    (h_source : Module.finrank ℂ S ≠ 0) {c value : T → ℂ} {C : ℂ}
    (h_period : ∀ t, period.IsScaledAdjointPeriod (u t) (G t) (c t))
    (h_norm : ∀ t, (‖c t‖ : ℂ) ^ 2 = C / value t) :
    value t₀ ≠ 0 ∧
    let compOp (t : T) := (O t).comparisonOperator (G t) a hk
    let pulledBack := (O t₀).pullbackComparison (u t₀) (compOp t₀)
    (∀ y, y ≠ 0 → 0 < inner ℂ y (pulledBack y)) ∧
    ∀ t x y, inner ℂ (u t x) (compOp t (u t y)) =
      value t / value t₀ * inner ℂ x (pulledBack y) := by
  have h_adjoint t := MatrixAlgebra.ne_zero_and_adjoint_apply_eq_inv_smul_of_smul_comp_eq
    (u t) (G t) period h_source (h_period t).injective (h_period t).adjoint_comp_eq
  have h_constant_ne : C ≠ 0 := fun h_zero ↦ by simpa [h_zero, (h_adjoint t₀).1] using h_norm t₀
  have h_ratio t : value t / value t₀ = (‖c t₀‖ : ℂ) ^ 2 / (‖c t‖ : ℂ) ^ 2 := by
    rw [h_norm t₀, h_norm t, div_div_div_cancel_left' _ _ h_constant_ne]
  have h_value : value t₀ ≠ 0 := fun h_zero ↦ by simpa [h_zero, (h_adjoint t₀).1] using h_norm t₀
  let A : ℝ := a * (hk : ℝ) ^ 2
  have hA : 0 < A :=
    mul_pos (Nat.cast_pos.2 ha) (sq_pos_of_ne_zero (Int.cast_ne_zero.2 hhk))
  have h_pairing t := MatrixAlgebra.inner_smul_comp_adjoint_pos_and_ratio
    (u t) (u t₀) (G t) (G t₀) period (h_period t₀).injective A hA
    (h_adjoint t₀).1 (h_adjoint t).2 (h_adjoint t₀).2
  refine ⟨h_value, fun y hy ↦ ?_, fun t x y ↦ ?_⟩
  · rw [pullbackComparison, comp_apply, (u t₀).adjoint_inner_right]
    simpa only [comparisonOperator, A, comp_apply, Complex.ofReal_mul, Complex.ofReal_pow,
      Complex.ofReal_natCast, Complex.ofReal_intCast] using (h_pairing t₀).1 y hy
  · rw [pullbackComparison, comp_apply, (u t₀).adjoint_inner_right, h_ratio t]
    simpa only [comparisonOperator, A, comp_apply, Complex.ofReal_mul, Complex.ofReal_pow,
      Complex.ofReal_natCast, Complex.ofReal_intCast] using (h_pairing t).2 x y

/-- `O.comparisonOperator G a hk z` is orthogonal to false lifts for `z ∈ u.range`
when the glued period images are orthogonal to them and `period` is an injective
scaled-adjoint period for `u` and `G`. -/
theorem comparisonOperator_isOrthogonalToFalseLifts_of_period
    {E r n S U : Type} [Field E] [CMType E] [WeilData E]
    [Fintype r] [DecidableEq r] [Fintype n] [DecidableEq n]
    [AddCommGroup S] [Module ℂ S] [Module.Finite ℂ S]
    [NormedAddCommGroup U] [InnerProductSpace ℂ U] [Module.Finite ℂ U]
    (O : DescentPair E r n) (u : S →ₗ[ℂ] O.FormV) (G : U →ₗ[ℂ] O.FormV)
    (period : S →ₗ[ℂ] U) (a : ℕ) (hk : ℤ) (e₀ : MonoidAlgebra ℂ (O.ChosenGL r))
    (h_source : Module.finrank ℂ S ≠ 0) {c : ℂ} (h_period : period.IsScaledAdjointPeriod u G c)
    (h_orthogonal : ∀ x, O.IsOrthogonalToFalseLifts e₀ u.rangeᗮ (G (period x)))
    (z : u.range) :
    O.IsOrthogonalToFalseLifts e₀ u.rangeᗮ (O.comparisonOperator G a hk z) := by
  have h_adjoint := MatrixAlgebra.ne_zero_and_adjoint_apply_eq_inv_smul_of_smul_comp_eq
    u G period h_source h_period.injective h_period.adjoint_comp_eq
  exact O.isOrthogonalToFalseLifts_smul_comp_adjoint u G period (a * hk ^ 2 : ℂ)
    e₀ h_adjoint.2 h_orthogonal z

section GluedProductFamily

open scoped ComplexOrder NumberFields.HasFiniteType
open AutomorphicForm.Rows LevelPlaces New.Rows

variable {E r n N m a I J P X U W : Type} [Field E] [CMType E] [WeilData E]
    [Nontrivial (InfinitePlace E)]
    [Fintype r] [DecidableEq r] [Fintype n] [DecidableEq n]
    [Fintype N] [DecidableEq N] [Fintype m] [DecidableEq m]
    [Fintype a] [Fintype I] [Fintype J] [Fintype W]
    [NormedAddCommGroup X] [InnerProductSpace ℂ X] [Module.Finite ℂ X]
    [NormedAddCommGroup U] [InnerProductSpace ℂ U] [Module.Finite ℂ U]
    (O : P → DescentPair E r n) (z : r ↪ m) (V : ∀ t, DividedSplitting N m a (O t) z)
    (s : ∀ t, I → Matrix a N (O t).chosenModulusSq.ResidueRing)
    (L : ∀ t, I → DividedLattice (O t)) (x : J → Gf E m)
    (y : ∀ t, I → Gf E N → WeylValueSpace N (O t).colsPlus)
    {M : ℕ} [NeZero M]

local notation "glueMap" => (fun t ↦ DividedSplitting.classProductMap (V t)
  (M ^ DividedSplitting.denominatorExponent (V t) : ℂ) (s t) (L t) x (y t))

/-- For the class-product gluing operators `G t`, the pairing of
`A * H ^ 2 • G t ∘ₗ (G t).adjoint`
has ratio `value t / value t₀`, and the operators annihilate the pairing with false lifts on
the images of the source lifts. At `t₀` their squared norm grows by at most
`exp (S + T + S / 2 + frame) ^ 2`. At allowed primes they preserve integral forms.
The isometries `e t` identify the second-factor tuple spaces with a common period space.
The carrier estimates concern the first factors of the glued products in all four conclusions. -/
theorem comparisonOperator_spec_of_gluedProductFamily
    (t₀ : P) {A rank gap q : ℕ} (hA : 0 < A) {b S T : ℝ} (allowed : P → ℕ → Prop)
    (u : ∀ t, X →ₗ[ℂ] (O t).FormV) (h_source : Module.finrank ℂ X ≠ 0)
    (e₀ : ∀ t, MonoidAlgebra ℂ ((O t).ChosenGL r))
    (hL : ∀ t i, (V t).IsGlued (s t i) (L t i))
    (h_carrier : ∀ t i h,
      (∀ (p : ℕ) [Fact p.Prime] (ι : PadicPlace p), allowed t p →
        weylGauge (ι := ι) (O t).colsPlus 0 h (y t i h) ≤ 1) ∧
      (t = t₀ → ∀ σ : ℂ ≃+* ℂ, weylNormSq (σ ∘ y t i h) ≤ exp T))
    (e : ∀ t, U ≃ₗᵢ[ℂ] PiLp 2 (fun _ : I × J ↦ WeylValueSpace m (O t).colsMinus))
    (period : X →ₗ[ℂ] U) {H : ℤ}
    (h_hook : ∀ t, hookNumber (O t).colsMinus (rankAt fun _ ↦ m) = H)
    {c value : P → ℂ} {C : ℂ}
    (h_period : ∀ t, period.IsScaledAdjointPeriod (u t) (glueMap t ∘ₗ (e t).toLinearMap) (c t))
    (h_ratio : ∀ t, (‖c t‖ : ℂ) ^ 2 = C / value t)
    (h_orth : ∀ t v, (O t).IsOrthogonalToFalseLifts (e₀ t) (u t).rangeᗮ (glueMap t (e t (period v))))
    (h_rank : Fintype.card m ≤ rank) (h_columns : ∀ τ i, (O t₀).colsMinus τ i ≤ gap)
    (h_outer : (Nat.card (StdClasses (O t₀).levelGroup) : ℝ) ≤ exp b)
    (h_inner : ∀ i,
      (Nat.card (StdClasses (rowFixingLevel (O t₀).toLevelPlaces
        ((V t₀).stackOverGenScalar (s t₀ i)) (V t₀).fixedEmb)) : ℝ) ≤ exp b)
    (h_stabilizer : ∀ t g, Nat.card (classAut stdRatPoints (O t).levelGroup g) ∣ A)
    (h_scale : (M ^ (V t₀).denominatorExponent : ℝ) ^ 2 *
      (exp b * ((Fintype.card (I × J) : ℝ) * (exp b * A)) ^ 2) ≤ exp S)
    (f : ∀ t, W → (O t).ChosenIndex)
    (h_family : ∀ t, IsCommonResidueCardSubfamily (O t).chosenPlace (f t) q)
    (h_size : (2 * Fintype.card N) ^ 2 < q)
    (hM : ∀ t, (M : RingOfIntegers E) ∈ ((O t).levelModulus 1 false).ideal) :
    let comp (t : P) := (O t).comparisonOperator (glueMap t) A H
    let U₀ := (O t₀).pullbackComparison (u t₀) (comp t₀)
    let boxes := Fintype.card (InfinitePlace E) * (rank * (rank * gap))
    let frame := (boxes : ℝ) * (↑(rank + 1) : ℝ) + 6 * ((boxes : ℝ) * boxes)
    (value t₀ ≠ 0 ∧ (∀ v, v ≠ 0 → 0 < inner ℂ v (U₀ v)) ∧
      ∀ t v w, inner ℂ (u t v) (comp t (u t w)) =
        value t / value t₀ * inner ℂ v (U₀ w)) ∧
    (∀ t (φ : (u t).range), (O t).IsOrthogonalToFalseLifts (e₀ t) (u t).rangeᗮ (comp t φ)) ∧
    (∀ φ σ, (comp t₀ φ).normSqAt σ ≤ exp (S + T + S / 2 + frame) ^ 2 * φ.normSqAt σ) ∧
    ∀ t p [Fact p.Prime] (ι : PadicPlace p) (φ : (O t).FormV), allowed t p →
      φ ∈ IntegralForm ι → comp t φ ∈ IntegralForm ι := by
  intro comp U₀ boxes frame
  let G (t : P) := glueMap t ∘ₗ (e t).toLinearMap
  have h_comp (t : P) : (O t).comparisonOperator (G t) A H = comp t := by
    apply LinearMap.ext
    intro v
    simp only [comp, G, comparisonOperator, LinearMap.smul_apply, LinearMap.comp_apply,
      LinearMap.adjoint_comp, LinearIsometryEquiv.adjoint_toLinearMap_eq_symm,
      LinearEquiv.coe_coe, LinearIsometryEquiv.coe_toLinearEquiv,
      LinearIsometryEquiv.apply_symm_apply]
  have hH : H ≠ 0 := by
    rw [← h_hook t₀]
    exact ne_of_gt hookNumber_pos
  have h_pair := comparisonOperator_pairing_of_period O u G period t₀ A H hA
    hH h_source h_period h_ratio
  refine ⟨by simpa only [h_comp] using h_pair, ?_, ?_, ?_⟩
  · intro t φ
    rw [← h_comp t]
    exact (O t).comparisonOperator_isOrthogonalToFalseLifts_of_period
      (u t) (G t) period A H (e₀ t) h_source (h_period t) (h_orth t) φ
  · intro φ σ
    have h_arch := normSqAt_comparisonOperator_le_of_productForms (V t₀)
      (fun i : I × J ↦ rowFixingLevel (O t₀).toLevelPlaces
        ((V t₀).stackOverGenScalar (s t₀ i.1)) (V t₀).fixedEmb)
      (fun i ↦ L t₀ i.1) (fun i ↦ x i.2) (fun i ↦ y t₀ i.1)
      h_rank h_columns h_outer (fun i ↦ h_inner i.1)
      (fun g ↦ Nat.le_of_dvd hA (h_stabilizer t₀ g))
      (fun i h τ ↦ (h_carrier t₀ i.1 h).2 rfl τ) h_scale φ σ
    rw [h_hook t₀] at h_arch
    exact h_arch
  · intro t p _ ι φ hp hφ
    have h_integral := comparisonOperator_mem_integralForm_of_productForms (V t)
      (fun i : I × J ↦ s t i.1) (fun i ↦ L t i.1) (fun i ↦ hL t i.1)
      (fun i ↦ x i.2) (fun i ↦ y t i.1) (h_family t) h_size (hM t) A (h_stabilizer t) ι
      (fun ι' i h ↦ (h_carrier t i.1 h).1 p ι' hp) hφ
    rw [h_hook t] at h_integral
    exact h_integral

end GluedProductFamily

end ThetaLift.DescentPair

namespace New.Data

open Matrix NumberField Function ComplexConjugate IsAlgClosed Module Real Finset DescentPair Rows
open LinearMap Space «GL» LevelPlaces.LevelForm Selmer IsUltrametricDist
open scoped ComplexOrder

variable {P : Parameters} {D : Data P}

section Gluing

/-! ## Standard data -/

/-- Let `ϑ` be a twist (a tame character of `U(1)`, ramified at a finite set `Q` of places), `p` a
prime that does not divide the product `ϑ.normQ` of the norms of the places in `Q`, and `ι` a ring
homomorphism `ℂ → ℂ_[p]`. A form on `V_j`, the target of the `j`-th lift, is integral at `ι`
(`IntegralForm ι`) if for every `g` the vector `g⁻¹ ι (φ g)` has coordinates of norm at most `1`.
The comparison operator built from the gluing map, the stabilizer multiplier and the hook number
takes integral forms to integral forms. -/
lemma comparisonOp_mem_integralForm (bases : (Exchange.ShortRowBases D.m D.piM))
    (h_bases : UnitaryGroups.Space.IsShortBasisFamily (P.q₁ D.towerExp * P.d) bases) {j : D.LiftIndex} {ϑ : (ClassField.Twist D.E (D.M * D.N))} {p : ℕ} [Fact p.Prime]
    (L : GluingLattices j) (hL : ∀ s, (splittingV j 1).IsGlued s (L s)) (ι : PadicPlace p) (hp : p.Coprime ϑ.normQ) {φ : (D.descentPair ϑ j).FormV}
    (hφ : φ ∈ IntegralForm ι) :
    (D.descentPair ϑ j).comparisonOperator (glue (bases := bases) j ϑ L)
      D.chosenGroupOrder (hookNumberMinus j) φ ∈ IntegralForm ι := by
  have h_rank : Fintype.card (D.RowIndex ⊕ Fin D.t) ≤ 2 * D.n D.m :=
    (Exchange.card_rowIndex_sum_fin_le (R := D.RowIndex)
      (by simpa only [D.card_rowIndex] using D.t_eq_five_mul_r)
      (by simpa only [D.card_rowIndex] using (D.nat_le_of_hasLogBound : 6 * D.r ≤ D.n D.m))).trans (by omega)
  have h_first_rank : Fintype.card (Exchange.FirstFactorIndex D.RowIndex D.m j) ≤
      4 * D.n D.m := by
    have h_first := Exchange.card_firstFactorIndex_le (R := D.RowIndex)
      (n := D.n D.m) j.property.2
      (by simpa only [D.card_rowIndex] using D.r_add_one)
      (D.nat_lt_of_hasLogBound : 100 * D.m + 9 < D.k)
      (by simpa only [D.card_rowIndex] using (D.nat_le_of_hasLogBound : 6 * D.r ≤ D.n D.m))
    omega
  have h_size : (2 * Fintype.card (Exchange.FirstFactorIndex D.RowIndex D.m j)) ^ 2 <
      D.levelPrime 0 :=
    (by gcongr : _ ≤ (2 * (4 * D.n D.m)) ^ 2).trans_lt D.nat_lt_of_hasLogBound
  have hM : ↑D.M ∈ ((D.descentPair ϑ j).levelModulus 1 false).ideal :=
    D.ideal_untwistedModulus_eq_span.ge (by simp [← piM_mul_star, Ideal.mul_mem_right])
  simpa only [glue, DividedSplitting.classProductMap, hookNumberMinus] using!
    comparisonOperator_mem_integralForm_of_productForms
    (I := Exchange.ChoiceIndex D.RowIndex D.m j D.reducedHalfGap D.piM (D.untwistedModulus 2) ×
      Exchange.SecondFactorClasses D.RowIndex D.m D.t D.r D.piM)
    (splittingV j ϑ) (fun i ↦ i.1.1) (fun i ↦ glueLattice j ϑ L i.1)
    (fun i ↦ by
      have h_glued := hL i.1.1
      exact { h_glued with }) (fun i ↦ i.2.out)
    (fun i h ↦ firstFactor (bases := bases) j ϑ i.1 h)
    (f := fun w : D.ChosenPlace 0 ↦ ⟨0, w⟩)
    ⟨Subtype.val_injective, D.card_chosenPlace 0, fun w ↦ D.q_eq_levelPrime w.property.right⟩
    h_size (M := D.M) hM
    D.chosenGroupOrder (D.card_classAut_dvd_chosenGroupOrder h_rank levelOf_le_stdLevel) ι
    (fun ι' i h ↦
      let _ : PadicPlace p := ι'
      ((leftSideSeriesScale_spec bases h_bases j).2 i.1 ϑ h).1 p hp) hφ

/-- The comparison pairing and orthogonality to the false lifts from the same
period map obtained by the third exchange. -/
theorem comparisonOp_pairing_and_isOrthogonalToFalseLifts (bases : (Exchange.ShortRowBases D.m D.piM)) (j : D.LiftIndex)
    (h_source : finrank ℂ (D.GoodForm (D.spaceW j)) ≠ 0) (L : GluingLattices j)
    (hL : ∀ s, (splittingV j 1).IsGlued s (L s)) :
    let U (ϑ : (ClassField.Twist D.E (D.M * D.N))) := (D.descentPair ϑ j).comparisonOperator (glue (bases := bases) j ϑ L)
      D.chosenGroupOrder (hookNumberMinus j)
    let U₀ := (D.descentPair (1 : (ClassField.Twist D.E (D.M * D.N))) j).pullbackComparison (D.goodLift (1 : (ClassField.Twist D.E (D.M * D.N))) j) (U 1)
    (heckeValueProd j 1 ≠ 0 ∧
      (∀ y : D.GoodForm (D.spaceW j), y ≠ 0 → 0 < inner ℂ y (U₀ y)) ∧
      ∀ (ϑ : ClassField.Twist D.E (D.M * D.N)) (x y : D.GoodForm (D.spaceW j)),
        inner ℂ (D.goodLift ϑ j x) (U ϑ (D.goodLift ϑ j y)) =
          heckeValueProd j ϑ / heckeValueProd j 1 * inner ℂ x (U₀ y)) ∧
    ∀ (ϑ : ClassField.Twist D.E (D.M * D.N)) (z : (D.goodLift ϑ j).range),
      (D.descentPair ϑ j).IsOrthogonalToFalseLifts D.e₀ (D.goodLift ϑ j).rangeᗮ (U ϑ z) := by
  obtain ⟨C, c, hc⟩ := exists_mul_thirdExchangeLeftSide_eq_traceDatumCarrierPeriod (bases := bases) j
  have h_series ϑ := (hc ϑ).2
  let period := periodLift (bases := bases) j L (c 1)
  have h_period := periodLift_injective (bases := bases) j L hL h_series
  have h_scaledPeriod (ϑ : ClassField.Twist D.E (D.M * D.N)) :
      period.IsScaledAdjointPeriod (D.goodLift ϑ j) (glue (bases := bases) j ϑ L) (c ϑ) :=
    ⟨h_period, twistFactor_smul_adjoint_glue_comp (bases := bases) j ϑ L hL h_series⟩
  refine ⟨ThetaLift.DescentPair.comparisonOperator_pairing_of_period
    (fun (ϑ : ClassField.Twist D.E (D.M * D.N)) ↦ D.descentPair ϑ j)
    (fun ϑ ↦ D.goodLift ϑ j) (fun ϑ ↦ glue (bases := bases) j ϑ L) period
    1 D.chosenGroupOrder (hookNumberMinus j) (NeZero.pos _) (ne_of_gt hookNumber_pos)
    h_source h_scaledPeriod (fun ϑ ↦ (hc ϑ).1), ?_⟩
  intro ϑ z
  exact (D.descentPair ϑ j).comparisonOperator_isOrthogonalToFalseLifts_of_period
    (D.goodLift ϑ j) (glue (bases := bases) j ϑ L) period D.chosenGroupOrder
    (hookNumberMinus j) D.e₀ h_source (h_scaledPeriod ϑ)
    (isOrthogonalToFalseLifts_glue_periodLift (bases := bases) j ϑ L hL h_series) z

/-- Let `φ` be a form on `V_j`, the target of the `j`-th lift at the trivial twist `1`, and
`φ.normSqAt σ` the weighted sum over classes of the squared norms of its values after applying an
automorphism `σ` of `ℂ`. The operator `U_1`, a multiple of the gluing map
`glue j 1 L` after its adjoint, multiplies this number by at most `exp (6 f m b log² b)`. Here
`f = D.f` is the number of infinite places, `m = D.m` the number of lifts and `b = D.b` the weight
parameter, with `log b = D.logB`. -/
lemma normSqAt_comparisonOp_le (bases : (Exchange.ShortRowBases D.m D.piM))
    (h_bases : UnitaryGroups.Space.IsShortBasisFamily (P.q₁ D.towerExp * P.d) bases) (j : D.LiftIndex) (L : GluingLattices j)
    (φ : (D.descentPair (1 : (ClassField.Twist D.E (D.M * D.N))) j).FormV)
    (σ : ℂ ≃+* ℂ) :
    ((D.descentPair (1 : (ClassField.Twist D.E (D.M * D.N))) j).comparisonOperator (glue (bases := bases) j 1 L)
      D.chosenGroupOrder (hookNumberMinus j) φ).normSqAt σ ≤
      exp (3 * (D.f * D.m * D.b * D.logB ^ 2)) ^ 2 * φ.normSqAt σ := by
  have h_second : Fintype.card (Exchange.SecondFactorIndex D.RowIndex D.m D.t D.r) ≤ D.t :=
    Exchange.card_secondFactorIndex_le D.card_rowIndex.le (by
      rw [D.card_rowIndex, D.t_eq_five_mul_r]
      omega)
  have h_rank : Fintype.card (D.RowIndex ⊕ Fin D.t) ≤ 2 * D.n D.m :=
    (Exchange.card_rowIndex_sum_fin_le (R := D.RowIndex)
      (by simpa only [D.card_rowIndex] using D.t_eq_five_mul_r)
      (by simpa only [D.card_rowIndex] using (D.nat_le_of_hasLogBound : 6 * D.r ≤ D.n D.m))).trans
      (by omega)
  have h_firstRank : Fintype.card (Exchange.FirstFactorIndex D.RowIndex D.m j) ≤ 2 * D.n D.m :=
    Exchange.card_firstFactorIndex_le j.2.2
      (by simpa only [D.card_rowIndex] using D.r_add_one)
      (D.nat_lt_of_hasLogBound : 100 * D.m + 9 < D.k)
      (by simpa only [D.card_rowIndex] using (D.nat_le_of_hasLogBound : 6 * D.r ≤ D.n D.m))
  have hπ : D.piM ^ 2 ∈
      ((D.descentPair (1 : ClassField.Twist D.E (D.M * D.N)) j).levelModulus 2).ideal := by
    with_unfolding_all
      exact D.ideal_untwistedModulus_eq_span.ge (by simp)
  have h_class {u : Type} [Fintype u] [DecidableEq u] (hu : Fintype.card u ≤ 2 * D.n D.m) :
      Nat.card (StdClasses (principalLevel u (D.piM ^ 2))) ≤ exp D.b := by
    have h_level : principalLevel u ((D.M ^ 2 : ℕ) : RingOfIntegers D.E) ≤
        principalLevel u (D.piM ^ 2) := principalLevel_le_of_dvd (by simp [← piM_mul_star])
    exact (D.card_stdClasses_le_exp_mul_log _ hu h_level).trans (exp_le_exp.2 D.le_of_hasLogBound)
  have h_flatRank : Fintype.card (Exchange.FlatIndex D.m) ≤ 2 * D.n D.m := by
    grind [Fintype.card_fin, (D.nat_le_of_hasLogBound : 6 * D.r ≤ D.n D.m),
      (D.nat_lt_of_hasLogBound : 100 * D.m + 9 < D.k), D.r_add_one]
  have h_secondRank : Fintype.card (Exchange.SecondFactorIndex D.RowIndex D.m D.t D.r) ≤
      2 * D.n D.m := by
    have h := (D.nat_le_of_hasLogBound : 6 * D.r ≤ D.n D.m)
    refine h_second.trans ?_
    rw [D.t_eq_five_mul_r]
    omega
  have h_det (τ : InfinitePlace D.E) :
      ∑ i ∈ Finset.range (Fintype.card (Exchange.FirstFactorIndex D.RowIndex D.m j)),
        (untwistedDescentPair j).colsPlus τ i ≤ D.natB + D.offWeight + D.gap + D.m * D.gap :=
    (card_detIndex_eq_sum j τ) ▸ card_detIndex_le j τ
  have h_modulus : ((D.M ^ 2 : ℕ) : RingOfIntegers D.E) ∈ (D.untwistedModulus 2).ideal :=
    D.ideal_untwistedModulus_eq_span.ge (by simp [← piM_mul_star, Ideal.mem_span_singleton])
  have h_op :=
    normSqAt_comparisonOperator_le_of_gluingChoices
      (R := D.RowIndex) (m := D.m) (j := j) (t := D.t) (r := D.r)
      (M := D.M) (A := D.chosenGroupOrder) (piLevel := D.piM) (extra := D.reducedHalfGap)
      (b := D.b) (T := D.f * D.m * D.b * D.logB ^ 2) (gap := D.gap)
      (splittingV j 1) (glueLattice j 1 L) (firstFactor (bases := bases) j 1)
      NeZero.one_le h_modulus hπ h_det
      (fun τ i ↦ SchurModule.negativeColumnCount_targetParameterAt_le D.k_pos
        (D.weight τ) D.halfGap D.t j.property.1 (D.r - i)) h_second
      (h_class h_rank) (h_class h_firstRank) (h_class h_flatRank) (h_class h_secondRank)
      (fun h ↦ Nat.le_of_dvd (NeZero.pos _)
        (D.card_classAut_dvd_chosenGroupOrder h_rank levelOf_le_stdLevel h))
      (fun i h τ ↦ ((leftSideSeriesScale_spec bases h_bases j).2 i (1 : ClassField.Twist D.E (D.M * D.N)) h).2 rfl τ)
      φ σ
  let T : ℝ := D.f * D.m * D.b * D.logB ^ 2
  let e : ℕ := Fintype.card (InfinitePlace D.E) *
    (3 * D.m * (D.natB + D.offWeight + D.gap + D.m * D.gap) + D.t * (D.t * D.gap))
  let boxes : ℕ := Fintype.card (InfinitePlace D.E) * (D.t * (D.t * D.gap))
  have h_frame : (boxes : ℝ) * (↑(D.t + 1) : ℝ) + 6 * ((boxes : ℝ) * boxes) ≤ T / 4 := by
    simpa [boxes, T] using D.le_of_hasLogBound
  have h_size : Exchange.gluingScaleLogBound D.E D.RowIndex D.m j D.reducedHalfGap
      D.M D.chosenGroupOrder e (2 * Core.numInfPlaces D.E) D.b ≤ T := by
    let a : ℝ := Fintype.card (Exchange.CarrierIndex D.m) *
      (Fintype.card (Exchange.FirstFactorIndex D.RowIndex D.m j) *
        ((↑(2 * Core.numInfPlaces D.E : ℕ) : ℝ) * (2 * log D.M)))
    let c : ℝ := Fintype.card (InfinitePlace D.E) *
      (D.halfGap * ((2 * D.m : ℕ) * (Fintype.card (Exchange.FlatIndex D.m) : ℝ)))
    have h_round : 2 * (e * log D.M) + (D.b + 2 * (a + (D.b + c) + D.b +
        (D.b + log D.chosenGroupOrder))) ≤ T := by
      simpa [T, e, a, c, Nat.mul_add, D.t_eq_five_mul_r,
        Exchange.card_firstFactorIndex (R := D.RowIndex) j.2.2, D.card_rowIndex, add_assoc]
        using D.le_of_hasLogBound
    refine le_trans ?_ h_round
    unfold Exchange.gluingScaleLogBound
    dsimp only [c]
    gcongr
    · exact_mod_cast (Nat.sub_le D.halfGap ((D.t + 1) / 2))
    · exact Real.log_le_self (Nat.cast_nonneg _)
  let S := Exchange.gluingScaleLogBound D.E D.RowIndex D.m j D.reducedHalfGap
    D.M D.chosenGroupOrder e (2 * Core.numInfPlaces D.E) D.b
  have h_total : S + T + S / 2 +
      ((boxes : ℝ) * (↑(D.t + 1) : ℝ) + 6 * ((boxes : ℝ) * boxes)) ≤ 3 * T := by
    have hST : S ≤ T := h_size
    linarith only [hST, h_frame, (by positivity : 0 ≤ T)]
  have h_exp := exp_le_exp.2 h_total
  have h_sq := pow_le_pow_left₀ (exp_pos _).le h_exp 2
  simpa only [glue, DividedSplitting.classProductMap, hookNumberMinus] using!
    h_op.trans (mul_le_mul_of_nonneg_right h_sq (normSqAt_nonneg φ σ))

end Gluing

end New.Data
