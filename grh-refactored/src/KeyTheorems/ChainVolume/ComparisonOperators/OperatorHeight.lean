module

public import AutomorphicTheory.AutomorphicForm.Adelic.AutomorphicForms.PAdicGauge
public import AutomorphicTheory.AutomorphicForm.Adelic.AutomorphicForms.WeylValueIntegrality
public import AutomorphicTheory.AutomorphicForm.GLn.SchurModule.MovedTightFrame
public import AutomorphicTheory.ThetaLift.DescentPair.ComparisonOperator
public import AutomorphicTheory.ThetaLift.DescentPair.CompressionBounds
public import AutomorphicTheory.ThetaLift.DescentPair.DescentPairSplitPlaces
public import AutomorphicTheory.ThetaLift.DescentPair.FamilyTransport
public import Foundations.LinearAlgebra.General.LinearAlgebra.ScaledAdjointPairing
public import Foundations.LinearAlgebra.General.MatrixMinors.CompressionDeterminant
public import KeyTheorems.ChainVolume.ComparisonOperators.GluingData
public import KeyTheorems.ChainVolume.ComparisonOperators.GluingMapBounds
public import Representations.SchurModule.General.LinearAlgebra.SchurModule.WeylFrameBounds

/-!
# Compression of the comparison operator

The comparison operator preserves integral forms under the stabilizer and gluing hypotheses.
Its norm and its pairing on the source lift are controlled by the gluing and period scales.

## Relation to the literature

Source: undetermined.
-/

open AutomorphicForm ClassField DiscreteSeries FormalSeries MatrixAlgebra NumberFields SchurModule
  ThetaLift UnitaryGroups Weil

@[expose] public section

open ChainVolume

open Exchange

open ThetaLift.Rows Rows ThetaLift.Rows

namespace ThetaLift

/-- `comparisonFrameArchLogBound infinitePlaces rank gap = boxes * (rank + 1) + 6 * boxes^2`,
where `boxes = infinitePlaces * (rank * (rank * gap))` bounds the number of boxes in the
Weyl frame. The factor `6` comes from squaring the hook number, whose logarithm is bounded
by `3 * boxes^2` in `SchurModule.card_columnFilling_mul_hookNumber_sq_le_exp`. -/
def comparisonFrameArchLogBound (infinitePlaces rank gap : ℕ) : ℝ :=
  let boxes := infinitePlaces * (rank * (rank * gap))
  (boxes : ℝ) * (↑(rank + 1) : ℝ) + 6 * ((boxes : ℝ) * boxes)

/-- The archimedean allowance from gluing, the carrier and the frame at one stage. -/
noncomputable abbrev comparisonStageArchLogBound (S T frame : ℝ) : ℝ :=
  S + T + S / 2 + frame

/-- When gluing and the frame fit the carrier allowance, the stage cost is at most `11 T / 4`. -/
lemma comparisonStageArchLogBound_le {S T frame : ℝ}
    (hS : S ≤ T) (hframe : frame ≤ T / 4) :
    comparisonStageArchLogBound S T frame ≤ (11 / 4 : ℝ) * T := by
  unfold comparisonStageArchLogBound
  linarith

end ThetaLift

namespace ThetaLift.DescentPair

open NumberField Real Space LinearMap LevelPlaces.LevelForm

/-- The squared norm of the comparison operator is at most
`exp (T + S / 2 + frame) ^ 2 * φ.normSqAt σ`.
Here `exp T` bounds the squared norm of the tuple map, `exp S` bounds the square of
the tuple count times the stabilizer bound, and `frame` is `comparisonFrameArchLogBound`. -/
lemma normSqAt_comparisonOperator_le_of_weyl_bounds
    {E r n u I : Type} [Field E] [CMType E]
    [Fintype r] [DecidableEq r] [Fintype n] [DecidableEq n]
    [Fintype u] [Fintype I]
    (O : DescentPair E r n) (κ : InfinitePlace E → ℕ → ℕ)
    (G : (PiLp 2 fun _ : I ↦ WeylValueSpace u κ) →ₗ[ℂ] O.FormV)
    {a t g : ℕ} {S T : ℝ}
    (h_rank : Fintype.card u ≤ t) (h_columns : ∀ τ i, κ τ i ≤ g)
    (h_classes : ((Fintype.card I : ℝ) * a) ^ 2 ≤ exp S)
    (h_map : ∀ v τ, (G v).normSqAt τ ≤ exp T * WeylValueSpace.mappedNormSqSum τ v)
    (φ : O.FormV) (σ : ℂ ≃+* ℂ) :
    let frame := comparisonFrameArchLogBound (Fintype.card (InfinitePlace E)) t g
    (O.comparisonOperator G a (hookNumber κ (rankAt fun _ ↦ u)) φ).normSqAt σ ≤
      exp (T + S / 2 + frame) ^ 2 * φ.normSqAt σ := by
  classical
  intro frame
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
    simpa only [frame, comparisonFrameArchLogBound] using
      card_columnFilling_mul_hookNumber_sq_le_exp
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
open AutomorphicForm.Rows ThetaLift.Rows Rows in
/-- The comparison operator of the scaled product forms increases the squared norm by at most
`exp (S + T + S / 2 + frame) ^ 2`, using the squared gluing scale bound `exp S`,
the first-factor squared norm bound `exp T` and the Weyl frame bound `exp frame`. -/
lemma normSqAt_comparisonOperator_le_of_productForms
    {E r n N m a I : Type} [Field E] [CMType E]
    [Fintype r] [DecidableEq r] [Fintype n] [DecidableEq n]
    [Fintype N] [DecidableEq N] [Fintype m] [DecidableEq m]
    [Fintype a] [Fintype I]
    {O : DescentPair E r n} {z : r ↪ m} (V : ThetaLift.Rows.DividedSplitting N m a O z)
    (K : I → Subgroup (Gf E N)) [∀ i, IsLevel (K i)]
    (L : I → ThetaLift.Rows.DividedLattice O)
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
    let frame := comparisonFrameArchLogBound (Fintype.card (InfinitePlace E)) t g
    (O.comparisonOperator G A (hookNumber O.colsMinus (rankAt fun _ ↦ m)) φ).normSqAt σ ≤
      exp (S + T + S / 2 + frame) ^ 2 * φ.normSqAt σ := by
  intro F G frame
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

open ComplexConjugate in
/-- A gluing map that takes integral conjugate Weyl tuples to integral forms
gives an integral comparison operator whenever its stabilizer multiplier is
divisible by the class stabilizer orders. -/
lemma comparisonOperator_mem_integralForm_of_gluing
    {E r n u I : Type} [Field E] [CMType E]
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

open AutomorphicForm.Rows LevelPlaces ThetaLift.Rows Rows in
/-- The comparison operator of the scaled sum of product forms preserves
`IntegralForm ι` when the first factors have gauge at most one and the
row-fixing levels have trivial class stabilizers by the residue-cardinality bound.
The power of `M` clears the denominators of the product forms. -/
lemma comparisonOperator_mem_integralForm_of_productForms
    {E r n N m a I J : Type} [Field E] [CMType E]
    [Fintype r] [DecidableEq r] [Fintype n] [DecidableEq n]
    [Fintype N] [DecidableEq N] [Fintype m] [DecidableEq m]
    [Fintype a] [Fintype I] [Fintype J]
    {O : DescentPair E r n} {z : r ↪ m} (V : ThetaLift.Rows.DividedSplitting N m a O z)
    (s : I → Matrix a N O.chosenModulusSq.ResidueRing)
    (L : I → ThetaLift.Rows.DividedLattice O) (hL : ∀ i, V.IsGlued (s i) (L i))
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
    let K (i : I) := ThetaLift.Rows.rowFixingLevel O.toLevelPlaces (V.stackOverGenScalar (s i)) V.fixedEmb
    let F (i : I) (h : Gf E N) := V.productForm (L i) (h, x i) (y i h) ∘ₗ
      PiLp.projₗ (𝕜 := ℂ) 2 (fun _ ↦ WeylValueSpace m O.colsMinus) i
    O.comparisonOperator (scaledSumOfClassMaps K (M ^ V.denominatorExponent : ℂ) F)
      A (hookNumber O.colsMinus (rankAt fun _ ↦ m)) φ ∈ IntegralForm ι := by
  intro K F
  refine O.comparisonOperator_mem_integralForm_of_gluing O.colsMinus x _ A h_stabilizer
    ι (fun ι' ζ hζ ↦ ?_) hφ
  refine scaledSumOfClassMaps_mem_of_trivial_stabilizers K _ F ζ (IntegralForm ι').toAddSubmonoid
    (fun i h ↦ classAut_eq_bot_of_sq_lt_residueCard_on_subfamily h_family h_size
      (ThetaLift.Rows.rowFixingLevel_le_levelOf V (s i)) h) ?_
  intro i h
  obtain ⟨B, hB⟩ := (hL i).exists_cols_eq_zero
  exact smul_productForm_mem_integralForm ι' V (L i) hM B hB h (x i) (y i h) (ζ i)
    (hy ι' i h) (hζ i)

open scoped ComplexOrder in
/-- The pulled-back pairing scales by `value t / value t₀` for a family with a common
injective scaled-adjoint period. At the reference parameter `t₀` it is positive on
nonzero source vectors. -/
theorem comparisonOperator_pairing_of_period
    {E r n S U T : Type} [Field E] [CMType E]
    [Fintype r] [DecidableEq r] [Fintype n] [DecidableEq n]
    [NormedAddCommGroup S] [InnerProductSpace ℂ S] [Module.Finite ℂ S]
    [NormedAddCommGroup U] [InnerProductSpace ℂ U] [Module.Finite ℂ U]
    (O : T → DescentPair E r n) (u : ∀ t, S →ₗ[ℂ] (O t).FormV)
    (G : ∀ t, U →ₗ[ℂ] (O t).FormV) (period : S →ₗ[ℂ] U) (t₀ : T)
    (a : ℕ) (hk : ℤ) (ha : 0 < a) (hhk : hk ≠ 0)
    (h_source : Module.finrank ℂ S ≠ 0) {c value : T → ℂ} {C : ℂ}
    (h_period : ∀ t, period.IsScaledAdjointPeriod (u t) (G t) (c t))
    (h_value₀ : value t₀ ≠ 0)
    (h_norm : ∀ t, (‖c t‖ : ℂ) ^ 2 * value t = C) :
    let compOp (t : T) := (O t).comparisonOperator (G t) a hk
    let pulledBack := (O t₀).pullbackComparison (u t₀) (compOp t₀)
    (∀ y, y ≠ 0 → 0 < inner ℂ y (pulledBack y)) ∧
    ∀ t x y, inner ℂ (u t x) (compOp t (u t y)) =
      value t / value t₀ * inner ℂ x (pulledBack y) := by
  have h_adjoint t := MatrixAlgebra.ne_zero_and_adjoint_apply_eq_inv_smul_of_smul_comp_eq
    (u t) (G t) period h_source (h_period t).injective (h_period t).adjoint_comp_eq
  have h_sq_ne t : (‖c t‖ : ℂ) ^ 2 ≠ 0 :=
    pow_ne_zero 2 (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (h_adjoint t).1))
  have h_ratio t : value t / value t₀ = (‖c t₀‖ : ℂ) ^ 2 / (‖c t‖ : ℂ) ^ 2 := by
    rw [div_eq_div_iff h_value₀ (h_sq_ne t)]
    linear_combination h_norm t - h_norm t₀
  let A : ℝ := a * (hk : ℝ) ^ 2
  have hA : 0 < A :=
    mul_pos (Nat.cast_pos.2 ha) (sq_pos_of_ne_zero (Int.cast_ne_zero.2 hhk))
  have h_pairing t := MatrixAlgebra.inner_smul_comp_adjoint_pos_and_ratio
    (u t) (u t₀) (G t) (G t₀) period (h_period t₀).injective A hA
    (h_adjoint t₀).1 (h_adjoint t).2 (h_adjoint t₀).2
  refine ⟨fun y hy ↦ ?_, fun t x y ↦ ?_⟩
  · rw [pullbackComparison, comp_apply, (u t₀).adjoint_inner_right]
    simpa only [comparisonOperator, A, comp_apply, Complex.ofReal_mul, Complex.ofReal_pow,
      Complex.ofReal_natCast, Complex.ofReal_intCast] using (h_pairing t₀).1 y hy
  · rw [pullbackComparison, comp_apply, (u t₀).adjoint_inner_right, h_ratio t]
    simpa only [comparisonOperator, A, comp_apply, Complex.ofReal_mul, Complex.ofReal_pow,
      Complex.ofReal_natCast, Complex.ofReal_intCast] using (h_pairing t).2 x y

section GluedProductFamily

open scoped ComplexOrder NumberFields.HasFiniteType
open AutomorphicForm.Rows LevelPlaces ThetaLift.Rows Rows

variable {E r n N m a I J P X U W : Type} [Field E] [CMType E] [WeilData E]
    [Nontrivial (InfinitePlace E)]
    [Fintype r] [DecidableEq r] [Fintype n] [DecidableEq n]
    [Fintype N] [DecidableEq N] [Fintype m] [DecidableEq m]
    [Fintype a] [Fintype I] [Fintype J] [Fintype W]
    [NormedAddCommGroup X] [InnerProductSpace ℂ X] [Module.Finite ℂ X]
    [NormedAddCommGroup U] [InnerProductSpace ℂ U] [Module.Finite ℂ U]
    (O : P → DescentPair E r n) (z : r ↪ m) (V : ∀ t, ThetaLift.Rows.DividedSplitting N m a (O t) z)
    (s : ∀ t, I → Matrix a N (O t).chosenModulusSq.ResidueRing)
    (L : ∀ t, I → ThetaLift.Rows.DividedLattice (O t)) (x : J → Gf E m)
    (y : ∀ t, I → Gf E N → WeylValueSpace N (O t).colsPlus)
    {M : ℕ} [NeZero M]

local notation "glueMap" => (fun t ↦ ThetaLift.Rows.DividedSplitting.classProductMap (V t)
  (M ^ DividedSplitting.denominatorExponent (V t) : ℂ) (s t) (L t) x (y t))

omit [Nontrivial (InfinitePlace E)] in
/-- For the class-product gluing operators `G t`, the pairing of
`A * H ^ 2 • G t ∘ₗ (G t).adjoint`
has ratio `value t / value t₀`, and the operators annihilate the pairing with false lifts on
the images of the source lifts. At `t₀` their squared norm grows by at most
`exp (S + T + S / 2 + frame) ^ 2`. At allowed primes they preserve integral forms.
The isometries `e t` identify the second-factor tuple spaces with a common period space.
The carrier estimates concern the first factors of the glued products in all four conclusions. -/
theorem isComparisonOperatorFamily_of_gluedProductFamily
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
    (h_value₀ : value t₀ ≠ 0)
    (h_norm : ∀ t, (‖c t‖ : ℂ) ^ 2 * value t = C)
    (h_orth : ∀ t v, (O t).IsOrthogonalToFalseLifts (e₀ t) (u t).rangeᗮ (glueMap t (e t (period v))))
    (h_rank : Fintype.card m ≤ rank) (h_columns : ∀ τ i, (O t₀).colsMinus τ i ≤ gap)
    (h_outer : (Nat.card (StdClasses (O t₀).levelGroup) : ℝ) ≤ exp b)
    (h_inner : ∀ i,
      (Nat.card (StdClasses (ThetaLift.Rows.rowFixingLevel (O t₀).toLevelPlaces
        ((V t₀).stackOverGenScalar (s t₀ i)) (V t₀).fixedEmb)) : ℝ) ≤ exp b)
    (h_stabilizer : ∀ t g, Nat.card (classAut stdRatPoints (O t).levelGroup g) ∣ A)
    (h_scale : (M ^ (V t₀).denominatorExponent : ℝ) ^ 2 *
      (exp b * ((Fintype.card (I × J) : ℝ) * (exp b * A)) ^ 2) ≤ exp S)
    (f : ∀ t, W → (O t).ChosenIndex)
    (h_family : ∀ t, IsCommonResidueCardSubfamily (O t).chosenPlace (f t) q)
    (h_size : (2 * Fintype.card N) ^ 2 < q)
    (hM : ∀ t, (M : RingOfIntegers E) ∈ ((O t).levelModulus 1 false).ideal) :
    IsComparisonOperatorFamily O u (fun t ↦ (O t).comparisonOperator (glueMap t) A H)
      t₀ value e₀
      (comparisonStageArchLogBound S T (comparisonFrameArchLogBound (Fintype.card (InfinitePlace E)) rank gap))
      allowed := by
  let G (t : P) := glueMap t ∘ₗ (e t).toLinearMap
  have h_comp (t : P) :
      (O t).comparisonOperator (G t) A H = (O t).comparisonOperator (glueMap t) A H := by
    apply LinearMap.ext
    intro v
    simp only [G, comparisonOperator, LinearMap.smul_apply, LinearMap.comp_apply,
      LinearMap.adjoint_comp, LinearIsometryEquiv.adjoint_toLinearMap_eq_symm,
      LinearEquiv.coe_coe, LinearIsometryEquiv.coe_toLinearEquiv,
      LinearIsometryEquiv.apply_symm_apply]
  have hH : H ≠ 0 := by
    rw [← h_hook t₀]
    exact ne_of_gt hookNumber_pos
  obtain ⟨h_positive, h_pairing⟩ :=
    comparisonOperator_pairing_of_period O u G period t₀ A H hA hH h_source h_period h_value₀ h_norm
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simpa only [h_comp] using h_positive
  · simpa only [h_comp] using h_pairing
  · intro t φ
    rw [← h_comp t]
    have h_adjoint := MatrixAlgebra.ne_zero_and_adjoint_apply_eq_inv_smul_of_smul_comp_eq
      (u t) (G t) period h_source (h_period t).injective (h_period t).adjoint_comp_eq
    exact (O t).isOrthogonalToFalseLifts_smul_comp_adjoint (u t) (G t) period
      (A * H ^ 2 : ℂ) (e₀ t) h_adjoint.2 (h_orth t) φ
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
