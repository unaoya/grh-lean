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

namespace ThetaLift.DescentPair

open NumberField Real Space LinearMap LevelPlaces.LevelForm

/-- Bound the norm of the comparison operator using the class count, shape of the Weyl frame,
and the norm bound of the linear map on arbitrary tuples. The frame of tuples and its
cardinality estimate are constructed from these data.
Formerly `New.Data.normSqAt_comparisonOp_le` supplied the standard lift data. -/
lemma normSqAt_comparisonOperator_le_of_weyl_bounds
    {E r n u I : Type} [Field E] [CMType E] [WeilData E]
    [Fintype r] [DecidableEq r] [Fintype n] [DecidableEq n]
    [Fintype u] [DecidableEq u] [Fintype I]
    (O : DescentPair E r n) (κ : InfinitePlace E → ℕ → ℕ)
    (G : (PiLp 2 fun _ : I ↦ WeylValueSpace u κ) →ₗ[ℂ] O.FormV)
    {a t g : ℕ} {A : ℝ} (ha : 1 ≤ a)
    (h_rank : Fintype.card u ≤ t) (h_columns : ∀ τ i, κ τ i ≤ g)
    {denominator correction : ℝ} (h_denominator : 1 ≤ denominator) (h_correction : 1 ≤ correction)
    (h_scaledClasses : denominator ^ 2 *
      (correction * ((Fintype.card I : ℝ) * (correction * a)) ^ 2) ≤ exp A)
    (h_budget : let boxes := Fintype.card (InfinitePlace E) * (t * (t * g))
      (boxes : ℝ) * (↑(t + 1) : ℝ) + 6 * ((boxes : ℝ) * boxes) ≤ A / 4)
    (h_map : ∀ v τ, (G v).normSqAt τ ≤ exp (2 * A) * WeylValueSpace.mappedNormSqSum τ v)
    (φ : O.FormV) (σ : ℂ ≃+* ℂ) :
    (O.comparisonOperator G a (hookNumber κ (rankAt fun _ ↦ u)) φ).normSqAt σ ≤
      exp (3 * A) ^ 2 * φ.normSqAt σ := by
  let δ (_ : I) : U (stdSpace E u).J := 1
  let f := AutomorphicForm.tightFrameFormTuple κ 0 δ
  obtain ⟨h_frame, -, h_norm⟩ := AutomorphicForm.tightFrameFormTuple_spec (κ := κ) (e := 0) δ
  let J := I × ColumnFilling (fun _ ↦ u) κ
  let hk : ℤ := hookNumber κ (rankAt fun _ ↦ u)
  let N : ℝ := Fintype.card J * (a * (hk : ℝ) ^ 2)
  have h_image (i : J) (τ : ℂ ≃+* ℂ) :
      (G (f i)).normSqAt τ ≤ exp (2 * A) * (hk : ℝ) ^ 2 :=
    (h_map (f i) τ).trans (mul_le_mul_of_nonneg_left (h_norm i τ) (exp_nonneg _))
  have h_general :
      (O.comparisonOperator G a hk φ).normSqAt σ ≤
        (exp (2 * A) * N) ^ 2 * φ.normSqAt σ := by
    have h : (O.comparisonOperator G a hk φ).normSqAt σ ≤
        ((a : ℝ) * Fintype.card J * (exp (2 * A) * (hk : ℝ) ^ 2)) ^ 2 * φ.normSqAt σ :=
      O.normSqAt_smul_comp_adjoint_apply_le_of_frame_bound
        G f a h_frame (by positivity) h_image σ φ
    convert h using 2
    dsimp [N]
    ring
  have h_classes : ((Fintype.card I : ℝ) * a) ^ 2 ≤ exp A := calc
    _ = (1 : ℝ) ^ 2 * (1 * ((Fintype.card I : ℝ) * (1 * a)) ^ 2) := by simp
    _ ≤ denominator ^ 2 * (correction * ((Fintype.card I : ℝ) * (correction * a)) ^ 2) := by gcongr
    _ ≤ _ := h_scaledClasses
  have h_degree := sum_mul_columns_le_of_rank_and_columns_le
    (n := fun _ ↦ u) (fun _ ↦ h_rank) h_columns
  have h_fill := card_columnFilling_mul_hookNumber_sq_le_exp
    (n := fun _ ↦ u) (t := t + 1) (Nat.succ_pos _)
    (fun _ ↦ h_rank.trans t.le_succ) h_degree
  have h_frame_count : (Fintype.card I : ℝ) * N ^ 2 ≤ exp (2 * A) := by
    have h := card_mul_card_prod_mul_hookNumber_sq_le_exp
      (I := I) (n := fun _ ↦ u) (κ := κ) ha h_classes (h_fill.trans (exp_le_exp.2 h_budget))
    simpa only [show A / 2 + A + 2 * (A / 4) = 2 * A by ring] using h
  have hN_sq : N ^ 2 ≤ exp (2 * A) := by
    refine le_trans ?_ h_frame_count
    by_cases h_zero : Fintype.card I = 0
    · simp [N, J, Fintype.card_prod, h_zero]
    · exact le_mul_of_one_le_left (sq_nonneg _) (Nat.one_le_cast.2 (Nat.one_le_iff_ne_zero.2 h_zero))
  have h_sq : (exp (2 * A) * N) ^ 2 ≤ exp (3 * A) ^ 2 := calc
    _ = exp (2 * A) ^ 2 * N ^ 2 := mul_pow _ _ _
    _ ≤ exp (2 * A) ^ 2 * exp (2 * A) := mul_le_mul_of_nonneg_left hN_sq (sq_nonneg _)
    _ = _ := by simp only [← exp_nat_mul, ← exp_add]; ring_nf
  exact h_general.trans (mul_le_mul_of_nonneg_right h_sq (normSqAt_nonneg φ σ))

open scoped NumberFields.HasFiniteType in
open AutomorphicForm.Rows New.Rows in
/-- For the sum of product forms scaled by `M ^ V.denominatorExponent`, the class counts,
stabilizer orders and first-factor norm bound control the image of the Weyl frame.
Together with the column bound, these give the norm bound for the comparison operator. -/
lemma normSqAt_comparisonOperator_le_of_productForms
    {E r n N m a I : Type} [Field E] [CMType E] [WeilData E]
    [Fintype r] [DecidableEq r] [Fintype n] [DecidableEq n]
    [Fintype N] [DecidableEq N] [Fintype m] [DecidableEq m]
    [Fintype a] [Fintype I]
    {O : DescentPair E r n} {z : r ↪ m} (V : DividedSplitting N m a O z)
    (K : I → Subgroup (Gf E N)) [∀ i, IsLevel (K i)]
    (L : I → DividedLattice O)
    (x : I → Gf E m) (y : I → Gf E N → WeylValueSpace N O.colsPlus)
    {M A t g : ℕ} [NeZero M] (hA : 1 ≤ A)
    (h_rank : Fintype.card m ≤ t) (h_columns : ∀ τ i, O.colsMinus τ i ≤ g)
    {b T : ℝ}
    (h_outer : (Nat.card (StdClasses O.levelGroup) : ℝ) ≤ exp b)
    (h_inner : ∀ i, (Nat.card (StdClasses (K i)) : ℝ) ≤ exp b)
    (h_aut : ∀ h, Nat.card (classAut stdEmbFin.range O.levelGroup h) ≤ A)
    (h_y : ∀ i h (τ : ℂ ≃+* ℂ), weylNormSq (τ ∘ y i h) ≤ exp T)
    (h_scale : (M ^ V.denominatorExponent : ℝ) ^ 2 *
      (exp b * ((Fintype.card I : ℝ) * (exp b * A)) ^ 2) ≤ exp T)
    (h_budget : let boxes := Fintype.card (InfinitePlace E) * (t * (t * g))
      (boxes : ℝ) * (↑(t + 1) : ℝ) + 6 * ((boxes : ℝ) * boxes) ≤ T / 4)
    (φ : O.FormV) (σ : ℂ ≃+* ℂ) :
    let F (i : I) (h : Gf E N) := V.productForm (L i) (h, x i) (y i h) ∘ₗ
      PiLp.projₗ (𝕜 := ℂ) 2 (fun _ ↦ WeylValueSpace m O.colsMinus) i
    let G := scaledSumOfClassMaps K (M ^ V.denominatorExponent : ℂ) F
    (O.comparisonOperator G A (hookNumber O.colsMinus (rankAt fun _ ↦ m)) φ).normSqAt σ ≤
      exp (3 * T) ^ 2 * φ.normSqAt σ := by
  intro F G
  have h_classes : 1 ≤ (Nat.card (StdClasses O.levelGroup) : ℝ) :=
    Nat.one_le_cast.mpr Nat.card_pos
  refine O.normSqAt_comparisonOperator_le_of_weyl_bounds O.colsMinus G hA h_rank h_columns
    (one_le_pow₀ (Nat.one_le_cast.2 (NeZero.one_le (n := M)))) (h_classes.trans h_outer)
    h_scale h_budget (fun ζ τ ↦ ?_) φ σ
  have hc : ‖τ (M ^ V.denominatorExponent : ℂ)‖ ^ 2 *
      (exp b * ((Fintype.card I : ℝ) * (exp b * A)) ^ 2) ≤ exp T := by
    simpa only [map_pow, map_natCast, norm_pow, Complex.norm_natCast] using h_scale
  exact normSqAt_scaledSumOfProductForms_le V K L x _ y ζ τ
    h_outer h_inner h_aut (fun i h ↦ h_y i h τ) hc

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
    (f : J → O.ChosenIndex) (h_places : (O.chosenPlace ∘ f).Injective)
    (h_card : Fintype.card J = Core.numInfPlaces E)
    {q : ℕ} (h_q : ∀ j, (O.chosenPlace (f j)).q = q)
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
    (fun i h ↦ classAut_eq_bot_of_sq_lt_residueCard_on_subfamily f h_places h_card h_q h_size
      (rowFixingLevel_le_levelOf V (s i)) h) ?_
  intro i h
  obtain ⟨B, hB⟩ := (hL i).exists_cols_eq_zero
  exact smul_productForm_mem_integralForm ι' V (L i) hM B hB h (x i) (y i h) (ζ i)
    (hy ι' i h) (hζ i)

open scoped ComplexOrder in
/-- When the adjoint of each gluing map takes the lift to a scalar multiple of
one injective period map, the pullback of the comparison operator is positive
at the reference parameter and scales by the ratio of Hecke values.
Formerly `New.Data.comparisonOp_pairing` supplied the standard lift and gluing maps. -/
theorem comparisonOperator_pairing_of_period
    {E r n S U T : Type} [Field E] [CMType E] [WeilData E]
    [Fintype r] [DecidableEq r] [Fintype n] [DecidableEq n]
    [NormedAddCommGroup S] [InnerProductSpace ℂ S] [Module.Finite ℂ S]
    [NormedAddCommGroup U] [InnerProductSpace ℂ U] [Module.Finite ℂ U]
    (O : T → DescentPair E r n) (u : ∀ t, S →ₗ[ℂ] (O t).FormV)
    (G : ∀ t, U →ₗ[ℂ] (O t).FormV) (period : S →ₗ[ℂ] U) (t₀ : T)
    (a : ℕ) (hk : ℤ) (ha : 0 < a) (hhk : hk ≠ 0)
    (h_source : Module.finrank ℂ S ≠ 0) (h_period : Function.Injective period)
    {c value : T → ℂ} {C : ℂ}
    (h_comp : ∀ t, c t • (G t).adjoint ∘ₗ u t = period)
    (h_norm : ∀ t, (‖c t‖ : ℂ) ^ 2 = C / value t) :
    value t₀ ≠ 0 ∧
    let compOp (t : T) := (O t).comparisonOperator (G t) a hk
    let pulledBack := (O t₀).pullbackComparison (u t₀) (compOp t₀)
    (∀ y, y ≠ 0 → 0 < inner ℂ y (pulledBack y)) ∧
    ∀ t x y, inner ℂ (u t x) (compOp t (u t y)) =
      value t / value t₀ * inner ℂ x (pulledBack y) := by
  have h_adjoint t := MatrixAlgebra.ne_zero_and_adjoint_apply_eq_inv_smul_of_smul_comp_eq
    (u t) (G t) period h_source h_period (h_comp t)
  have h_constant_ne : C ≠ 0 := fun h_zero ↦ by simpa [h_zero, (h_adjoint t₀).1] using h_norm t₀
  have h_ratio t : value t / value t₀ = (‖c t₀‖ : ℂ) ^ 2 / (‖c t‖ : ℂ) ^ 2 := by
    rw [h_norm t₀, h_norm t, div_div_div_cancel_left' _ _ h_constant_ne]
  have h_value : value t₀ ≠ 0 := fun h_zero ↦ by simpa [h_zero, (h_adjoint t₀).1] using h_norm t₀
  let A : ℝ := a * (hk : ℝ) ^ 2
  have hA : 0 < A :=
    mul_pos (Nat.cast_pos.2 ha) (sq_pos_of_ne_zero (Int.cast_ne_zero.2 hhk))
  have h_pairing t := MatrixAlgebra.inner_smul_comp_adjoint_pos_and_ratio
    (u t) (u t₀) (G t) (G t₀) period h_period A hA
    (h_adjoint t₀).1 (h_adjoint t).2 (h_adjoint t₀).2
  refine ⟨h_value, fun y hy ↦ ?_, fun t x y ↦ ?_⟩
  · rw [pullbackComparison, comp_apply, (u t₀).adjoint_inner_right]
    simpa only [comparisonOperator, A, comp_apply, Complex.ofReal_mul, Complex.ofReal_pow,
      Complex.ofReal_natCast, Complex.ofReal_intCast] using (h_pairing t₀).1 y hy
  · rw [pullbackComparison, comp_apply, (u t₀).adjoint_inner_right, h_ratio t]
    simpa only [comparisonOperator, A, comp_apply, Complex.ofReal_mul, Complex.ofReal_pow,
      Complex.ofReal_natCast, Complex.ofReal_intCast] using (h_pairing t).2 x y

/-- If the scaled adjoint of the gluing map sends the lift to an injective
period map, the comparison operator inherits the orthogonality of the glued
period images to the false lifts.
Formerly `New.Data.comparisonOp_isOrthogonalToFalseLifts` used the standard
period identity. -/
theorem comparisonOperator_isOrthogonalToFalseLifts_of_period
    {E r n S U : Type} [Field E] [CMType E] [WeilData E]
    [Fintype r] [DecidableEq r] [Fintype n] [DecidableEq n]
    [AddCommGroup S] [Module ℂ S] [Module.Finite ℂ S]
    [NormedAddCommGroup U] [InnerProductSpace ℂ U] [Module.Finite ℂ U]
    (O : DescentPair E r n) (u : S →ₗ[ℂ] O.FormV) (G : U →ₗ[ℂ] O.FormV)
    (period : S →ₗ[ℂ] U) (a : ℕ) (hk : ℤ) (e₀ : MonoidAlgebra ℂ (O.ChosenGL r))
    (h_source : Module.finrank ℂ S ≠ 0) (h_period : Function.Injective period)
    {c : ℂ} (h_comp : c • G.adjoint ∘ₗ u = period)
    (h_orthogonal : ∀ x, O.IsOrthogonalToFalseLifts e₀ u.rangeᗮ (G (period x)))
    (z : u.range) :
    O.IsOrthogonalToFalseLifts e₀ u.rangeᗮ (O.comparisonOperator G a hk z) := by
  have h_adjoint := MatrixAlgebra.ne_zero_and_adjoint_apply_eq_inv_smul_of_smul_comp_eq
    u G period h_source h_period h_comp
  exact O.isOrthogonalToFalseLifts_smul_comp_adjoint u G period (a * hk ^ 2 : ℂ)
    e₀ h_adjoint.2 h_orthogonal z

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
  simpa only [glue, gluingLevel, hookNumberMinus] using!
    comparisonOperator_mem_integralForm_of_productForms
    (I := Exchange.ChoiceIndex D.RowIndex D.m j D.reducedHalfGap D.piM (D.untwistedModulus 2) ×
      Exchange.SecondFactorClasses D.RowIndex D.m D.t D.r D.piM)
    (splittingV j ϑ) (fun i ↦ i.1.1) (fun i ↦ glueLattice j ϑ L i.1)
    (fun i ↦ by
      have h_glued := hL i.1.1
      exact { h_glued with }) (fun i ↦ i.2.out)
    (fun i h ↦ firstFactor (bases := bases) j ϑ i.1 h)
    (fun w : D.ChosenPlace 0 ↦ ⟨0, w⟩) Subtype.val_injective (D.card_chosenPlace 0)
    (fun w ↦ D.q_eq_levelPrime w.property.right) h_size (M := D.M) hM
    D.chosenGroupOrder (D.card_classAut_dvd_chosenGroupOrder h_rank levelOf_le_stdLevel) ι
    (fun ι' i h ↦
      let _ : PadicPlace p := ι'
      weylGauge_firstFactor_le_one (bases := bases) (h_bases := h_bases) j ϑ i.1 h p hp) hφ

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
  have h_comp (ϑ : ClassField.Twist D.E (D.M * D.N)) :
      c ϑ • (glue (bases := bases) j ϑ L).adjoint ∘ₗ D.goodLift ϑ j = period :=
    twistFactor_smul_adjoint_glue_comp (bases := bases) j ϑ L hL h_series
  refine ⟨ThetaLift.DescentPair.comparisonOperator_pairing_of_period
    (fun (ϑ : ClassField.Twist D.E (D.M * D.N)) ↦ D.descentPair ϑ j)
    (fun ϑ ↦ D.goodLift ϑ j) (fun ϑ ↦ glue (bases := bases) j ϑ L) period
    1 D.chosenGroupOrder (hookNumberMinus j) (NeZero.pos _) (ne_of_gt hookNumber_pos)
    h_source h_period h_comp (fun ϑ ↦ (hc ϑ).1), ?_⟩
  intro ϑ z
  exact (D.descentPair ϑ j).comparisonOperator_isOrthogonalToFalseLifts_of_period
    (D.goodLift ϑ j) (glue (bases := bases) j ϑ L) period D.chosenGroupOrder
    (hookNumberMinus j) D.e₀ h_source h_period (h_comp ϑ)
    (isOrthogonalToFalseLifts_glue_periodLift (bases := bases) j ϑ L hL h_series) z

/-- The comparison pairing at a twist is the Hecke-value ratio times the untwisted
pairing. The untwisted Hecke value is nonzero and the untwisted pullback is positive
on nonzero good forms. -/
theorem comparisonOp_pairing (bases : (Exchange.ShortRowBases D.m D.piM)) (j : D.LiftIndex)
    (h_source : finrank ℂ (D.GoodForm (D.spaceW j)) ≠ 0) (L : GluingLattices j)
    (hL : ∀ s, (splittingV j 1).IsGlued s (L s)) :
    heckeValueProd j 1 ≠ 0 ∧
    let U (ϑ : (ClassField.Twist D.E (D.M * D.N))) := (D.descentPair ϑ j).comparisonOperator (glue (bases := bases) j ϑ L)
      D.chosenGroupOrder (hookNumberMinus j)
    let U₀ := (D.descentPair (1 : (ClassField.Twist D.E (D.M * D.N))) j).pullbackComparison (D.goodLift (1 : (ClassField.Twist D.E (D.M * D.N))) j) (U 1)
    (∀ y : D.GoodForm (D.spaceW j), y ≠ 0 → 0 < inner ℂ y (U₀ y)) ∧
    ∀ (ϑ : (ClassField.Twist D.E (D.M * D.N))) (y' y : D.GoodForm (D.spaceW j)),
      inner ℂ (D.goodLift ϑ j y') (U ϑ (D.goodLift ϑ j y)) =
        heckeValueProd j ϑ / heckeValueProd j 1 * inner ℂ y' (U₀ y) := by
  exact (comparisonOp_pairing_and_isOrthogonalToFalseLifts bases j h_source L hL).1

/-- The comparison operator sends the range of the lift to forms orthogonal to the false lifts.
Here the adjoint of the gluing map on a lift is determined by the common period map. -/
theorem comparisonOp_isOrthogonalToFalseLifts (bases : (Exchange.ShortRowBases D.m D.piM)) (j : D.LiftIndex)
    (h_source : finrank ℂ (D.GoodForm (D.spaceW j)) ≠ 0) (L : GluingLattices j)
    (hL : ∀ s, (splittingV j 1).IsGlued s (L s)) (ϑ : (ClassField.Twist D.E (D.M * D.N)))
    (z : (D.goodLift ϑ j).range) :
    IsOrthogonalToFalseLifts (D.descentPair ϑ j) D.e₀ (D.goodLift ϑ j).rangeᗮ
      ((D.descentPair ϑ j).comparisonOperator (glue (bases := bases) j ϑ L)
        D.chosenGroupOrder (hookNumberMinus j) z) := by
  exact (comparisonOp_pairing_and_isOrthogonalToFalseLifts bases j h_source L hL).2 ϑ z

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
  simpa only [glue, hookNumberMinus] using!
    normSqAt_comparisonOperator_le_of_productForms
      (I := Exchange.ChoiceIndex D.RowIndex D.m j D.reducedHalfGap D.piM (D.untwistedModulus 2) ×
        Exchange.SecondFactorClasses D.RowIndex D.m D.t D.r D.piM)
      (splittingV j 1) (fun i ↦ gluingLevel j 1 i.1.1) (fun i ↦ glueLattice j 1 L i.1)
      (fun i ↦ i.2.out) (fun i h ↦ firstFactor (bases := bases) j 1 i.1 h)
      (M := D.M) (A := D.chosenGroupOrder) NeZero.one_le h_second (g := D.gap)
      (fun τ i ↦ SchurModule.negativeColumnCount_targetParameterAt_le D.k_pos
        (D.weight τ) D.halfGap D.t j.property.1 (D.r - i))
      (b := D.b) (T := D.f * D.m * D.b * D.logB ^ 2)
      ((Nat.cast_le.2 (card_stdClasses_levelGroup_le_of_mem_levelModulus
        (D.descentPair (1 : ClassField.Twist D.E (D.M * D.N)) j) hπ)).trans (h_class h_rank))
      (fun i ↦ (Nat.cast_le.2 (card_stdClasses_rowFixingLevel_le_of_mem_levelModulus
        (splittingV j 1) i.1.1 hπ)).trans (h_class h_firstRank))
      (fun h ↦ Nat.le_of_dvd (NeZero.pos _)
        (D.card_classAut_dvd_chosenGroupOrder h_rank levelOf_le_stdLevel h))
      (fun i h τ ↦ weylNormSq_firstFactor_le (bases := bases) (h_bases := h_bases) j i.1 h τ)
      (M_pow_denominatorExponent_sq_mul_le_exp j) (by simpa using D.le_of_hasLogBound) φ σ

end Gluing

end New.Data
