module

public import New.ThetaLift.SingleLifts.DescentPairOfData
public import AutomorphicTheory.ThetaLift.DescentPair.DescentPairSplitPlaces
public import New.LowerBound.ChainDeterminants.RallisProductDeterminant
public import New.LowerBound.ComparisonOperators.GluingMaps
public import New.LowerBound.HeckeValues.MainPairReciprocal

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

namespace New.Data

open Matrix NumberField Function ComplexConjugate IsAlgClosed Module Real Finset DescentPair Rows
open LinearMap Space «GL» LevelPlaces.LevelForm Selmer IsUltrametricDist
open scoped ComplexOrder

/-- Let `u : U → V` be an injective linear map of finite-dimensional complex inner product spaces,
`pr` the orthogonal projection of `V` to the range of `u`, and `T` an operator on `V`. The
determinant of `pr T` on the range of `u`, times `u.normDet ^ 2 = det (u* u)`, is `det (u* T u)`. -/
lemma normDet_sq_mul_det_compression {U V : Type}
    [NormedAddCommGroup U] [InnerProductSpace ℂ U] [Module.Finite ℂ U]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [Module.Finite ℂ V]
    (T : End ℂ V) {u : U →ₗ[ℂ] V} (hu : Injective u) :
    u.normDet ^ 2 * (u.range.orthogonalProjectionOnto.toLinearMap ∘ₗ T.domRestrict u.range).det =
      (u.adjoint ∘ₗ T ∘ₗ u).det := by
  -- `u*` kills the orthogonal complement of the range, so `u* u (u⁻¹ pr T u) = u* T u`.
  let e : U ≃ₗ[ℂ] u.range := .ofInjective u hu
  let S : End ℂ u.range := u.range.orthogonalProjectionOnto.toLinearMap ∘ₗ T.domRestrict u.range
  have h_apply (z : u.range) : u (e.symm z) = z := congrArg Subtype.val (e.apply_symm_apply z)
  have h_comp : u.adjoint ∘ₗ T ∘ₗ u =
      (u.adjoint ∘ₗ u) ∘ₗ (e.symm.toLinearMap ∘ₗ S ∘ₗ e.symm.symm.toLinearMap) := by
    refine LinearMap.ext fun y ↦ ext_inner_left ℂ fun x ↦ ?_
    have h_proj : inner ℂ (u x) (u.range.starProjection (T (u y))) = inner ℂ (u x) (T (u y)) :=
      u.range.inner_orthogonalProjectionOnto_eq_of_mem_left ⟨u x, x, rfl⟩ (T (u y))
    simpa [adjoint_inner_right, h_apply, S, e] using h_proj.symm
  rw [h_comp, det_comp, LinearMap.det_conj, ← normDet_sq, RCLike.ofReal_pow]
  rfl

/-- If every eigenvalue `α` of `u` satisfies `‖f α‖ ≤ B`, then `‖f u.det‖ ≤ B ^ finrank ℂ L`.
The determinant is the product of the roots of the characteristic polynomial, with multiplicity. -/
lemma norm_map_det_le_pow {K L : Type} [NormedField K] [AddCommGroup L] [Module ℂ L]
    [Module.Finite ℂ L] (f : ℂ →+* K) (u : End ℂ L) {B : ℝ}
    (h_eigen : ∀ (α : ℂ) (z : L), u.HasEigenvector α z → ‖f α‖ ≤ B) :
    ‖f u.det‖ ≤ B ^ finrank ℂ L := by
  let N : ℂ →* ℝ := (normHom (α := K)).toMonoidHom.comp f.toMonoidHom
  change N u.det ≤ B ^ finrank ℂ L
  rw [End.det_eq_prod_roots_charpoly_of_splits (splits _), map_multiset_prod,
    ← u.charpoly_natDegree, ← card_roots_eq_natDegree]
  refine Multiset.prod_map_le_pow_card (fun α _ ↦ norm_nonneg (f α)) fun α hα ↦ ?_
  obtain ⟨z, hz⟩ := ((End.hasEigenvalue_iff_isRoot_charpoly u α).2
    (Polynomial.isRoot_of_mem_roots hα)).exists_hasEigenvector
  exact h_eigen α z hz

open AutomorphicForm.LevelPlaces AutomorphicForm.LevelPlaces.LevelForm in
/-- Multiplying a form on the space `V` of a descent pair `O` by `c` multiplies its squared norm
`normSqAt` at an automorphism `σ` of `ℂ` by `‖σ c‖ ^ 2`. -/
lemma _root_.AutomorphicForm.LevelPlaces.LevelForm.normSqAt_smul {E r n : Type} [Field E] [CMType E]
    [WeilData E] [Fintype r] [DecidableEq r] [Fintype n] [DecidableEq n] {O : DescentPair E r n}
    (c : ℂ) (φ : O.FormV) (σ : ℂ ≃+* ℂ) :
    (c • φ).normSqAt σ = ‖σ c‖ ^ 2 * φ.normSqAt σ := by
  rw [normSqAt, normSqAt, mul_classSum]
  exact congrArg _ (funext fun g ↦ weylNormSq_comp_smul (φ g) σ c)

open AutomorphicForm.LevelPlaces AutomorphicForm.LevelPlaces.LevelForm in
/-- The squared norm `φ.normSqAt σ` of a form (the weighted sum over classes of the squared norms
of the values after applying `σ`) is not negative. -/
lemma _root_.AutomorphicForm.LevelPlaces.LevelForm.normSqAt_nonneg {E r n : Type} [Field E] [CMType E]
    [WeilData E] [Fintype r] [DecidableEq r] [Fintype n] [DecidableEq n] {O : DescentPair E r n}
    (φ : O.FormV) (σ : ℂ ≃+* ℂ) :
    0 ≤ φ.normSqAt σ := by
  rw [normSqAt, classSum]
  exact finsum_nonneg fun _ ↦ smul_nonneg (by positivity) (weylNormSq_nonneg _)

open AutomorphicForm.LevelPlaces AutomorphicForm.LevelPlaces.LevelForm in
/-- Let `E` be a CM field with a CM type and Weil data, and `O` a descent pair over `E`: the datum
of a lift from a hermitian space `W` with basis indexed by `r` to the standard space `V` with basis
indexed by `n`. For `φ ≠ 0` in `O.FormV`, the algebraic forms on `V` of the weight and level of `O`,
the squared norm `φ.normSqAt σ` is positive at every automorphism `σ` of `ℂ`. -/
lemma _root_.AutomorphicForm.LevelPlaces.LevelForm.normSqAt_pos {E r n : Type} [Field E] [CMType E]
    [WeilData E] [Fintype r] [DecidableEq r] [Fintype n] [DecidableEq n] {O : DescentPair E r n}
    {φ : O.FormV} (hφ : φ ≠ 0) (σ : ℂ ≃+* ℂ) :
    0 < φ.normSqAt σ := by
  obtain ⟨c, hc⟩ : ∃ c : StdClasses (levelOf O.placeAt
    (descentResidueLevel O.toLevelPlaces O.incl)),
      φ c.out ≠ 0 := by
    by_contra! h
    exact hφ (levelSpace_ext_doubleCosets Quot.out_eq h)
  exact classSum_pos (c := c) (by simp)
    (weylGramOver_posDef.re_dotProduct_pos (by simpa [funext_iff] using hc : σ ∘ φ c.out ≠ 0))

open ThetaLift.DescentPair in
/-- A nonzero form `φ` in the space `O.FormV` of forms on `V` of a descent pair `O` over the CM
field `E` can be scaled to valuation `0` at a place `ι` (an embedding `ι.ιₚ` of `ℂ` into `ℂ_[p]`):
there is `c ≠ 0` such that `c • φ` is integral at `ι`, and `α • c • φ` is integral only if
`‖ι.ιₚ α‖ ≤ 1`. -/
lemma _root_.ThetaLift.DescentPair.exists_smul_mem_integralForm_maximal {E r n : Type} [Field E]
    [CMType E] [WeilData E] [Fintype r] [DecidableEq r] [Fintype n] [DecidableEq n]
    {O : DescentPair E r n} {φ : O.FormV} (hφ : φ ≠ 0) {p : ℕ} [Fact p.Prime] (ι : PadicPlace p) :
    ∃ c : ℂ, c ≠ 0 ∧ c • φ ∈ IntegralForm ι ∧
      ∀ α : ℂ, α • c • φ ∈ IntegralForm ι → ‖ι.ιₚ α‖ ≤ 1 := by
  -- Divide by a coordinate of least valuation at representatives that are integral above `p`.
  let K : Subgroup (Gf E n) := levelOf O.placeAt (descentResidueLevel O.toLevelPlaces O.incl)
  obtain ⟨s, hs_mk, hs_int⟩ := exists_reps_integralAbove (K := K) p
  obtain ⟨x₁, hx₁⟩ : ∃ x : StdClasses K × WeylIndex n O.columnCount, φ (s x.1) x.2 ≠ 0 := by
    by_contra! h
    exact hφ (levelSpace_ext_doubleCosets hs_mk fun q ↦ funext fun i ↦ h (q, i))
  have : Nonempty (StdClasses K × WeylIndex n O.columnCount) := ⟨x₁⟩
  obtain ⟨x, h_max⟩ :=
    Finite.exists_max fun y : StdClasses K × WeylIndex n O.columnCount ↦ ‖ι.ιₚ (φ (s y.1) y.2)‖
  have hx : 0 < ‖ι.ιₚ (φ (s x.1) x.2)‖ := lt_of_lt_of_le (by simpa using hx₁) (h_max x₁)
  have hx_ne : φ (s x.1) x.2 ≠ 0 := by simpa using hx
  have h_smul (c : ℂ) (ψ : O.FormV) (g : Gf E n) : (c • ψ) g = c • ψ g := rfl
  refine ⟨(φ (s x.1) x.2)⁻¹, inv_ne_zero hx_ne, fun g ↦ ?_, fun α hα ↦ ?_⟩
  · -- Write `g = γ (s q) k` with `γ` rational and `k` in the level; the gauge is that at `s q`.
    let q : StdClasses K := DoubleCoset.mk _ _ g
    let ψ : O.FormV := (φ (s x.1) x.2)⁻¹ • φ
    obtain ⟨_, ⟨γ, rfl⟩, k, hk, hg⟩ :
        ∃ γ' ∈ (stdSpace E n).Γf, ∃ k ∈ K, g = γ' * s q * k :=
      (DoubleCoset.eq ..).1 (hs_mk q)
    have h_char : ‖ι.ιₚ (O.levelChar ⟨k, hk⟩)‖ = 1 :=
      (ι.ιₚ.isOfFinOrder (LevelPlaces.isOfFinOrder_level_char _)).norm_eq_one
    have h_bound (i : WeylIndex n O.columnCount) : ‖ι.ιₚ (ψ (s q) i)‖ ≤ 1 := by
      simpa [ψ, h_smul, ← div_eq_inv_mul] using (div_le_one hx).2 (h_max (q, i))
    have h_value : ψ g =
        O.levelChar ⟨k, hk⟩ • (stdSpace E n).weightRep O.columnCount O.detExp γ (ψ (s q)) := by
      rw [hg]
      exact levelSpace_smoothFormRep_apply ψ.2 γ (s q) ⟨k, hk⟩
    calc weylGauge O.columnCount O.detExp g (ψ g)
      _ = weylGauge O.columnCount O.detExp (s q) (ψ (s q)) := by
        rw [h_value, weylGauge_smul, h_char, one_mul, hg,
          weylGauge_mul_of_mem_integralAbove _ (stdLevel_le_localLevel (levelOf_le_stdLevel hk)),
            weylGauge_embFin]
      _ ≤ 1 := (weylGauge_le_one_iff _ (hs_int q)).2 h_bound
  · simpa [h_smul, hx_ne] using (weylGauge_le_one_iff _ (hs_int x.1)).1 (hα (s x.1)) x.2

section Operator

variable {P : Parameters} {D : Data P}

/-- The untwisted pullback is `Θ₁.adjoint ∘ₗ U 1 ∘ₗ Θ₁`, where `Θ₁ = D.goodLift 1 j`. -/
noncomputable def untwistedComparison (j : D.LiftIndex)
    (U : ∀ ϑ : D.Twist, End ℂ (D.descentPair ϑ j).FormV) : End ℂ (D.GoodForm (D.spaceW j)) :=
  (D.goodLift (1 : D.Twist) j).adjoint ∘ₗ U 1 ∘ₗ D.goodLift (1 : D.Twist) j

/-- A comparison operator for the lift from `W_j`: a family of operators `U_ϑ` on the forms on `V_j`
through which the lifts `Θ_ϑ = D.goodLift ϑ j` at the twists `ϑ` are compared with the untwisted
one. In the bound, `f = D.f` is the number of infinite places, `m = D.m` the number of lifts in the
chain and `b = D.b`, with `log b = D.logB`, the weight at the infinite places in `D.bPlaces`. -/
structure IsComparisonOperator (j : D.LiftIndex)
    (U : ∀ ϑ : D.Twist, End ℂ (D.descentPair ϑ j).FormV) : Prop where
  /-- The ratio of the twisted to the untwisted Hecke values of the lift is not `0`. -/
  ratio_ne_zero (ϑ : D.Twist) : heckeValueProd j ϑ / heckeValueProd j 1 ≠ 0
  /-- `⟨Θ_ϑ y', U_ϑ Θ_ϑ y⟩` is this ratio times `⟨y', U° y⟩`, for a positive definite operator `U°`
  on the good forms that does not depend on `ϑ`. The shape of the ratio is given by
  `heckeValueRatioFactors`. -/
  untwistedComparison_spec :
    let U₀ := untwistedComparison j U
    (∀ y : D.GoodForm (D.spaceW j), y ≠ 0 → 0 < inner ℂ y (U₀ y)) ∧
    ∀ (ϑ : D.Twist) (y' y : D.GoodForm (D.spaceW j)),
      inner ℂ (D.goodLift ϑ j y') (U ϑ (D.goodLift ϑ j y)) =
        heckeValueProd j ϑ / heckeValueProd j 1 * inner ℂ y' (U₀ y)
  /-- `U_ϑ` takes lifts to forms that are orthogonal to the false lifts
  (`IsOrthogonalToFalseLifts`). -/
  isOrthogonalToFalseLifts (ϑ : D.Twist) (z : (D.goodLift ϑ j).range) :
    IsOrthogonalToFalseLifts (D.descentPair ϑ j) D.e₀ (D.goodLift ϑ j).rangeᗮ (U ϑ z)
  /-- `U_ϑ` keeps integrality above every prime that does not divide `ϑ.normQ`, the product
  of the norms of the places in the set `Q` of `ϑ`. -/
  mem_integralForm (ϑ : D.Twist) (p : ℕ) [Fact p.Prime] (ι : PadicPlace p)
    (hp : p.Coprime ϑ.normQ) : ∀ φ ∈ IntegralForm ι, U ϑ φ ∈ IntegralForm ι
  /-- `U_1` multiplies norms at every `σ` by at most `exp (3 f m b log² b)`. -/
  normSqAt_le (φ : (D.descentPair (1 : D.Twist) j).FormV) (σ : ℂ ≃+* ℂ) :
    (U 1 φ).normSqAt σ ≤ exp (3 * (D.f * D.m * D.b * D.logB ^ 2)) ^ 2 * φ.normSqAt σ

/-- The operator `U_ϑ = n_Aut hk² glue_ϑ glue_ϑ*` on the forms on `V_j`. Here `glue_ϑ = glue j ϑ L`
is the linear map that builds a form on `V_j` from a tuple of forms on `V°`,
`hk = hookNumberMinus j` is the hook number of the diagram `μ⁻` (the weight of the forms on `V°`),
and `n_Aut = D.chosenGroupOrder` is a multiple of the orders of all stabilisers. -/
noncomputable def comparisonOp (bases : D.ShortRowBases) (j : D.LiftIndex) (L : GluingLattices j) (ϑ : D.Twist) : End ℂ (D.descentPair ϑ j).FormV :=
  (D.chosenGroupOrder * hookNumberMinus j ^ 2 : ℂ) •
    glue (bases := bases) j ϑ L ∘ₗ (glue (bases := bases) j ϑ L).adjoint

/-- The normalized Hecke product is `heckeValueProd j ϑ / heckeValueProd j 1 = ‖c 1‖² / ‖c ϑ‖²`.
Here `c` is the supplied third-exchange coefficient and `c 1 ≠ 0`. -/
lemma heckeValueProd_div_eq (j : D.LiftIndex) (ϑ : D.Twist) {C : ℂ} {c : D.Twist → ℂ}
    (h_norm : ∀ ϑ : D.Twist, (‖c ϑ‖ : ℂ) ^ 2 = C / heckeValueProd j ϑ)
    (h_one : c 1 ≠ 0) :
    heckeValueProd j ϑ / heckeValueProd j 1 = (‖c 1‖ : ℂ) ^ 2 / (‖c ϑ‖ : ℂ) ^ 2 := by
  have hC : C ≠ 0 := fun h ↦ by simpa [h, h_one] using h_norm 1
  rw [h_norm, h_norm, div_div_div_cancel_left' _ _ hC]

/-- The adjoint gluing map takes the lift of `y` at `ϑ` to the period map multiplied by the
inverse of the supplied third-exchange coefficient. -/
lemma adjoint_glue_goodLift (bases : D.ShortRowBases) (j : D.LiftIndex) (ϑ : D.Twist) (L : GluingLattices j)
    (hL : ∀ s, (splittingV j 1).IsGlued s (L s)) {c : D.Twist → ℂ}
    (h_series : ∀ (ϑ : D.Twist) (i : ChoiceIndex j) (g : G D.E (D.signsW j)),
      c ϑ * thirdExchangeLeftSide (bases := bases) ϑ j i g = traceDatumCarrierPeriod (bases := bases) j i g)
    (y : D.GoodForm (D.spaceW j)) :
    (glue (bases := bases) j ϑ L).adjoint (D.goodLift ϑ j y) = (c ϑ)⁻¹ • periodLift (bases := bases) j L (c 1) y := by
  rw [eq_inv_smul_iff₀ (twistFactor_ne_zero (bases := bases) j ϑ L hL h_series)]
  exact LinearMap.congr_fun (twistFactor_smul_adjoint_glue_comp (bases := bases) j ϑ L hL h_series) y

end Operator

/-- Let `D` be the data of the chain of lifts, `1 ≤ j ≤ D.m`, `ϑ` a twist, and `y'`, `y` good forms
on the hermitian space `W_j = D.spaceW j`. Let `Θ_ϑ = D.goodLift ϑ j` be the theta lift to forms on
the definite space `V_j`, and `glue_ϑ = glue j ϑ L` the linear map that builds a form on `V_j` from a
tuple of forms on the smaller definite space `V°`, with adjoint `glue_ϑ*`. For
`U_ϑ = comparisonOp j L ϑ = n_Aut hk² glue_ϑ glue_ϑ*` we have `⟨Θ_ϑ y', U_ϑ Θ_ϑ y⟩ = n_Aut hk²
|c′_ϑ|⁻² ⟨Θ° y', Θ° y⟩`. Here `n_Aut = D.chosenGroupOrder` is a multiple of the orders of all
stabilisers, `hk = hookNumberMinus j` is the hook number of the weight of the forms on `V°`, and
`c′_ϑ = c ϑ` is the supplied third-exchange coefficient. The common map is
`Θ° = periodLift j L (c 1)`. -/
lemma inner_goodLift_comparisonOp {P : Parameters} {D : Data P} (bases : D.ShortRowBases) (j : D.LiftIndex) (ϑ : D.Twist)
    (L : GluingLattices j) (hL : ∀ s, (splittingV j 1).IsGlued s (L s)) {c : D.Twist → ℂ}
    (h_series : ∀ (ϑ : D.Twist) (i : ChoiceIndex j) (g : G D.E (D.signsW j)),
      c ϑ * thirdExchangeLeftSide (bases := bases) ϑ j i g = traceDatumCarrierPeriod (bases := bases) j i g)
    (y' y : D.GoodForm (D.spaceW j)) :
    inner ℂ (D.goodLift ϑ j y') (comparisonOp (bases := bases) j L ϑ (D.goodLift ϑ j y)) =
      D.chosenGroupOrder * hookNumberMinus j ^ 2 / ‖c ϑ‖ ^ 2 *
        inner ℂ (periodLift (bases := bases) j L (c 1) y') (periodLift (bases := bases) j L (c 1) y) := by
  calc
    _ = D.chosenGroupOrder * hookNumberMinus j ^ 2 *
        inner ℂ ((glue (bases := bases) j ϑ L).adjoint (D.goodLift ϑ j y'))
          ((glue (bases := bases) j ϑ L).adjoint (D.goodLift ϑ j y)) := by
      simp only [comparisonOp, LinearMap.smul_apply, inner_smul_right, LinearMap.comp_apply,
        adjoint_inner_left]
    _ = _ := by
      rw [adjoint_glue_goodLift (bases := bases) j ϑ L hL h_series, adjoint_glue_goodLift (bases := bases) j ϑ L hL h_series, inner_smul_left,
        inner_smul_right, ← Complex.conj_mul', map_inv₀]
      ring

/-- Let `D` be the data of the chain of lifts, `1 ≤ j ≤ D.m` and `ϑ` a twist. Let `z` be a lift: a
form on `V_j` in the range of the theta lift `D.goodLift ϑ j` of the good forms on `W_j`;
`D.descentPair ϑ j` is the datum of this lift. Then the image of `z` under `comparisonOp j L ϑ`, a
positive multiple of the gluing map `glue j ϑ L` after its adjoint, is orthogonal to the false
lifts. -/
lemma isOrthogonalToFalseLifts_comparisonOp {P : Parameters} {D : Data P} (bases : D.ShortRowBases) {j : D.LiftIndex}
    {ϑ : D.Twist} (L : GluingLattices j) (hL : ∀ s, (splittingV j 1).IsGlued s (L s)) {c : D.Twist → ℂ}
    (h_series : ∀ (ϑ : D.Twist) (i : ChoiceIndex j) (g : G D.E (D.signsW j)),
      c ϑ * thirdExchangeLeftSide (bases := bases) ϑ j i g = traceDatumCarrierPeriod (bases := bases) j i g)
    (z : (D.goodLift ϑ j).range) :
    IsOrthogonalToFalseLifts (D.descentPair ϑ j) D.e₀ (D.goodLift ϑ j).rangeᗮ
      (comparisonOp (bases := bases) j L ϑ z) := by
  obtain ⟨y, hy⟩ := LinearMap.mem_range.1 z.2
  have h_op : comparisonOp (bases := bases) j L ϑ z = ((D.chosenGroupOrder : ℂ) * hookNumberMinus j ^ 2 *
      (c ϑ)⁻¹) • glue (bases := bases) j ϑ L (periodLift (bases := bases) j L (c 1) y) := by
    rw [← hy, comparisonOp, LinearMap.smul_apply, LinearMap.comp_apply,
      adjoint_glue_goodLift (bases := bases) j ϑ L hL h_series, map_smul, smul_smul]
  intro w hw hS
  rw [h_op]
  exact Submodule.smul_mem _ _ (isOrthogonalToFalseLifts_glue_periodLift (bases := bases) j ϑ L hL h_series y w hw hS)

variable {P : Parameters} {D : Data P}

section Gluing

/-- The index set of the frame of tuples of forms on `V°`: an index `ChoiceIndex j` of a component
of the tuple (a matrix modulo `D.piM ^ 2` with a row choice), a class of `U(V°)` at principal level
`D.piM ^ 2`, and a basis tensor of the shape `μ⁻ = (untwistedDescentPair j).colsMinus`, the column
counts of the negative sign for the descent pair at the trivial twist. -/
abbrev TightFrameIndex (j : D.LiftIndex) : Type :=
  (ChoiceIndex j × D.SecondFactorClasses) ×
    ColumnFilling (fun _ ↦ D.SecondFactorIndex) (untwistedDescentPair j).colsMinus

open scoped Classical in
/-- For the integer frame vector `v` of `T`, the moved vector is
`star (weightRep κ 0 γ⁻¹ (star v))`, where `κ = (untwistedDescentPair j).colsMinus`. -/
noncomputable def movedTightFrameVector (j : D.LiftIndex)
    (γ : U (stdSpace D.E D.SecondFactorIndex).J)
    (T : ColumnFilling (fun _ ↦ D.SecondFactorIndex) (untwistedDescentPair j).colsMinus) :
    WeylIndex D.SecondFactorIndex (untwistedDescentPair j).colsMinus → ℂ :=
  star ((stdSpace D.E D.SecondFactorIndex).weightRep (untwistedDescentPair j).colsMinus 0 γ⁻¹
    (star (Int.cast ∘ GL.tightFrameVector T)))

/-- Let `V° = stdSpace D.E D.SecondFactorIndex` be the standard definite hermitian space over the CM
field `D.E` of the data `D`, with basis `D.SecondFactorIndex`. Let `γ` be an element of its rational
unitary group `U (stdSpace D.E D.SecondFactorIndex).J`. Let
`μ⁻ = (untwistedDescentPair j).colsMinus` be the family of Young diagrams, one at each infinite
place and given by its column counts. The group acts by `weightRep μ⁻ 0` on coordinate vectors
indexed by the standard fillings `WeylIndex` of `μ⁻`. The vectors `η T = movedTightFrameVector j γ T`
form a tight frame indexed by fillings `T` of `μ⁻` with increasing columns (`ColumnFilling`). They satisfy (a)
`∑ T, ⟨η T, ξ⟩ η T = hk² ξ` for all `ξ`, where `hk = hookNumberMinus j` is the hook number of `μ⁻`
and `⟨·, ·⟩ = gramForm` is the Hermitian form of the integer Gram matrix; (b) `γ` takes the complex
conjugate of each `η T` to an integer vector; (c) each has squared norm (`weylNormSq`, for that
form) at most `hk²` after every automorphism of `ℂ`. -/
lemma movedTightFrameVector_spec (j : D.LiftIndex)
    (γ : U (stdSpace D.E D.SecondFactorIndex).J) :
    let η := movedTightFrameVector j γ;
      (∀ ξ : WeylIndex D.SecondFactorIndex (untwistedDescentPair j).colsMinus → ℂ,
        ∑ T : ColumnFilling (fun _ ↦ D.SecondFactorIndex) (untwistedDescentPair j).colsMinus,
          gramForm (η T) ξ • η T = (hookNumberMinus j : ℂ) ^ 2 • ξ) ∧
      (∀ T : ColumnFilling (fun _ ↦ D.SecondFactorIndex) (untwistedDescentPair j).colsMinus,
        (stdSpace D.E D.SecondFactorIndex).weightRep (untwistedDescentPair j).colsMinus 0 γ
          (star (η T)) = Int.cast ∘ GL.tightFrameVector T) ∧
      ∀ (T : ColumnFilling (fun _ ↦ D.SecondFactorIndex) (untwistedDescentPair j).colsMinus)
        (σ : ℂ ≃+* ℂ),
        weylNormSq (σ ∘ η T) ≤ (hookNumberMinus j : ℝ) ^ 2 := by
  -- Move the integral frame of `GL.tightFrameVector` by the unitary map `ξ ↦ star (γ⁻¹ (star ξ))`.
  classical
  let W : Type := WeylIndex D.SecondFactorIndex (untwistedDescentPair j).colsMinus → ℂ
  let η := GL.tightFrameVector (n := fun _ ↦ D.SecondFactorIndex)
    (κ := (untwistedDescentPair j).colsMinus)
  obtain ⟨h_sum, h_norm⟩ := GL.tightFrameVector_spec (n := fun _ ↦ D.SecondFactorIndex)
    (κ := (untwistedDescentPair j).colsMinus)
  have h_frame (ξ : W) :
      ∑ T, gramForm (Int.cast ∘ η T) ξ • (Int.cast ∘ η T : W) =
        (hookNumberMinus j : ℂ) ^ 2 • ξ := h_sum ξ
  let ρ : Representation ℂ (U (stdSpace D.E D.SecondFactorIndex).J) W :=
    (stdSpace D.E D.SecondFactorIndex).weightRep (untwistedDescentPair j).colsMinus 0
  let u (δ : U (stdSpace D.E D.SecondFactorIndex).J) : W →ₗ[ℂ] W :=
    { toFun := fun ξ ↦ star (ρ δ (star ξ))
      map_add' ξ ξ' := by rw [star_add, map_add, star_add]
      map_smul' := by simp }
  have h_inv (δ : U (stdSpace D.E D.SecondFactorIndex).J) (ξ : W) : u δ⁻¹ (u δ ξ) = ξ := by simp [u]
  have h_move (T : ColumnFilling (fun _ ↦ D.SecondFactorIndex) (untwistedDescentPair j).colsMinus) :
      movedTightFrameVector j γ T = u γ⁻¹ (Int.cast ∘ η T) := rfl
  dsimp only
  simp only [h_move]
  refine ⟨fun ξ ↦ ?_, fun T ↦ ?_, fun T σ ↦ ?_⟩
  · have h_unitary (ξ' : W) : gramForm (u γ⁻¹ ξ') ξ = gramForm ξ' (u γ ξ) := by
      have h_conj : gramForm (u γ⁻¹ ξ') (u γ⁻¹ (u γ ξ)) =
          gramForm (star (star ξ')) (star (star (u γ ξ))) :=
        gramForm_map_weightRep (e := 0) conj γ⁻¹ (star ξ') (star (u γ ξ))
      rwa [h_inv, star_star, star_star] at h_conj
    calc ∑ T, gramForm (u γ⁻¹ (Int.cast ∘ η T)) ξ • u γ⁻¹ (Int.cast ∘ η T)
      _ = u γ⁻¹ (∑ T, gramForm (Int.cast ∘ η T) (u γ ξ) • Int.cast ∘ η T) := by simp [h_unitary]
      _ = (hookNumberMinus j : ℂ) ^ 2 • ξ := by rw [h_frame, map_smul, h_inv]
  · have h_real : star (Int.cast ∘ η T : W) = Int.cast ∘ η T := funext fun _ ↦ by simp
    simp [u, ρ, h_real]
    rfl
  · -- After `σ` the map `u` is still unitary, and `σ` fixes the integer vector `ξ`.
    let ξ : W := Int.cast ∘ η T
    have h_fix : σ ∘ ξ = ξ := funext fun i ↦ map_intCast σ (η T i)
    have h_value : (weylNormSq (σ ∘ u γ⁻¹ ξ) : ℂ) = weylNormSq (σ ∘ star (star ξ)) := by
      rw [coe_weylNormSq, coe_weylNormSq]
      exact gramForm_map_weightRep (e := 0) (σ.toRingHom.comp conj) γ⁻¹ (star ξ) (star ξ)
    rw [star_star, h_fix] at h_value
    exact (Complex.ofReal_injective h_value).le.trans (h_norm T)

open scoped Classical in
/-- The tuple is `Pi.single a.1 (movedTightFrameVector j (δ a.1.2) a.2)` with the `ℓ²` norm. -/
noncomputable def tightFrameFormTuple (j : D.LiftIndex)
    (δ : D.SecondFactorClasses → U (stdSpace D.E D.SecondFactorIndex).J)
    (a : TightFrameIndex j) : FormTuple j :=
  .toLp 2 (Pi.single a.1 (movedTightFrameVector j (δ a.1.2) a.2))

open scoped Classical in
/-- The integral coordinates at `b = a.1` are `GL.tightFrameVector a.2`. Every other component is zero. -/
noncomputable def tightFrameIntegralCoords (j : D.LiftIndex) (a : TightFrameIndex j)
    (b : ChoiceIndex j × D.SecondFactorClasses) :
    WeylIndex D.SecondFactorIndex (untwistedDescentPair j).colsMinus → ℤ :=
  if b = a.1 then GL.tightFrameVector a.2 else 0

/-- A tuple (`FormTuple j`) has one form for each `i` in the finite set `ChoiceIndex j`, given by
its values at the classes `c` in `D.SecondFactorClasses`, the double cosets of `U(V°)(𝔸_f)` by the
rational points and a principal congruence subgroup. The values are coordinate vectors, indexed by
standard fillings (`WeylIndex`), of the representation `weightRep` whose weight is the family of
Young diagrams `μ⁻ = (untwistedDescentPair j).colsMinus`. Let `δ c` be an element of the rational
unitary group of `V°` for each class `c`. For `f a = tightFrameFormTuple j δ a`, with `a` in
`TightFrameIndex j`, we have (a) `∑ a, ⟨f a, ζ⟩ f a = hk² ζ` for all `ζ`, where `hk` is the hook number of `μ⁻`; (b) `δ c`
takes the complex conjugate of the value of `f a` at `(i, c)` to an integer vector; (c) squared norm
(`formTupleNormSq`) at most `hk²` at every automorphism of `ℂ`. -/
lemma tightFrameFormTuple_spec (j : D.LiftIndex)
    (δ : D.SecondFactorClasses → U (stdSpace D.E D.SecondFactorIndex).J) :
    let f := tightFrameFormTuple j δ;
      (∀ ζ : FormTuple j,
        ∑ a : TightFrameIndex j, inner ℂ (f a) ζ • f a = (hookNumberMinus j : ℂ) ^ 2 • ζ) ∧
      (∀ (a : TightFrameIndex j) (i : ChoiceIndex j) (c : D.SecondFactorClasses),
        (stdSpace D.E D.SecondFactorIndex).weightRep (untwistedDescentPair j).colsMinus 0 (δ c)
          (star (f a (i, c))) = Int.cast ∘ tightFrameIntegralCoords j a (i, c)) ∧
      ∀ (a : TightFrameIndex j) (σ : ℂ ≃+* ℂ),
        formTupleNormSq σ (f a) ≤ (hookNumberMinus j : ℝ) ^ 2 := by
  -- The tuple `f (b, T)` is the vector `η b T` of the moved frame at `b`, and `0` elsewhere.
  classical
  intro f
  let η (b : ChoiceIndex j × D.SecondFactorClasses) := movedTightFrameVector j (δ b.2)
  have h_frame (b : ChoiceIndex j × D.SecondFactorClasses) := (movedTightFrameVector_spec j (δ b.2)).1
  have h_coord (b : ChoiceIndex j × D.SecondFactorClasses) :=
    (movedTightFrameVector_spec j (δ b.2)).2.1
  have h_norm (b : ChoiceIndex j × D.SecondFactorClasses) := (movedTightFrameVector_spec j (δ b.2)).2.2
  -- The metric of `SecondFactorFormValues` is the form of the Gram matrix.
  have h_inner (ξ ξ' : SecondFactorFormValues j) : inner ℂ ξ ξ' = gramForm ξ ξ' :=
    dotProduct_comm ..
  refine ⟨fun ζ ↦ ?_, fun a i c ↦ ?_, fun a σ ↦ ?_⟩
  · have h_coeff (a : TightFrameIndex j) : inner ℂ (f a) ζ = gramForm (η a.1 a.2) (ζ a.1) := by
      rw [← h_inner, PiLp.inner_apply, Fintype.sum_eq_single a.1 fun b hb ↦ by simp [f, tightFrameFormTuple, hb]]
      simp [f, tightFrameFormTuple, η]
    ext1 b
    calc (∑ a : TightFrameIndex j, inner ℂ (f a) ζ • f a) b
      _ = ∑ T, gramForm (η b T) (ζ b) • η b T := by
        simp only [h_coeff]
        simp [Fintype.sum_prod_type (α₁ := ChoiceIndex j × D.SecondFactorClasses), f,
          tightFrameFormTuple, η, Pi.single_apply]
      _ = ((hookNumberMinus j : ℂ) ^ 2 • ζ) b := h_frame b (ζ b)
  · rcases eq_or_ne (i, c) a.1 with hb | hb
    · simpa [f, tightFrameFormTuple, tightFrameIntegralCoords, ← hb] using h_coord (i, c) a.2
    · simp [f, tightFrameFormTuple, tightFrameIntegralCoords, hb]
  · rw [formTupleNormSq, Fintype.sum_eq_single a.1 fun b hb ↦ by simp [f, tightFrameFormTuple, hb, weylNormSq]]
    simpa [f, tightFrameFormTuple, η] using h_norm a.1 a.2 σ

/-- The operator `U_ϑ = comparisonOp j L ϑ` is a sum of operators of rank one: if the tuples `f a`
satisfy `∑ a, ⟨f a, ζ⟩ f a = hk² ζ` for all tuples `ζ` of forms on `V°`, with the hook number
`hk = hookNumberMinus j`, then `U_ϑ φ = ∑ n_Aut ⟨φ′, φ⟩ φ′`. Here `n_Aut = D.chosenGroupOrder` and
`φ′` runs over the glued forms `glue_ϑ (f a) = glue j ϑ L (f a)`. -/
lemma comparisonOp_eq_sum (bases : D.ShortRowBases) {j : D.LiftIndex} {ϑ : D.Twist} {f : TightFrameIndex j → FormTuple j}
    (L : GluingLattices j) (h_frame : ∀ ζ : FormTuple j,
      ∑ a : TightFrameIndex j, inner ℂ (f a) ζ • f a = (hookNumberMinus j : ℂ) ^ 2 • ζ)
    (φ : (D.descentPair ϑ j).FormV) :
    comparisonOp (bases := bases) j L ϑ φ = ∑ a : TightFrameIndex j,
      (D.chosenGroupOrder • inner ℂ (glue (bases := bases) j ϑ L (f a)) φ) • glue (bases := bases) j ϑ L (f a) := by
  have h_sum : ∑ a : TightFrameIndex j, inner ℂ (glue (bases := bases) j ϑ L (f a)) φ • glue (bases := bases) j ϑ L (f a) =
      (hookNumberMinus j : ℂ) ^ 2 • glue (bases := bases) j ϑ L ((glue (bases := bases) j ϑ L).adjoint φ) := by
    simp only [← adjoint_inner_right, ← map_smul, ← map_sum, h_frame]
  simp [comparisonOp, mul_smul, nsmul_eq_mul, ← smul_sum, ← h_sum]

/-- Let `ϑ` be a twist (a tame character of `U(1)`, ramified at a finite set `Q` of places), `p` a
prime that does not divide the product `ϑ.normQ` of the norms of the places in `Q`, and `ι` a ring
homomorphism `ℂ → ℂ_[p]`. A form on `V_j`, the target of the `j`-th lift, is integral at `ι`
(`IntegralForm ι`) if for every `g` the vector `g⁻¹ ι (φ g)` has coordinates of norm at most `1`.
The operator `comparisonOp j L ϑ`, an integer multiple of the gluing map `glue j ϑ L` after its adjoint,
takes integral forms to integral forms. -/
lemma comparisonOp_mem_integralForm (bases : D.ShortRowBases)
    (h_bases : bases.IsShort) {j : D.LiftIndex} {ϑ : D.Twist} {p : ℕ} [Fact p.Prime]
    (L : GluingLattices j) (hL : ∀ s, (splittingV j 1).IsGlued s (L s)) (ι : PadicPlace p) (hp : p.Coprime ϑ.normQ) {φ : (D.descentPair ϑ j).FormV}
    (hφ : φ ∈ IntegralForm ι) :
    comparisonOp (bases := bases) j L ϑ φ ∈ IntegralForm ι := by
  -- Take the frame `f` at representatives that are integral above `p`. The forms `φ′ = glue (f a)`
  -- are integral at `ι` and at its conjugate, so the coefficients `n_Aut ⟨φ′, φ⟩` are integral.
  have h_exists (c : D.SecondFactorClasses) : ∃ γ : U (stdSpace D.E D.SecondFactorIndex).J,
      (stdSpace D.E D.SecondFactorIndex).embFin γ * c.out ∈ integralAbove D.SecondFactorIndex p :=
    (exists_mul_mem_integralAbove p c.out 1).imp fun _ ↦ And.left
  choose δ hδ using h_exists
  let f := tightFrameFormTuple j δ
  obtain ⟨h_frame, h_coord, -⟩ := tightFrameFormTuple_spec j δ
  have h_int (ι' : PadicPlace p) (a : TightFrameIndex j) :
      glue (bases := bases) j ϑ L (f a) ∈ IntegralForm ι' := by
    refine glue_mem_integralForm (bases := bases) (h_bases := h_bases) j ϑ L hL ι' hp fun b ↦ ?_
    have hz := h_coord a b.1 b.2
    -- The gauge at a rational translate is the gauge of the translated vector.
    rw [← weylGauge_embFin, weylGauge_le_one_iff (ι := ⟨ι'.ιₚ.comp conj⟩) _ (hδ b.2), hz]
    simp [IsUltrametricDist.norm_intCast_le_one]
  rw [comparisonOp_eq_sum (bases := bases) L h_frame]
  refine sum_mem fun a _ ↦ ?_
  have h_conj : glue (bases := bases) j ϑ L (f a) ∈ IntegralForm ⟨ι.ιₚ.comp conj⟩ := h_int _ a
  have h_coeff : ‖ι.ιₚ (D.chosenGroupOrder • inner ℂ (glue (bases := bases) j ϑ L (f a)) φ)‖ ≤ 1 :=
    (glue (bases := bases) j ϑ L (f a)).norm_nsmul_inner_le_one φ ι (D.card_classAut_dvd_chosenGroupOrder
      (card_rowIndex_sum_fin_le_two_mul_n D) levelOf_le_stdLevel) h_conj hφ
  exact (IntegralForm ι).smul_mem ⟨_, h_coeff⟩ (h_int ι a)

/-- A tuple of forms on the definite space `V°` has one value for each pair of an index in
`ChoiceIndex j` and a class in `D.SecondFactorClasses`. The number of these pairs, times the square
of `#(TightFrameIndex j) n_Aut hk²`, is at most `exp (2 f m b log² b)`. Here `TightFrameIndex j` is
the set of such pairs together with a filling with increasing columns of the Young diagrams `μ⁻`
that give the weight of the forms on `V°`, `hk = hookNumberMinus j` is the hook number of `μ⁻` and
`n_Aut = D.chosenGroupOrder` is a multiple of the orders of all stabilisers; `f = D.f` is the number
of infinite places, `m = D.m` the number of lifts in the chain and `b = D.b`, with `log b = D.logB`,
the weight at the infinite places in `D.bPlaces`. -/
lemma card_prod_mul_card_tightFrameIndex_mul_sq_le (j : D.LiftIndex) :
    Fintype.card (ChoiceIndex j × D.SecondFactorClasses) *
        (Fintype.card (TightFrameIndex j) * (D.chosenGroupOrder * hookNumberMinus j ^ 2) : ℝ) ^ 2 ≤
      exp (2 * (D.f * D.m * D.b * D.logB ^ 2)) := by
  set A : ℝ := D.f * D.m * D.b * D.logB ^ 2 with hA
  set N : ℝ := Nat.cast (Fintype.card (ChoiceIndex j × D.SecondFactorClasses))
  have h_aut : (1 : ℝ) ≤ D.chosenGroupOrder := mod_cast NeZero.one_le
  have h_classes : (N * D.chosenGroupOrder) ^ 2 ≤ exp A := by
    have hM : (1 : ℝ) ≤ D.M := mod_cast NeZero.one_le
    have hb : 1 ≤ exp D.b := one_le_exp (exp_pos _).le
    -- `M_pow_denominatorExponent_sq_mul_le_exp` has further factors `M` and `exp b`, all of which
    -- are at least `1`.
    calc (N * D.chosenGroupOrder) ^ 2
      _ = (1 ^ (splittingV j 1).denominatorExponent) ^ 2 *
        (1 * (N * (1 * D.chosenGroupOrder)) ^ 2) := by simp
      _ ≤ (D.M ^ (splittingV j 1).denominatorExponent) ^ 2 *
          (exp D.b * (N * (exp D.b * D.chosenGroupOrder)) ^ 2) := by gcongr
      _ ≤ exp A := M_pow_denominatorExponent_sq_mul_le_exp j
  have h_root : N * D.chosenGroupOrder ≤ exp (A / 2) := by
    refine le_of_sq_le_sq ?_ (exp_pos _).le
    rwa [← exp_nat_mul, Nat.cast_two, mul_div_cancel₀ _ two_ne_zero]
  have h_card : N ≤ exp (A / 2) := (le_mul_of_one_le_right (Nat.cast_nonneg _) h_aut).trans h_root
  calc
    _ = N * (N * D.chosenGroupOrder) ^ 2 * (Nat.card (ColumnFilling (fun _ ↦ D.SecondFactorIndex)
        (untwistedDescentPair j).colsMinus) * hookNumberMinus j ^ 2) ^ 2 := by
      rw [Fintype.card_prod _ (ColumnFilling _ _), Nat.card_eq_fintype_card, Nat.cast_mul]
      ring
    _ ≤ exp (A / 2) * exp A * exp (A / 4) ^ 2 := by
      have h_fill := card_columnFilling_mul_hookNumberMinus_sq_le j
      rw [← hA] at h_fill
      grw [h_classes, h_card, h_fill]
    _ = exp (2 * A) := by
      simp only [← exp_nat_mul, ← exp_add]
      ring_nf

/-- Let `φ` be a form on `V_j`, the target of the `j`-th lift at the trivial twist `1`, and
`φ.normSqAt σ` the weighted sum over classes of the squared norms of its values after applying an
automorphism `σ` of `ℂ`. The operator `U_1 = comparisonOp j L 1`, a multiple of the gluing map
`glue j 1 L` after its adjoint, multiplies this number by at most `exp (6 f m b log² b)`. Here
`f = D.f` is the number of infinite places, `m = D.m` the number of lifts and `b = D.b` the weight
parameter, with `log b = D.logB`. -/
lemma normSqAt_comparisonOp_le (bases : D.ShortRowBases)
    (h_bases : bases.IsShort) (j : D.LiftIndex) (L : GluingLattices j)
    (φ : (D.descentPair (1 : D.Twist) j).FormV)
    (σ : ℂ ≃+* ℂ) :
    (comparisonOp (bases := bases) j L 1 φ).normSqAt σ ≤
      exp (3 * (D.f * D.m * D.b * D.logB ^ 2)) ^ 2 * φ.normSqAt σ := by
  -- `U_1 φ` is glued from the tuple `∑ c a • f a` with `c a = n_Aut ⟨glue (f a), φ⟩`.
  -- Cauchy–Schwarz bounds `σ (c a)`, and there are few terms.
  set A : ℝ := D.f * D.m * D.b * D.logB ^ 2
  let f := tightFrameFormTuple j 1
  obtain ⟨h_frame, -, h_norm⟩ := tightFrameFormTuple_spec j 1
  -- `formTupleNormSq` is the sum of the Gram norms `weylNormSq` of the values of a tuple.
  let hk : ℝ := hookNumberMinus j
  let c (a : TightFrameIndex j) : ℂ := D.chosenGroupOrder • inner ℂ (glue (bases := bases) j 1 L (f a)) φ
  let S : ℝ := exp (2 * A) * φ.normSqAt σ
  have h_hook : 0 < hk := Int.cast_pos.2 hookNumber_pos
  have h_normSq_nonneg : 0 ≤ φ.normSqAt σ := φ.normSqAt_nonneg σ
  have h_coeff (a : TightFrameIndex j) : ‖σ (c a)‖ ≤ D.chosenGroupOrder * (√S * hk) := by
    calc ‖σ (c a)‖
      _ = D.chosenGroupOrder * ‖σ (inner ℂ (glue (bases := bases) j 1 L (f a)) φ)‖ := by
        rw [map_nsmul, nsmul_eq_mul, norm_mul, Complex.norm_natCast]
      _ ≤ D.chosenGroupOrder * (√(φ.normSqAt σ) * √(exp (2 * A) * hk ^ 2)) := by
        grw [norm_map_inner_le, normSqAt_glue_le (bases := bases) (h_bases := h_bases), h_norm]
      _ = _ := by
        rw [sqrt_mul (exp_pos _).le, sqrt_mul (exp_pos _).le, sqrt_sq h_hook.le]
        ring
  have h_value (b : ChoiceIndex j × D.SecondFactorClasses) :
      √(weylNormSq (σ ∘ (∑ a : TightFrameIndex j, c a • f a) b)) ≤
        Fintype.card (TightFrameIndex j) * (D.chosenGroupOrder * hk ^ 2) * √S := by
    have h_term (a : TightFrameIndex j) :
        √(weylNormSq (σ ∘ (c a • f a b))) ≤ D.chosenGroupOrder * hk ^ 2 * √S := by
      have h_single : weylNormSq (σ ∘ f a b) ≤ formTupleNormSq σ (f a) :=
        single_le_sum (fun b _ ↦ weylNormSq_nonneg (σ ∘ f a b)) (mem_univ b)
      calc √(weylNormSq (σ ∘ (c a • f a b)))
        _ = ‖σ (c a)‖ * √(weylNormSq (σ ∘ f a b)) := by
          rw [weylNormSq_comp_smul, sqrt_mul (sq_nonneg _), sqrt_sq (norm_nonneg _)]
        _ ≤ D.chosenGroupOrder * (√S * hk) * √(hk ^ 2) := by grw [h_coeff, h_single, h_norm a σ]
        _ = _ := by
          rw [sqrt_sq h_hook.le]
          ring
    rw [WithLp.ofLp_sum, Finset.sum_apply, mul_assoc, ← nsmul_eq_mul]
    exact sqrt_weylNormSq_sum_le_card_nsmul σ univ _ fun a _ ↦ h_term a
  have h_tupleNormSq : formTupleNormSq σ (∑ a : TightFrameIndex j, c a • f a) ≤
      Fintype.card (ChoiceIndex j × D.SecondFactorClasses) *
        (Fintype.card (TightFrameIndex j) * (D.chosenGroupOrder * hk ^ 2)) ^ 2 * S := by
    rw [mul_assoc, ← nsmul_eq_mul]
    refine sum_le_card_nsmul _ _ _ fun b _ ↦ ?_
    grw [(sqrt_le_left (by positivity)).1 (h_value b), mul_pow, sq_sqrt (by positivity)]
  calc
    _ = (glue (bases := bases) j 1 L (∑ a : TightFrameIndex j, c a • f a)).normSqAt σ := by
      simp only [comparisonOp_eq_sum (bases := bases) L h_frame, map_sum, map_smul, c, f]
    _ ≤ exp (2 * A) * (exp (2 * A) * S) := by
      grw [normSqAt_glue_le (bases := bases) (h_bases := h_bases), h_tupleNormSq, card_prod_mul_card_tightFrameIndex_mul_sq_le]
    _ = _ := by
      simp only [S, ← exp_nat_mul, ← mul_assoc, ← exp_add]
      ring_nf

/-- The operators `U_ϑ = comparisonOp j L ϑ = n_Aut hk² glue_ϑ glue_ϑ*` on the forms on `V_j`, one for
each twist `ϑ`, satisfy `IsComparisonOperator`. Here `glue_ϑ = glue j ϑ L` builds a form on `V_j` from
a tuple of forms on `V°`, `n_Aut = D.chosenGroupOrder` and `hk = hookNumberMinus j`. That is, for
the theta lift `Θ_ϑ = D.goodLift ϑ j` and the nonzero ratio
`ρ_ϑ = heckeValueProd j ϑ / heckeValueProd j 1` of Hecke values,
`⟨Θ_ϑ y', U_ϑ Θ_ϑ y⟩ = ρ_ϑ ⟨y', U° y⟩` with `U°` positive definite and independent of `ϑ`. Also,
`U_ϑ` takes lifts to forms orthogonal to the false lifts, which are the forms orthogonal to the
lifts with the same idempotent and Hecke conditions at a split place. `U_ϑ` keeps integrality above
the primes that do not divide `ϑ.normQ`, and `U_1` multiplies norms by at most
`exp (3 f m b log² b)`, with `f = D.f`, `m = D.m` and `b = D.b`. -/
theorem isComparisonOperator_comparisonOp (bases : D.ShortRowBases)
    (h_bases : bases.IsShort) (j : D.LiftIndex) (L : GluingLattices j)
    (hL : ∀ s, (splittingV j 1).IsGlued s (L s)) :
    IsComparisonOperator j (comparisonOp (bases := bases) j L) := by
  obtain ⟨C, c, hc⟩ := exists_mul_thirdExchangeLeftSide_eq_traceDatumCarrierPeriod (bases := bases) j
  have h_series ϑ := (hc ϑ).2
  have h_norm ϑ := (hc ϑ).1
  have h_ne ϑ := twistFactor_ne_zero (bases := bases) j ϑ L hL h_series
  refine
    { ratio_ne_zero := fun ϑ ↦ by simp [heckeValueProd_div_eq j ϑ h_norm (h_ne 1), h_ne]
      untwistedComparison_spec := ?_
      isOrthogonalToFalseLifts := fun _ ↦ isOrthogonalToFalseLifts_comparisonOp (bases := bases) L hL h_series
      mem_integralForm := fun ϑ p _ ι hp φ hφ ↦ comparisonOp_mem_integralForm (bases := bases) (h_bases := h_bases) L hL ι hp hφ
      normSqAt_le := normSqAt_comparisonOp_le (bases := bases) (h_bases := h_bases) j L }

  have h_untwisted (y' y : D.GoodForm (D.spaceW j)) :
      inner ℂ y' (untwistedComparison j (comparisonOp (bases := bases) j L) y) =
        inner ℂ (D.goodLift (1 : D.Twist) j y') (comparisonOp (bases := bases) j L 1 (D.goodLift (1 : D.Twist) j y)) :=
    (D.goodLift (1 : D.Twist) j).adjoint_inner_right _ _
  refine ⟨fun y hy ↦ ?_, fun ϑ y' y ↦ ?_⟩
  · rw [h_untwisted, inner_goodLift_comparisonOp (bases := bases) j 1 L hL h_series, inner_self_eq_norm_sq_to_K]
    have h_norm : 0 < ‖periodLift (bases := bases) j L (c 1) y‖ :=
      norm_pos_iff.2 ((map_ne_zero_iff _ (periodLift_injective (bases := bases) j L hL h_series)).2 hy)
    have h_scale : 0 < (D.chosenGroupOrder * hookNumberMinus j ^ 2 / ‖c 1‖ ^ 2 : ℝ) :=
      div_pos (mul_pos (Nat.cast_pos.2 (NeZero.pos _))
        (sq_pos_of_pos (Int.cast_pos.2 hookNumber_pos))) (by simp [h_ne])
    have h_pos := Complex.zero_lt_real.2 (mul_pos h_scale (pow_pos h_norm 2))
    push_cast at h_pos
    exact h_pos
  · rw [h_untwisted, inner_goodLift_comparisonOp (bases := bases) j ϑ L hL h_series, inner_goodLift_comparisonOp (bases := bases) j 1 L hL h_series,
      heckeValueProd_div_eq j ϑ h_norm (h_ne 1)]
    have h_norm_ne : (‖c 1‖ : ℂ) ≠ 0 := by simp [h_ne]
    field_simp

end Gluing

/-- The lift `D.goodLift ϑ j` is injective, so the lifts have the dimension of the good forms on
`W_j`. -/
lemma finrank_range_goodLift (j : D.LiftIndex) (ϑ : D.Twist) :
    finrank ℂ (D.goodLift ϑ j).range = finrank ℂ (D.GoodForm (D.spaceW j)) :=
  finrank_range_of_inj (by simp [singleLift_injective])

/-- For a split place `w` off the level, the lifts lie in the image of the idempotent `e₀ = D.e₀`
that cuts out the good forms and are killed by the Hecke polynomial `heckePolyOnForms` at
`liftHeckeRoot w`, a power of the norm of `w` times a power of the value of the Weil data's
character at `w`. -/
lemma range_goodLift_le_range_inf_ker {j : D.LiftIndex} {ϑ : D.Twist} {w : FinPlace D.E}
    (hw : star w ≠ w) (hS : w ∉ (D.descentPair ϑ j).places.conjClosure) :
    (D.goodLift ϑ j).range ≤ ((D.descentPair ϑ j).groupAlgAction D.e₀).range ⊓
      ((D.descentPair ϑ j).heckePolyOnForms hw hS ((D.descentPair ϑ j).liftHeckeRoot w)).ker := by
  refine D.range_goodLift_le fun eigensystem y hy c hc h_mem ↦ ?_
  exact ⟨D.range_tupleIdem_le hc h_mem, D.heckePolyOnForms_liftHeckeRoot_singleLift_eq_zero ϑ hw hS
    y⟩

/-- Let `y` be a form on `V_j` that is orthogonal to the false lifts. Then the orthogonal projection
of `y` to the lifts has norm (`normSqAt`) at most that of `y`, at every automorphism `σ` of `ℂ`. -/
lemma normSqAt_starProjection_range_goodLift_le {j : D.LiftIndex} {ϑ : D.Twist}
    {y : (D.descentPair ϑ j).FormV}
    (hy : (D.descentPair ϑ j).IsOrthogonalToFalseLifts D.e₀ (D.goodLift ϑ j).rangeᗮ y)
    (σ : ℂ ≃+* ℂ) :
    normSqAt ((D.goodLift ϑ j).range.starProjection y) σ ≤ normSqAt y σ := by
  obtain ⟨w, hw, hw_off⟩ := (frequently_isSplit_notMem_places (D.descentPair ϑ j)).exists
  exact normSqAt_starProjection_le _ hw hw_off D.isCentralProj_e₀
    (range_goodLift_le_range_inf_ker hw hw_off) hy σ

/-- For operators `U_ϑ` on the forms on `V_j`, the operator `pr U_ϑ` on the lifts (the range of
`D.goodLift ϑ j`), with `pr` the orthogonal projection to them. -/
noncomputable def liftCompression {j : D.LiftIndex}
    (U : ∀ ϑ : D.Twist, End ℂ (D.descentPair ϑ j).FormV) (ϑ : D.Twist) :
    End ℂ (D.goodLift ϑ j).range :=
  (D.goodLift ϑ j).range.orthogonalProjectionOnto.toLinearMap ∘ₗ
    (U ϑ).domRestrict (D.goodLift ϑ j).range

section Comparison

/-- The determinant on the space of good forms is `det (Θ₁.adjoint ∘ₗ U 1 ∘ₗ Θ₁)`, for the
untwisted good lift `Θ₁ = D.goodLift 1 j`. -/
noncomputable def comparisonDet (j : D.LiftIndex)
    (U : ∀ ϑ : D.Twist, End ℂ (D.descentPair ϑ j).FormV) : ℂ :=
  (untwistedComparison j U).det

/-- Let `Θ_ϑ = D.goodLift ϑ j` be the theta lift at the twist `ϑ` to the forms on `V_j`. Its source
is the good forms (the image of the idempotent `D.e₀`, a space of dimension `d`) on the hermitian
space `W_j = D.spaceW j`. Let `ρ_ϑ` be the ratio of the values at `ϑ` and at `1` of
`heckeValueProd j`. Let `U` be a comparison operator, so that `⟨Θ_ϑ y', U_ϑ Θ_ϑ y⟩ = ρ_ϑ ⟨y', U° y⟩`
with `U°` positive definite. Then the Gram determinant `Θ_ϑ.normDet ^ 2 = det (Θ_ϑ* Θ_ϑ)`, times the
determinant of `pr U_ϑ = liftCompression U ϑ`, is `C ρ_ϑ ^ d` for a constant `C ≠ 0` that does not
depend on `ϑ`. -/
lemma IsComparisonOperator.comparisonDet_spec {j : D.LiftIndex}
    {U : ∀ ϑ : D.Twist, End ℂ (D.descentPair ϑ j).FormV} (hU : IsComparisonOperator j U) :
    let C := comparisonDet j U
    C ≠ 0 ∧ ∀ ϑ : D.Twist,
      (D.goodLift ϑ j).normDet ^ 2 * (liftCompression U ϑ).det =
        C * (heckeValueProd j ϑ / heckeValueProd j 1) ^ finrank ℂ (D.GoodForm (D.spaceW j)) := by
  -- `U₀` is positive definite and gives the inner products `⟨Θ_ϑ y', U_ϑ Θ_ϑ y⟩` up to the ratio.
  obtain ⟨h_pos, h_inner⟩ := hU.untwistedComparison_spec
  let U₀ := untwistedComparison j U
  change ∀ y, y ≠ 0 → 0 < inner ℂ y (U₀ y) at h_pos
  have h_ker : ker U₀ = ⊥ :=
    ker_eq_bot'.2 fun y hy ↦ by_contra fun hy_ne ↦ by simpa [hy] using h_pos y hy_ne
  have h_det : U₀.det ≠ 0 := fun h ↦ (bot_lt_ker_of_det_eq_zero h).ne' h_ker
  refine ⟨h_det, fun ϑ ↦ ?_⟩
  have h_comp : (D.goodLift ϑ j).adjoint ∘ₗ U ϑ ∘ₗ D.goodLift ϑ j =
      (heckeValueProd j ϑ / heckeValueProd j 1) • U₀ := by
    refine LinearMap.ext fun y ↦ ext_inner_left ℂ fun y' ↦ ?_
    rw [LinearMap.smul_apply, inner_smul_right, ← h_inner]
    exact (D.goodLift ϑ j).adjoint_inner_right y' (U ϑ (D.goodLift ϑ j y))
  rw [liftCompression, normDet_sq_mul_det_compression _ (by simp [singleLift_injective]), h_comp,
    LinearMap.det_smul, mul_comm]
  rfl

/-- Let `ϑ` be a twist, ramified at a finite set `Q` of places with product of norms `ϑ.normQ`, and
`ι` an isomorphism of `ℂ` with `ℚ̄_p` for a prime `p` that does not divide `ϑ.normQ`. Let `U` be a
comparison operator: `U_ϑ` takes lifts to forms orthogonal to the false lifts and keeps integrality
at `ι`. Let `ClearsProjection` hold with `β`: for some operator `Λ` on the lifts with
`|ι (det Λ)| ≥ exp (-d r β)` and the orthogonal projection `pr` to the lifts, `Λ (pr y)` is integral
at `ι` for all integral `y` orthogonal to the false lifts. Then `det (pr U_ϑ)`, with
`pr U_ϑ = liftCompression U ϑ`, has norm at most `exp (d r β)` at `ι`, with `d` the dimension of the
good forms on `W_j = D.spaceW j` and `r = D.r` the rank of `W_j`. -/
lemma IsComparisonOperator.norm_padic_det_liftCompression_le {j : D.LiftIndex}
    {U : ∀ ϑ : D.Twist, End ℂ (D.descentPair ϑ j).FormV} (hU : IsComparisonOperator j U)
    (ϑ : D.Twist) (ι : PrimePadicIso) (hι : (ι.prime : ℕ).Coprime ϑ.normQ) {β : ℝ}
    (h_clears : D.ClearsProjection ι.iso ϑ j β) :
    ‖ι.iso (liftCompression U ϑ).det‖ ≤
      exp (finrank ℂ (D.GoodForm (D.spaceW j)) * (D.r * β)) := by
  -- If `Λ` clears the denominator of the projection, then `Λ pr U_ϑ` keeps the integral lifts, so
  -- its eigenvalues are integral.
  obtain ⟨Λ, h_det, hΛ_integral⟩ := h_clears
  have h_one : ‖ι.iso (Λ * liftCompression U ϑ).det‖ ≤ 1 ^ finrank ℂ (D.goodLift ϑ j).range := by
    refine norm_map_det_le_pow ι.iso.toRingHom _ fun α z hz ↦ ?_
    let ιp : PadicPlace ι.prime := ⟨(algebraMap _ ℂ_[ι.prime]).comp ι.iso.toRingHom⟩
    obtain ⟨c, -, h_int, h_least⟩ : ∃ c : ℂ, c ≠ 0 ∧ c • z.1 ∈ IntegralForm ιp ∧
        ∀ μ : ℂ, μ • c • z.1 ∈ IntegralForm ιp → ‖ιp.ιₚ μ‖ ≤ 1 :=
      DescentPair.exists_smul_mem_integralForm_maximal (Subtype.coe_ne_coe.2 hz.2) ιp
    have h_image : (Λ ((D.goodLift ϑ j).range.orthogonalProjectionOnto (U ϑ (c • z.1))) :
        (D.descentPair ϑ j).FormV) ∈ IntegralForm ιp :=
      -- `U_ϑ (c • z)` is integral and orthogonal to the false lifts.
      hΛ_integral _ (hU.mem_integralForm ϑ ι.prime ιp hι _ h_int)
        (hU.isOrthogonalToFalseLifts ϑ (c • z))
    have h_apply : Λ ((D.goodLift ϑ j).range.orthogonalProjectionOnto (U ϑ z.1)) = α • z :=
      hz.apply_eq_smul
    have h_eigen : (Λ ((D.goodLift ϑ j).range.orthogonalProjectionOnto (U ϑ (c • z.1))) :
        (D.descentPair ϑ j).FormV) = α • c • z.1 := by
      rw [map_smul, map_smul, map_smul, h_apply, smul_comm α c]
      rfl
    rw [h_eigen] at h_image
    -- The place `ιp` is `ι` followed by the isometric inclusion of `ℚ̄_p` into `ℂ_p`.
    have h_norm : ‖algebraMap (PadicAlgCl ι.prime) ℂ_[ι.prime] (ι.iso α)‖ ≤ 1 := h_least α h_image
    simpa using h_norm
  rw [map_mul, map_mul, norm_mul, one_pow] at h_one
  rw [finrank_range_goodLift, D.card_rowIndex] at h_det
  set d : ℕ := finrank ℂ (D.GoodForm (D.spaceW j))
  have h_mul : exp (-(d * (D.r * β))) * ‖ι.iso (liftCompression U ϑ).det‖ ≤ 1 :=
    (mul_le_mul_of_nonneg_right h_det (norm_nonneg _)).trans h_one
  rwa [Real.exp_neg, inv_mul_le_iff₀ (exp_pos _), mul_one] at h_mul

/-- Let `U` be a comparison operator on the forms on `V_j`, the target of the `j`-th lift, and
`pr U_1 = liftCompression U 1` its compression to the range of the untwisted lift. The image of
`det (pr U_1)` under every ring automorphism `σ` of `ℂ` has modulus at most
`exp (3 d f m b log² b)`. Here `d` is the dimension of the good forms on `W_j = D.spaceW j`,
`f = D.f` the number of infinite places, `m = D.m` the number of lifts in the chain and `b = D.b`,
with `log b = D.logB`, the weight at the infinite places in `D.bPlaces`. -/
lemma IsComparisonOperator.norm_map_det_liftCompression_le {j : D.LiftIndex}
    {U : ∀ ϑ : D.Twist, End ℂ (D.descentPair ϑ j).FormV} (hU : IsComparisonOperator j U)
    (σ : ℂ ≃+* ℂ) :
    ‖σ (liftCompression U 1).det‖ ≤
      exp (finrank ℂ (D.GoodForm (D.spaceW j)) * (3 * (D.f * D.m * D.b * D.logB ^ 2))) := by
  rw [exp_nat_mul, ← finrank_range_goodLift j 1]
  refine norm_map_det_le_pow σ.toRingHom _ fun α z hz ↦ ?_
  have hz_pos : 0 < normSqAt z.1 σ := normSqAt_pos (Subtype.coe_ne_coe.2 hz.2) σ
  -- `U_1 z` is orthogonal to the false lifts, so projecting it does not raise its norm at `σ`.
  have h_proj : normSqAt ((D.goodLift (1 : D.Twist) j).range.starProjection (U 1 z)) σ ≤
      normSqAt (U 1 z) σ :=
    normSqAt_starProjection_range_goodLift_le (hU.isOrthogonalToFalseLifts 1 z) σ
  have h_eigen : (D.goodLift (1 : D.Twist) j).range.starProjection (U 1 z) = α • z.1 :=
    congrArg Subtype.val hz.apply_eq_smul
  rw [h_eigen, normSqAt_smul] at h_proj
  have h_sq : ‖σ α‖ ^ 2 ≤ exp (3 * (D.f * D.m * D.b * D.logB ^ 2)) ^ 2 :=
    le_of_mul_le_mul_right (h_proj.trans (hU.normSqAt_le z σ)) hz_pos
  exact le_of_sq_le_sq h_sq (exp_pos _).le

end Comparison

/-- The `j`-th power of the trivial `m`-fold twist, formed as a tame character (`TameChar.pow`), is
the trivial tame character `TameChar.one`. -/
lemma mFoldTwist_one_pow (j : ℕ) : (1 : D.MFoldTwist).pow j = (TameChar.one : D.TameChar) := by
  rw [TameChar.pow]
  congr 1 <;> exact one_pow j

end New.Data
