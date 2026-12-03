module

public import KeyTheorems.PoincareMap.Series.SourceFrameCoordinates
public import AutomorphicTheory.AutomorphicForm.Adelic.AutomorphicForms.RealConvolution
public import KeyTheorems.PoincareMap.RealPlace.LargeFunction
public import KeyTheorems.PoincareMap.Terms.Cutoffs.AmplitudeSums
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelN.ScalarFinAtPlace
public import Representations.UnitaryGroups.Weil.Periods.Grading

/-!
# Poincaré series and the Petersson product

Sum the Bessel kernels over rational terms of a fitting space to form the
Poincaré series. Unfolding expresses the Petersson product through the
corresponding amplitude sums.

## Main definitions and results

* `poincareSeries` is the series attached to the prescribed Bessel coefficients.
* `integral_mul_poincareSeries` unfolds the pairing with a form.

## Relation to the literature

Source: new. The Poincaré series of the prescribed Bessel coefficients and its unfolding, shown for
this proof.
-/

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule ThetaFunction UnitaryGroups Weil

@[expose] public section

open PoincareMap

noncomputable section

section PoincareSeries

open MeasureTheory Matrix Complex Subgroup Finset PiLp

namespace PoincareMap.BesselSeriesData

open PoincareMap.Filling MatrixAlgebra.Filling NumberFields.Filling UnitaryGroups.Filling

variable {E : Type} {𝔰 : Shape} {ε : 𝔰.BesselIndex → ℤˣ}
  [Field E] [CMType E] [HasPrimitiveRoot5040 E] [signFrame : DiscreteSeries.UnitarySignFrame 𝔰 ε]

namespace MatchesGradedSpace

section Series

variable {S : BesselSeriesData E 𝔰} {V : Space E 𝔰.BesselIndex ε}
  {l : NumberField.InfinitePlace E → HCParam ε} {kw : NumberField.InfinitePlace E → ℕ → ℕ}
  {Y : Grading V S.N 𝔰.κ (2 * 𝔰.ϱ + 1)} {η : Gf E 𝔰.κ}
  {fitScale : (𝔸f E)ˣ} {fitChange : GL 𝔰.BesselIndex (𝔸f E)}

variable (X : S.MatchesGradedSpace V l kw Y η fitScale fitChange) (a : S.Classes × S.BesselCoord)
  (φ : EuclideanSpace ℂ (S.Classes × S.BesselCoord)) (g : UnitaryGroups.G E ε)

section

omit [HasPrimitiveRoot5040 E]

/-! ### The Poincaré series -/

open scoped Classical in
/-- For a = (c, i), the function of adelic g equal to β_c(y) W_i(y), y the image of g_∞ under
`PoincareMap.BesselSeriesData.MatchesGradedSpace.realHomeomorph`, if ψ⁻¹(h_c⁻¹ ι(η)) g_f lies in `PoincareMap.BesselSeriesData.stdPrincipalLevel`,
and 0 otherwise; here ψ = `PoincareMap.BesselSeriesData.MatchesGradedSpace.finiteEquiv`, ι = `PoincareMap.BesselSeriesData.inclHFin`, and β_c is the
cutoff of c.
The name `cutBessel` referred to the archimedean cutoff and the finite support condition. -/
def classSupportedBesselCoord (a : S.Classes × S.BesselCoord) (g : UnitaryGroups.G E ε) : ℂ :=
  if X.finiteEquiv.symm ((S.classRep a.1)⁻¹ * S.inclHFin η) * g.2 ∈ S.stdPrincipalLevel then
    (S.classCutoff a.1 (X.realHomeomorph g.1)).toReal • S.besselFn .full (X.realHomeomorph g.1) a.2
  else 0

open scoped Classical in
/-- For a = (c, i) and a rational point γ of the unitary group of S,
`PoincareMap.BesselSeriesData.MatchesGradedSpace.classSupportedBesselCoord` a
evaluated at (image of γ under `PoincareMap.BesselSeriesData.MatchesGradedSpace.ratEquiv`)·g equals β_c(y) W_i(y) if h_c⁻¹ γ_f ι(η)
ψ(g_f) lies in `PoincareMap.BesselSeriesData.principalLevel`, and 0 otherwise. Here y is γ_∞ times the image of g_∞
under `PoincareMap.BesselSeriesData.MatchesGradedSpace.realHomeomorph`. Also ψ = `PoincareMap.BesselSeriesData.MatchesGradedSpace.finiteEquiv`,
ι = `PoincareMap.BesselSeriesData.inclHFin`, h_c = `PoincareMap.BesselSeriesData.classRep` of c and β_c is the cutoff of c. The
element η is the central finite adelic point of U(X₀) in the fit `X : S.MatchesGradedSpace V l kw Y η fitScale fitChange`. -/
theorem classSupportedBesselCoord_ratEquiv_mul (γ : S.G E) :
    X.classSupportedBesselCoord a (X.ratEquiv γ * g) =
      let y : NumberField.InfinitePlace E → 𝔰.G₁ := S.ratToInf γ * X.realHomeomorph g.1
      if (S.classRep a.1)⁻¹ * (S.ratToFin γ * (S.inclHFin η * X.finiteEquiv g.2)) ∈
          S.principalLevel then
        (S.classCutoff a.1 y).toReal • S.besselFn .full y a.2
      else 0 := by
  have h_inf : X.realHomeomorph (X.ratEquiv γ * g).1 = S.ratToInf γ * X.realHomeomorph g.1 := by
    rw [realHomeomorph_mul, adelicEquiv_ratEquiv, ratToInf, MonoidHom.comp_apply]
  have h_fin : X.finiteEquiv (X.ratEquiv γ : UnitaryGroups.G E ε).2 =
      (S.inclHFin η)⁻¹ * S.ratToFin γ * S.inclHFin η := by
    rw [finiteEquiv_eq_conj_adelicToFin, adelicEquiv_ratEquiv, ratToFin, MonoidHom.comp_apply]
  rw [classSupportedBesselCoord, h_inf]
  simp [X.mem_stdPrincipalLevel_iff, h_fin, mul_assoc]

/-- The cut-off function of a = (c, i) at γ·g is bounded by β_c(y) ∏_v ‖W_v(y_v)‖, where y is γ_∞
times the image of g_∞ under `PoincareMap.BesselSeriesData.MatchesGradedSpace.realHomeomorph`, β_c is the cutoff of c and W_v is
the local Bessel function. -/
theorem enorm_classSupportedBesselCoord_ratEquiv_mul_le (γ : S.G E) :
    ‖X.classSupportedBesselCoord a (X.ratEquiv γ * g)‖ₑ ≤
      S.classCutoff a.1 (S.ratToInf γ * X.realHomeomorph g.1) *
        ∏ v : NumberField.InfinitePlace E,
          ‖(S.besselSystem v).besselFn .full ((S.ratToInf γ * X.realHomeomorph g.1) v)‖ₑ := by
  -- A coordinate of a vector is bounded by its norm.
  have h_coord (y : NumberField.InfinitePlace E → 𝔰.G₁) :
      ‖S.besselFn .full y a.2‖ₑ ≤ ∏ v, ‖(S.besselSystem v).besselFn .full (y v)‖ₑ := by
    simp only [besselFn, enorm_eq_nnnorm, nnnorm_prod]
    norm_cast
    gcongr
    exact nnnorm_apply_le _ _
  simp only [classSupportedBesselCoord_ratEquiv_mul]
  split
  · grw [enorm_toReal_smul_le, h_coord]
  · simp

end

/-- The Poincaré series of φ: g ↦ ∑_a φ_a ∑_{γ∈Γ}
`PoincareMap.BesselSeriesData.MatchesGradedSpace.classSupportedBesselCoord` a (γg), where
Γ = `V.Γ` is the group of rational points and a runs over pairs (class, coordinate). -/
@[local simp]
def poincareSeries (φ : EuclideanSpace ℂ (S.Classes × S.BesselCoord)) (g : UnitaryGroups.G E ε) : ℂ :=
  ∑ a : S.Classes × S.BesselCoord, φ a * ∑' γ : V.Γ, X.classSupportedBesselCoord a (γ * g)

variable {X} [S.HasLevelAndSizeBounds]

/-- For admissible filling data, the cut-off Bessel function of a is measurable on the adelic
group. -/
@[fun_prop]
theorem measurable_classSupportedBesselCoord : Measurable (X.classSupportedBesselCoord a) :=
  .indicator (by fun_prop) S.stdPrincipalLevel.isOpen'.preimage_of_continuous.measurableSet

open scoped Classical in
/-- Assume `S.HasLevelAndSizeBounds`. For a = (c, i) and adelic g, sum
`X.classSupportedBesselCoord a` at u·g over u in the
rational unipotent group `S.classUnipotent c`, with u embedded by `X.ratEquiv`. The sum is W_i(y),
the i-th coordinate of the full Bessel function `S.besselFn` at the image y of g_∞ under
`X.realHomeomorph`, if h_c⁻¹ ι(η) ψ(g_f) lies in `S.principalLevel`, and 0 otherwise. Here
h_c = `S.classRep c`, η is the central element in `X : S.MatchesGradedSpace V l kw Y η fitScale fitChange`, ι = `S.inclHFin` and
ψ = `X.finiteEquiv`. -/
theorem tsum_classSupportedBesselCoord_classUnipotent :
    ∑' u : S.classUnipotent a.1, X.classSupportedBesselCoord a (X.ratEquiv u * g) =
      if (S.classRep a.1)⁻¹ * (S.inclHFin η * X.finiteEquiv g.2) ∈ S.principalLevel then
        S.besselFn .full (X.realHomeomorph g.1) a.2
      else 0 := by
  -- `S.besselFn` and the condition at the finite places are invariant under `S.classUnipotent a.1`,
  -- and the cutoffs `S.classCutoff` sum to `1` over this group.
  let x : S.GFin := S.inclHFin η * X.finiteEquiv g.2
  have h_level (u : S.classUnipotent a.1) :
      (S.classRep a.1)⁻¹ * (S.ratToFin u * x) ∈ S.principalLevel ↔
        (S.classRep a.1)⁻¹ * x ∈ S.principalLevel := by
    have hu : (S.classRep a.1)⁻¹ * S.ratToFin u * S.classRep a.1 ∈ S.principalLevel := by
      simpa using (Subgroup.mem_inf.1 u.2).2
    simp [← S.principalLevel.mul_mem_cancel_left hu (y := (S.classRep a.1)⁻¹ * x), mul_assoc]
  simp only [classSupportedBesselCoord_ratEquiv_mul, besselFn_mul_of_mem_classUnipotent, h_level, x]
  split
  · exact tsum_toReal_smul_of_tsum_eq_one (S.tsum_classCutoff_eq_one a.1 (X.realHomeomorph g.1)) _
  · exact tsum_zero

/-- Let V fit the admissible filling data S (the hypothesis X) and let a = (class, coordinate). The
sums over γ in the group `V.Γ` of rational points of the norms of the cut-off Bessel function
`X.classSupportedBesselCoord a` at γg are bounded uniformly in the adelic point g. -/
theorem tsum_enorm_classSupportedBesselCoord_le :
    ∀ g : UnitaryGroups.G E ε, ∑' γ : V.Γ, ‖X.classSupportedBesselCoord a (γ * g)‖ₑ ≤ classCutoffSumBound S .full := by
  let T : Set (S.G E) := Set.univ ∩ S.termsOver a.1 1 a.1
  let M := classCutoffSumBound S .full
  have hM (y : NumberField.InfinitePlace E → 𝔰.G₁) :
      ∑' γ : T, S.classCutoff a.1 ((S.ratToInf γ)⁻¹ * y) *
        ∏ v, ‖(S.besselSystem v).besselFn .full (((S.ratToInf γ)⁻¹ * y) v)‖ₑ ≤ M :=
    (ENNReal.le_tsum a.1).trans (classCutoffSumBound_spec .univ a.1 1 y)
  intro g
  -- All terms vanish unless some `δ` satisfies the level condition `InLevel δ` at the finite
  -- places. Then write the terms as `γ⁻¹ * δ` and compare with `hM` at the point
  -- `S.ratToInf δ * X.realHomeomorph g.1`.
  let InLevel (δ : S.G E) : Prop :=
    (S.classRep a.1)⁻¹ * (S.ratToFin δ * (S.inclHFin η * X.finiteEquiv g.2)) ∈ S.principalLevel
  have h_zero (δ : S.G E) (hδ : ¬InLevel δ) : X.classSupportedBesselCoord a (X.ratEquiv δ * g) = 0 :=
    (X.classSupportedBesselCoord_ratEquiv_mul a g δ).trans (ite_eq_right hδ)
  rw [← X.ratEquiv.tsum_eq]
  obtain h_none | ⟨δ, hδ⟩ : (∀ δ, ¬InLevel δ) ∨ ∃ δ, InLevel δ := by grind
  · simp [h_zero _ (h_none _)]
  -- If `γ⁻¹ * δ` satisfies the condition too, then `γ` lies in `T`.
  have h_over (γ : S.G E) (hγ : InLevel (γ⁻¹ * δ)) : γ ∈ T := by
    simpa [T, principalLevel, termsOver, translateByClassReps, mul_assoc] using mul_mem hδ
      (inv_mem hγ)
  calc ∑' γ : S.G E, ‖X.classSupportedBesselCoord a (X.ratEquiv γ * g)‖ₑ
      = ∑' γ : S.G E, ‖X.classSupportedBesselCoord a (X.ratEquiv (γ⁻¹ * δ) * g)‖ₑ :=
        ((Equiv.divLeft δ).symm.tsum_eq _).symm
    _ = ∑' γ : T, ‖X.classSupportedBesselCoord a (X.ratEquiv (γ.val⁻¹ * δ) * g)‖ₑ := by
        refine (tsum_subtype_eq_of_support_subset fun γ hγ ↦ h_over γ (by_contra fun h ↦ ?_)).symm
        exact hγ (by simp only [h_zero _ h, enorm_zero])
    _ ≤ M := by
        refine le_trans (ENNReal.tsum_le_tsum fun γ ↦ ?_) (hM (S.ratToInf δ * X.realHomeomorph g.1))
        simpa only [map_mul S.ratToInf, map_inv, mul_assoc] using
          X.enorm_classSupportedBesselCoord_ratEquiv_mul_le a g (γ.val⁻¹ * δ)

/-! ### Unfolding and Petersson products -/

/-- If the filling data are admissible, each cut-off Bessel function `X.classSupportedBesselCoord a` is integrable
on the adelic group. -/
theorem integrable_classSupportedBesselCoord : Integrable (X.classSupportedBesselCoord a) := by
  -- The sum of its norms over `V.Γ` is bounded and the quotient by `V.Γ` has finite volume.
  refine ⟨by fun_prop, ?_⟩
  calc ∫⁻ g, ‖X.classSupportedBesselCoord a g‖ₑ
    _ = ∫⁻ g, ∫⁻ γ : V.Γ, ‖X.classSupportedBesselCoord a (γ • g)‖ₑ ∂.count ∂V.quotMeasure :=
      (lintegral_orbitMeasure_lintegral (by fun_prop)).symm
    _ < ⊤ := by
      simp_rw [lintegral_count]
      exact IsFiniteMeasure.lintegral_lt_top_of_bounded_to_ennreal _
        ⟨classCutoffSumBound S .full, X.tsum_enorm_classSupportedBesselCoord_le a⟩

omit [S.HasLevelAndSizeBounds] [HasPrimitiveRoot5040 E] in
/-- A function y invariant under Γ = `V.Γ` moves into the sum over Γ of the translates of
`X.classSupportedBesselCoord a`. -/
private theorem mul_tsum_classSupportedBesselCoord {y : UnitaryGroups.G E ε → ℂ}
    (hy_inv : ∀ (γ : V.Γ) (g : UnitaryGroups.G E ε), y (γ * g) = y g) :
    y g * ∑' γ : V.Γ, X.classSupportedBesselCoord a (γ * g) =
      ∑' γ : V.Γ, y (γ * g) * X.classSupportedBesselCoord a (γ * g) := by
  simp only [hy_inv, tsum_mul_left]

/-- For admissible filling data and a form y on V of any type e (a bounded automorphic function),
the product y·`X.classSupportedBesselCoord a` is integrable on the adelic group. -/
theorem integrable_mul_classSupportedBesselCoord {e : GInf E ε → ℂ} {y : UnitaryGroups.G E ε → ℂ} (hy : V.IsForm e y) :
    Integrable fun g : UnitaryGroups.G E ε ↦ y g * X.classSupportedBesselCoord a g := by
  simpa only [mul_comm, id] using
    hy.isBoundedMeasurable.integrable_mul_comp (X.integrable_classSupportedBesselCoord a) id

/-- For admissible filling data and a form y on V of any type e, the product of y with the sum over
Γ = `V.Γ` of the translates of `X.classSupportedBesselCoord a` is integrable on Γ∖G. -/
theorem integrable_mul_tsum_classSupportedBesselCoord {e : GInf E ε → ℂ} {y : UnitaryGroups.G E ε → ℂ} (hy : V.IsForm e y) :
    Integrable (fun g : UnitaryGroups.G E ε ↦ y g * ∑' γ : V.Γ, X.classSupportedBesselCoord a (γ * g)) V.Γ.quotMeasure := by
  have hy_inv (γ : V.Γ) (g : UnitaryGroups.G E ε) : y (γ * g) = y g := hy.rat_mul _ γ.property g
  simpa only [mul_tsum_classSupportedBesselCoord a _ hy_inv] using
    integrable_quotMeasure_tsum V.Γ (integrable_mul_classSupportedBesselCoord a hy)

/-- Unfolding of one term, for admissible filling data and a form y on V of any type e: the
integral over Γ∖G of y times the sum over Γ = `V.Γ` of the translates of `X.classSupportedBesselCoord a` is
∫_G y·`X.classSupportedBesselCoord a`. -/
theorem integral_mul_tsum_classSupportedBesselCoord {e : GInf E ε → ℂ} {y : UnitaryGroups.G E ε → ℂ} (hy : V.IsForm e y) :
    ∫ g : UnitaryGroups.G E ε, y g * ∑' γ : V.Γ, X.classSupportedBesselCoord a (γ * g) ∂V.Γ.quotMeasure =
      ∫ g : UnitaryGroups.G E ε, y g * X.classSupportedBesselCoord a g := by
  have hy_inv (γ : V.Γ) (g : UnitaryGroups.G E ε) : y (γ * g) = y g := hy.rat_mul _ γ.property g
  simpa only [mul_tsum_classSupportedBesselCoord a _ hy_inv] using
    integral_quotMeasure_tsum_eq V.Γ (integrable_mul_classSupportedBesselCoord a hy)

omit [S.HasLevelAndSizeBounds] [HasPrimitiveRoot5040 E] in
/-- The product of y with the Poincaré series of φ, expanded over the pairs a. -/
private theorem mul_poincareSeries_eq_sum (y : UnitaryGroups.G E ε → ℂ) :
    y g * X.poincareSeries φ g =
      ∑ a : S.Classes × S.BesselCoord, φ a * (y g * ∑' γ : V.Γ, X.classSupportedBesselCoord a (γ * g)) := by
  simp only [poincareSeries, Finset.mul_sum, mul_left_comm]

/-- Unfolding, for admissible filling data and a form y on V of any type e (a bounded automorphic
function): the integral over Γ∖G of y times the Poincaré series of φ is
∑_a φ_a ∫_G y·`X.classSupportedBesselCoord a`. -/
theorem integral_mul_poincareSeries {e : GInf E ε → ℂ} {y : UnitaryGroups.G E ε → ℂ} (hy : V.IsForm e y) :
    ∫ g : UnitaryGroups.G E ε, y g * X.poincareSeries φ g ∂V.Γ.quotMeasure =
      ∑ a : S.Classes × S.BesselCoord, φ a * ∫ g : UnitaryGroups.G E ε, y g * X.classSupportedBesselCoord a g := by
  simp only [mul_poincareSeries_eq_sum]
  rw [integral_finsetSum _ fun a _ ↦ (integrable_mul_tsum_classSupportedBesselCoord a hy).const_mul (φ a)]
  simp only [integral_const_mul, integral_mul_tsum_classSupportedBesselCoord _ hy]

omit [S.HasLevelAndSizeBounds] [HasPrimitiveRoot5040 E] in
/-- Right convolution over the real points with `typeKernel l ε` fixes each coordinate of the full
Bessel function, read on G_∞ through `X.realHomeomorph`. -/
theorem integral_typeKernel_mul_besselFn (x : GInf E ε) (i : S.BesselCoord) :
    ∫ z : GInf E ε, typeKernel l ε z * S.besselFn .full (X.realHomeomorph (x * z)) i =
      S.besselFn .full (X.realHomeomorph x) i := by
  -- `X.realHomeomorph` is `frameEquiv.symm` at each place, followed by a left translation.
  have h_homeo (z : GInf E ε) (v : NumberField.InfinitePlace E) :
      X.realHomeomorph (x * z) v = X.realHomeomorph x v * DiscreteSeries.frameEquiv.symm (z v) := by
    simp [realHomeomorph, mul_assoc]
    rfl
  -- The integrand is a product over the places, and the kernel at `v` fixes the local function.
  let F (v : NumberField.InfinitePlace E) (z : USign ε) : ℂ := (l v).dsKernel z *
    (S.besselSystem v).besselFn .full (X.realHomeomorph x v * DiscreteSeries.frameEquiv.symm z)
      (i v)
  calc ∫ z : GInf E ε, typeKernel l ε z * S.besselFn .full (X.realHomeomorph (x * z)) i
      = ∫ z : GInf E ε, ∏ v, F v (z v) := by simp only [F, besselFn, h_homeo, prod_mul_distrib]
    _ = ∏ v, ∫ z : USign ε, F v z := integral_fintype_prod_volume_eq_prod F
    _ = S.besselFn .full (X.realHomeomorph x) i :=
        prod_congr rfl fun v _ ↦ (X.isDiscreteSeriesBessel v).integral_dsKernel_mul
          (X.realHomeomorph x v) (i v)

/-- Assume `S.HasLevelAndSizeBounds`. Let a = (c, i) and δ be in the adelic group. Consider the function
x ↦ sum over u in `S.classUnipotent c` of `X.classSupportedBesselCoord a` (u δ x). This function is fixed by right
convolution with `typeKernel l ε`: its convolution at each g equals its value at g. -/
theorem realConv_tsum_classSupportedBesselCoord_classUnipotent (δ : UnitaryGroups.G E ε) :
    realConv (FormKernel.ofHC l ε)
        (fun x : UnitaryGroups.G E ε ↦ ∑' u : S.classUnipotent a.1, X.classSupportedBesselCoord a (X.ratEquiv u * (δ * x))) g
          =
      ∑' u : S.classUnipotent a.1, X.classSupportedBesselCoord a (X.ratEquiv u * (δ * g)) := by
  classical
  -- The sum is a translate of `S.besselFn` times an indicator at the finite places.
  have h_sum (x : GInf E ε) :
      ∑' u : S.classUnipotent a.1, X.classSupportedBesselCoord a ((X.ratEquiv u : UnitaryGroups.G E ε) * (δ * (g * (x, 1)))) =
        if (S.classRep a.1)⁻¹ * (S.inclHFin η * X.finiteEquiv (δ * g).2) ∈ S.principalLevel then
          S.besselFn .full (X.realHomeomorph ((δ * g).1 * x)) a.2
        else 0 := by
    simp [tsum_classSupportedBesselCoord_classUnipotent, mul_assoc]
  simp only [realConv, h_sum, tsum_classSupportedBesselCoord_classUnipotent]
  split
  · exact X.integral_typeKernel_mul_besselFn _ _
  · simp only [mul_zero, integral_zero]

/-- Let V fit the admissible filling data S (the hypothesis X) and let a = (class, coordinate). The
series g ↦ ∑_γ `X.classSupportedBesselCoord a` (γg) over the rational points γ ∈ `V.Γ` is a form on V of type
`typeKernel l ε` (the discrete series kernel of parameter l) and level `S.stdPrincipalLevel`. -/
theorem poincareBasisSeries_spec :
    let series : UnitaryGroups.G E ε → ℂ := fun g ↦ ∑' γ : V.Γ, X.classSupportedBesselCoord a (γ * g)
    V.IsForm (FormKernel.ofHC l ε) series ∧ HasLevel series S.stdPrincipalLevel := by
  let M := classCutoffSumBound S .full
  have hM := X.tsum_enorm_classSupportedBesselCoord_le a
  -- Group the series by cosets of `S.classUnipotent a.1`; `F q` is the part of the coset `q`.
  let cosetEquiv : (S.G E ⧸ S.classUnipotent a.1) × S.classUnipotent a.1 ≃ V.Γ :=
    (cosetProdEquiv (S.classUnipotent a.1)).trans X.ratEquiv.toEquiv
  let F (q : S.G E ⧸ S.classUnipotent a.1) (g : UnitaryGroups.G E ε) : ℂ :=
    ∑' u : S.classUnipotent a.1, X.classSupportedBesselCoord a (cosetEquiv (q, u) * g)
  have h_group (g : UnitaryGroups.G E ε) :
      ∑' γ : V.Γ, X.classSupportedBesselCoord a (γ * g) = ∑' q : S.G E ⧸ S.classUnipotent a.1, F q g := by
    rw [← cosetEquiv.tsum_eq]
    exact (cosetEquiv.summable_iff.2 (.of_enorm ((hM g).trans_lt ENNReal.coe_lt_top).ne)).tsum_prod
  have h_bound (g : UnitaryGroups.G E ε) : ∑' q : S.G E ⧸ S.classUnipotent a.1, ‖F q g‖ₑ ≤ M := by
    grw [← hM g, ← cosetEquiv.tsum_eq, ENNReal.tsum_prod', ← enorm_tsum_le_tsum_enorm]
  have h_fix (q : S.G E ⧸ S.classUnipotent a.1) (g : UnitaryGroups.G E ε) :
      realConv (typeKernel l ε) (F q) g = F q g := by
    simpa [F, cosetEquiv, mul_assoc] using
      X.realConv_tsum_classSupportedBesselCoord_classUnipotent a g (X.ratEquiv q.out⁻¹)
  have h_level : HasLevel (X.classSupportedBesselCoord a) S.stdPrincipalLevel := fun k hk g ↦ by
    classical
    rw [classSupportedBesselCoord, classSupportedBesselCoord, show (g * ((1 : GInf E ε), k)).1 = g.1 from mul_one g.1]
    exact if_congr (by rw [Prod.snd_mul, ← mul_assoc, mul_mem_cancel_right hk]) rfl rfl
  have : Countable (S.G E ⧸ S.classUnipotent a.1) := inferInstanceAs (Countable (Quotient _))
  obtain ⟨y, hy⟩ :
      ∃ y : levelSpace (V.formRep (typeKernel l ε)) S.stdPrincipalLevel.toSubgroup,
        (y.val : UnitaryGroups.G E ε → ℂ) = fun g : UnitaryGroups.G E ε ↦
          ∑' q : S.G E ⧸ S.classUnipotent a.1, realConv (typeKernel l ε) (F q) g :=
    V.exists_form_eq_tsum X.isIdempotentKernel S.stdPrincipalLevel (by fun_prop) h_level h_group
      ENNReal.coe_ne_top h_bound
  have h_eq : (y.val : UnitaryGroups.G E ε → ℂ) = fun g ↦ ∑' γ : V.Γ, X.classSupportedBesselCoord a (γ * g) := by
    funext g
    simp only [hy, h_fix, h_group]
  have h_y_level : HasLevel (y.val : UnitaryGroups.G E ε → ℂ) S.stdPrincipalLevel :=
    V.mem_levelSpace_formRep_iff.1 y.property
  exact ⟨h_eq ▸ y.val.isForm, h_eq ▸ h_y_level⟩

/-- The basis form at `a`, with the sum of translates as its underlying function. -/
def poincareBasisForm
    (X : S.MatchesGradedSpace V l kw Y η fitScale fitChange) (a : S.Classes × S.BesselCoord) :
    levelSpace (V.formRep (FormKernel.ofHC l ε)) S.stdPrincipalLevel :=
  ⟨⟨fun g ↦ ∑' γ : V.Γ, X.classSupportedBesselCoord a (γ * g), (X.poincareBasisSeries_spec a).1⟩,
    V.mem_levelSpace_formRep_iff.2 (X.poincareBasisSeries_spec a).2⟩

omit [S.HasLevelAndSizeBounds] [HasPrimitiveRoot5040 E] in
/-- The homeomorphism `X.realHomeomorph` from G_∞ onto ∏_v `𝔰.G₁` preserves the volumes. -/
theorem measurePreserving_realHomeomorph : MeasurePreserving X.realHomeomorph.toMeasurableEquiv :=
  .symm X.realHomeomorph.symm.toMeasurableEquiv <| volume_preserving_pi fun _ ↦
    DiscreteSeries.measurePreserving_frameEquiv.comp (measurePreserving_mul_left _ _)

variable (X) in
/-- The point ψ⁻¹(ι(η)⁻¹ h_c) of the finite adelic group of V that represents the class c. Here
h_c = `S.classRep c`, ψ = `PoincareMap.BesselSeriesData.MatchesGradedSpace.finiteEquiv`, ι = `PoincareMap.BesselSeriesData.inclHFin`, and η is the
central element of the fit. -/
def classPoint (c : S.Classes) : Gf E 𝔰.BesselIndex :=
  X.finiteEquiv.symm ((S.inclHFin η)⁻¹ * S.classRep c)

open scoped Classical in
omit [S.HasLevelAndSizeBounds] [HasPrimitiveRoot5040 E] in
/-- The function `X.classSupportedBesselCoord a g` equals `S.classCutoff a.1` times the `a.2`-th coordinate of
`S.besselFn .full`, both evaluated at `X.realHomeomorph g.1`, times the indicator of
`S.stdPrincipalLevel` evaluated at `(X.classPoint a.1)⁻¹ * g.2`. -/
theorem classSupportedBesselCoord_eq_mul_indicator (g : UnitaryGroups.G E ε) :
    X.classSupportedBesselCoord a g =
      ((S.classCutoff a.1 (X.realHomeomorph g.1)).toReal • S.besselFn .full (X.realHomeomorph g.1)
        a.2) *
        S.stdPrincipalLevel.carrier.indicator 1 ((X.classPoint a.1)⁻¹ * g.2) := by
  have h_point : (X.classPoint a.1)⁻¹ = X.finiteEquiv.symm ((S.classRep a.1)⁻¹ * S.inclHFin η) := by
    simp [classPoint]
  simp [classSupportedBesselCoord, h_point, Set.indicator]

/-- **Folding.** Let V fit the admissible filling data S (the hypothesis X), and let z be a form on
V of type e and principal level J = `S.stdPrincipalLevel`. The integral over Γ∖G, Γ = `V.Γ`, of z
times the Poincaré series of φ is the volume of J times the sum over the classes c of ∫_{G_∞} β_c(y)
(∑_i φ_{(c, i)} W_i(y)) z(x, x_c) dx. Here y is the image of x under `X.realHomeomorph`,
x_c = `X.classPoint c`, W_i is the i-th coordinate of the Bessel function, and
β_c = `S.classCutoff c` is the cutoff for the quotient by `S.classUnipotent c`. -/
theorem integral_mul_poincareSeries_eq_sum_classes {e : GInf E ε → ℂ} {z : UnitaryGroups.G E ε → ℂ}
    (hz : V.IsForm e z) (hz_level : HasLevel z S.stdPrincipalLevel.toSubgroup) :
    ∫ g : UnitaryGroups.G E ε, z g * X.poincareSeries φ g ∂V.Γ.quotMeasure =
      volume.real S.stdPrincipalLevel.carrier * ∑ c : S.Classes, ∫ x : GInf E ε,
        (S.classCutoff c (X.realHomeomorph x)).toReal •
          (∑ i : S.BesselCoord, φ (c, i) * S.besselFn .full (X.realHomeomorph x) i) *
            z (x, X.classPoint c) := by
  rw [X.integral_mul_poincareSeries φ hz, Fintype.sum_prod_type, mul_sum]
  refine sum_congr rfl fun c _ ↦ ?_
  -- On the coset of `x_c` the form `z` does not depend on the finite part, so the integrand splits.
  set A : GInf E ε → ℂ := fun x ↦ (S.classCutoff c (X.realHomeomorph x)).toReal •
    (∑ i : S.BesselCoord, φ (c, i) * S.besselFn .full (X.realHomeomorph x) i) * z
      (x, X.classPoint c)
  let χ (x : Gf E 𝔰.BesselIndex) : ℂ :=
    S.stdPrincipalLevel.carrier.indicator 1 ((X.classPoint c)⁻¹ * x)
  have h_split (g : UnitaryGroups.G E ε) :
      ∑ i : S.BesselCoord, φ (c, i) * (z g * X.classSupportedBesselCoord (c, i) g) = A g.1 * χ g.2 := by
    simp only [classSupportedBesselCoord_eq_mul_indicator]
    by_cases hg : (X.classPoint c)⁻¹ * g.2 ∈ S.stdPrincipalLevel.carrier
    · have h_value : z g = z (g.1, X.classPoint c) := by
        simpa using hz_level _ hg (g.1, X.classPoint c)
      simp only [A, χ, h_value, real_smul, mul_sum, sum_mul]
      exact sum_congr rfl fun i _ ↦ by ring
    · simp [χ, Set.indicator_of_notMem hg]
  have h_vol : ∫ x : Gf E 𝔰.BesselIndex, χ x = volume.real S.stdPrincipalLevel.carrier := by
    rw [integral_mul_left_eq_self (Set.indicator _ 1), Pi.one_def,
      integral_indicator_const _ S.stdPrincipalLevel.isOpen'.measurableSet, real_smul, mul_one]
  calc
    ∑ i : S.BesselCoord, φ (c, i) * ∫ g : UnitaryGroups.G E ε, z g * X.classSupportedBesselCoord (c, i) g
      = ∫ g : UnitaryGroups.G E ε, A g.1 * χ g.2 := by
        simp only [← h_split, ← integral_const_mul]
        exact (integral_finsetSum _ fun i _ ↦ (integrable_mul_classSupportedBesselCoord (c, i) hz).const_mul _).symm
    _ = (∫ x : GInf E ε, A x) * ∫ x : Gf E 𝔰.BesselIndex, χ x := integral_prod_mul A χ
    _ = _ := by rw [h_vol, mul_comm]

end Series

omit [HasPrimitiveRoot5040 E] signFrame in
/-- The principal level `S.stdPrincipalLevel` is normalised by the integral group `UnitaryGroups.stdLevel`, so
the translate by an integral k of a function of principal level has principal level. -/
theorem hasLevel_mul_right {S : BesselSeriesData E 𝔰} {z : UnitaryGroups.G E ε → ℂ}
    (hz : HasLevel z S.stdPrincipalLevel.toSubgroup) (k : stdLevel E 𝔰.BesselIndex) :
    HasLevel (fun g : UnitaryGroups.G E ε ↦ z (g * (1, k.1))) S.stdPrincipalLevel.toSubgroup := by
  rintro _ ⟨u, hu, rfl⟩ g
  have h_conj : ((k⁻¹ * u * k : stdLevel E 𝔰.BesselIndex) : Gf E 𝔰.BesselIndex) ∈
      S.stdPrincipalLevel.toSubgroup :=
    ⟨k⁻¹ * u * k, Normal.conj_mem' inferInstance u hu k, rfl⟩
  have h_swap : g * (1, u.1) * (1, k.1) = g * (1, k.1) * (1, (k⁻¹ * u * k).1) := by
    simp [mul_assoc]
  exact (congrArg z h_swap).trans (hz _ h_conj (g * (1, k.1)))

omit [HasPrimitiveRoot5040 E] in
/-- Let S be filling data, K = `S.latticeStabilizer` the integral points of its finite adelic
unitary group, and K(M) = `S.principalLevel` the elements of K whose reduction at the chosen places
is 1. Let c, c' be classes with representatives h_c = `S.classRep c` and h_c', let x be a finite
adelic point with h_c⁻¹ x ∈ K(M), and let k ∈ K have reduction s. For a rational point γ with finite
part γ_f = `S.ratToFin γ`, the element h_c'⁻¹ γ_f⁻¹ x k lies in K(M) if and only if γ is a term over
(c, s, c'). -/
theorem mem_principalLevel_iff_mem_termsOver {S : BesselSeriesData E 𝔰} {c : S.Classes} (c' : S.Classes)
    {s : S.ResidueGL} {x : S.GFin} (hx : (S.classRep c)⁻¹ * x ∈ S.principalLevel)
    {k : S.latticeStabilizer} (hk : S.reduction k = s) (γ : S.G E) :
    (S.classRep c')⁻¹ * ((S.ratToFin γ)⁻¹ * (x * (k : S.GFin))) ∈ S.principalLevel ↔
      γ ∈ S.termsOver c s c' := by
  -- With `m = h_c⁻¹ x` in K of reduction 1, the element in question is `(h_c⁻¹ γ_f h_c')⁻¹ m k`.
  obtain ⟨m, hm_red, hm⟩ : ∃ m : S.latticeStabilizer,
      S.reduction m = 1 ∧ (m : S.GFin) = (S.classRep c)⁻¹ * x := mem_map.1 hx
  have h_elem : (S.classRep c')⁻¹ * ((S.ratToFin γ)⁻¹ * (x * (k : S.GFin))) =
      (S.translateByClassReps c c' γ)⁻¹ * (m * k : S.latticeStabilizer) := by
    simp [hm, translateByClassReps, mul_assoc]
  have h_red : S.reduction (m * k) = s := by rw [map_mul, hm_red, hk, one_mul]
  rw [h_elem]
  constructor
  · intro h_mem
    obtain ⟨n, hn_red, hn⟩ : ∃ n : S.latticeStabilizer, S.reduction n = 1 ∧
        (n : S.GFin) = (S.translateByClassReps c c' γ)⁻¹ * (m * k : S.latticeStabilizer) :=
          mem_map.1 h_mem
    have h_term : S.reduction (m * k * n⁻¹) = s := by
      rw [map_mul, map_inv, hn_red, h_red, inv_one, mul_one]
    exact ⟨m * k * n⁻¹, h_term, by simp [hn, mul_assoc]⟩
  · rintro ⟨n, hn_red, hn⟩
    have h_one : S.reduction (n⁻¹ * (m * k)) = 1 := by
      rw [map_mul, map_inv, hn_red, h_red, inv_mul_cancel]
    exact mem_map.2 ⟨n⁻¹ * (m * k), h_one, by simp [hn]⟩

/-- Let the filling data S be admissible, let T be a set of rational points, c and c' classes with
representatives h_c and h_c', and s a family of matrices over the residue fields of the chosen
places. The terms over (c, s, c') are the rational γ such that h_c⁻¹ γ h_c' lies in
`S.latticeStabilizer` and has reduction s. The amplitude sum is the sum, over the terms γ in T, of
the integrals over y ∈ ∏_v `𝔰.G₁` of β_c(y) β_c'(γ⁻¹y) `S.besselKernel .full γ y`. In its entry
i = (i₁, i₂) sum and integral can be exchanged. Here `𝔰.G₁` is the complex unitary group of the
hermitian form of the shape 𝔰, β_c is the cutoff `S.classCutoff c`, and the entry i of the kernel is
W_{i₁}(y) conj(W_{i₂}(γ⁻¹y)), with W the full Bessel function. -/
theorem amplitudeSum_apply_eq_integral_tsum {S : BesselSeriesData E 𝔰} [S.HasLevelAndSizeBounds] (T : Set (S.G E))
    (c : S.Classes) (s : S.ResidueGL) (c' : S.Classes) (i : S.BesselCoord × S.BesselCoord) :
    S.amplitudeSum .full T c s c' i =
      ∫ y : NumberField.InfinitePlace E → 𝔰.G₁, ∑' γ : ↥(T ∩ S.termsOver c s c'),
        (S.classCutoff c y * S.classCutoff c' ((S.ratToInf γ)⁻¹ * y)).toReal •
          S.besselKernel .full γ y i := by
  have h_fin : ∑' γ : ↥(T ∩ S.termsOver c s c'), ∫⁻ y,
      ‖(S.classCutoff c y * S.classCutoff c' ((S.ratToInf γ)⁻¹ * y)).toReal •
        S.besselKernel .full γ y‖ₑ < ⊤ := by
    grw [enorm_toReal_smul_le]
    exact (ENNReal.le_tsum c').trans_lt (tsum_amplitudeMajorant_lt_top T c s)
  simpa only [amplitudeSum, amplitude, PiLp.smul_apply] using
    tsum_integral_apply (by fun_prop) h_fin i

end MatchesGradedSpace

end PoincareMap.BesselSeriesData

end PoincareSeries

end
