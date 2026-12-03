module

public import KeyTheorems.PoincareMap.Series.PeriodExpansion

/-!
# The Poincaré map of a Bessel series

The linear map sends each coordinate vector to the Poincaré series of its
Bessel function. The translated Petersson products give the amplitude sums.

| Symbol | Meaning |
|---|---|
| `𝔰` | Shape of the Hermitian space and its Bessel frame |
| `S` | `BesselSeriesData` over the CM field `E` |
| `S.M` | Product of the two level primes |
| `ε` | Signs of the Hermitian form, indexed by `𝔰.BesselIndex` |
| `signFrame` | Unitary frame identifying that form with the one of signs `ε` |
| `T` | Set of finite places when forming a product of their completions |

## Relation to the literature

Source: new. The Poincaré map of a Bessel series, defined for this proof.
-/

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule ThetaFunction ThetaLift UnitaryGroups Weil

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

variable {X} [S.HasLevelAndSizeBounds]

variable (X) in
open scoped Classical in
/-- For admissible filling data, the linear map from source forms φ to forms of type
`typeKernel l ε` and level `S.stdPrincipalLevel` that sends the basis vector at a to the form
g ↦ ∑_{γ∈Γ} `X.classSupportedBesselCoord a` (γg). It sends φ to the Poincaré series of φ, by
`PoincareMap.BesselSeriesData.MatchesGradedSpace.coe_poincareMap`. The basis images now use the series itself in place of
forms selected from the existence theorem. -/
def poincareMap :
    EuclideanSpace ℂ (S.Classes × S.BesselCoord) →ₗ[ℂ]
      levelSpace (V.formRep (FormKernel.ofHC l ε)) S.stdPrincipalLevel :=
  (basisFun 2 ℂ (S.Classes × S.BesselCoord)).constr ℂ fun a : S.Classes × S.BesselCoord ↦
    X.poincareBasisForm a

variable (X) in
/-- The Poincaré map in Bessel coordinates, normalized by the scale of the filling data. -/
def scaledPoincare :
    EuclideanSpace ℂ (S.Classes × S.BesselCoord) →ₗ[ℂ]
      levelSpace (V.formRep (FormKernel.ofHC l ε)) S.stdPrincipalLevel :=
  (S.poincareScale : ℂ) • X.poincareMap

omit [S.HasLevelAndSizeBounds] in
/-- Let the hermitian space V fit the admissible filling data S (the hypothesis X), and let φ be a
vector with coordinates φ_a indexed by pairs a = (class, Bessel coordinate). The form
`X.poincareMap φ` on V, of type `typeKernel l ε` and level `S.stdPrincipalLevel`, is as a function
on the adelic group the Poincaré series `X.poincareSeries φ`. Evaluation of each basis image
now gives its defining series directly. -/
theorem coe_poincareMap
    (X : S.MatchesGradedSpace V l kw Y η fitScale fitChange) [S.HasLevelAndSizeBounds]
    (φ : EuclideanSpace ℂ (S.Classes × S.BesselCoord)) :
    ⇑(X.poincareMap φ : V.Form (FormKernel.ofHC l ε)) = X.poincareSeries φ := by
  -- The series of each `X.classSupportedBesselCoord a` is a form `y a`, and `X.poincareMap φ = ∑_a φ_a y a`.
  let y (a : S.Classes × S.BesselCoord) :
      levelSpace (V.formRep (typeKernel l ε)) S.stdPrincipalLevel :=
    X.poincareBasisForm a
  have hy (a : S.Classes × S.BesselCoord) (g : UnitaryGroups.G E ε) :
      ∑' γ : V.Γ, X.classSupportedBesselCoord a (γ * g) = (y a : V.Form (typeKernel l ε)) g :=
    rfl
  have h_sum : X.poincareMap φ = ∑ a : S.Classes × S.BesselCoord, φ a • y a := by
    simp [poincareMap, y]
  funext g
  -- Evaluation at `g` is linear.
  let ev : levelSpace (V.formRep (typeKernel l ε)) S.stdPrincipalLevel →ₗ[ℂ] ℂ :=
    { toFun z := (z : V.Form (typeKernel l ε)) g
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  calc ev (X.poincareMap φ)
      = ∑ a : S.Classes × S.BesselCoord, φ a * ev (y a) := by
        simp only [h_sum, map_sum, map_smul, smul_eq_mul]
    _ = X.poincareSeries φ g := sum_congr rfl fun a _ ↦ congrArg (φ a * ·) (hy a g).symm

end Series

open scoped Classical in
/-- Let the hermitian space V fit the admissible filling data S, and let 𝒫a be the Poincaré series
(`X.poincareMap`) of the basis vector at a, as a form on V of type `typeKernel l ε`. For a = (c, i),
a' = (c', i') and k in `UnitaryGroups.stdLevel` with reduction s at the chosen places, the Petersson product
⟨k𝒫a', 𝒫a⟩ is the volume of `S.stdPrincipalLevel` times the (i, i') entry of the amplitude sum, ∑_γ
∫ β_c(y) β_c'(γ⁻¹y) W_i(y) conj(W_i'(γ⁻¹y)) dy. Here γ runs over the rational points such that h_c⁻¹
γ h_c' lies in `S.latticeStabilizer` and has reduction s, y runs over ∏_v `𝔰.G₁`,
h_c = `S.classRep c`, β_c = `S.classCutoff c`, and W is the full Bessel function
`S.besselFn .full`. -/
theorem petersson_poincare {S : BesselSeriesData E 𝔰} {V : Space E 𝔰.BesselIndex ε}
    {l : NumberField.InfinitePlace E → HCParam ε} {kw : NumberField.InfinitePlace E → ℕ → ℕ}
    {Y : Grading V S.N 𝔰.κ (2 * 𝔰.ϱ + 1)} {η : Gf E 𝔰.κ}
    {fitScale : (𝔸f E)ˣ} {fitChange : GL 𝔰.BesselIndex (𝔸f E)}
    {X : S.MatchesGradedSpace V l kw Y η fitScale fitChange} [S.HasLevelAndSizeBounds]
    (c c' : S.Classes) (i i' : S.BesselCoord) {k : stdLevel E 𝔰.BesselIndex} {s : S.ResidueGL}
    (hs : stdLevel.reduceFamily (fun w : Σ j : Fin 2, S.chosenPlaces j ↦ (w.snd : FinPlace E)) k =
      Sigma.uncurry s) :
    inner ℂ
        (V.formRep (FormKernel.ofHC l ε) (k : Gf E 𝔰.BesselIndex)
          (X.poincareMap (EuclideanSpace.single (c', i') 1) : V.Form (FormKernel.ofHC l ε)))
        (X.poincareMap (EuclideanSpace.single (c, i) 1)) =
      volume.real S.stdPrincipalLevel.carrier *
        S.amplitudeSum .full Set.univ c s c' (i, i') := by
  -- Fold the series of `(c, i)` against the translate `z` of that of `(c', i')`, which stays a sum.
  set z : V.Form (typeKernel l ε) := V.formRep (typeKernel l ε) (k : Gf E 𝔰.BesselIndex)
    (X.poincareMap (EuclideanSpace.single (c', i') 1) : V.Form (typeKernel l ε))
  have hz_level : HasLevel (star ⇑z) S.stdPrincipalLevel.toSubgroup := fun u hu g ↦
    congrArg star (hasLevel_mul_right
      (V.mem_levelSpace_formRep_iff.1 (X.poincareMap (.single (c', i') 1)).property) k u hu g)
  -- At `(x, x_c)` the term `γ⁻¹` of the series survives exactly when `γ` lies over `(c, s, c')`.
  have h_value (x : GInf E ε) : z (x, X.classPoint c) =
      ∑' γ : ↥(Set.univ ∩ S.termsOver c s c'),
        (S.classCutoff c' ((S.ratToInf γ)⁻¹ * X.realHomeomorph x)).toReal •
          S.besselFn .full ((S.ratToInf γ)⁻¹ * X.realHomeomorph x) i' := by
    obtain ⟨hk_mem, hk_red⟩ := (X.reduction_finiteEquiv_iff k s).2 ⟨k.property, hs⟩
    have h_one : (S.classRep c)⁻¹ * S.classRep c ∈ S.principalLevel := by simp
    have h_term (γ : S.G E) :
        X.classSupportedBesselCoord (c', i') ((X.ratEquiv γ⁻¹ : UnitaryGroups.G E ε) * ((x, X.classPoint c) * (1, k.1))) =
          if γ ∈ S.termsOver c s c' then
            (S.classCutoff c' ((S.ratToInf γ)⁻¹ * X.realHomeomorph x)).toReal •
              S.besselFn .full ((S.ratToInf γ)⁻¹ * X.realHomeomorph x) i' else 0 := by
      rw [classSupportedBesselCoord_ratEquiv_mul]
      simp [← mem_principalLevel_iff_mem_termsOver c' h_one hk_red γ, classPoint, mul_assoc]
    calc
      _ = ∑' γ : S.G E,
          X.classSupportedBesselCoord (c', i')
            ((X.ratEquiv γ⁻¹ : UnitaryGroups.G E ε) * ((x, X.classPoint c) * (1, k.1))) := by
        change (X.poincareMap (.single (c', i') 1)).val ((x, X.classPoint c) * (1, k.1)) = _
        rw [X.coe_poincareMap]
        simp [poincareSeries, ← ((Equiv.inv (S.G E)).trans X.ratEquiv.toEquiv).tsum_eq]
      _ = _ := by
        rw [← tsum_subtype_eq_of_support_subset (s := Set.univ ∩ S.termsOver c s c')]
        · exact tsum_congr fun γ ↦ by rw [h_term, ite_eq_left γ.property.2]
        · exact fun γ hγ ↦ ⟨trivial, by_contra fun h ↦ hγ ((h_term γ).trans (ite_eq_right h))⟩
  calc
    _ = ∫ g : UnitaryGroups.G E ε, star (z g) * X.poincareSeries (.single (c, i) 1) g ∂V.Γ.quotMeasure := by
      rw [← X.coe_poincareMap]
      rfl
    _ = volume.real S.stdPrincipalLevel.carrier * ∫ x : GInf E ε,
        (S.classCutoff c (X.realHomeomorph x)).toReal • S.besselFn .full (X.realHomeomorph x) i *
          star (z (x, X.classPoint c)) := by
      refine (integral_mul_poincareSeries_eq_sum_classes _ (z.property : V.IsForm _ z).conj
        hz_level).trans ?_
      rw [Fintype.sum_eq_single c fun d hd ↦ by simp [Prod.ext_iff, hd]]
      simp [Prod.ext_iff]
    _ = _ := by
      rw [amplitudeSum_apply_eq_integral_tsum, ← X.measurePreserving_realHomeomorph.integral_comp']
      refine congrArg _ (integral_congr_ae (.of_forall fun x ↦ ?_))
      simp only [h_value, tsum_star, ← tsum_mul_left, besselKernel, ENNReal.toReal_mul, real_smul,
        ofReal_mul, star_mul', Homeomorph.toMeasurableEquiv_coe, RCLike.star_def, conj_ofReal]
      exact tsum_congr fun γ ↦ by ring

end MatchesGradedSpace

end PoincareMap.BesselSeriesData

end PoincareSeries

section MatchesGradedSpace

open Matrix Fintype Subgroup AddChar Function Fin

namespace PoincareMap.BesselSeriesData.MatchesGradedSpace

open PoincareMap.Filling MatrixAlgebra.Filling NumberFields.Filling UnitaryGroups.Filling

open DiscreteSeries

variable {E : Type} {𝔰 : Shape} [Field E] [CMType E] {S : BesselSeriesData E 𝔰}
  {ε : 𝔰.BesselIndex → ℤˣ} {l : NumberField.InfinitePlace E → HCParam ε}
  {kw : NumberField.InfinitePlace E → ℕ → ℕ} {V : Space E 𝔰.BesselIndex ε}
  {Y : Grading V S.N 𝔰.κ (2 * 𝔰.ϱ + 1)} {η : Gf E 𝔰.κ}
  {fitScale : (𝔸f E)ˣ} {fitChange : GL 𝔰.BesselIndex (𝔸f E)} [DiscreteSeries.UnitarySignFrame 𝔰 ε]

open MeasureTheory Measure ComplexConjugate

variable [WeilData E]

/-- The Poincaré series represents the Bessel period from the supplied local averages. -/
theorem integral_poincareSeries_eq_period_of_average
    (h : S.MatchesGradedSpace V l kw Y η fitScale fitChange) [S.HasLevelAndSizeBounds]
    (a : NumberField.InfinitePlace E → ℝ) (x₀ : NumberField.InfinitePlace E → 𝔰.G₁)
    (u : (v : NumberField.InfinitePlace E) → EuclideanSpace ℂ (S.besselSystem v).Index)
    (h_int : ∀ v y, Integrable (besselIntegrand (l v) (S.besselSystem v).rep (x₀ v) (u v) y)
      𝔰.besselGraphMeasure)
    (h_eq : ∀ v y, (S.besselSystem v).besselFn .full y =
      a v • besselAverage (l v) (S.besselSystem v).rep (x₀ v) (u v) y)
    (hj_genericConst : WeilData.j * Y.genericConst = -(S.M * S.deltaE : E)⁻¹) :
    let g₀ := h.realHomeomorph.symm x₀
    let t := h.besselPeriodFunctional a u
      ∀ (ψ : levelSpace (algFormRep kw 0) S.sourceLevel) {y : UnitaryGroups.G E ε → ℂ},
        V.IsForm (star (typeKernel l ε)) y → HasLevel y S.stdPrincipalLevel.toSubgroup →
        ∫ x : UnitaryGroups.G E ε, (y * h.poincareSeries (h.sourceFormCoords ψ)) x ∂V.Γ.quotMeasure =
          ∫ r : Y.besselGroup, Y.sourceFn t (algFormRep kw 0 η ψ.1) r *
            y (r.1 * (g₀, 1)) ∂Y.besselMeasure := by
  let g₀ := h.realHomeomorph.symm x₀
  let t := h.besselAverageFunctional a u
  let volJ' := h.classIntegralFactor
  let volJ : ℝ := volume.real S.stdPrincipalLevel.carrier
  have h_bessel (ψ : AlgForm (E := E) 𝔰.κ kw 0) (c : S.Classes) (x : GInf E ε) :
      h.weylBesselEquiv (ψ.val c.out) ⬝ᵥ S.besselFn .full (h.realHomeomorph x) =
        ∫ s : Y.besselReal, conj (typeKernel l ε (g₀⁻¹ * s.1⁻¹ * x)) *
          Y.sourceFn t (algFormRep kw 0 η ψ) (h.classSection c s) ∂haar :=
    h.dotProduct_besselFn_eq_integral_of_average a x₀ u h_int h_eq hj_genericConst ψ c x
  obtain ⟨h_vol, h_classes⟩ := h.integral_besselMeasure_eq_sum
  dsimp only
  intro ψ y hy hy_level
  let W : Y.besselGroup → ℂ := Y.sourceFn t (algFormRep kw 0 η ψ.1)
  have hW : Y.IsEquivariant W := Y.isEquivariant_sourceFn (odd_two_mul_add_one _) _ _
  have hW_cont : Continuous W := hW.continuous
  have hy_cont : Continuous y := hy.continuous
  have hW_rat : (Y.ratBessel.subgroupOf Y.besselGroup).FixesLeft W :=
    fun γ hγ ↦ hW.rat_mul γ (mem_subgroupOf.mp hγ).1
  have hW_level (r) (k : Y.besselFin) (hk : k.1 ∈ S.stdPrincipalLevel) :
      W (r * Y.besselProdEquiv (1, k)) = W r :=
    h.sourceFn_mul_of_mem_stdPrincipalLevel hj_genericConst t ψ r hk
  -- The function `𝒲` is integrable over each `U_c \ R(F_∞)`, since `[R]` is compact.
  obtain ⟨hW_int, -⟩ := h_classes hW_cont.measurable hW_rat hW_level
    (integrable_of_isCocompact Y.isCocompact_ratBessel hW_cont hW_rat)
  have hW_inv (c : S.Classes) (u : S.classUnipotent c) (s : Y.besselReal) :
      W (h.classSection c (h.classUnipotentToReal c u * s)) = W (h.classSection c s) := by
    let k := h.classPointConjFinite u
    obtain ⟨hk, h_eq⟩ := h.classPointConjFinite_spec u
    let γ : Y.besselGroup := ⟨h.ratEquiv u, h.ratEquiv_classUnipotent_mem_besselGroup u⟩
    have h_move : γ * h.classSection c s = h.classSection c (h.classUnipotentToReal c u * s) *
        Y.besselProdEquiv (1, k) := Subtype.ext (h_eq s)
    rw [← hW_level _ k hk, ← h_move, hW.rat_mul γ (h.ratEquiv u).2]
  -- The period integrates a function `F` on `[R]` that is right invariant under `J'`.
  let F (r : Y.besselGroup) : ℂ := W r * y (r.1 * (g₀, 1))
  have hF_rat : (Y.ratBessel.subgroupOf Y.besselGroup).FixesLeft F := fun γ hγ r ↦ by
    simp [F, hW_rat γ hγ r, mul_assoc, hy.rat_mul _ (mem_subgroupOf.mp hγ).1]
  have hF_level (r) (k : Y.besselFin) (hk : k.1 ∈ S.stdPrincipalLevel) :
      F (r * Y.besselProdEquiv (1, k)) = F r := by
    simp only [F, hW_level r k hk, ← hy_level k hk (r.1 * (g₀, 1))]
    simp [Grading.besselProdEquiv, mul_assoc]
  obtain ⟨-, h_period⟩ :=
    h_classes (by fun_prop) hF_rat hF_level (hW.integrable_mul hy.toIsAutomorphic (g₀, 1))
  calc _ = (volJ : ℂ) * ∑ c, ∫ x, (S.classCutoff c (h.realHomeomorph x)).toReal •
          (∫ s : Y.besselReal, conj (typeKernel l ε (g₀⁻¹ * s.1⁻¹ * x)) *
            W (h.classSection c s) ∂haar) * y (x, h.classPoint c) := by
        simpa only [W, ← h_bessel, dotProduct, sourceFormCoords_apply, Pi.mul_apply] using
          integral_mul_poincareSeries_eq_sum_classes (X := h) (h.sourceFormCoords ψ) hy hy_level
    _ = (volJ : ℂ) * ∑ c, ∫ s : Y.besselReal, (S.classCutoff c (h.realHomeomorph s)).toReal •
          (W (h.classSection c s) * y (s * g₀, h.classPoint c)) ∂haar := by
        congr 2 with c
        exact h.integral_classCutoff_integral_mul c h.isIdempotentKernel.continuous.star
          ((starL' ℝ).integrable_comp_iff.2 h.isIdempotentKernel.integrable) g₀ hy hy_level
          (by unfold classSection; fun_prop) (hW_inv c) (hW_int c)
    _ = (volJ / volJ' : ℂ) * ∫ r : Y.besselGroup, F r ∂Y.besselMeasure := by
        simp [h_period, ← mul_assoc, h_vol, volJ', F, classSection, Grading.besselProdEquiv]
    _ = _ := by
      simp only [besselPeriodFunctional, F, W, g₀, t, volJ, volJ',
        Grading.sourceFn_smul_left, mul_assoc, integral_const_mul]

end PoincareMap.BesselSeriesData.MatchesGradedSpace

end MatchesGradedSpace

end
