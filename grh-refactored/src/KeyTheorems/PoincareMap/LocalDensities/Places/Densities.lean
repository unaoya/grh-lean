module

public import KeyTheorems.PoincareMap.LocalDensities.Places.FloorForms
public import KeyTheorems.PoincareMap.DiscreteSeries.Bruhat.FloorConvolutions
public import KeyTheorems.PoincareMap.DiscreteSeries.Bruhat.FloorGroupConjugation
public import KeyTheorems.PoincareMap.DiscreteSeries.Bruhat.FloorGroups
public import KeyTheorems.PoincareMap.DiscreteSeries.Bruhat.FloorMeasures

/-!
# Descent of the integral forms on the floors

A pushforward formula for the floor measure expresses the form at floor
`b` as the integral of a product of correlations from floor `b + 1` on.
The descent is applied with a measurable weight and then with an
additive character.

The forms and the mass formula at floor 0 are in
`KeyTheorems.PoincareMap.LocalDensities.Places.FloorForms`.

## Relation to the literature

Source: new. Part of the proof of the Poincaré map estimate, shown for this proof.
-/

open Analysis DiscreteSeries MatrixAlgebra NumberFields UnitaryGroups

@[expose] public section

open PoincareMap

noncomputable section

namespace PoincareMap.Floors
open MatrixAlgebra.Floors

open Matrix MeasureTheory Measure ENNReal Fintype FloorGroups ComplexConjugate InnerProductSpace
  PlaceData Finset Function RCLike Place

variable {A : Type} [CommRing A] [StarRing A] [TopologicalSpace A] [MeasureSpace A] [P : Place A]
  {ι : Type} [Fintype ι] [DecidableEq ι] {m : ℕ} {𝔰 : Shape} (j : ℕ)
  {T : 𝔰.Form A} [IsHermitianUnit T.splitGram]
  {F : PlaceData ι T m} (p q : ℕ → Aˣ) {I : Type} [Fintype I]
  (W : T.G → EuclideanSpace ℂ I) (x : T.G) (Γ : Gauge F)

variable {j p q W x}

/-- The form of floor `b` as an integral of products of correlations from floor `b + 1` on. Let the
place datum `F` have a gauge, let `W` be a cut Bessel function whose majorant
`F.formMajorant b p q W`, for sequences of units `p q : ℕ → Aˣ`, has a finite integral against
𝖬 = `F.groupMeasure`, and let φ be measurable with |φ| ≤ 1. Let `F.floorMeasure b` be the image
under `(c, n) ↦ (v c)⁻¹ * n` of the product of `volume.withDensity ρ` and `ζ`, where `v` and `ρ` are
measurable, `ρ` is a.e. finite and `ζ` is carried by
`partialUnitriangularGroup (b + 1) ⊓ floorGroup b`. Write Z(x) for the Gram entry
`T.frameGram x b b`. Let `Ψ c` be, for almost every `c`, the product of `t`, the density
`F.headDensity b p q`, `ρ c`, φ(Z(v c)) and the integral over positions and points of
`F.partialCorrelationProduct (b + 1)` for the twist `weylRatio b p q` and the element
`weylElem b p * v c`. Then `Ψ` is integrable, and its integral is `t` times the form
`F.floorForm b p q W (φ ∘ Z)`. -/
lemma PlaceData.integrable_and_integral_succ_eq_mul_floorForm {W : T.G → EuclideanSpace ℂ I}
    (Γ : Gauge F) (hW : F.IsCut W) (b : Fin 𝔰.n) {ζ : Measure T.G} [SFinite ζ] {v : A → T.G}
    {ρ : A → ℝ≥0∞} {Ψ φ : A → ℂ} {t : ℂ} (hφ : Measurable φ) (hφ_le : ∀ c : A, ‖φ c‖ ≤ 1)
    (h_fin : ∫⁻ x : T.G, F.formMajorant b p q W x ∂F.groupMeasure ≠ ∞)
    (hζ : ∀ᵐ n : T.G ∂ζ, n ∈ partialUnitriangularGroup (b + 1) ⊓ floorGroup b)
    (hρ : ∀ᵐ c : A, ρ c < ∞)
    (h_conv : F.floorMeasure b = (volume.withDensity ρ).map (fun c : A ↦ (v c)⁻¹) ∗ₘ ζ)
    (hΨ : ∀ᵐ c : A,
      Ψ c = t *
          (F.headDensity b p q * ρ c).toReal •
            (φ (T.frameGram (v c) b b) *
              ∫ z : T.G × T.G, F.partialCorrelationProduct (b + 1) W z.1 (weylRatio b p q)
                (weylElem b p * v c)
                z.2 ∂F.groupMeasure.prod ((ζ ∗ₘ F.floorMeasure b) ∗ₘ F.partialGroupMeasure 0 b)))
    (hv : Measurable v := by fun_prop) (hρm : Measurable ρ := by fun_prop) :
    Integrable Ψ ∧ ∫ c : A, Ψ c =
      t * F.floorForm b p q W fun x : T.G ↦ φ (T.frameGram x b b) := by
  -- The substitution `τ = (v c)⁻¹ n σ`, `g' = n σ g` (`n` under `ζ`) shows that the integrand
  -- `succTerm` on floor `b + 1` and the integrand `formTerm` of `formIntegrand` have the same image
  -- measure; Fubini does the rest.
  let χ (x : T.G) : ℂ := φ (T.frameGram x b b)
  have hχ : Measurable χ := by fun_prop [frameGram]
  have hχ_left {n : T.G} (hn : n ∈ partialUnitriangularGroup (b + 1) ⊓ floorGroup b) (y : T.G) :
      χ (n * y) = χ y := congrArg φ (frameGram_diag_mul hn y).1
  have hχ_right {n : T.G} (hn : n ∈ partialUnitriangularGroup (b + 1) ⊓ floorGroup b) (y : T.G) :
      χ (y * n) = χ y := congrArg φ (frameGram_diag_mul hn y).2
  have h_plain : F.IsPairingKernel b (frameCorrelation W 1) 1 :=
    Γ.isPairingKernel_frameCorrelation_one hW b
  have h_twisted : F.IsPairingKernel b (frameCorrelation W (weylRatio b p q)) (weylRatio b p q) :=
    Γ.isPairingKernel_frameCorrelation hW b p q
  let succTerm : (T.G × T.G) × A → ℂ := fun (z, c) ↦
    χ (v c) * F.partialCorrelationProduct (b + 1) W z.1 (weylRatio b p q) (weylElem b p * v c) z.2
  let formTerm : ((T.G × T.G) × T.G) × T.G → ℂ := fun (((x, g), σ), τ) ↦
    χ (σ * τ⁻¹) * F.partialCorrelationProduct (b + 1) W x (weylRatio b p q) (σ * weylElem b p * τ⁻¹)
      (σ * g)
  have h_succ_meas : Measurable succTerm := by
    unfold succTerm
    fun_prop [partialCorrelationProduct]
  have h_form_meas : Measurable formTerm := by
    unfold formTerm
    fun_prop [partialCorrelationProduct]
  let ν : Measure (T.G × T.G) :=
    F.groupMeasure.prod ((ζ ∗ₘ F.floorMeasure b) ∗ₘ F.partialGroupMeasure 0 b)
  let μ_succ : Measure ((T.G × T.G) × A) := ν.prod (volume.withDensity ρ)
  let μ_form : Measure (((T.G × T.G) × T.G) × T.G) :=
    ((F.groupMeasure.prod (F.partialGroupMeasure 0 b)).prod (F.floorMeasure b)).prod
      (F.floorMeasure b)
  have h_invariant (x g σ τ : T.G) {s : T.G}
      (hs : s ∈ partialUnitriangularGroup (b + 1) ⊓ floorGroup b) :
      formTerm (((x, g), σ), s * τ) = formTerm (((x, g), σ), τ) := by
    simp [formTerm, partialCorrelationProduct, mul_assoc s, ← mul_assoc σ, hχ_right (inv_mem hs),
      h_twisted.partialCorrelation_mul_left (b : ℕ).le_succ hs]
  have h_subst (x g : T.G) (c : A) {σ n : T.G} (hσ : σ ∈ floorGroup b)
      (hn : n ∈ partialUnitriangularGroup (b + 1) ⊓ floorGroup b) :
      formTerm (((x, g), σ), (v c)⁻¹ * n * σ) = succTerm ((x, n * σ * g), c) := by
    simp [formTerm, succTerm, partialCorrelationProduct, weylElem_mul_left_comm hn.2,
      weylElem_mul_left_comm hσ, h_plain.partialCorrelation_mul_left (b : ℕ).le_succ hn,
      hχ_left (inv_mem hn), mul_assoc]
  -- For fixed `x`, `g`, `σ`: translate `τ` by `σ`, then expand `F.floorMeasure b` by `h_conv`.
  have h_fiber {f : ℂ → ℝ≥0∞} (hf : Measurable f) (x g : T.G) {σ : T.G} (hσ : σ ∈ floorGroup b) :
      ∫⁻ n : T.G, ∫⁻ c : A, f (succTerm ((x, n * σ * g), c)) ∂volume.withDensity ρ ∂ζ =
        ∫⁻ τ : T.G, f (formTerm (((x, g), σ), τ)) ∂F.floorMeasure b :=
    calc
      _ = ∫⁻ n : T.G, ∫⁻ c : A, f (formTerm (((x, g), σ), (v c)⁻¹ * n * σ))
            ∂volume.withDensity ρ ∂ζ :=
        lintegral_congr_of_ae_imp hζ fun n hn ↦ by simp only [h_subst x g _ hσ hn]
      _ = ∫⁻ τ : T.G, f (formTerm (((x, g), σ), τ * σ)) ∂F.floorMeasure b := by
        rw [h_conv, lintegral_mconv_symm (by fun_prop)]
        exact lintegral_congr fun n ↦ by rw [lintegral_map (by fun_prop) (by fun_prop)]
      _ = ∫⁻ τ : T.G, f (formTerm (((x, g), σ), τ)) ∂F.floorMeasure b :=
        lintegral_floorMeasure_mul_right (f := fun τ : T.G ↦ f (formTerm (((x, g), σ), τ))) le_rfl
          (fun s hs τ ↦ congrArg f (h_invariant x g σ τ hs))
          ⟨mem_partialUnitriangularGroup_of_mem_floorGroup hσ, hσ⟩
  have h_law : ProbabilityTheory.IdentDistrib succTerm formTerm μ_succ μ_form := by
    refine ⟨h_succ_meas.aemeasurable, h_form_meas.aemeasurable, ext_of_lintegral _ fun f hf ↦ ?_⟩
    rw [lintegral_map hf h_succ_meas, lintegral_map hf h_form_meas]
    -- Write both sides as iterated integrals over `x`, `g`, `σ` and the remaining variables.
    -- (As a discharger, `fun_prop` needs `with_unfolding_all` to treat the inner integrals.)
    simp (disch := with_unfolding_all fun_prop) only [μ_succ, μ_form, ν, lintegral_prod,
      lintegral_mconv_symm]
    refine lintegral_congr fun x ↦ lintegral_congr fun g ↦ ?_
    exact lintegral_congr_of_ae_imp ae_floorMeasure_mem fun σ hσ ↦ h_fiber hf x g hσ
  -- As `‖χ‖ ≤ 1`, the integral of `‖formTerm‖` is at most that of `F.formMajorant`.
  have h_form_le : ∫⁻ z : ((T.G × T.G) × T.G) × T.G, ‖formTerm z‖ₑ ∂μ_form ≤
      ∫⁻ x : T.G, F.formMajorant b p q W x ∂F.groupMeasure := by
    have hχ_le (y : T.G) : ‖χ y‖ₑ ≤ 1 := by
      rw [← ofReal_norm]
      exact ofReal_le_one.2 (hφ_le _)
    simp (disch := with_unfolding_all fun_prop) only [μ_form, lintegral_prod]
    refine lintegral_mono fun x ↦ lintegral_mono fun g ↦ ?_
    simp only [formTerm, enorm_mul]
    grw [hχ_le]
    -- The remaining double integral over floor `b` splits into the two factors `floorCorrelationL1Norm`.
    simp only [one_mul, floorCorrelationL1Norm, partialCorrelationProduct, enorm_mul, enorm_conj,
      _root_.mul_inv_rev,
      inv_inv, mul_assoc, inv_mul_cancel_left]
    exact (lintegral_lintegral_mul (by fun_prop) (by fun_prop)).le
  have h_form_int : Integrable formTerm μ_form :=
    ⟨h_form_meas.aestronglyMeasurable, h_form_le.trans_lt h_fin.lt_top⟩
  have h_succ_int : Integrable succTerm μ_succ := h_law.integrable_iff.2 h_form_int
  constructor
  · have h_int : Integrable fun c : A ↦ (ρ c).toReal • ∫ z : T.G × T.G, succTerm (z, c) ∂ν :=
      (integrable_withDensity_iff_integrable_smul' hρm hρ).1 h_succ_int.integral_prod_right
    simpa [succTerm, χ, ν, integrable_congr hΨ, mul_assoc, integral_const_mul] using
      (h_int.const_mul _).const_mul t
  · -- The integrals of `succTerm` and `formTerm` are equal; Fubini gives the two sides.
    have h_fubini : ∫ c : A, (ρ c).toReal • ∫ z : T.G × T.G, succTerm (z, c) ∂ν =
        ∫ z : T.G × T.G, ∫ σ : T.G, ∫ τ : T.G, formTerm ((z, σ), τ) ∂F.floorMeasure b
          ∂F.floorMeasure b ∂F.groupMeasure.prod (F.partialGroupMeasure 0 b) := by
      have h_eq : ∫ z, succTerm z ∂μ_succ = ∫ z, formTerm z ∂μ_form := h_law.integral_eq
      rwa [integral_prod_symm _ h_succ_int, integral_prod _ h_form_int,
        integral_prod _ h_form_int.integral_prod_left,
        integral_withDensity_eq_integral_toReal_smul hρm hρ] at h_eq
    calc ∫ c : A, Ψ c
      _ = t * ((F.headDensity b p q).toReal *
          ∫ c : A, (ρ c).toReal • ∫ z : T.G × T.G, succTerm (z, c) ∂ν) := by
        simp [succTerm, χ, ν, integral_congr_ae hΨ, mul_assoc, integral_const_mul]
      _ = t * F.floorForm b p q W χ := by
        simp only [h_fubini, formTerm, floorForm, formIntegrand]

/-- Descent. Let the place datum F have a gauge, let W be a cut Bessel function, `p q : ℕ → Aˣ`
sequences of units and a < ϱ. Let the majorant `F.formMajorant a p q W` have a finite integral
against 𝖬 = `F.groupMeasure`, and let φ be a measurable function on A with |φ| ≤ 1. Then
c ↦ φ(c) · t · 𝓘_{a+1}((p, c), (q, c); 1) is integrable, with integral t · 𝓘_a(p, q; φ(Z_{a,a})).
Here 𝓘_j(p, q; ω) is `F.floorForm j p q W ω`, (p, c) is p with the entry a replaced by c, and
Z_{a,a}(x) = h(f_a, x f_a) is a diagonal entry of `T.frameGram x`. -/
theorem Gauge.integral_weight_mul_floorForm_succ {W : T.G → EuclideanSpace ℂ I} (Γ : Gauge F)
    (hk : F.IsCut W) (a : Fin 𝔰.ϱ) (t : ℂ) {φ : A → ℂ} (hφ : Measurable φ)
    (hφ_le : ∀ c : A, ‖φ c‖ ≤ 1)
    (h_fin : ∫⁻ x : T.G, F.formMajorant a p q W x ∂F.groupMeasure ≠ ∞) :
    let f (c : A) : ℂ :=
      φ c * (t * F.floorForm (a + 1) (update p a (unitOrOne c)) (update q a (unitOrOne c)) W 1)
    Integrable f ∧
    ∫ c : A, f c =
      t * F.floorForm a p q W fun x : T.G ↦ φ (T.frameGram x a.castSucc a.castSucc) := by
  -- This is `integrable_and_integral_succ_eq_mul_floorForm` for the big cell: `F.floorMeasure a` is
  -- the law of `(floorWeyl a c)⁻¹ * n`, for `c` with the density `ρ` and `n` under
  -- `heisenbergMeasure a`.
  have h_cell : F.floorMeasure a.castSucc =
      (volume.withDensity fun c : A ↦ P.modulus c ^ (𝔰.k + 1 + 2 * (𝔰.ϱ - (a + 1)))).map
        (fun c : A ↦ (floorWeyl a.castSucc c)⁻¹) ∗ₘ heisenbergMeasure a.castSucc :=
          ite_eq_left a.isLt
  refine integrable_and_integral_succ_eq_mul_floorForm Γ hk a.castSucc hφ hφ_le h_fin
    (ae_mem_floorUnipotent.mono fun n hn ↦ ⟨unipotentBelow_le_partialUnitriangularGroup hn.2, hn.1⟩)
    (ae_isUnit.mono ?_) h_cell (ae_isUnit.mono ?_)
  · rintro _ ⟨c, rfl⟩
    simp [Ne.lt_top]
  · -- At a unit `c` the integrand is the one of `integrable_and_integral_succ_eq_mul_floorForm`:
    -- the Weyl element of floor `a + 1` is `weylElem a p * floorWeyl a c`, the twist `weylRatio` is
    -- unchanged, `floorWeyl a c` has Gram entry `c`, and the new factor of `headDensity` gives the
    -- density `ρ c`.
    rintro _ ⟨c, rfl⟩
    have h_density : F.headDensity (a + 1) (update p a c) (update q a c) =
        F.headDensity a p q * P.modulus (c : A) ^ (𝔰.k + 1 + 2 * (𝔰.ϱ - (a + 1))) := by
      simp [headDensity, ← sq, LT.lt.ne, ← rpow_two, -rpow_ofNat, field, prod_range,
        Fin.prod_univ_castSucc]
    have h_weyl : (weylElem (a + 1) (update p a c) : T.G) = weylElem a p * floorWeyl a (c : A) := by
      simp [weylElem_succ, (commute_weylElem _).eq]
    have h_ratio : (weylRatio (a + 1) (update p a c) (update q a c) : T.G) = weylRatio a p q := by
      simp [weylRatio, weylElem_succ, mul_assoc]
    have h_form : F.floorForm (a + 1) (update p a c) (update q a c) W 1 =
        (F.headDensity (a + 1) (update p a c) (update q a c)).toReal *
          ∫ z : T.G × T.G, F.partialCorrelationProduct (a + 1) W z.1 (weylRatio a p q)
            (weylElem a p * floorWeyl a (c : A)) z.2
            ∂F.groupMeasure.prod (F.partialGroupMeasure 0 (a + 1)) := by
      simp only [floorForm, ← h_weyl, ← h_ratio, ← partialCorrelationProduct_eq Γ hk]
    have h_stack : F.partialGroupMeasure 0 (a + 1) =
        (heisenbergMeasure a ∗ₘ F.floorMeasure a) ∗ₘ F.partialGroupMeasure 0 a := descConv_succ a
    simp only [Fin.val_castSucc, unitOrOne_val, h_form, h_density, h_stack, frameGram_floorWeyl,
      Complex.real_smul]
    ring

/-- Descent for a character: the case φ(c) = ψ(ηc) of
`PoincareMap.Floors.Gauge.integral_weight_mul_floorForm_succ`, for a cut Bessel function `W` whose majorant
on floor `a` has a finite integral against `F.groupMeasure`. As a function of the common entry `c`
of `p` and `q` at `a`, ψ(ηc) times `t` times the form of floor `a + 1` with weight `1` is
integrable, and its integral is `t` times the form of floor `a` with the weight ψ(η Z(x)), where
Z(x) is the Gram entry `T.frameGram x a a`. -/
theorem Gauge.integral_psi_mul_floorForm_succ (Γ : Gauge F) (hW : F.IsCut W) (a : Fin 𝔰.ϱ) (t : ℂ)
    (η : A) (h_fin : ∫⁻ x : T.G, F.formMajorant a p q W x ∂F.groupMeasure ≠ ∞) :
    let f (c : A) : ℂ :=
      ψ (η * c) *
        (t * F.floorForm (a + 1) (update p a (unitOrOne c)) (update q a (unitOrOne c)) W 1)
    Integrable f ∧
    ∫ c : A, f c =
      t * F.floorForm a p q W fun x : T.G ↦ ψ (η * T.frameGram x a.castSucc a.castSucc) :=
  Γ.integral_weight_mul_floorForm_succ hW a t (φ := fun c : A ↦ ψ (η * c)) (by fun_prop)
    (fun c ↦ (P.norm_psi (η * c)).le) h_fin

end PoincareMap.Floors

end
