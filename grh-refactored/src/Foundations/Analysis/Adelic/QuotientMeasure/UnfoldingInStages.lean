module

public import Foundations.Analysis.Adelic.QuotientMeasure.Basic

/-!
# Pushing forward quotient measures, unfolding in stages and vanishing criteria

This file studies integrals over a quotient `Γ \ G` by a discrete subgroup `Γ`, with `μ` a Haar
measure. For a `Γ`-invariant `F`, `(Γ.quotMeasure μ)[F]` is the integral of `F` over `Γ \ G`. Such
integrals are compared with integrals over a quotient `Λ \ H` of a second group mapping to `G`, and
are written as iterated integrals with inner integral over `Λ \ H`. From this follow two criteria
for the integral of a continuous left `Γ`-invariant function to vanish.

## Main definitions and results

* `Analysis.integral_comp_quotMeasure_eq_smul`: for a continuous surjection `H → G` of unimodular
  groups taking `Λ` into `Γ`, the integral over `Λ \ H` of a pulled-back invariant function is a
  fixed multiple of its integral over `Γ \ G`. Unimodular means the Haar measures are also right
  invariant.
* `Analysis.integral_quotMeasure_stages`: the integral over `Γ \ G` is an iterated integral whose inner
  integral is over `Λ \ H`.
* `Analysis.integral_quotMeasure_eq_integral_cosetMeasure`: the case of a closed subgroup, with the outer
  integral over `i(H) \ G` (`Analysis.cosetMeasure`).
* `Analysis.integral_stages_eq_cosetIntegral_mul`: if the inner integral through each `g` is
  `ρ g * c`, unfolding gives the integral of `ρ` over the coset measure times `c`.
* `Analysis.integral_quotMeasure_eq_zero_of_mean`: the integral vanishes if an average of translates of
  `F` by elements of a closed subgroup `H ≥ Γ` is `a • F` and these elements scale the Haar measure
  of `H` by `d ≠ a`.
* `Analysis.integral_quotMeasure_eq_zero_of_twist`: the integral vanishes if `F (u * y) = c • F y` with
  `‖c‖ = 1` and `c ≠ 1`.

## Relation to the literature

Known; see `Foundations.Analysis.Adelic.QuotientMeasure.Basic` for sources.
-/

/-! ## Pushing forward quotient measures and unfolding in stages -/

open Analysis MatrixAlgebra

@[expose] public section

section UnfoldingInStages

open MeasureTheory Measure Topology MulAction Function ProbabilityTheory

variable {G H V : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H]
  [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H] [NormedAddCommGroup V]
  [NormedSpace ℝ V] [MeasurableSpace V] [BorelSpace V]
  {Γ : Subgroup G} [DiscreteTopology Γ]
  (Λ : Subgroup H) [DiscreteTopology Λ]
  (μ : Measure G) [IsHaarMeasure μ]
  (ν : Measure H) [IsHaarMeasure ν]

/-- Unfold the source quotient measure along the homomorphism and the target lattice. -/
noncomputable def Analysis.unfoldingPushforward [T2Space H] (π : H →* G) : Measure G :=
  ((Λ.quotMeasure ν).prod count).map fun p : H × Γ ↦ (p.2 : G) * π p.1

/-- The scaling factor for integrals pulled back between the two quotients. -/
noncomputable def Analysis.quotientPullbackScale [T2Space H] (π : H →* G) : ℝ :=
  (rightHaarScale μ (unfoldingPushforward (Γ := Γ) Λ ν π)).toReal

/-- The explicit scale relates the integrals of every measurable invariant function. -/
lemma Analysis.integral_comp_quotMeasure_eq_smul [T2Space H]
    [μ.IsMulRightInvariant] [ν.IsMulRightInvariant]
    {π : H →* G} (hπ : Continuous π) (hπ_surj : Surjective π) (hΛ : Λ ≤ Γ.comap π) :
    ∀ F : G → V, Measurable F → Γ.FixesLeft F →
      ∫ r : H, F (π r) ∂Λ.quotMeasure ν =
        quotientPullbackScale (Γ := Γ) Λ μ ν π • ∫ g : G, F g ∂Γ.quotMeasure μ := by
  -- The image `κ` of `Λ.quotMeasure ν ⊗ count` under `(r, γ) ↦ γ * π r` is right invariant,
  -- hence equals `d • μ`. So for invariant `F`, `F ∘ π` on `Λ \ H` is distributed as `F` for `d`
  -- times the measure of `Γ \ G`, and `c = d.toReal`.
  let κ := unfoldingPushforward (Γ := Γ) Λ ν π
  have hκ : κ.IsMulRightInvariant := by
    refine ⟨hπ_surj.forall.2 fun a ↦ ext_of_lintegral _ fun f hf ↦ ?_⟩
    -- The sum of `f` over the orbit `Γ * π r` is a `Λ`-invariant function of `r`, as `π Λ ≤ Γ`.
    let S (r : H) : ENNReal := ∫⁻ γ : Γ, f (γ * π r) ∂count
    have hS (δ : Λ) (r : H) : S (δ • r) = S r := by
      simpa [S, Subgroup.smul_def, mul_assoc] using
        lintegral_mul_right_eq_self (μ := count) (fun γ : Γ ↦ f (γ * π r)) ⟨π δ, hΛ δ.2⟩
    -- So its integral over `Λ \ H` is unchanged by the right translation `r ↦ r * a`.
    have h_transl : ∫⁻ r, S (r * a) ∂Λ.quotMeasure ν = ∫⁻ r, S r ∂Λ.quotMeasure ν :=
      (identDistrib_orbitMeasure_mul_right a hS).lintegral_eq
    simpa (disch := fun_prop) [κ, unfoldingPushforward, lintegral_map, lintegral_prod, S, mul_assoc] using h_transl
  have : SFinite κ := by
    dsimp [κ, unfoldingPushforward]
    infer_instance
  let d := rightHaarScale μ κ
  have hd : κ = d • μ := rightHaarScale_spec μ hκ
  intro F hF hF_inv
  -- `κ = d • μ` says that the measure of `Λ \ H` unfolds to `d • μ` along `π`.
  have h_dist : IdentDistrib F (F ∘ π) (Γ.quotMeasure (d • μ)) (Λ.quotMeasure ν) :=
    identDistrib_orbitMeasure_of_unfold (.id _) ⟨by fun_prop, hd⟩ hF (by fun_prop)
      fun γ ↦ hF_inv γ γ.2
  simpa [quotientPullbackScale, d, κ, withDensity_smul_measure] using h_dist.integral_eq.symm

/-- Unfolding in stages. Let `i : H → G` be an injective homomorphism with `i Λ = Γ` (both
discrete), `ν` a Haar measure on `H`, and let `(z, h) ↦ i h * T z` carry `m ⊗ ν` to `μ`. Let `F`
be measurable, left `Γ`-invariant and integrable on `Γ \ G`. Then (a) the integral of
`a ↦ F (i a * T z)` over `Λ \ H` is `m`-integrable in `z` and (b) its integral against `m` is the
integral of `F` over `Γ \ G`. -/
lemma Analysis.integral_quotMeasure_stages [T2Space H] {Z : Type*} [MeasurableSpace Z] {m : Measure Z}
    {μ : Measure G} [SFinite m] (T : Z → G) {i : H →* G} (hi : Injective i)
    (hT : MeasurePreserving (fun p : Z × H ↦ i p.2 * T p.1) (m.prod ν) μ) (hΓ : Λ.map i = Γ)
    {F : G → V} (hF : Measurable F) (hF_inv : Γ.FixesLeft F)
    (hF_int : Integrable F (Γ.quotMeasure μ)) :
    Integrable (fun z : Z ↦ ∫ a : H, F (i a * T z) ∂Λ.quotMeasure ν) m ∧
    ∫ g : G, F g ∂Γ.quotMeasure μ = ∫ z : Z, ∫ a : H, F (i a * T z) ∂Λ.quotMeasure ν ∂m := by
  -- The map `((z, a), l) ↦ i l * (i a * T z)` unfolds `m ⊗ Λ.quotMeasure ν` to `μ`, so `F` on
  -- `Γ \ G` is distributed as `(z, a) ↦ F (i a * T z)`; Fubini's theorem finishes.
  let e : Λ ≃* Γ := (Λ.equivMapOfInjective _ hi).trans (.subgroupCongr hΓ)
  have h_unfold : MeasurePreserving (fun p : (Z × H) × Λ ↦ e p.2 • (i p.1.2 * T p.1.1))
      ((m.prod (Λ.quotMeasure ν)).prod count) μ := by
    -- Unfold `Λ \ H` to `H` in the second factor by `(a, l) ↦ l • a`, then apply `hT`.
    simpa [Function.comp_def, MeasurableEquiv.prodAssoc, Subgroup.smul_def, e, mul_assoc] using
      hT.comp (((MeasurePreserving.id m).prod measurePreserving_orbitMeasure).comp
        (measurePreserving_prodAssoc m (Λ.quotMeasure ν) count))
  have h_dist :
      IdentDistrib F (fun p : Z × H ↦ F (i p.2 * T p.1)) (Γ.quotMeasure μ)
        (m.prod (Λ.quotMeasure ν)) :=
    identDistrib_orbitMeasure_of_unfold (measurePreserving_count e.toEquiv) h_unfold hF
      hT.measurable fun γ ↦ hF_inv γ γ.2
  have h_int := h_dist.integrable_snd hF_int
  exact ⟨h_int.integral_prod_left, h_dist.integral_eq.trans (integral_prod _ h_int)⟩

/-- The quotient measure on `i(H) \ G`, carried by `G`, of the Haar measures `μ` on `G` and `ν` on
`H`, for `H` acting on `G` by left translation through `i`; it is used for closed embeddings
`i : H → G`. -/
noncomputable def Analysis.cosetMeasure (i : H →* G) : Measure G :=
  letI := compHom G i
  orbitMeasure ν μ

open scoped Pointwise ENNReal in
/-- The saturation `i(H) * C` of a compact set has finite mass for the left coset measure. -/
lemma Analysis.cosetMeasure_saturation_lt_top [T2Space H] [ν.IsMulRightInvariant]
    {i : H →* G} (hi : IsClosedEmbedding i) {C : Set G} (hC : IsCompact C) :
    cosetMeasure μ ν i ((i.range : Set G) * C) < ⊤ := by
  classical
  let : MulAction H G := compHom G i
  have : SMulInvariantMeasure H G μ := ⟨by simp [compHom_smul_def]⟩
  have : ProperSMul H G := properSMul_of_isClosedEmbedding i hi fun _ _ ↦ rfl
  have : HasCutoff ν G := hasCutoff_of_proper
  obtain ⟨B, hB, hB_one⟩ := exists_compact_mem_nhds (1 : H)
  have hB_pos : 0 < ν B := measure_pos_of_mem_nhds ν hB_one
  let D : Set G := i '' B * C
  have hD : IsCompact D := (hB.image hi.continuous).mul hC
  let S : Set G := (i.range : Set G) * C
  have hS : MeasurableSet S := (hi.isClosed_range.mul_right_of_isCompact hC).measurableSet
  let f : G → ℝ≥0∞ := D.indicator fun _ ↦ 1
  have hf : Measurable f := measurable_one.indicator hD.measurableSet
  have h_lower (g : G) : S.indicator (fun _ ↦ ν B) g ≤ ∫⁻ h : H, f (i h * g) ∂ν := by
    by_cases hg : g ∈ S
    · obtain ⟨_, ⟨a, rfl⟩, c, hc, rfl⟩ := Set.mem_mul.1 hg
      rw [Set.indicator_of_mem hg, ← one_mul (ν B),
        ← lintegral_indicator_const hB.measurableSet 1,
        ← lintegral_mul_right_eq_self (B.indicator fun _ ↦ (1 : ℝ≥0∞)) a]
      refine lintegral_mono fun h ↦ ?_
      by_cases hh : h * a ∈ B
      · have hmem : i h * (i a * c) ∈ D := by
          rw [← mul_assoc, ← map_mul]
          exact Set.mul_mem_mul ⟨h * a, hh, rfl⟩ hc
        simp [Set.indicator_of_mem hh, f, Set.indicator_of_mem hmem]
      · simp [Set.indicator_of_notMem hh]
    · simp [Set.indicator_of_notMem hg]
  have h_bound : ν B * cosetMeasure μ ν i S ≤ μ D := calc
    _ = ∫⁻ g, S.indicator (fun _ ↦ ν B) g ∂cosetMeasure μ ν i :=
      (lintegral_indicator_const hS _).symm
    _ ≤ ∫⁻ g, ∫⁻ h : H, f (i h * g) ∂ν ∂cosetMeasure μ ν i := lintegral_mono h_lower
    _ = ∫⁻ g, f g ∂μ := lintegral_orbitMeasure_lintegral (ν := ν) hf
    _ = μ D := by
      simpa only [one_mul] using lintegral_indicator_const (μ := μ) hD.measurableSet 1
  by_contra! h_top
  rw [top_unique h_top, ENNReal.mul_top hB_pos.ne'] at h_bound
  exact hD.measure_ne_top (top_unique h_bound)

omit [NormedSpace ℝ V] in
open scoped Pointwise in
/-- A measurable bounded function supported in `i(H) * C` is integrable for the coset measure
when `C` is compact. -/
lemma Analysis.integrable_cosetMeasure_of_support_subset [T2Space H] [ν.IsMulRightInvariant]
    [SecondCountableTopology V]
    {i : H →* G} (hi : IsClosedEmbedding i) {C : Set G} (hC : IsCompact C) {f : G → V}
    (hf : Measurable f) {M : ℝ} (h_bound : ∀ g, ‖f g‖ ≤ M)
    (h_support : support f ⊆ (i.range : Set G) * C) :
    Integrable f (cosetMeasure μ ν i) := by
  apply (integrableOn_iff_integrable_of_support_subset h_support).1
  exact Measure.integrableOn_of_bounded (cosetMeasure_saturation_lt_top μ ν hi hC).ne
    hf.aestronglyMeasurable (ae_of_all _ h_bound)

/-- Integration in stages. Let `i : H → G` be a closed embedding, `Λ` a discrete subgroup of the
unimodular group `H`, and `F` measurable, left `i(Λ)`-invariant and integrable on `i(Λ) \ G`. Then
(a) the integral of `a ↦ F (i a * g)` over `Λ \ H` is integrable in `g` on `i(H) \ G` and (b) its
integral there is the integral of `F` over `i(Λ) \ G`. -/
lemma Analysis.integral_quotMeasure_eq_integral_cosetMeasure [T2Space H]
    [ν.IsMulRightInvariant] {i : H →* G}
    (hi : IsClosedEmbedding i) {F : G → V} (hF : Measurable F) (hF_inv : (Λ.map i).FixesLeft F)
    (hF_int : Integrable F ((Λ.map i).quotMeasure μ)) :
    Integrable (fun g : G ↦ ∫ a : H, F (i a * g) ∂Λ.quotMeasure ν) (cosetMeasure μ ν i) ∧
    ∫ g : G, F g ∂(Λ.map i).quotMeasure μ =
      ∫ g : G, ∫ a : H, F (i a * g) ∂Λ.quotMeasure ν ∂cosetMeasure μ ν i := by
  let : MulAction H G := compHom G i
  have : SMulInvariantMeasure H G μ := ⟨by simp [compHom_smul_def]⟩
  have : ProperSMul H G := properSMul_of_isClosedEmbedding i hi fun _ _ ↦ rfl
  have : HasCutoff ν G := hasCutoff_of_proper
  have : DiscreteTopology (Λ.map i) := (hi.isEmbedding.homeomorphImage Λ).discreteTopology
  have : SFinite (cosetMeasure μ ν i) := inferInstanceAs (SFinite (orbitMeasure ν μ))
  -- The quotient measure unfolds to `μ` along the action of `H` through `i`.
  have h_unfold : MeasurePreserving (fun p : G × H ↦ i p.2 * p.1)
      ((cosetMeasure μ ν i).prod ν) μ := measurePreserving_orbitMeasure
  exact integral_quotMeasure_stages Λ ν (T := fun g : G ↦ g) hi.injective h_unfold (hΓ := rfl) hF
    hF_inv hF_int

/-- Let `i : H → G` be a closed embedding of a unimodular group and `ρ ≥ 0` a function on `G`,
invariant under left translation by `i(H)`, integrable and with integral zero for the quotient
measure `Analysis.cosetMeasure` on `i(H) \ G`. Then `ρ` vanishes on a dense set. -/
lemma Analysis.dense_eq_zero_of_integral_cosetMeasure_eq_zero [ν.IsMulRightInvariant] {i : H →* G}
    (hi : IsClosedEmbedding i) {ρ : G → ℝ} (hρ_nonneg : 0 ≤ ρ)
    (hρ_inv : ∀ (a : H) (g : G), ρ (i a * g) = ρ g) (hρ_int : Integrable ρ (cosetMeasure μ ν i))
    (h_zero : ∫ g : G, ρ g ∂cosetMeasure μ ν i = 0) : Dense {g : G | ρ g = 0} := by
  let : MulAction H G := compHom G i
  have : SMulInvariantMeasure H G μ := ⟨by simp [compHom_smul_def]⟩
  have : ProperSMul H G := properSMul_of_isClosedEmbedding i hi fun _ _ ↦ rfl
  have : HasCutoff ν G := hasCutoff_of_proper
  exact dense_of_ae_orbitMeasure (fun a g hg ↦ (hρ_inv a g).trans hg)
    ((integral_eq_zero_iff_of_nonneg hρ_nonneg hρ_int).1 h_zero)

/-- Let `i : H → G` be a closed embedding of a unimodular group and `ρ ≥ 0` a continuous function
on `G`, invariant under left translation by `i(H)` and integrable for the quotient measure
`Analysis.cosetMeasure` on `i(H) \ G`. If its integral is zero, then `ρ = 0`. -/
lemma Analysis.eq_zero_of_integral_cosetMeasure_eq_zero [ν.IsMulRightInvariant] {i : H →* G}
    (hi : IsClosedEmbedding i) {ρ : G → ℝ} (hρ_cont : Continuous ρ) (hρ_nonneg : 0 ≤ ρ)
    (hρ_inv : ∀ (a : H) (g : G), ρ (i a * g) = ρ g) (hρ_int : Integrable ρ (cosetMeasure μ ν i))
    (h_zero : ∫ g : G, ρ g ∂cosetMeasure μ ν i = 0) : ρ = 0 :=
  hρ_cont.ext_on (dense_eq_zero_of_integral_cosetMeasure_eq_zero μ ν hi hρ_nonneg hρ_inv hρ_int
    h_zero) continuous_zero fun _ hg ↦ hg

/-- Let `i : H → G` be a closed embedding of a unimodular group and `ρ : G → ℂ` invariant under
left translation by `i(H)`, with nonnegative real part, integrable and with integral zero for the
quotient measure `Analysis.cosetMeasure` on `i(H) \ G`. Then the real part of `ρ` vanishes on a dense
set. -/
lemma Analysis.dense_re_eq_zero_of_integral_cosetMeasure_eq_zero [ν.IsMulRightInvariant] {i : H →* G}
    (hi : IsClosedEmbedding i) {ρ : G → ℂ} (hρ_nonneg : ∀ g : G, 0 ≤ (ρ g).re)
    (hρ_inv : ∀ (a : H) (g : G), ρ (i a * g) = ρ g) (hρ_int : Integrable ρ (cosetMeasure μ ν i))
    (h_zero : ∫ g : G, ρ g ∂cosetMeasure μ ν i = 0) : Dense {g : G | (ρ g).re = 0} :=
  dense_eq_zero_of_integral_cosetMeasure_eq_zero μ ν hi (ρ := fun g ↦ (ρ g).re) hρ_nonneg
    (fun a g ↦ by rw [hρ_inv]) hρ_int.re ((integral_re hρ_int).trans (congrArg Complex.re h_zero))

variable [T2Space H]

omit [LocallyCompactSpace G] [SecondCountableTopology G] [T2Space G] [MeasurableSpace G]
  [BorelSpace G] in
/-- Let `i : L × H → G` be a continuous homomorphism, `κ` a right invariant measure on `L`, `ν` a
right invariant Haar measure on `H`, and `F` continuous, left invariant under the image of the
discrete `Λ ≤ H`. The integral of `F (i (l, a) * g)` over `a` in `Λ \ H` and then over `l` in `L`
is unchanged if `g` is replaced by `i k * g`. -/
lemma Analysis.integral_integral_quotMeasure_translate {L : Type*} [Group L] [TopologicalSpace L]
    [MeasurableSpace L] [MeasurableMul L] (κ : Measure L) [κ.IsMulRightInvariant]
    [ν.IsMulRightInvariant] {i : L × H →* G} (hi : Continuous i) {F : G → ℂ} (hF : Continuous F)
    (hF_inv : (Λ.map (i.comp (MonoidHom.inr L H))).FixesLeft F) (k : L × H) (g : G) :
    ∫ l : L, ∫ a : H, F (i (l, a) * (i k * g)) ∂Λ.quotMeasure ν ∂κ =
      ∫ l : L, ∫ a : H, F (i (l, a) * g) ∂Λ.quotMeasure ν ∂κ := by
  -- Translate first in `Λ \ H`, then in `L`.
  have h_fibre (l : L) :
      ∫ a, F (i (l, a * k.2) * g) ∂Λ.quotMeasure ν = ∫ a, F (i (l, a) * g) ∂Λ.quotMeasure ν := by
    have h_left (γ : Λ) (a : H) : F (i (l, γ • a) * g) = F (i (l, a) * g) := by
      simpa [Subgroup.smul_def, ← mul_assoc, ← map_mul] using
        hF_inv (i (1, γ)) ⟨γ, γ.2, rfl⟩ (i (l, a) * g)
    exact (identDistrib_orbitMeasure_mul_right (F := fun a ↦ F (i (l, a) * g)) k.2 h_left
      (Continuous.measurable (by fun_prop))).integral_eq
  calc
    _ = ∫ l, ∫ a, F (i (l * k.1, a * k.2) * g) ∂Λ.quotMeasure ν ∂κ := by
      simp [Prod.mul_def, ← mul_assoc, ← map_mul]
    _ = ∫ l, ∫ a, F (i (l * k.1, a) * g) ∂Λ.quotMeasure ν ∂κ := by simp only [h_fibre]
    _ = ∫ l, ∫ a, F (i (l, a) * g) ∂Λ.quotMeasure ν ∂κ :=
      integral_mul_right_eq_self (fun l ↦ ∫ a, F (i (l, a) * g) ∂Λ.quotMeasure ν) k.1

/-- Let `i` embed `L × H` as a closed subgroup of `G`, with `L` and `H` unimodular, and let `Λ ≤ H`
be discrete with image `Γ`. For `F` continuous, left `Γ`-invariant and integrable on `Γ \ G`, the
integral of `F (i (l, a) * g)` over `a` in `Λ \ H` and then over `l` in `L` is integrable in `g` on
the quotient of `G` by `L × H`, and its integral there is the integral of `F` over `Γ \ G`. -/
lemma Analysis.integral_quotMeasure_eq_integral_cosetMeasure_prod {L : Type*} [Group L]
    [TopologicalSpace L] [IsTopologicalGroup L] [PolishSpace L] [LocallyCompactSpace L]
    [MeasurableSpace L] [BorelSpace L] (κ : Measure L) [IsHaarMeasure κ] [κ.IsMulRightInvariant]
    [ν.IsMulRightInvariant] {i : L × H →* G} (hi : IsClosedEmbedding i) {F : G → ℂ}
    (hF : Continuous F) (hF_inv : (Λ.map (i.comp (MonoidHom.inr L H))).FixesLeft F)
    (hF_int : Integrable F ((Λ.map (i.comp (MonoidHom.inr L H))).quotMeasure μ)) :
    Integrable (fun g : G ↦ ∫ l : L, ∫ a : H, F (i (l, a) * g) ∂Λ.quotMeasure ν ∂κ)
      (cosetMeasure μ (κ.prod ν) i) ∧
    ∫ g : G, F g ∂(Λ.map (i.comp (MonoidHom.inr L H))).quotMeasure μ =
      ∫ g : G, ∫ l : L, ∫ a : H, F (i (l, a) * g) ∂Λ.quotMeasure ν ∂κ
        ∂cosetMeasure μ (κ.prod ν) i := by
  -- Unfold `Γ \ G` over `((L × H) \ G) × L` with fibre `Λ \ H`, then integrate over `L` first.
  let : MulAction (L × H) G := compHom G i
  have : SMulInvariantMeasure (L × H) G μ := ⟨by simp [compHom_smul_def]⟩
  have : ProperSMul (L × H) G := properSMul_of_isClosedEmbedding i hi fun _ _ ↦ rfl
  have : HasCutoff (κ.prod ν) G := hasCutoff_of_proper
  have hi_inr : IsEmbedding (i ∘ Prod.mk 1) := hi.isEmbedding.comp (isEmbedding_prodMkRight 1)
  have : DiscreteTopology (Λ.map (i.comp (.inr L H))) := (hi_inr.homeomorphImage Λ).discreteTopology
  let m : Measure G := cosetMeasure μ (κ.prod ν) i -- the measure on the quotient by `L × H`
  have : SFinite m := inferInstanceAs (SFinite (orbitMeasure (κ.prod ν) μ))
  have h_orbit : MeasurePreserving (fun p : G × (L × H) ↦ i p.2 * p.1) (m.prod (κ.prod ν)) μ :=
    measurePreserving_orbitMeasure
  have h_unfold : MeasurePreserving
      (fun p : (G × L) × H ↦ i (1, p.2) * (i (p.1.2, 1) * p.1.1)) ((m.prod κ).prod ν) μ := by
    simpa [Function.comp_def, MeasurableEquiv.prodAssoc, ← mul_assoc, ← map_mul] using
      h_orbit.comp (measurePreserving_prodAssoc m κ ν)
  obtain ⟨h_int, h_eq⟩ := integral_quotMeasure_stages Λ ν
    (T := fun p : G × L ↦ i (p.2, 1) * p.1) (i := i.comp (.inr L H)) hi_inr.injective h_unfold
    (hΓ := rfl) hF.measurable hF_inv hF_int
  rw [h_eq, integral_prod _ h_int]
  constructor
  · simpa [← mul_assoc, ← map_mul] using h_int.integral_prod_left
  · simp [m, ← mul_assoc, ← map_mul]

/-- If the inner integrals equal `ρ g * c`, then unfolding gives
`(∫ g, ρ g ∂cosetMeasure μ (κ.prod ν) i) * c`. -/
lemma Analysis.integral_stages_eq_cosetIntegral_mul {L : Type*} [Group L] [TopologicalSpace L]
    [IsTopologicalGroup L] [PolishSpace L] [LocallyCompactSpace L] [MeasurableSpace L]
    [BorelSpace L] (κ : Measure L) [IsHaarMeasure κ] [κ.IsMulRightInvariant] [ν.IsMulRightInvariant]
    (i : L × H →* G) (hi : IsClosedEmbedding i) (ρ : G → ℂ)
    (F : G → ℂ) (hF : Continuous F)
    (hF_inv : (Λ.map (i.comp (MonoidHom.inr L H))).FixesLeft F)
    (hF_int : Integrable F ((Λ.map (i.comp (MonoidHom.inr L H))).quotMeasure μ)) (c : ℂ)
    (h_inner : ∀ g : G, ∃ k : L × H,
      ∫ l : L, ∫ a : H, F (i (l, a) * (i k * g)) ∂Λ.quotMeasure ν ∂κ = ρ g * c) :
    ∫ g : G, F g ∂(Λ.map (i.comp (MonoidHom.inr L H))).quotMeasure μ =
      (∫ g : G, ρ g ∂cosetMeasure μ (κ.prod ν) i) * c := by
  let innerIntegral (g : G) : ℂ :=
    ∫ l : L, ∫ a : H, F (i (l, a) * g) ∂Λ.quotMeasure ν ∂κ
  have h_translate (k : L × H) (g : G) : innerIntegral (i k * g) = innerIntegral g :=
    integral_integral_quotMeasure_translate Λ ν κ hi.continuous hF hF_inv k g
  have h_inner_eq : innerIntegral = fun g : G ↦ ρ g * c :=
    funext fun g ↦ (h_inner g).elim fun k hk ↦ (h_translate k g).symm.trans hk
  have h_stages : _ = ∫ g : G, innerIntegral g ∂cosetMeasure μ (κ.prod ν) i :=
    (integral_quotMeasure_eq_integral_cosetMeasure_prod Λ μ ν κ hi hF hF_inv hF_int).2
  rw [h_inner_eq, integral_mul_const] at h_stages
  exact h_stages

end UnfoldingInStages

/-!
## Vanishing of quotient integrals by averaging or by a twist

The first criterion is proved by unfolding the integral along `H`
(`Analysis.integral_quotMeasure_stages`). The second follows from the first, applied to a closed
subgroup built from the twist.
-/

section QuotientVanishing

open MeasureTheory Measure MulAction ProbabilityTheory Subgroup

variable {G V : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
  (μ : Measure G) [IsHaarMeasure μ]
  {Γ : Subgroup G} [DiscreteTopology Γ] {F : G → V}

/-- Let `Γ ≤ H ≤ G` with `Γ` discrete and `H` closed, and let `F` be continuous and left
`Γ`-invariant. Let `κ` be a probability measure and `translator x b` elements of `H`, measurable in
`b`, such that right translation by `translator x b` carries the Haar measure of `H` to `d` times
itself and the `κ`-average over `b` of `F (s * translator x b * x)` is `a • F (s * x)` for all `s`
in `H`. If `a ≠ d`, the integral of `F` over `Γ \ G` vanishes. -/
lemma Analysis.integral_quotMeasure_eq_zero_of_mean (hF_inv : Γ.FixesLeft F) (hF : Continuous F)
    {H : Subgroup G} [IsClosed (H : Set G)] (hΓH : Γ ≤ H)
    {C : Type*} [MeasurableSpace C] (κ : Measure C) [IsProbabilityMeasure κ]
    (translator : G → C → H) (h_meas : ∀ x : G, Measurable (translator x)) (d : NNReal)
    (h_scale : ∀ (x : G) (b : C), (haar : Measure H).map (· * translator x b) = d • haar)
    {a : ℂ} (ha : a ≠ (d : ℂ))
    (h_mean : ∀ (s : H) (x : G), ∫ b : C, F (↑(s * translator x b) * x) ∂κ = a • F (s * x)) :
    (Γ.quotMeasure μ)[F] = 0 := by
  -- If the integral is nonzero, unfolding along `H` gives an `x` where the integral `I` of
  -- `s ↦ F (s * x)` over `Γ \ H` is nonzero. Integrating `F (s * translator x b * x)` over `s`
  -- and `b` in the two orders gives `a • I = d • I`.
  obtain ⟨β, hβ, hβ_one⟩ : HasCutoff (haar (G := H)).inv G := inferInstance
  contrapose ha with h_ne
  borelize V
  -- `Λ` is `Γ` as a subgroup of `H`, and `σ` the measure of `Γ \ H`
  let Λ : Subgroup H := Γ.subgroupOf H
  let σ : Measure H := Λ.quotMeasure haar
  -- `(x, s) ↦ s • x` carries `βμ ⊗ haar` to `μ`, as `β` has integral one on each orbit of `H`.
  have h_unfold :
      MeasurePreserving (fun p : G × H ↦ p.2 • p.1) ((μ.withDensity β).prod haar) μ := by
    simpa [hβ_one] using measurePreserving_smul_prod (ν := haar (G := H)) (μ := μ) hβ
  have h_integral_eq : (Γ.quotMeasure μ)[F] = ∫ x, ∫ s, F (s * x) ∂σ ∂μ.withDensity β :=
    (integral_quotMeasure_stages Λ haar (T := fun x : G ↦ x) H.subtype_injective h_unfold
      (map_subgroupOf_eq_of_le hΓH) hF.measurable hF_inv (.of_integral_ne_zero h_ne)).2
  obtain ⟨x, hx⟩ : ∃ x : G, ∫ s, F (s * x) ∂σ ≠ 0 :=
    exists_ne_zero_of_integral_ne_zero (by rwa [← h_integral_eq])
  -- Right translation by `translator x b` multiplies the measure of `Γ \ H` by `d`.
  have h_identDistrib (b : C) : IdentDistrib (fun s : H ↦ F (s * translator x b * x))
      (fun s : H ↦ F (s * x)) σ (d • σ) := by
    simpa [σ, ← coe_nnreal_smul, withDensity_smul_measure] using
      identDistrib_orbitMeasure_comp (.id (count : Measure Λ)) (F := fun s : H ↦ F (s * x))
        ⟨measurable_mul_const (translator x b), h_scale x b⟩
        (fun γ s ↦ smul_mul_assoc γ s (translator x b))
        (fun γ s ↦ by simpa [smul_def, mul_assoc] using hF_inv γ γ.2 (s * x))
  have h_prod : Integrable (Function.uncurry fun (s : H) b ↦ F (s * translator x b * x))
      (σ.prod κ) := by
    have h_slice (b : C) : Integrable (fun s : H ↦ F (s * translator x b * x)) σ :=
      (h_identDistrib b).integrable_iff.2 (Integrable.of_integral_ne_zero hx).smul_measure_nnreal
    rw [integrable_prod_iff' (by fun_prop)]
    simp [h_slice, fun b ↦ (h_identDistrib b).norm.integral_eq]
  apply smul_left_injective ℂ hx
  calc a • ∫ s, F (s * x) ∂σ
      = ∫ s, ∫ b, F (s * translator x b * x) ∂κ ∂σ := by simp [← h_mean, ← integral_smul a]
    _ = ∫ b, ∫ s, F (s * translator x b * x) ∂σ ∂κ := integral_integral_swap h_prod
    _ = (d : ℂ) • ∫ s, F (s * x) ∂σ := by simp [(h_identDistrib _).integral_eq, NNReal.smul_def]

/-- Let `F` be continuous and left invariant under the discrete subgroup `Γ`. If left translation
by some `u` multiplies `F` by a constant `c ≠ 1` of modulus one, the integral of `F` over
`Γ \ G` vanishes. -/
lemma Analysis.integral_quotMeasure_eq_zero_of_twist (hF_inv : Γ.FixesLeft F) (hF : Continuous F)
    {u : G} {c : ℂ} (hc : ‖c‖ = 1) (hc_ne : c ≠ 1) (hu : ∀ y : G, F (u * y) = c • F y) :
    (Γ.quotMeasure μ)[F] = 0 := by
  -- Apply `integral_quotMeasure_eq_zero_of_mean` to the Dirac mass at `u` and the closed group `S`
  -- of left translations that preserve `twistDefect`; it contains `Γ` and `u`.
  let twistDefect (s y : G) : ℝ := dist (F (s * u * y)) (c • F (s * y))
  let S : Subgroup G :=
    { carrier := {s : G | ∀ t y : G, twistDefect (s * t) y = twistDefect t y}
      one_mem' := by simp
      mul_mem' := fun {r s} hr hs t y ↦ by rw [mul_assoc, hr, hs]
      inv_mem' := fun {s} hs t y ↦ by simpa using (hs (s⁻¹ * t) y).symm }
  have : IsClosed (S : Set G) := by
    change IsClosed {s : G | ∀ t y : G, twistDefect (s * t) y = twistDefect t y}
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun t ↦ isClosed_iInter fun y ↦ isClosed_eq (by fun_prop) continuous_const
  -- `Γ ≤ S` because `F` is left invariant under `Γ`, and `u ∈ S` because `‖c‖ = 1`.
  have hΓS : Γ ≤ S := fun γ hγ t y ↦ by simp [twistDefect, mul_assoc, hF_inv γ hγ]
  have huS : u ∈ S := fun t y ↦ by simp [twistDefect, mul_assoc, hu, dist_smul₀, hc]
  -- For `s ∈ S`, the defect at `s` is the defect at `1`, which is zero.
  have h_twist (s : S) (x : G) : F (s * u * x) = c • F (s * x) := by
    simpa [twistDefect, hu] using s.property 1 x
  -- `d` is the factor by which right translation by `u` scales the Haar measure of `S`.
  obtain ⟨d, hd⟩ : ∃ d : NNReal, (haar : Measure S).map (· * ⟨u, huS⟩) = d • haar :=
    ⟨_, isMulLeftInvariant_eq_smul _ haar⟩
  -- If `c` were `d`, a non-negative real, then `c = ‖c‖ = 1`.
  have hcd : c ≠ d := fun h ↦ hc_ne (by simp [← hc, h])
  exact integral_quotMeasure_eq_zero_of_mean μ hF_inv hF hΓS (dirac u)
    (fun _ _ ↦ ⟨u, huS⟩) (fun _ ↦ measurable_const) d (fun _ _ ↦ hd) hcd
    fun s x ↦ by simpa using h_twist s x

end QuotientVanishing
