module

public import KeyTheorems.PoincareMap.Terms.Cutoffs.CutoffIntegral
public import KeyTheorems.PoincareMap.DiscreteSeries.Bruhat.FloorBesselSubgroups

/-!
# Cutoff weights and majorants of block amplitudes

For a term `γ` over `(c, s, c')`, the real integral of the kernel
`W(y) ⊗ W(γ⁻¹ y)^*` is weighted by `β_c(y) β_c'(γ⁻¹ y)`. Here
`β_c = S.classCutoff c`. Bounds for the two Bessel functions control the
norm of each amplitude and the error from replacing the full functions by the cut ones.

## Main definitions and results

* `scaledBesselLengthProd` combines the scaled lengths at the infinite places.
* `tsum_classCutoff_mul_inv_pow_le` bounds the weighted sums by layers.
* `enorm_besselKernel_sub_cut_le` controls the change of the kernel under truncation.

## Relation to the literature

Source: new. Majorants of the block amplitudes of the Poincaré map estimate, shown for this proof.
-/

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence MatrixAlgebra NumberFields ThetaFunction UnitaryGroups Weil

@[expose] public section

open PoincareMap

open NumberField MeasureTheory Measure Complex ENNReal Finset Fintype

namespace PoincareMap.BesselSeriesData

open PoincareMap.Filling MatrixAlgebra.Filling NumberFields.Filling UnitaryGroups.Filling

variable {E : Type} [Field E] [CMType E]
  {𝔰 : Shape} {S : BesselSeriesData E 𝔰} {side : FullOrCut}

/-! ### Preliminaries on cutoffs, the kernel, sums by layers and majorants -/

/-- The rational points of the Bessel subgroup `besselS` form a stable set: multiplying on either
side by rational points of `besselU` does not affect membership in `besselS`. -/
lemma isStable_besselS : S.IsStable (S.ratMiddle E).besselS := by
  simp +contextual [IsStable, mul_mem_cancel_right, mul_mem_cancel_left]

/-- The quotient measure of a unimodular Haar measure `ν` on a subgroup of `G₁` is σ-finite, as its
density, a chosen cutoff for `ν`, is almost everywhere finite. -/
instance sigmaFinite_orbitMeasure
    {A : Subgroup 𝔰.G₁} (ν : Measure A) [h : RealPlace.IsUnimodularHaar ν] :
    SigmaFinite (orbitMeasure ν (@volume 𝔰.G₁ _)) :=
  have h_cutoff : IsCutoff ν (chosenCutoff ν) := Classical.epsilon_spec h.out
  .withDensity_of_ne_top (h_cutoff.ae_cutoff_lt_top.mono fun _ hy ↦ hy.ne)

/-- Unfolding at several places: if `ν` is a unimodular Haar measure on a subgroup of `G₁`, then
`(x, u) ↦ (u v * x v)_v` carries the product of the quotient measures and of the copies of `ν` to
the Haar measure on `P → G₁`, for a finite type `P`. -/
lemma measurePreserving_pi_orbitMeasure {A : Subgroup 𝔰.G₁} (ν : Measure A)
    [RealPlace.IsUnimodularHaar ν] {P : Type*} [Fintype P] :
    MeasurePreserving (fun p : (P → 𝔰.G₁) × (P → A) ↦ (fun v : P ↦ (p.2 v).1) * p.1)
      ((Measure.pi fun _ : P ↦ orbitMeasure ν (volume : Measure 𝔰.G₁)).prod
        (Measure.pi fun _ : P ↦ ν))
      (volume : Measure (P → 𝔰.G₁)) :=
  (measurePreserving_pi _ _ fun _ : P ↦
      measurePreserving_orbitMeasure (ν := ν) (μ := (volume : Measure 𝔰.G₁))).comp
    (measurePreserving_arrowProdEquivProdArrow ..).symm

/-- Let `g j`, for `j` in a countable index set `J`, be measurable functions with values in a
finite-dimensional space `EuclideanSpace ℂ I`, and let the sum over `j` of the integrals of `‖g j‖`
be finite. Then the `i`-th coordinate of `∑' j, ∫ g j` equals the integral of `∑' j, (g j x) i`. -/
lemma tsum_integral_apply {X J I : Type*} [MeasurableSpace X] {μ : Measure X} [Countable J]
    [Fintype I] {g : J → X → EuclideanSpace ℂ I} (hg_meas : ∀ j : J, Measurable (g j))
    (hg_fin : ∑' j : J, ∫⁻ x : X, ‖g j x‖ₑ ∂μ < ∞) (i : I) :
    (∑' j : J, ∫ x : X, g j x ∂μ) i = ∫ x : X, ∑' j : J, g j x i ∂μ := by
  -- Take the `i`-th coordinate through the sum and the integral, then exchange the two.
  have h_integrable (j) : Integrable (g j) μ := ⟨by fun_prop, (ENNReal.le_tsum j).trans_lt hg_fin⟩
  have h_coord_fin : ∑' j, ∫⁻ x, ‖g j x i‖ₑ ∂μ < ∞ := by grw [PiLp.enorm_apply_le, hg_fin]
  have h_summable : Summable fun j ↦ ∫ x, g j x ∂μ :=
    .of_enorm (ne_of_lt (by grw [enorm_integral_le_lintegral_enorm, hg_fin]))
  calc
    _ = ∑' j, (∫ x, g j x ∂μ) i := (EuclideanSpace.proj i).map_tsum h_summable
    _ = ∑' j, ∫ x, g j x i ∂μ := tsum_congr fun j ↦ eval_integral_piLp (h_integrable j).eval_piLp i
    _ = ∫ x, ∑' j, g j x i ∂μ := (integral_tsum (by fun_prop) h_coord_fin.ne).symm

/-- The group `S.ResidueGL`, a finite product of general linear groups over finite residue fields,
is finite. -/
noncomputable instance : Fintype S.ResidueGL := .ofFinite _

/-- The Bessel function `S.besselFn side` is invariant under left translation by the image at the
infinite places of the group `S.classUnipotent c` of a class `c`. -/
lemma besselFn_mul_of_mem_classUnipotent {c : S.Classes} (u : S.classUnipotent c)
    (y : InfinitePlace E → 𝔰.G₁) :
    S.besselFn side (S.ratToInf u * y) = S.besselFn side y := by
  -- `besselFn` changes by the inverse of `unipotentChar`. The conjugate of `u` by the
  -- representative of `c` lies in `S.principalLevel`, so the character has at `u` its value at `1`.
  obtain ⟨hu_besselU, hu_level⟩ := u.2
  have h_char : S.unipotentChar (S.ratToFin u) = 1 := by
    simp_all [unipotentChar_eq_of_mem_principalLevel (one_mem _) _ c.out]
  simp [besselFn_ratToInf_mul hu_besselU, h_char]

/-- Let `besselKernel γ y` be the tensor `besselFn(y) ⊗ besselFn(γ⁻¹ y)^*` of Bessel functions. Let
`u`, `u'` lie in the unipotent subgroup `besselU` of `(S.ratMiddle E).G`, the group `S.G E` of
rational isometries of the form with middle Gram matrix `S.ratMiddle E`. Then the kernel at
`(u γ u'⁻¹, u y)` is `ψ(u)⁻¹ ψ(u')` times the kernel at `(γ, y)`. Here `ψ` is `unipotentChar`
applied to the finite-adelic images `ratToFin u` and `ratToFin u'`. -/
lemma besselKernel_besselU_mul {u u' : (S.ratMiddle E).G} (hu : u ∈ besselU) (hu' : u' ∈ besselU)
    (γ : S.G E) (y : InfinitePlace E → 𝔰.G₁) :
    S.besselKernel side (u * γ * u'⁻¹) (S.ratToInf u * y) =
      ((S.unipotentChar (S.ratToFin u))⁻¹ * S.unipotentChar (S.ratToFin u')) •
        S.besselKernel side γ y := by
  -- Apply `besselFn_ratToInf_mul` in both factors; conjugation inverts the second character, of
  -- modulus `1`.
  ext p
  have h_arg : (S.ratToInf (u * γ * u'⁻¹))⁻¹ * (S.ratToInf u * y) =
      S.ratToInf u' * ((S.ratToInf γ)⁻¹ * y) := by
    simp [mul_assoc]
  have h_conj : starRingEnd ℂ (S.unipotentChar (S.ratToFin u')) =
      (S.unipotentChar (S.ratToFin u'))⁻¹ := by simp [unipotentChar, ← inv_eq_conj]
  simp only [besselKernel, PiLp.smul_apply, h_arg, besselFn_ratToInf_mul hu,
    besselFn_ratToInf_mul hu']
  simp [h_conj]
  ring

/-- Unfolding: let each `w v` be measurable and left invariant under the unipotent group `besselU`
(`FixesLeft`). Then the integral of the cutoff `S.classCutoff c y` of the class `c` times
`∏ v, w v (y v)` is the covolume `S.unipotentCovolume` times the product of the integrals of the
`w v` for the quotient measure `besselQuotMeasure` on `𝖴 \ G₁`. -/
lemma lintegral_classCutoff_mul_prod [HasPrimitiveRoot5040 E] [S.HasLevelAndSizeBounds]
    {w : InfinitePlace E → 𝔰.G₁ → ℝ≥0∞} (hw_meas : ∀ v : InfinitePlace E, Measurable (w v))
    (hw_inv : ∀ v : InfinitePlace E, besselU.FixesLeft (w v)) (c : S.Classes) :
    ∫⁻ y : InfinitePlace E → 𝔰.G₁, S.classCutoff c y * ∏ v : InfinitePlace E, w v (y v) =
      .ofReal S.unipotentCovolume *
        ∏ v : InfinitePlace E, ∫⁻ y : 𝔰.G₁, w v y ∂besselQuotMeasure := by
  -- Unfold `y = u * x` with `u` in the product of the groups `besselU`: the factors `w v` do not
  -- see `u`, and the integral of `S.classCutoff c` over `u` is `S.unipotentCovolume`.
  calc
    _ = ∫⁻ x, (∫⁻ u, S.classCutoff c (fun v ↦ ((u v).1 : 𝔰.G₁) * x v)
          ∂(Measure.pi fun _ : InfinitePlace E ↦ 𝔰.besselHaar)) *
        ∏ v, w v (x v) ∂(Measure.pi fun _ : InfinitePlace E ↦ besselQuotMeasure) := by
      simp (disch := measurability) [lintegral_prod, Pi.mul_def, hw_inv, lintegral_mul_const,
        ← (measurePreserving_pi_orbitMeasure 𝔰.besselHaar).lintegral_comp]
    _ = .ofReal S.unipotentCovolume *
        ∫⁻ x, ∏ v, w v (x v) ∂(.pi fun _ : InfinitePlace E ↦ besselQuotMeasure) := by
      simp only [lintegral_classCutoff_eq_unipotentCovolume]
      exact lintegral_const_mul' _ _ ofReal_ne_top
    _ = _ := by simp (disch := measurability) [lintegral_pi_prod]

/-- Summation by layers. Let `u ≥ 1` and `K ≥ 0`. If the points with `u p ≤ R` have total weight at
most `(K R ^ e) ^ d` for all `R ≥ 1`, then the weighted sum of `u p ^ (-i)` is at most `2 K ^ d` as
soon as `2 e d < i`. -/
lemma tsum_mul_inv_pow_le_of_layers {α : Type*} {w : α → ℝ≥0∞} {u : α → ℝ} {K : ℝ} {e d i : ℕ}
    (hu : ∀ p : α, 1 ≤ u p) (hK : 0 ≤ K)
    (h_count : ∀ R ≥ (1 : ℝ), ∑' p : α, {p : α | u p ≤ R}.indicator w p ≤ .ofReal ((K * R ^ e) ^ d))
    (hi : 2 * (e * d) < i) :
    ∑' p : α, w p * .ofReal ((u p)⁻¹ ^ i) ≤ .ofReal (2 * K ^ d) := by
  -- Apply the layer cake bound to the measure with mass `w p` at the point `p`.
  let : MeasurableSpace α := ⊤
  let μ : Measure α := Measure.count.withDensity w
  have hi_real : 2 * ((e : ℝ) * d) < i := mod_cast hi
  have h_ed : 0 ≤ (e : ℝ) * d := by positivity
  have h_vol (R : ℝ) (hR : R ≥ 1) : μ {p | u p ≤ R} ≤ .ofReal ((K * R ^ e) ^ d) * 1 := by
    rw [withDensity_apply _ MeasurableSpace.measurableSet_top,
      ← lintegral_indicator MeasurableSpace.measurableSet_top, lintegral_count, mul_one]
    exact h_count R hR
  calc
    _ = ∫⁻ p, .ofReal (u p ^ (-i : ℝ)) ∂μ := by
      rw [lintegral_withDensity_eq_lintegral_mul _ measurable_from_top measurable_from_top,
        lintegral_count]
      simp only [Pi.mul_apply, Real.rpow_neg (zero_le_one.trans (hu _)), Real.rpow_natCast, inv_pow]
    _ ≤ .ofReal (K ^ d * 2) * 1 :=
      lintegral_rpow_neg_le_of_measure_sublevel_le measurable_from_top hu hK h_vol (by linarith)
        (by linarith)
    _ = .ofReal (2 * K ^ d) := by rw [mul_one, mul_comm]

variable (S) in
/-- The product over the infinite places `v` of the scaled lengths of `y v`, each of which is
`max 1 (besselLength (y v) / b ^ (6 n))`. Here `besselLength x` is the infimum of `‖s x‖ + 1` over
`s` in the Bessel subgroup `besselS`, `b = S.b` and `n = ϱ + 1`. -/
noncomputable def scaledBesselLengthProd (y : InfinitePlace E → 𝔰.G₁) : ℝ :=
  ∏ v : InfinitePlace E, scaledBesselLength (y v) S.b

/-- The product of the scaled lengths over the infinite places is at least one. -/
lemma one_le_scaledBesselLengthProd (y : InfinitePlace E → 𝔰.G₁) : 1 ≤ S.scaledBesselLengthProd y :=
  Finset.one_le_prod₀ fun v _ ↦ one_le_scaledBesselLength (y v) S.b

/-- The scaled length at one infinite place is at most the product of all of them. -/
lemma scaledBesselLength_le_scaledBesselLengthProd (y : InfinitePlace E → 𝔰.G₁)
    (v : InfinitePlace E) :
    scaledBesselLength (y v) S.b ≤ S.scaledBesselLengthProd y := by
  rw [scaledBesselLengthProd, ← mul_prod_erase _ _ (mem_univ v)]
  exact le_mul_of_one_le_right (zero_le_one.trans (one_le_scaledBesselLength ..))
    (Finset.one_le_prod₀ fun w _ ↦ one_le_scaledBesselLength (y w) S.b)

/-- Let `S` be admissible, `T` a set of rational elements, `c` a class and `s` an element of the
finite group `S.ResidueGL`. Write `γ⁻¹ y` for `(S.ratToInf γ)⁻¹ * y`. Over all classes `d` and all
`γ` in `T ∩ S.termsOver c s d`, the cutoff `S.classCutoff d` at `γ⁻¹ y` times
`S.scaledBesselLengthProd (γ⁻¹ y) ^ (-(r ^ 3 * f))` adds up to at most `2 b ^ (12 n ^ 3 r f)`. Here
`b = S.b` is the real size parameter of `S`, `f` is the number of infinite places, `n = ϱ + 1` and
`r` is the rank of `G₁`. -/
lemma tsum_classCutoff_mul_inv_pow_le [HasPrimitiveRoot5040 E] [S.HasLevelAndSizeBounds]
    (T : Set (S.G E)) (c : S.Classes) (s : S.ResidueGL) (y : InfinitePlace E → 𝔰.G₁) :
    ∑' (d : S.Classes) (γ : ↥(T ∩ S.termsOver c s d)), S.classCutoff d ((S.ratToInf γ)⁻¹ * y) *
        .ofReal ((S.scaledBesselLengthProd ((S.ratToInf γ)⁻¹ * y))⁻¹ ^ (𝔰.r ^ 3 * numInfPlaces E)) ≤
      .ofReal (2 * S.b ^ (12 * 𝔰.n ^ 3 * 𝔰.r * numInfPlaces E)) := by
  -- Sort the terms by the product `S.scaledBesselLengthProd` of the scaled lengths of `γ⁻¹ y` over
  -- the infinite places. Packing in the space of tuples of vectors, of real dimension `2 n r f`,
  -- bounds the total weight of the terms for which this product is at most `R`.
  have hb : 1 ≤ S.b := S.one_le_b
  let z (p : Σ d : S.Classes, ↥(T ∩ S.termsOver c s d)) : InfinitePlace E → 𝔰.G₁ :=
    (S.ratToInf p.2)⁻¹ * y
  let weight (p : Σ d : S.Classes, ↥(T ∩ S.termsOver c s d)) : ℝ≥0∞ :=
    S.classCutoff p.1 (z p)
  have h_dim : Module.finrank ℝ (⊤ : Submodule ℝ
      (InfinitePlace E → Fin (𝔰.ϱ + 1) → EuclideanSpace ℂ 𝔰.BesselIndex)) =
      2 * 𝔰.n * 𝔰.r * numInfPlaces E := by
    simp [finrank_top, Module.finrank_pi_fintype, finrank_real_of_complex]
    ring
  have h_count (R : ℝ) (hR : R ≥ 1) :
      ∑' p, {p | S.scaledBesselLengthProd (z p) ≤ R}.indicator weight p ≤
        .ofReal ((S.b ^ (6 * 𝔰.n ^ 2) * R ^ 2) ^ (2 * 𝔰.n * 𝔰.r * numInfPlaces E)) := by
    have h_size (p) (hp : p ∈ ({p | S.scaledBesselLengthProd (z p) ≤ R}.indicator weight).support)
        (v : InfinitePlace E) : besselLength (z p v) ≤ S.b ^ (6 * 𝔰.n + 2) * R := by
      have h_scaled : besselLength (z p v) / S.b ^ (6 * 𝔰.n) ≤ R :=
        (le_max_right ..).trans ((scaledBesselLength_le_scaledBesselLengthProd (z p) v).trans
          (Set.mem_of_indicator_ne_zero (s := {p | S.scaledBesselLengthProd (z p) ≤ R}) hp))
      grw [(div_le_iff₀' (by positivity)).1 h_scaled,
        pow_le_pow_right₀ hb (Nat.le_add_right (6 * 𝔰.n) 2)]
    rw [← h_dim, ← mul_one (ENNReal.ofReal _)]
    exact tsum_le_of_le_classCutoff_mul (y := y)
      (k := fun p : Σ d, ↥(T ∩ S.termsOver c s d) ↦ p.1) (γ := fun p ↦ p.2) hR Sigma.subtype_ext
      (fun p _ ↦ p.2.property.2) h_size
      (fun p _ ↦ (Set.indicator_le_self _ _ p).trans_eq (mul_one _).symm)
      fun _ _ _ _ ↦ Submodule.mem_top
  -- The exponent `r ^ 3 f` exceeds four times the dimension, as `8 n < r ^ 2`.
  have h_exp : 2 * (2 * (2 * 𝔰.n * 𝔰.r * numInfPlaces E)) < 𝔰.r ^ 3 * numInfPlaces E := by
    have hϱ := S.ten_pow_five_le_varrho
    have hr : 2 * 𝔰.ϱ + 1 ≤ 𝔰.r := by simp; lia
    have h_rank : 8 * 𝔰.n < 𝔰.r ^ 2 := by nlinarith
    nlinarith [show 0 < 𝔰.r * numInfPlaces E by positivity]
  calc
    _ = ∑' p, weight p *
        .ofReal ((S.scaledBesselLengthProd (z p))⁻¹ ^ (𝔰.r ^ 3 * numInfPlaces E)) :=
      (ENNReal.tsum_sigma' _).symm
    _ ≤ .ofReal (2 * (S.b ^ (6 * 𝔰.n ^ 2)) ^ (2 * 𝔰.n * 𝔰.r * numInfPlaces E)) :=
      tsum_mul_inv_pow_le_of_layers (fun p ↦ one_le_scaledBesselLengthProd (z p)) (by positivity)
        h_count h_exp
    _ = _ := by rw [← pow_mul]; ring_nf

/-- Let `besselKernel γ y` be the tensor `besselFn(y) ⊗ besselFn(γ⁻¹ y)^*` of Bessel functions.
Where the kernel chosen by `side` differs from the cut kernel, the full and the cut Bessel function
differ at some place, at `y` or at `γ⁻¹ y`; so the product of the scaled lengths
(`scaledBesselLengthProd`) of the two points is at least the size parameter `S.b`. -/
lemma le_scaledBesselLengthProd_mul {γ : S.G E} {y : InfinitePlace E → 𝔰.G₁}
    (h_ne : S.besselKernel side γ y ≠ S.besselKernel .cut γ y) :
    S.b ≤ S.scaledBesselLengthProd y * S.scaledBesselLengthProd ((S.ratToInf γ)⁻¹ * y) := by
  by_contra h_near
  have h_eq (z : InfinitePlace E → 𝔰.G₁) (hz : ¬S.b ≤ S.scaledBesselLengthProd z)
    (v : InfinitePlace E) :
      (S.besselSystem v).besselFn .cut (z v) = (S.besselSystem v).besselFn .full (z v) := by
    by_contra h_cut
    have h_size : S.b ≤ scaledBesselLength (z v) S.b :=
      le_scaledBesselLength (by linarith [S.thousand_le_b])
        ((S.besselSystem v).isCutPair.lt_besselLength_of_ne _ h_cut)
    exact hz (h_size.trans (scaledBesselLength_le_scaledBesselLengthProd z v))
  have h_one_y : 1 ≤ S.scaledBesselLengthProd y := one_le_scaledBesselLengthProd y
  have h_one_z : 1 ≤ S.scaledBesselLengthProd ((S.ratToInf γ)⁻¹ * y) :=
    one_le_scaledBesselLengthProd _
  have h_left : ∀ v,
      (S.besselSystem v).besselFn .cut (y v) = (S.besselSystem v).besselFn .full (y v) :=
    h_eq y fun h ↦ h_near (h.trans (le_mul_of_one_le_right (by linarith) h_one_z))
  have h_right : ∀ v, (S.besselSystem v).besselFn .cut (((S.ratToInf γ)⁻¹ * y) v) =
      (S.besselSystem v).besselFn .full (((S.ratToInf γ)⁻¹ * y) v) :=
    h_eq _ fun h ↦ h_near (h.trans (le_mul_of_one_le_left (by linarith) h_one_y))
  -- For the full kernel this gives equality; for the cut kernel there is nothing to prove.
  cases side with
  | full => exact h_ne (by simp only [besselKernel, besselFn, h_left, h_right])
  | cut => exact h_ne rfl

section Majorant

variable {w : InfinitePlace E → 𝔰.G₁ → ℝ≥0∞} {a : InfinitePlace E → ℝ≥0∞}

/-- Let `hw` say that at each infinite place `v` the function `w v` is a decay majorant
(`IsDecayMajorant`, with constants `S.b` and `a v`) of the Bessel functions
`(S.besselSystem v).besselFn`. That is, `w v` bounds their norms times the scaled length
`max 1 (besselLength x / b ^ (6 n))` to the power `3 * r ^ 3 * f`. Here `b = S.b`, `n = ϱ + 1`, `r`
is the rank of `G₁` and `f = numInfPlaces E`. Then for every `y`, the product over `v` of the norms
`‖besselFn side (y v)‖`, times `scaledBesselLengthProd y` to the power
`r ^ 3 * f + 2 * (r ^ 3 * f)`, is at most the product over `v` of `w v (y v)`. -/
lemma pow_mul_pow_mul_prod_enorm_le
    (hw : ∀ v : InfinitePlace E,
      IsDecayMajorant S.b (numInfPlaces E) (S.besselSystem v).besselFn (w v) (a v))
    (y : InfinitePlace E → 𝔰.G₁) :
    ENNReal.ofReal (S.scaledBesselLengthProd y) ^ (𝔰.r ^ 3 * numInfPlaces E) *
      (ENNReal.ofReal (S.scaledBesselLengthProd y) ^ (2 * (𝔰.r ^ 3 * numInfPlaces E)) *
        ∏ v : InfinitePlace E, ‖(S.besselSystem v).besselFn side (y v)‖ₑ) ≤
      ∏ v : InfinitePlace E, w v (y v) := by
  have h_nonneg (v : InfinitePlace E) : 0 ≤ scaledBesselLength (y v) S.b :=
    zero_le_one.trans (one_le_scaledBesselLength ..)
  calc
    _ = ∏ v, ENNReal.ofReal (scaledBesselLength (y v) S.b ^ (3 * 𝔰.r ^ 3 * numInfPlaces E)) *
        ‖(S.besselSystem v).besselFn side (y v)‖ₑ := by
      simp only [scaledBesselLengthProd, ofReal_prod_of_nonneg fun v _ ↦ h_nonneg v,
        ofReal_pow (h_nonneg _), prod_mul_distrib, prod_pow]
      ring
    _ ≤ _ := prod_le_prod fun v _ ↦ (hw v).pow_mul_enorm_le side (y v)

/-- At each infinite place `v` let the function `w v` be a decay majorant (`IsDecayMajorant`) of the
Bessel functions: it bounds their norm times the scaled length to the power `3 * r ^ 3 * f`, where
`r` is the rank of `G₁` and `f` the number of infinite places. Then the product over the places of
the norms, times the product `scaledBesselLengthProd` of the scaled lengths to the power
`2 * (r ^ 3 * f)`, is at most the product of the `w v`. -/
lemma pow_mul_prod_enorm_le_majorant
    (hw : ∀ v : InfinitePlace E,
      IsDecayMajorant S.b (numInfPlaces E) (S.besselSystem v).besselFn (w v) (a v))
    (y : InfinitePlace E → 𝔰.G₁) :
    ENNReal.ofReal (S.scaledBesselLengthProd y) ^ (2 * (𝔰.r ^ 3 * numInfPlaces E)) *
      ∏ v : InfinitePlace E, ‖(S.besselSystem v).besselFn side (y v)‖ₑ ≤
      ∏ v : InfinitePlace E, w v (y v) := by
  refine (le_mul_of_one_le_left' (one_le_pow₀ ?_)).trans (pow_mul_pow_mul_prod_enorm_le hw y)
  exact one_le_ofReal.2 (one_le_scaledBesselLengthProd y)

/-- At each infinite place `v` let the function `w v`, bounded by the constant `a v`, be a decay
majorant (`IsDecayMajorant`) of the Bessel functions: it bounds their norm times the scaled length
to the power `3 * r ^ 3 * f`, where `r` is the rank of `G₁` and `f` the number of infinite places.
Then the product of the norms, times the product `scaledBesselLengthProd` of the scaled lengths to
the power `2 * (r ^ 3 * f)`, is at most the product of the `a v` times `scaledBesselLengthProd` to
the power `-(r ^ 3 * f)`. -/
lemma pow_mul_prod_enorm_le_bound
    (hw : ∀ v : InfinitePlace E,
      IsDecayMajorant S.b (numInfPlaces E) (S.besselSystem v).besselFn (w v) (a v))
    (y : InfinitePlace E → 𝔰.G₁) :
    ENNReal.ofReal (S.scaledBesselLengthProd y) ^ (2 * (𝔰.r ^ 3 * numInfPlaces E)) *
        ∏ v : InfinitePlace E, ‖(S.besselSystem v).besselFn side (y v)‖ₑ ≤
      (∏ v : InfinitePlace E, a v) *
        .ofReal ((S.scaledBesselLengthProd y)⁻¹ ^ (𝔰.r ^ 3 * numInfPlaces E)) := by
  have h_pos : 0 < S.scaledBesselLengthProd y := one_pos.trans_le (one_le_scaledBesselLengthProd y)
  -- Move the power `-(r ^ 3 * f)` to the left side.
  rw [mul_comm (∏ v, a v), ofReal_pow (inv_pos.2 h_pos).le, ofReal_inv_of_pos h_pos,
    ← ENNReal.inv_pow, ← mul_le_iff_le_inv (pow_ne_zero _ (ofReal_pos.2 h_pos).ne')
      (pow_ne_top ofReal_ne_top)]
  exact (pow_mul_pow_mul_prod_enorm_le hw y).trans (prod_le_prod fun v _ ↦ (hw v).le_bound (y v))

/-- At each infinite place `v` there are a Bessel function W and its cut W♭, of bounded support
modulo the Bessel subgroup. Let the function `w v`, bounded by the constant `a v`, be a decay
majorant (`IsDecayMajorant`): it bounds the norms of W and W♭ times the scaled length
`max 1 (besselLength / b ^ (6 n))` to the power `3 * r ^ 3 * f`. Then the kernel
`W(y) ⊗ W(γ⁻¹ y)^*`, built from W or W♭ as `side` says, and the kernel built from W♭ differ by at
most `2 * b ^ (-(2 * (r ^ 3 * f)))` times the product of the `w v` at `y`, the product of the `a v`
and the product of the scaled lengths of `γ⁻¹ y` (`scaledBesselLengthProd`) to the power
`-(r ^ 3 * f)`. Here `b = S.b`, `n = ϱ + 1`, `r` is the rank of `G₁` and `f` the number of infinite
places. -/
lemma enorm_besselKernel_sub_cut_le
    (hw : ∀ v : InfinitePlace E,
      IsDecayMajorant S.b (numInfPlaces E) (S.besselSystem v).besselFn (w v) (a v))
    (γ : S.G E) (y : InfinitePlace E → 𝔰.G₁) :
    ‖S.besselKernel side γ y - S.besselKernel .cut γ y‖ₑ ≤
      (ENNReal.ofReal (S.b ^ (2 * (𝔰.r ^ 3 * numInfPlaces E))))⁻¹ *
        (2 * ((∏ v : InfinitePlace E, w v (y v)) * ((∏ v : InfinitePlace E, a v) *
          .ofReal ((S.scaledBesselLengthProd ((S.ratToInf γ)⁻¹ * y))⁻¹ ^
            (𝔰.r ^ 3 * numInfPlaces E))))) := by
  rcases eq_or_ne (S.besselKernel side γ y) (S.besselKernel .cut γ y) with h_eq | h_ne
  · simp [h_eq]
  have hb : 0 < S.b := one_pos.trans_le S.one_le_b
  set z : InfinitePlace E → 𝔰.G₁ := (S.ratToInf γ)⁻¹ * y
  let gain : ℝ≥0∞ := .ofReal (S.b ^ (2 * (𝔰.r ^ 3 * numInfPlaces E)))
  -- The cut acts at one of the two points, so the spare powers of the scaled lengths pay for the
  -- gain.
  have h_gain : gain ≤ ENNReal.ofReal (S.scaledBesselLengthProd y) ^
    (2 * (𝔰.r ^ 3 * numInfPlaces E)) *
      ENNReal.ofReal (S.scaledBesselLengthProd z) ^ (2 * (𝔰.r ^ 3 * numInfPlaces E)) := by
    have h_far : S.b ≤ S.scaledBesselLengthProd y * S.scaledBesselLengthProd z :=
      le_scaledBesselLengthProd_mul h_ne
    rw [← mul_pow, ← ofReal_mul (zero_le_one.trans (one_le_scaledBesselLengthProd y)),
      ← ofReal_pow (hb.le.trans h_far)]
    exact ofReal_le_ofReal (pow_le_pow_left₀ hb.le h_far _)
  have h_kernel (τ : FullOrCut) : gain * ‖S.besselKernel τ γ y‖ₑ ≤ (∏ v, w v (y v)) *
      ((∏ v, a v) * .ofReal ((S.scaledBesselLengthProd z)⁻¹ ^ (𝔰.r ^ 3 * numInfPlaces E))) := by
    grw [h_gain, enorm_besselKernel, mul_mul_mul_comm, pow_mul_prod_enorm_le_majorant hw,
      pow_mul_prod_enorm_le_bound hw]
  rw [← mul_le_iff_le_inv (by positivity) ofReal_ne_top]
  grw [enorm_sub_le, mul_add, h_kernel, h_kernel, two_mul]

end Majorant

end PoincareMap.BesselSeriesData
