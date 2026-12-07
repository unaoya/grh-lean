module

public import NumberTheory.NumberFields.Adelic.FiniteAdeles.FiniteAdeleIdempotents
public import NumberTheory.NumberFields.Adelic.FiniteAdeles.FiniteAdeleMaps
public import Representations.UnitaryGroups.Adelic.Unitary.Defs
public import Foundations.Analysis.Adelic.QuotientMeasure.PeriodicFourier
public import NumberTheory.NumberFields.General.NumberTheory.EmbeddingsAndDifferent
public import NumberTheory.NumberFields.Adelic.Adeles.AdditiveStrongApproximation
public import Representations.UnitaryGroups.Adelic.Unitary.FiniteRationalEmbedding

/-!
# Standard character, self-duality, strong approximation and one-sided Poisson summation

Let `E` be a totally complex field with adele ring `NumberFields.𝔸 E`, and let `NumberFields.toAdele` be the diagonal
embedding of `E`. `NumberFields.stdAddChar` is the standard additive character, and its finite part `NumberFields.ψf`
is trivial on the integral adeles `NumberFields.Ô`. The file shows that, over a CM field, rational points of
unitary groups are discrete in the adelic group. It treats the conductor and nondegeneracy of the
character, proves that `E` is its own annihilator (also for matrices), and proves strong
approximation for adeles and adelic matrices. It ends with a one-sided Poisson summation inequality
and the compact open group given by the inverse different among self-adjoint finite adeles.

## Main definitions and results

* `UnitaryGroups.Space.discreteTopology_Gamma`: `UnitaryGroups.Space.Γ` is discrete, because the rational matrices
  `NumberFields.ratMatrices` are discrete among the adelic ones. So the image under `UnitaryGroups.Space.ratEmbed` of
  any subgroup is discrete.
* `UnitaryGroups.stdAddChar_toAdele`, `UnitaryGroups.mem_ratAdeles_of_stdAddChar_eq_one`: for `E` totally complex,
  `NumberFields.stdAddChar` is trivial on `E`. An adele that pairs trivially with all of `E` lies in `E`. So
  `E` is its own annihilator.
* `UnitaryGroups.isDualFamily_ratAdeles`: the characters `x ↦ stdAddChar E (toAdele a * x)`, `a : E`, form a
  dual family for the adeles modulo `E`.
* `UnitaryGroups.isDualFamily_ratMatrices`: the same for matrices, with the trace pairing.
* `UnitaryGroups.strong_approximation`: strong approximation; `E` plus the adeles supported on a nonempty set
  `S` of finite places is dense in the adeles.
* `UnitaryGroups.Exchange.denseRange_rat_matrix_add`: strong approximation for matrices.

Notions from other files:
* `NumberFields.𝔸f E`, `NumberFields.Ô E`: the finite adeles of `E` and the subring of integral finite adeles.
* `NumberFields.PlaceEmbedding.Φ`: a chosen complex embedding `Φ w` of `E` for each infinite place `w`; the
  adele ring `NumberFields.𝔸 E` is the product of one copy of `ℂ` for each `w` with `NumberFields.𝔸f E`.
* `NumberFields.ratAdeles`, `NumberFields.ratMatrices`: the images of `E` and of the matrices over `E` under
  `NumberFields.toAdele`, as additive subgroups.
* `Analysis.IsDualFamily B₀ χ`: `i ↦ χ i` is an injective homomorphism to the continuous unitary
  characters trivial on `B₀`, and the common kernel of the `χ i` lies in `B₀`.

## Relation to the literature

Known result: Self-duality of a number field in its adeles, strong approximation and a Poisson
inequality. For totally complex fields only, the field is shown to be its own annihilator and the
pairing is shown to be non-degenerate. Strong approximation omits a nonempty set of finite places
and is deduced from duality. Poisson summation is proved only as an inequality, for nonnegative
integrable functions that are lower semicontinuous at the rational points of the sum. Source: J.
Tate, Fourier analysis in number fields and Hecke's zeta-functions, thesis 1950, in Cassels-Fröhlich
ch. XV, Theorem 4.1.4; for strong approximation, Cassels, ch. II §15.

See also `Lib.Adelic.Unitary.WeakApproximation`.
-/

/-!
## Rational points of a space embed injectively and discretely

For a hermitian space `V = (J, x)` (`UnitaryGroups.Space`: a matrix `J` over the CM field `E` and an adelic
change of basis `x` that brings it to the standard form), `UnitaryGroups.Space.ratEmbed` sends a rational
point `γ` of the unitary group of `J` to `x⁻¹ γ x` in the adelic group `UnitaryGroups.G` (its underlying
adelic matrix is `adeleMatrix`), and `UnitaryGroups.Space.embFin` is its finite part.
-/

open Analysis MatrixAlgebra NumberFields UnitaryGroups

namespace Analysis.IsDualFamily
end Analysis.IsDualFamily

@[expose] public section

namespace UnitaryGroups

open NumberField Matrix Function Subtype

variable {E : Type*} [Field E] [CMType E]
  {n : Type*} [Fintype n] [DecidableEq n] {s : n → ℤˣ} (V : Space E n s)

namespace Space

/-- The finite part `UnitaryGroups.Space.embFin` of the embedding of rational points is injective. -/
instance fact_embFin_injective : Fact (Injective V.embFin) :=
  ⟨by simp [Injective, Gf.val_ext_iff, coe_embFin, GeneralLinearGroup.ext_iff]⟩

lemma ratEmbed_injective : Injective V.ratEmbed :=
  .of_comp (f := Prod.snd) V.fact_embFin_injective.out

/-- The group `V.Γ = x⁻¹ U(J)(E) x` of rational points of a space `V = (J, x)` is discrete, because
the rational matrices are discrete among the adelic ones. -/
instance discreteTopology_Gamma : DiscreteTopology V.Γ := by
  -- `V.toRatCoords : g ↦ x g x⁻¹` is a continuous injection of `V.Γ` into the rational matrices
  have h_mem (g : V.Γ) : (V.toRatCoords g : GL n (𝔸 E)).val ∈ ratMatrices E n n := by
    obtain ⟨γ, hγ⟩ : ∃ γ : U V.J, V.ratEmbed γ = g := g.prop
    exact ⟨(γ : GL n E), by simp [← hγ, ratEmbed, U.map]⟩
  let f (g : V.Γ) : ratMatrices E n n := ⟨(V.toRatCoords g : GL n (𝔸 E)), h_mem g⟩
  have hf_cont : Continuous f := .subtype_mk ((continuous_const.matrix_mul
    (G.continuous_adeleMatrix.comp continuous_subtype_val)).matrix_mul continuous_const) h_mem
  exact .of_continuous_injective hf_cont (by simp [f, Injective, Units.val_inj])

/-- The image in the adelic group of any subgroup of the rational points is discrete. -/
instance {S : Subgroup (U V.J)} : DiscreteTopology (Subgroup.map V.ratEmbed S) :=
  .of_subset V.discreteTopology_Gamma (S.map_le_range V.ratEmbed)

end Space

end UnitaryGroups

/-! ## Strong approximation for adelic matrices -/

/-- Strong approximation for matrices over a field `E` with a CM type. Let `S` be a nonempty set of
finite places and `x` an invertible `n × n` adelic matrix. The matrices `x⁻¹ A + idemAdele S • B`,
with `A` over `E` and `B` adelic, are dense in the `n × m` adelic matrices. Here `idemAdele S` is
the adele that is `1` at the places in `S` and `0` at all other places. -/
lemma UnitaryGroups.Exchange.denseRange_rat_matrix_add {E m n : Type*} [Field E] [CMType E] [Fintype n]
    [DecidableEq n] {S : Set (FinPlace E)} (hS : S.Nonempty) (x : GL n (𝔸 E)) :
    DenseRange fun p : Matrix n m E × Matrix n m (𝔸 E) ↦
      x⁻¹.val * p.1.map toAdele + idemAdele (E := E) S • p.2 := by
  intro Y
  -- Strong approximation entry by entry: `x * Y` is a limit of matrices `A + idemAdele S • B`.
  have h_approx : x.val * Y ∈ closure (Set.range fun p : n → m → E × 𝔸 E ↦
      (Matrix.of fun i j ↦ (p i j).1).map toAdele + idemAdele S • Matrix.of fun i j ↦ (p i j).2) :=
    DenseRange.piMap (fun _ ↦ .piMap fun _ ↦ strong_approximation hS) _
  -- Multiply by `x⁻¹`, using `x⁻¹ * (A + idemAdele S • B) = x⁻¹ * A + idemAdele S • (x⁻¹ * B)`.
  rw [← Matrix.one_mul Y, ← x.inv_mul, Matrix.mul_assoc]
  refine map_mem_closure (f := fun Z ↦ x⁻¹.val * Z) (by fun_prop) h_approx ?_
  rintro _ ⟨p, rfl⟩
  refine ⟨(.of fun i j ↦ (p i j).1, x⁻¹.val * .of fun i j ↦ (p i j).2), ?_⟩
  simp only [Matrix.mul_add, Matrix.mul_smul]
  rfl

/-!
## One-sided Poisson summation on the adeles

The main result is `Analysis.IsDualFamily.sum_le_of_fourier`: a finite sum of a non-negative integrable
function over rational points is at most any bound for the finite sums of the absolute values of its
Fourier transform over `E`. Only lower semicontinuity at these points is needed. The proof smooths
the function by a bump on the compact quotient of the adeles by `E` (`NumberFields.ratAdeles`) and applies
Fourier inversion there, with the standard character `NumberFields.stdAddChar`.
-/

section OneSidedPoisson

open MeasureTheory Measure Complex QuotientAddGroup NumberField Finset Circle

namespace UnitaryGroups

open Analysis.IsDualFamily in
/-- Smooth an integrable function `F` on the adeles by a continuous function `η` on `𝔸 E ⧸ E` with
`|η| ≤ 1`. The Fourier coefficient at `ξ : E` of `z ↦ ∫ η(z + x) F(x) dx` (a mean `quotMean` over
`𝔸 E ⧸ E`: the integral, for the Haar probability measure `addHaarMeasure ⊤`, of the value at a lift
`q.out` of each class `q`) is the coefficient of `η` times the Fourier transform
`∫ ψ(-ξ x) F(x) dx`. Here `ψ = stdAddChar E` is the standard character and `ratAdeles E` the image
of `E` in the adeles. -/
lemma _root_.Analysis.IsDualFamily.quotMean_stdAddChar_mul_integral {E : Type*} [Field E] [NumberField E]
    [IsTotallyComplex E] [PlaceEmbedding E] {F : 𝔸 E → ℝ} (hF : Integrable F)
    {η : C(𝔸 E ⧸ ratAdeles E, ℝ)} (hη_le : ∀ q : 𝔸 E ⧸ ratAdeles E, ‖η q‖ ≤ 1) (ξ : E) :
    (quotMean (ratAdeles E) fun z : 𝔸 E ↦
        stdAddChar E (toAdele ξ * z) * ∫ x : 𝔸 E, (η ↑(z + x) * F x : ℂ)) =
      (quotMean (ratAdeles E) fun z : 𝔸 E ↦ stdAddChar E (toAdele ξ * z) * ofReal (η z)) *
        ∫ x : 𝔸 E, stdAddChar E (toAdele ξ * -x) * ofReal (F x) := by
  let ψ (z : 𝔸 E) : ℂ := stdAddChar E (toAdele ξ * z)
  have h_shift (x : 𝔸 E) : (quotMean (ratAdeles E) fun z ↦ ψ z * η ↑(z + x)) =
      (quotMean (ratAdeles E) fun z ↦ ψ z * η z) * ψ (-x) := by
    have h_per : IsContPeriodic (ratAdeles E) fun y : 𝔸 E ↦ ofReal (η ↑(y + x)) :=
      ⟨by fun_prop, by simp +contextual [← eq_zero_iff]⟩
    simpa [ψ, mul_comm] using (mul_quotMean_translate h_per ξ (-x)).symm
  -- `F` is integrable and the other factors are measurable and bounded by one
  have h_int : Integrable (fun p : (𝔸 E ⧸ ratAdeles E) × 𝔸 E ↦ ψ p.1.out * η (p.1 + p.2) * F p.2)
      ((addHaarMeasure ⊤).prod volume) :=
    (hF.comp_snd _).ofReal.bdd_mul (c := 1)
      ((isDualFamily_ratAdeles.periodic ξ).integrable_out.aestronglyMeasurable.comp_fst.mul
        (by fun_prop)) (.of_forall fun p ↦ by simpa [ψ, norm_coe] using hη_le _)
  -- exchange the mean over `z` and the integral over `x`, then apply `h_shift`
  simp only [ψ, quotMean, mk_add, out_eq'] at h_shift ⊢
  simp only [← integral_const_mul, ← mul_assoc]
  rw [integral_integral_swap h_int]
  simp only [integral_mul_const, h_shift]

open Analysis.IsDualFamily in
/-- Upper bound for `∫ η F` by Fourier inversion on `𝔸 E ⧸ E`. Let `F` be integrable on the adeles
and `η` continuous on `𝔸 E ⧸ E` with values in `[0, 1]`. If `S` bounds the finite sums over `ξ : E`
of the absolute values of the Fourier transform `∫ ψ(-ξ x) F(x) dx`, then `∫ η F ≤ (∫ η) S`. Here
`ψ = stdAddChar E` is the standard character, `ratAdeles E` is the image of `E` under the diagonal
embedding `toAdele`, and `addHaarMeasure ⊤` is the Haar probability measure on the quotient. -/
lemma _root_.Analysis.IsDualFamily.integral_mul_le_of_sum_norm_le {E : Type*} [Field E] [NumberField E]
    [IsTotallyComplex E] [PlaceEmbedding E] {S : ℝ} {F : 𝔸 E → ℝ} (hF : Integrable F)
    (hS : ∀ Y : Finset E, ∑ ξ ∈ Y, ‖∫ x : 𝔸 E, stdAddChar E (toAdele ξ * -x) * ofReal (F x)‖ ≤ S)
    {η : C(𝔸 E ⧸ ratAdeles E, ℝ)} (hη_nonneg : ∀ q : 𝔸 E ⧸ ratAdeles E, 0 ≤ η q)
    (hη_le : ∀ q : 𝔸 E ⧸ ratAdeles E, ‖η q‖ ≤ 1) :
    ∫ x : 𝔸 E, η x * F x ≤ (∫ q : 𝔸 E ⧸ ratAdeles E, η q ∂addHaarMeasure ⊤) * S := by
  set J : ℝ := ∫ q : 𝔸 E ⧸ ratAdeles E, η q ∂addHaarMeasure ⊤ with hJ
  have hJ_nonneg : 0 ≤ J := integral_nonneg hη_nonneg
  -- `G` is `F` smoothed by `η`: a continuous periodic function with `G 0 = ∫ η F`.
  let G (z : 𝔸 E) : ℂ := ∫ x : 𝔸 E, η ↑(z + x) * F x
  have hG_per : IsContPeriodic (ratAdeles E) G := by
    refine ⟨continuous_of_dominated (by fun_prop) (fun z ↦ .of_forall fun x ↦ ?_) hF.norm
      (.of_forall (by fun_prop)), by simp +contextual [G, ← eq_zero_iff]⟩
    grw [norm_mul, norm_real, hη_le, one_mul, norm_real]
  let coeff (ξ : E) (f : 𝔸 E → ℂ) : ℂ :=
    quotMean (ratAdeles E) fun z : 𝔸 E ↦ stdAddChar E (toAdele ξ * z) * f z
  have coeff_G (ξ : E) : coeff ξ G =
      coeff ξ (fun z ↦ η z) * ∫ x : 𝔸 E, stdAddChar E (toAdele ξ * -x) * ofReal (F x) :=
    quotMean_stdAddChar_mul_integral hF hη_le ξ
  have coeff_η (ξ : E) : ‖coeff ξ fun z ↦ η z‖ ≤ J :=
    (norm_integral_le_integral_norm _).trans (by simp [hJ, norm_coe, abs_of_nonneg, hη_nonneg])
  have h_sum_le (Y : Finset E) : ∑ ξ ∈ Y, ‖coeff ξ G‖ ≤ J * S := by
    simp only [coeff_G, norm_mul]
    grw [coeff_η, ← mul_sum, hS]
  -- Fourier inversion at `0`: the real part of every partial sum of the series is at most `J * S`.
  have h_inv : HasSum (fun ξ : E ↦ coeff ξ G) (G 0) := by
    simpa using isDualFamily_ratAdeles.fourier_inversion hG_per
      (summable_of_sum_le (fun _ ↦ norm_nonneg _) h_sum_le).of_norm (fun _ ↦ rfl) 0
  have h_re_le : (G 0).re ≤ J * S := le_of_tendsto' (hasSum_re h_inv) fun Y ↦
    (sum_le_sum fun ξ _ ↦ re_le_norm (coeff ξ G)).trans (h_sum_le Y)
  simpa [G, ← ofReal_mul, integral_complex_ofReal] using h_re_le

open Analysis.IsDualFamily in
/-- Lower bound for `∫ η F` by folding the integral over `E`. Let `F ≥ 0` be integrable on `𝔸 E`
(for its `volume` measure, which is also used for `∫ x, η x * F x`), let `T` be a finite subset of
the image `ratAdeles E` of `E`, and let `η` be continuous on `𝔸 E ⧸ E` with values in `[0, 1]` and
positive integral; `η x` for `x : 𝔸 E` means `η` evaluated at the class of `x`. If every class at
which `η` is not zero contains a point `u` with `c ≤ ∑ t ∈ T, F (t + u)`, then `(∫ η) * c ≤ ∫ η F`,
where `∫ η` is taken for the Haar probability measure `addHaarMeasure ⊤` on the quotient. -/
lemma _root_.Analysis.IsDualFamily.mul_le_integral_mul_of_le_sum {E : Type*} [Field E] [NumberField E]
    [IsTotallyComplex E] [PlaceEmbedding E] {c : ℝ} {F : 𝔸 E → ℝ} (hF : Integrable F)
    (hF_nonneg : 0 ≤ F) {T : Finset (ratAdeles E)} {η : C(𝔸 E ⧸ ratAdeles E, ℝ)}
    (hη_nonneg : ∀ q : 𝔸 E ⧸ ratAdeles E, 0 ≤ η q) (hη_le : ∀ q : 𝔸 E ⧸ ratAdeles E, ‖η q‖ ≤ 1)
    (hη_pos : 0 < ∫ q : 𝔸 E ⧸ ratAdeles E, η q ∂addHaarMeasure ⊤)
    (hη_supp : ∀ x : 𝔸 E, η x ≠ 0 → ∃ u : 𝔸 E, x - u ∈ ratAdeles E ∧ c ≤ ∑ t ∈ T, F (t + u)) :
    (∫ q : 𝔸 E ⧸ ratAdeles E, η q ∂addHaarMeasure ⊤) * c ≤ ∫ x : 𝔸 E, η x * F x := by
  -- `μ` computes integrals over `𝔸 E ⧸ E` and has total mass one.
  set μ : Measure (𝔸 E) := (ratAdeles E).quotMeasure
  have hJ_eq : ∫ q : 𝔸 E ⧸ ratAdeles E, η q ∂addHaarMeasure ⊤ = ∫ x : 𝔸 E, η x ∂μ := by
    simpa [μ, quotMean, integral_complex_ofReal, average_eq_integral] using
      (average_quotMeasure_eq_quotMean (ratAdeles E) volume (F := fun y ↦ ofReal (η y))
        ⟨by fun_prop, by simp +contextual [← eq_zero_iff]⟩).symm
  have hη_int : Integrable (fun x : 𝔸 E ↦ η x) μ := .of_integral_ne_zero (hη_pos.trans_eq hJ_eq).ne'
  have hη_add (g : ratAdeles E) (x : 𝔸 E) : η (g + x : 𝔸 E) = η x := by simp [(eq_zero_iff _).2]
  obtain ⟨h_int, h_fold⟩ :
      Integrable (fun p : 𝔸 E × ratAdeles E ↦ η p.1 * F (p.2 + p.1)) (μ.prod count) ∧
        ∫ x : 𝔸 E, ∫ g : ratAdeles E, η x * F (g + x) ∂count ∂μ = ∫ x : 𝔸 E, η x * F x := by
    simpa only [Function.comp_def, AddSubgroup.vadd_def, vadd_eq_add, hη_add] using
      (measurePreserving_addOrbitMeasure (H := ratAdeles E) (ν := count)).fubini
        (hF.bdd_mul (by fun_prop) (.of_forall fun x ↦ hη_le x))
  -- The inner sum over `E` is at least `η x * c`.
  have h_inner (x : 𝔸 E) (hx : Integrable (fun g : ratAdeles E ↦ η x * F (g + x)) count) :
      η x * c ≤ ∫ g : ratAdeles E, η x * F (g + x) ∂count := by
    obtain h_zero | h_pos : η x = 0 ∨ 0 < η x := (hη_nonneg x).eq_or_lt'
    · simp [h_zero]
    -- Keep the terms `g` with `g + x = t + u` for `t ∈ T`.
    obtain ⟨u, hux, hu⟩ := hη_supp x h_pos.ne'
    calc η x * c ≤ η x * ∑ t ∈ T, F (t + u) := by gcongr
      _ = ∑ g ∈ T.map (addRightEmbedding (-⟨x - u, hux⟩)), η x * F (g + x) := by
        simp [add_assoc, mul_sum]
      _ ≤ ∫ g : ratAdeles E, η x * F (g + x) ∂count :=
        sum_le_hasSum _ (fun g _ ↦ mul_nonneg h_pos.le (hF_nonneg (g + x)))
          (by simpa [count] using hasSum_integral_measure (μ := dirac) hx)
  rw [hJ_eq, ← integral_mul_const, ← h_fold]
  exact integral_mono_ae (hη_int.mul_const c) h_int.integral_prod_left
    (h_int.prod_right_ae.mono h_inner)

open Analysis.IsDualFamily in
/-- One-sided Poisson summation on the adeles `𝔸 E` of a totally complex number field `E`, with the
diagonal embedding `toAdele` given by the chosen complex embeddings of `PlaceEmbedding`. Let `F ≥ 0`
be integrable and lower semicontinuous at each point of a finite set `T` of rational points
(elements of the image `ratAdeles E` of `E`). Put `F̂(ξ) = ∫ ψ(-toAdele ξ · x) F(x) dx`, where
`ψ = stdAddChar E` and `dx` is the measure `volume` on `𝔸 E`, for which `E` has covolume one (its
`quotMeasure` for `𝔸 E ⧸ E` has mass one); if `S` bounds `∑ ξ ∈ Y, ‖F̂(ξ)‖` for every finite set
`Y ⊂ E`, then `∑ t ∈ T, F t ≤ S`. -/
lemma _root_.Analysis.IsDualFamily.sum_le_of_fourier {E : Type*} [Field E] [NumberField E] [IsTotallyComplex E]
    [PlaceEmbedding E] {S : ℝ} {F : 𝔸 E → ℝ} (hF : Integrable F) (hF_nonneg : 0 ≤ F)
    (T : Finset (ratAdeles E)) (hT : ∀ t ∈ T, LowerSemicontinuousAt F t)
    (hS : ∀ Y : Finset E, ∑ ξ ∈ Y, ‖∫ x : 𝔸 E, stdAddChar E (toAdele ξ * -x) * ofReal (F x)‖ ≤ S) :
    ∑ t ∈ T, F t ≤ S := by
  -- Let `m < ∑ t ∈ T, F t`. Smooth `F` by a bump `η` on `𝔸 E ⧸ E` supported where the sum of the
  -- translates still exceeds `m`. With `J = ∫ η`, the value `∫ η F` is at least `J m` (fold over
  -- `E`) and at most `J S` (Fourier inversion on the compact quotient).
  refine le_of_forall_lt_imp_le_of_dense fun m hm ↦ ?_
  let W : Set (𝔸 E) := {x : 𝔸 E | ∀ᶠ y : 𝔸 E in nhds x, m < ∑ t ∈ T, F (t + y)}
  have h_lsc : LowerSemicontinuousAt (fun y : 𝔸 E ↦ ∑ t ∈ T, F (t + y)) 0 :=
    lowerSemicontinuousAt_sum fun t ht ↦ .comp (by simpa using hT t ht) (by fun_prop)
  obtain ⟨η, hη_one, hη_compact, hη_supp, hη_mem⟩ : ∃ η : C(𝔸 E ⧸ ratAdeles E, ℝ),
      Set.EqOn η 1 {0} ∧ IsCompact (tsupport η) ∧ tsupport η ⊆ QuotientAddGroup.mk '' W ∧
        ∀ q : 𝔸 E ⧸ ratAdeles E, η q ∈ Set.Icc 0 1 :=
    exists_continuousMap_one_of_isCompact_subset_isOpen isCompact_singleton
      (isOpenMap_coe W isOpen_setOfPred_eventually_nhds)
      (Set.singleton_subset_iff.2 ⟨0, h_lsc m (by simpa using hm), mk_zero _⟩)
  have hη_nonneg (q : 𝔸 E ⧸ ratAdeles E) : 0 ≤ η q := (hη_mem q).1
  have hη_le (q : 𝔸 E ⧸ ratAdeles E) : ‖η q‖ ≤ 1 := by
    simpa [abs_of_nonneg, hη_nonneg] using (hη_mem q).2
  have hη_sum (x : 𝔸 E) (hx : η x ≠ 0) :
      ∃ u : 𝔸 E, x - u ∈ ratAdeles E ∧ m ≤ ∑ t ∈ T, F (t + u) := by
    obtain ⟨u, hu, hux⟩ : ∃ u ∈ W, (u : 𝔸 E ⧸ ratAdeles E) = x := hη_supp (subset_closure hx)
    exact ⟨u, eq_iff_sub_mem.1 hux.symm, hu.self_of_nhds.le⟩
  set J : ℝ := ∫ q : 𝔸 E ⧸ ratAdeles E, η q ∂addHaarMeasure ⊤
  have hJ_pos : 0 < J := η.continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := 0)
    hη_compact hη_nonneg (by simp [hη_one rfl])
  refine le_of_mul_le_mul_left ?_ hJ_pos
  calc J * m ≤ ∫ x : 𝔸 E, η x * F x :=
      mul_le_integral_mul_of_le_sum hF hF_nonneg hη_nonneg hη_le hJ_pos hη_sum
    _ ≤ J * S := integral_mul_le_of_sum_norm_le hF hS hη_nonneg hη_le

end UnitaryGroups
end OneSidedPoisson

/-!
## The inverse different in self-adjoint adeles is compact and open

`UnitaryGroups.selfAdjointCodifferent E M` is the group of self-adjoint finite adeles `z` (those with
`z̄ = z`) for which `M z` lies in the inverse different. For `M = 1` it normalises the Haar measure
on the self-adjoint finite adeles.
-/

section Codifferent

open NumberField AddSubgroup AddChar MeasureTheory Measure Ideal

variable (E : Type*) [Field E] [NumberField E] [IsCMField E]

/-- The additive group of self-adjoint (conjugation-invariant) finite adeles `z` of `E` with
`ψf E (M * z * x) = 1` for all integral finite adeles `x ∈ Ô E`, that is, with `M * z` in the
inverse different. Here `ψf E` is the finite part of the standard additive character. -/
def UnitaryGroups.selfAdjointCodifferent (M : 𝔸f E) : AddSubgroup (selfAdjoint (𝔸f E)) where
  carrier := {z : selfAdjoint (𝔸f E) | ∀ x ∈ Ô E, ψf E (M * z * x) = 1}
  add_mem' := by simp +contextual [mul_add, add_mul, map_add_eq_mul]
  zero_mem' := by simp
  neg_mem' := by simp +contextual [map_neg_eq_inv]

/-- For a CM field `E` and a finite adele `M`, the group `selfAdjointCodifferent E M` of
self-adjoint finite adeles `z` with `M * z` in the inverse different is open in the self-adjoint
finite adeles. -/
lemma UnitaryGroups.isOpen_selfAdjointCodifferent (M : 𝔸f E) : (selfAdjointCodifferent E M).IsOpen := by
  -- the subgroup contains an open neighbourhood `U` of `0`
  let U : Set (selfAdjoint (𝔸f E)) := {z : selfAdjoint (𝔸f E) | M * z ∈ Ô E}
  have hU_open : IsOpen U := isOpen_Ô.preimage (by fun_prop)
  have hU_zero : 0 ∈ U := by simp [U]
  have hU_sub : U ⊆ selfAdjointCodifferent E M := fun z hz x hx ↦ ψf_eq_one_of_mem (mul_mem hz hx)
  exact isOpen_of_zero_mem_interior _ (mem_interior.2 ⟨U, hU_sub, hU_open, hU_zero⟩)

/-- For a CM field `E` and an invertible finite adele `M`, the group `selfAdjointCodifferent E M` of
self-adjoint finite adeles `z` with `M * z` in the inverse different is compact. -/
lemma UnitaryGroups.isCompact_selfAdjointCodifferent {M : 𝔸f E} (hM : IsUnit M) :
    IsCompact (selfAdjointCodifferent E M : Set (selfAdjoint (𝔸f E))) := by
  -- The subgroup is open, hence closed, and lies in the compact set of `z` with `d M z ∈ Ô E`,
  -- where `d` is the norm of the different, a nonzero natural number that lies in the different.
  let d : ℕ := absNorm (differentIdeal ℤ (𝓞 E))
  have h_unit : IsUnit (d * M) :=
    (isUnit_natCast_finAdele (mt absNorm_eq_zero_iff.1 differentIdeal_ne_bot)).mul hM
  have h_compact : IsCompact {z : selfAdjoint (𝔸f E) | h_unit.unit • (z : 𝔸f E) ∈ Ô E} :=
    (isCompact_Ô.preimage_smul h_unit.unit).preimage_val
  refine h_compact.of_isClosed_subset (isClosed_of_isOpen _ (isOpen_selfAdjointCodifferent E M))
    fun z hz ↦ ?_
  -- By duality (`forall_ψf_mul_eq_one_iff`) every element of the different makes `M z` integral.
  have h_dual (u : 𝔸f E) (hu : u ∈ Ô E) : ψf E (u * (M * z)) = 1 := by rw [mul_comm, hz u hu]
  simpa [d, mul_assoc] using forall_ψf_mul_eq_one_iff.1 h_dual _ (absNorm_mem _)

/-- The Haar measure on the self-adjoint finite adeles that gives `UnitaryGroups.selfAdjointCodifferent E 1`
mass one. -/
noncomputable instance : MeasureSpace (selfAdjoint (𝔸f E)) where
  volume := addHaarMeasure ⟨⟨selfAdjointCodifferent E 1,
    isCompact_selfAdjointCodifferent E isUnit_one⟩,
    by simp [(isOpen_selfAdjointCodifferent E 1).interior_eq]⟩

/-- The volume on the self-adjoint finite adeles is an additive Haar measure. -/
instance : IsAddHaarMeasure (volume : Measure (selfAdjoint (𝔸f E))) :=
  isAddHaarMeasure_addHaarMeasure _

/-- The group `selfAdjointCodifferent E 1` of self-adjoint finite adeles in the inverse different
has volume one. -/
@[simp]
lemma UnitaryGroups.volume_selfAdjointCodifferent_one :
    volume (selfAdjointCodifferent E 1 : Set (selfAdjoint (𝔸f E))) = 1 :=
  addHaarMeasure_self

end Codifferent
