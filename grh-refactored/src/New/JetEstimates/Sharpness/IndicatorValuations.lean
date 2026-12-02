module

public import Lib.Weil.DualPair.LevelModulus
public import New.JetEstimates.Sharpness.Cases
public import New.JetEstimates.Sharpness.PowerSeriesCopies
public import New.ThetaFunction.Vacuum.ShortVectors

/-!
# Taylor coefficients of indicator data

Fourier inversion expresses a vector from a tight frame in translates of the vacuum, then in
indicator data at the given modulus. The maximum over residue classes bounds the coefficient,
and a class attaining that maximum supplies the coefficient in the sharpness argument.
-/

@[expose] public section

open Finset MvPowerSeries ComplexConjugate Real IsUltrametricDist Fintype Nat Finsupp

namespace New

namespace Data

open CMLattice Parameters QuadField Pointwise

/-- The hermitian space `Hom(E, E¹²)` of `12 × 1` matrices over `E = D.E`, where `E` and `E¹²` carry
the sum of the norms of the coordinates (`stdSpace`). The sign of a coordinate is the product of
the signs of its row and column, here always `+1` (`homSigns 1 1`). The vectors of this file lie
in `𝒮 D.twelveSpace`, the space of functions on adelic vectors that models the adelic Heisenberg
representation. The abbreviation exposes the standard hom space and its standardness instance. -/
noncomputable abbrev twelveSpace {P : Parameters} (D : Data P) :
    Space D.E (Fin 12 × Unit) (homSigns 1 1) :=
  (stdSpace D.E Unit).hom (stdSpace D.E (Fin 12))

/-- The series `Space.jetSeries` of a vector `F` on `Hom(E, E¹²)` at the scale `a = π_M * jetScale`:
for `F` in the finite part it is the Taylor series at `0` of `z ↦ Θ_F(a z)`, where `Θ_F` is the
theta function `Space.entireTheta F`. Here `π_M` is the conjugate of `D.piMBar` and
`jetScale = periodFactor * areaScale / cmPeriod`, where `cmPeriod 𝓞_K` is the lattice of the curve
`P.cmCurve`, `areaScale = √(2π / √d)` for `d = P.d`, and
`periodFactor = vacuumRoot / chowlaSelbergUnit` is a constant of the field `D.E = P.E D.towerExp`,
the cyclotomic extension of `K` at the level `D.towerExp` of the tower. This abbreviation specializes
`Space.jetSeries` at that scale and space. -/
noncomputable abbrev twelveTaylor {P : Parameters} (D : Data P) :
    𝒮 D.twelveSpace →ₗ[ℂ] MvPowerSeries (D.Φ × Fin 12 × Unit) ℂ :=
  D.twelveSpace.jetSeries (conj ↑D.piMBar * P.jetScale D.towerExp)

/-- The vector on `Hom(E, E¹²)` whose part at infinity is the Gaussian `exp(-|x|² / 2)`
(`Fock.vacVector`), whose part at the places dividing `𝔪` is the indicator of the class `y₀` of
matrices over the residue ring `𝔪.ResidueRing = O_E/𝔪`, and which agrees with the vacuum
`Space.vacElem` at the other finite places. The abbreviation is `modDatum` applied to the
residue indicator and `Fock.vacVector`. -/
noncomputable abbrev indicatorDatum {P : Parameters} (D : Data P) (𝔪 : Modulus D.E)
    (y₀ : Matrix (Fin 12) Unit 𝔪.ResidueRing) : 𝒮 D.twelveSpace :=
  modDatum (stdSpace D.E Unit) (stdSpace D.E (Fin 12)) 𝔪 (Pi.single y₀ 1) Fock.vacVector

/-- The maximum of `‖ιₚ (L (D.indicatorDatum 𝔪 y₀))‖` as `y₀` varies over all residue classes. -/
noncomputable def indicatorDatumNormMax {P : Parameters} {p : ℕ} [Fact p.Prime] [PadicPlace p]
    (D : Data P) (𝔪 : Modulus D.E) (L : 𝒮 D.twelveSpace →ₗ[ℂ] ℂ) : ℝ :=
  (univ : Finset (Matrix (Fin 12) Unit 𝔪.ResidueRing)).sup' univ_nonempty fun y₀ ↦
    ‖(ιₚ (L (D.indicatorDatum 𝔪 y₀)) : ℂ_[p])‖

lemma norm_le_indicatorDatumNormMax {P : Parameters} {p : ℕ} [Fact p.Prime] [PadicPlace p]
    (D : Data P) {𝔪 : Modulus D.E} (L : 𝒮 D.twelveSpace →ₗ[ℂ] ℂ)
    (y₀ : Matrix (Fin 12) Unit 𝔪.ResidueRing) :
    ‖(ιₚ (L (D.indicatorDatum 𝔪 y₀)) : ℂ_[p])‖ ≤ D.indicatorDatumNormMax 𝔪 L := by
  unfold indicatorDatumNormMax
  exact Finset.le_sup' (fun y ↦ ‖(ιₚ (L (D.indicatorDatum 𝔪 y)) : ℂ_[p])‖) (mem_univ y₀)

/-- The maximum `indicatorDatumNormMax` is attained at a residue class. -/
lemma exists_norm_eq_indicatorDatumNormMax {P : Parameters} {p : ℕ} [Fact p.Prime] [PadicPlace p]
    (D : Data P) {𝔪 : Modulus D.E} (L : 𝒮 D.twelveSpace →ₗ[ℂ] ℂ) :
    ∃ y₀ : Matrix (Fin 12) Unit 𝔪.ResidueRing,
      D.indicatorDatumNormMax 𝔪 L = ‖(ιₚ (L (D.indicatorDatum 𝔪 y₀)) : ℂ_[p])‖ := by
  obtain ⟨y₀, -, hy₀⟩ := Finset.exists_mem_eq_sup' (s := univ) univ_nonempty
    (fun y₀ ↦ ‖(ιₚ (L (D.indicatorDatum 𝔪 y₀)) : ℂ_[p])‖)
  exact ⟨y₀, hy₀⟩

/-- Degrees of the monomial section `θ^(c - 3e) (y θ^3)^e` in each copy. -/
def twelveMonomialDegrees {J : Type} (c : J → ℕ) (e : Fin 12 → J → ℕ)
    (x : J × Fin 12 × Unit) : ℕ × ℕ × ℕ :=
  (c x.1 - e x.2.1 x.1 * 3, 0, e x.2.1 x.1)

/-- Let `D` be admissible data for the parameters `P`, with `K = P.K = ℚ(√-d)` and `E = D.E` the
cyclotomic extension `P.E D.towerExp` of `K`; `D.Φ` is the set of its infinite places `τ`. Let `w`
be a tight frame of length `M = D.M` with multiplicities `c`. Let
`μ_i(z) = periodFactor * ∑ conj(Φ_τ(w i)) z_τ` be its linear forms (`resolutionForms`, read through
an embedding `ιₚ : ℂ → ℂ_[p]`). Let `θ` be the theta function of the elliptic curve
`P.cmCurve = ℂ / cmPeriod 𝓞_K`, let `y(z) = ½(℘′(z + t) - a₁(℘(z + t) - ℘(t)))` for its point `t`
and coefficient `a₁` (`translatedY`), and `Θ = ∏ θ(μ_i z) ^ c i` (`thetaProd`).

If `3 e b i ≤ c i`, there is a vector `F` of `𝒮 D.twelveSpace`, the Heisenberg model of functions on
the adelic `12 × 1` matrices over `E`, such that
* the rescaled Taylor series `twelveTaylor F` of its theta function `Space.entireTheta F` is the
  product over twelve copies `b` of the variables of the series `∏ y(μ_i z) ^ e b i * Θ`;
* its values at the adelic vectors `finVec x = (0, α x)`, for `x` over the finite adeles `𝔸f E`, are
  integral at `ιₚ`;
* its theta function is fixed by the signed translations along `π_M 𝔞₀¹²` (`IsThetaFunction`). -/
lemma exists_integral_isThetaFunction_twelveTaylor_eq {P : Parameters} {p : ℕ} [Fact p.Prime]
    [PadicPlace p] (D : Data P) {J : Type} [Fintype J] {w : J → D.E} {c : J → ℕ}
    (hw : IsTightFrame w c D.M) {e : Fin 12 → J → ℕ}
    (he : ∀ (b : Fin 12) (i : J), e b i * 3 ≤ c i) : ∃ F : 𝒮 D.twelveSpace,
    (D.twelveTaylor F).map ιₚ = ∏ b : Fin 12, rename (copyEmbedding b)
      ((∏ i : J, (taylorVia ιₚ P.cmCurve.translatedY).subst
        (linearSeries (P.resolutionForms (p := p) D.towerExp w i)) ^ e b i) *
        P.cmCurve.thetaProd (P.resolutionForms D.towerExp w) c) ∧
    (∀ x : Fin 12 × Unit → 𝔸f D.E, ‖(ιₚ (F (finVec x)) : ℂ_[p])‖ ≤ 1) ∧
    IsThetaFunction (star (algebraMap P.K D.E D.piMBar) • idealLattice D.E (Fin 12 × Unit))
      (Space.entireTheta F) := by
  -- `y ^ e θ ^ c = (y θ ^ 3) ^ e θ ^ (c - 3 e)` is a monomial section of degree `c`
  have h_area : P.cmCurve.area = ‖(P.cmPeriod : ℂ)‖ ^ 2 / D.M * D.M * √P.d / 2 := by
    simp [area_eq_of_eq_scaledIdeal latticeModule_cmCurve, NeZero.ne D.M]
  obtain ⟨F, hF, hF_int, h_periods⟩ := exists_isResolutionProduct_of_isTightFrame D.twelveSpace
    D.piMBar (NeZero.ne D.M) D.piMBar_mul_conj hw (twelveMonomialDegrees c e)
    (fun x ↦ Nat.sub_add_cancel (he x.2.1 x.1)) cmPeriod_mem_cmCurve_lattice h_area
  refine ⟨F, ?_, hF_int p, h_periods⟩
  have h_scale : P.cmPeriod / conj ↑D.piMBar / P.areaScale *
      (conj ↑D.piMBar * P.jetScale D.towerExp) = P.periodFactor D.towerExp := by
    simp [jetScale, field]
  -- the form `μ_i` in the variables of copy `b`
  let copyForm : J × Fin 12 × Unit → D.Φ × Fin 12 × Unit → ℂ :=
    resolutionFormCoeff (P.periodFactor D.towerExp) w
  have h_taylor : D.twelveTaylor F = ∏ x : J × Fin 12 × Unit,
      (taylorAtZero (P.cmCurve.monomialSection (twelveMonomialDegrees c e x))).subst
        (linearSeries (copyForm x)) := by
    simpa [resolutionShift, h_scale] using hF.jetSeries_translate 0
      (conj ↑D.piMBar * P.jetScale D.towerExp)
  have h_monomial (x : J × Fin 12 × Unit) :
      taylorAtZero (P.cmCurve.monomialSection (twelveMonomialDegrees c e x)) =
      taylorAtZero P.cmCurve.translatedY ^ e x.2.1 x.1 * taylorAtZero P.cmCurve.θ ^ c x.1 := by
    simp (disch := fun_prop) [twelveMonomialDegrees, taylorAtZero_congr _ (monomialSection_eq _ _),
      Nat.sub_add_cancel (he x.2.1 x.1), mul_comm (taylorAtZero P.cmCurve.θ ^ c x.1)]
  have h_copy (f : ℂ → ℂ) (i : J) (b : Fin 12) :
      ((taylorAtZero f).subst (linearSeries (copyForm (i, b, ())))).map ιₚ =
        rename (copyEmbedding b)
          ((taylorVia ιₚ f).subst (linearSeries (P.resolutionForms (p := p) D.towerExp w i))) :=
    map_subst_linearSeries_copy f (fun τ ↦ P.periodFactor D.towerExp * conj (New.Φ τ (w i))) b
  have h_subst (x : J × Fin 12 × Unit) : PowerSeries.HasSubst (linearSeries (copyForm x)) :=
    .of_constantCoeff_zero (constantCoeff_linearSeries _)
  simp only [h_taylor, h_monomial, PowerSeries.subst_mul (h_subst _),
    PowerSeries.subst_pow (h_subst _), map_prod, map_mul, map_pow, prod_prod_type_right,
    Fintype.prod_unique, h_copy, thetaProd, prod_mul_distrib]

/-- For a complex linear form `L` on `𝒮 D.twelveSpace`, the norm of
`ιₚ (M ^ (12 f) * L F * vacElem (finVec y))` is at most `indicatorDatumNormMax D 𝔪 L`.
Here `y` is a finite adelic vector and `𝔪 = (π_M)`. The finite values of `F` must be integral,
and its theta function must be fixed by the signed translations along `π_M 𝔞₀¹²`. -/
lemma norm_le_norm_indicatorDatumMax {P : Parameters} {p : ℕ} [Fact p.Prime] [PadicPlace p]
    (D : Data P) {F : 𝒮 D.twelveSpace}
    (hF_int : ∀ x : Fin 12 × Unit → 𝔸f D.E, ‖(ιₚ (F (finVec x)) : ℂ_[p])‖ ≤ 1)
    (h_periods : IsThetaFunction
      (star (algebraMap P.K D.E D.piMBar) • idealLattice D.E (Fin 12 × Unit)) (Space.entireTheta F))
    {𝔪 : Modulus D.E} (h𝔪 : 𝔪.ideal = .span {D.piM}) (L : 𝒮 D.twelveSpace →ₗ[ℂ] ℂ)
    (y : Fin 12 × Unit → 𝔸f D.E) :
    ‖(ιₚ (D.M ^ (D.f * 12) * L F * D.twelveSpace.vacElem (finVec y)) : ℂ_[p])‖ ≤
      D.indicatorDatumNormMax 𝔪 L := by
  -- Fourier inversion writes `M ^ (12 f) F = ∑ i, c i • ϱ(u i) vac` with `π̄_M u i` in `𝔞₀¹²`,
  -- where `ϱ(u i)` is the translation by the finite part of the rational vector `u i`.
  set v : ℂ := D.twelveSpace.vacElem (finVec y)
  have h_integral : algebraMap D.E (𝔸f D.E) (algebraMap P.K D.E D.piMBar) ∈ Ô D.E :=
    coe_mem_Ô (algebraMap (NumberField.RingOfIntegers P.K) _ D.piMBar)
  have h_norm : algebraMap P.K D.E D.piMBar * star (algebraMap P.K D.E D.piMBar) = D.M :=
    (New.Φ 1).injective (by simpa using D.piMBar_mul_conj)
  obtain ⟨Y, _, u, hu_reps⟩ := exists_isRepresentativeSystem_inv_smul (n := Fin 12 × Unit)
    h_integral (NeZero.ne D.M) h_norm
  obtain ⟨Γ, _, γ, hγ⟩ := exists_isRepresentativeSystem_star_smul (n := Fin 12 × Unit)
    h_integral (NeZero.ne D.M) h_norm
  let c (i : Y) := D.twelveSpace.weilFourierCoefficient γ F (u i)
  have hu (i : Y) := (mem_inv_smul_idealLattice (ne_zero_of_mul_star_eq (NeZero.ne D.M) h_norm)).1
    (hu_reps.mem i)
  obtain ⟨h_average, h_inversion⟩ :=
    D.twelveSpace.weilFourierCoefficient_spec hu_reps hγ h_integral (NeZero.ne D.M) h_norm h_periods
  -- The values of `c i • vac`, among them `c i * v`, are integral with those of `F`.
  have hc (i : Y) : ‖(ιₚ (c i * v) : ℂ_[p])‖ ≤ 1 :=
    D.twelveSpace.norm_mul_vacElem_le_one_of_eq_sum hF_int (h_average i) y
  -- Use one section of reduction to evaluate the phases for every translate of the vacuum.
  obtain ⟨lift, h_lift⟩ := 𝔪.reduction_surjective.hasRightInverse
  have hu_int (i : Y) (k : Fin 12 × Unit) :
      algebraMap D.E (𝔸f D.E) (algebraMap P.K D.E D.piMBar) * finiteImage (u i) k ∈ Ô D.E := by
    simpa [finiteImage, mul_left_comm, Algebra.smul_def] using mem_idealLattice.1 (hu i) k
  let z (i : Y) := finVecModDatumPhase 𝔪 (finiteImage (u i)) h𝔪 (hu_int i) lift
  have hz (i : Y) : D.twelveSpace.ϱ (finVec (finiteImage (u i))) D.twelveSpace.vacElem =
      ∑ y₀ : Matrix (Fin 12) Unit 𝔪.ResidueRing,
        stdLattice.selfDualAddChar D.E (z i y₀) • D.indicatorDatum 𝔪 y₀ :=
    finVecModDatumPhase_spec _ _ h𝔪 (hu_int i) lift h_lift
  have h_sum : D.M ^ (D.f * 12) * L F * v = ∑ x : Y × Matrix (Fin 12) Unit 𝔪.ResidueRing,
      stdLattice.selfDualAddChar D.E (z x.1 x.2) * (c x.1 * v) * L (D.indicatorDatum 𝔪 x.2) :=
    calc D.M ^ (D.f * 12) * L F * v
        = L ((D.M : ℂ) ^ card (D.Φ × Fin 12 × Unit) • F) * v := by simp
      _ = ∑ i : Y, c i * (∑ y₀ : Matrix (Fin 12) Unit 𝔪.ResidueRing,
            stdLattice.selfDualAddChar D.E (z i y₀) * L (D.indicatorDatum 𝔪 y₀)) * v := by
        simp only [← h_inversion, hz, c, map_sum, map_smul, smul_eq_mul, Finset.sum_mul]
      _ = _ := by
        simp only [Finset.mul_sum, Finset.sum_mul, sum_prod_type]
        exact sum_congr rfl fun i _ ↦ sum_congr rfl fun y₀ _ ↦ by ring
  have h_nonneg : 0 ≤ D.indicatorDatumNormMax 𝔪 L :=
    (norm_nonneg _).trans (D.norm_le_indicatorDatumNormMax L (0 : Matrix (Fin 12) Unit 𝔪.ResidueRing))
  rw [h_sum, map_sum]
  refine norm_sum_le_of_forall_le_of_nonneg h_nonneg fun x _ ↦ ?_
  grw [map_mul, map_mul, norm_mul, norm_mul, norm_map_selfDualAddChar, hc, one_mul, one_mul,
    D.norm_le_indicatorDatumNormMax L x.2]

/-- Reduction to the curve. Let `D` be admissible data for the parameters `P`, with CM field
`E = D.E = P.E D.towerExp`, whose `f = D.f` infinite places form `D.Φ`; valuations are taken at
`ιₚ : ℂ → ℂ_[p]`. Let `w` be a tight frame of length `M = D.M` with linear forms `μ_i`
(`resolutionForms`) and multiplicities `c i ≥ 3 |l|`. Suppose `val₁₂(l) ≤ r` (`LeastValLE`): some
coefficient of degree `l` in some product over twelve copies of the variables of series `H Θ` has
valuation at most `r`, where `Θ = ∏ θ(μ_i z) ^ c i` and each `H` is an integral series in the
`y(μ_i z)`, for the functions `θ` and `y` of the elliptic curve `P.cmCurve`. Then for some class
`y₀` modulo `𝔪 = (π_M)`, `π_M = D.piM`, some coefficient of degree `l` of the rescaled Taylor series
(`twelveTaylor`) of the theta function of `indicatorDatum 𝔪 y₀`, times `vacuumScale ^ 12`, has
valuation at most `r + v(M ^ (12 f) c₀)`.

The vacuum is the Gaussian times the twisted indicator of the standard lattice, on the adelic
`12 × 1` matrices over `E` (`twelveSpace`); `indicatorDatum 𝔪 y₀` is the vacuum with its part at the
places dividing `𝔪` replaced by the indicator of `y₀`. The integral vacuum `intVacuum` is the vacuum
times `vacuumScale ^ 12`, a constant that makes its values integral, and `c₀` is its value at the
adelic vector `finVec y` with zero part at infinity. -/
lemma exists_le_norm_coeff_indicatorDatum {P : Parameters} {p : ℕ} [Fact p.Prime] [PadicPlace p]
    (D : Data P) {J : Type} [Fintype J] {w : J → D.E} {c : J → ℕ}
    (hw : IsTightFrame w c D.M) {l : D.Φ × Unit →₀ ℕ} (hc : ∀ i : J, l.degree * 3 ≤ c i) {r : ℝ}
    (h_val : P.cmCurve.LeastValLE (p := p) (P.resolutionForms D.towerExp w) c 12 l r)
    {𝔪 : Modulus D.E} (h𝔪 : 𝔪.ideal = .span {D.piM}) (y : Fin 12 × Unit → 𝔸f D.E) :
    ∃ (γ : D.Φ × Fin 12 × Unit →₀ ℕ) (y₀ : Matrix (Fin 12) Unit 𝔪.ResidueRing),
      (∀ σ : D.Φ, ∑ b : Fin 12, γ (σ, b, ()) = l (σ, ())) ∧
      p ^ (-r) * ‖(ιₚ (D.M ^ (D.f * 12) * intVacuum D.twelveSpace (finVec y)) : ℂ_[p])‖ ≤
        ‖(ιₚ (P.vacuumScale D.towerExp ^ 12 * coeff γ (D.twelveTaylor (D.indicatorDatum 𝔪 y₀))) :
          ℂ_[p])‖ := by
  -- Take twelve series `∏ y(μ_i z) ^ e b i * Θ` with `|e b| ≤ |l|` whose coefficients at exponents
  -- `α b` of sum `l` have a product of valuation at most `r`. Lift them to a vector and expand it.
  obtain ⟨α, e, rfl, he_deg, h_prod⟩ := h_val.exists_monomial
  have he (b : Fin 12) (i : J) : e b i * 3 ≤ c i := by grw [le_degree, he_deg, hc]
  obtain ⟨F, h_series, hF_int, h_periods⟩ :=
    D.exists_integral_isThetaFunction_twelveTaylor_eq (p := p) hw he
  let L := P.vacuumScale D.towerExp ^ 12 • coeff (copyExponent α) ∘ₗ D.twelveTaylor
  have h_indicator_bound := D.norm_le_norm_indicatorDatumMax hF_int h_periods h𝔪 L y
  obtain ⟨y₀, h_y₀⟩ := D.exists_norm_eq_indicatorDatumNormMax (𝔪 := 𝔪) L
  rw [h_y₀] at h_indicator_bound
  refine ⟨copyExponent α, y₀, by simp [copyExponent_apply], ?_⟩
  set a : ℂ := coeff (copyExponent α) (D.twelveTaylor F) with ha
  have h_coeff : p ^ (-r) ≤ ‖(ιₚ a : ℂ_[p])‖ := by
    rwa [ha, ← coeff_map, h_series, coeff_prod_rename_copyEmbedding, norm_prod]
  have h_vac : a * (D.M ^ (D.f * 12) * intVacuum D.twelveSpace (finVec y)) =
      D.M ^ (D.f * 12) * (P.vacuumScale D.towerExp ^ 12 * a) *
        D.twelveSpace.vacElem (finVec y) := by
    rw [intVacuum, Space.smul_apply, Fintype.card_prod, Fintype.card_fin, Fintype.card_unique]
    ring
  calc p ^ (-r) * ‖(ιₚ (D.M ^ (D.f * 12) * intVacuum D.twelveSpace (finVec y)) : ℂ_[p])‖
      ≤ ‖(ιₚ a : ℂ_[p])‖ *
        ‖(ιₚ (D.M ^ (D.f * 12) * intVacuum D.twelveSpace (finVec y)) : ℂ_[p])‖ := by gcongr
    _ = ‖(ιₚ (D.M ^ (D.f * 12) * (P.vacuumScale D.towerExp ^ 12 * a) *
          D.twelveSpace.vacElem (finVec y)) : ℂ_[p])‖ := by
      rw [← norm_mul, ← map_mul, h_vac]
    _ ≤ _ := h_indicator_bound

end Data

end New
