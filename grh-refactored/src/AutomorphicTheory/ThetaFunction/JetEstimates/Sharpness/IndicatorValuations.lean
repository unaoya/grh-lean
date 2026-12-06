module

public import AutomorphicTheory.ThetaFunction.IntegralVacuum
public import AutomorphicTheory.Weil.DualPair.LevelModulus
public import AutomorphicTheory.ThetaFunction.JetEstimates.Sharpness.ResolutionForms
public import AutomorphicTheory.ThetaFunction.JetEstimates.Sharpness.PowerSeriesCopies
public import AutomorphicTheory.ThetaFunction.Weil.ThetaExpansions.FourierInversion

/-!
# Taylor coefficients of indicator data

Fourier inversion expresses a vector from a tight frame in translates of the vacuum, then in
indicator data at the given modulus. The maximum over residue classes bounds the coefficient,
and a class attaining that maximum supplies the coefficient in the sharpness argument.
-/

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule ThetaFunction UnitaryGroups Weil Weil

@[expose] public section


open Finset MvPowerSeries ComplexConjugate Real IsUltrametricDist Fintype Nat Finsupp

namespace ThetaFunction

open CMLattice Parameters QuadField Pointwise NumberField

/-- The standard hom space of twelve vectors over the CM field. -/
noncomputable abbrev V₁₂ (P : Parameters) (s : ℕ) :=
  (stdSpace (P.E s) Unit).hom (stdSpace (P.E s) (Fin 12))

/-- The jet series on the twelve-copy space with scale `conj piBar * P.jetScale s`. -/
noncomputable abbrev twelveTaylorAt {P : Parameters} (s : ℕ) (piBar : 𝓞 P.K) :
    𝒮 (V₁₂ P s) →ₗ[ℂ] MvPowerSeries (P.Φ s × Fin 12 × Unit) ℂ :=
  (V₁₂ P s).jetSeries (conj (piBar : ℂ) * P.jetScale s)

/-- The vacuum with its finite part at the modulus replaced by one residue indicator. -/
noncomputable abbrev indicatorDatumAt {P : Parameters} {s : ℕ} (𝔪 : Modulus (P.E s))
    (y₀ : Matrix (Fin 12) Unit 𝔪.ResidueRing) : 𝒮 (V₁₂ P s) :=
  modDatum (stdSpace (P.E s) Unit) (stdSpace (P.E s) (Fin 12)) 𝔪 (Pi.single y₀ 1) Fock.vacVector

/-- The maximum of `‖ιₚ (L (indicatorDatumAt 𝔪 y₀))‖` as `y₀` varies over all residue classes. -/
noncomputable def indicatorDatumNormMax {P : Parameters} {p : ℕ} [Fact p.Prime] [PadicPlace p]
    {s : ℕ} (𝔪 : Modulus (P.E s)) (L : 𝒮 (V₁₂ P s) →ₗ[ℂ] ℂ) : ℝ :=
  (univ : Finset (Matrix (Fin 12) Unit 𝔪.ResidueRing)).sup' univ_nonempty fun y₀ ↦
    ‖(ιₚ (L (indicatorDatumAt 𝔪 y₀)) : ℂ_[p])‖

lemma norm_le_indicatorDatumNormMax {P : Parameters} {p : ℕ} [Fact p.Prime] [PadicPlace p]
    {s : ℕ} {𝔪 : Modulus (P.E s)} (L : 𝒮 (V₁₂ P s) →ₗ[ℂ] ℂ)
    (y₀ : Matrix (Fin 12) Unit 𝔪.ResidueRing) :
    ‖(ιₚ (L (indicatorDatumAt 𝔪 y₀)) : ℂ_[p])‖ ≤ indicatorDatumNormMax 𝔪 L := by
  unfold indicatorDatumNormMax
  exact Finset.le_sup' (fun y ↦ ‖(ιₚ (L (indicatorDatumAt 𝔪 y)) : ℂ_[p])‖) (mem_univ y₀)

/-- The maximum `indicatorDatumNormMax` is attained at a residue class. -/
lemma exists_norm_eq_indicatorDatumNormMax {P : Parameters} {p : ℕ} [Fact p.Prime] [PadicPlace p]
    {s : ℕ} {𝔪 : Modulus (P.E s)} (L : 𝒮 (V₁₂ P s) →ₗ[ℂ] ℂ) :
    ∃ y₀ : Matrix (Fin 12) Unit 𝔪.ResidueRing,
      indicatorDatumNormMax 𝔪 L = ‖(ιₚ (L (indicatorDatumAt 𝔪 y₀)) : ℂ_[p])‖ := by
  obtain ⟨y₀, -, hy₀⟩ := Finset.exists_mem_eq_sup' (s := univ) univ_nonempty
    (fun y₀ ↦ ‖(ιₚ (L (indicatorDatumAt 𝔪 y₀)) : ℂ_[p])‖)
  exact ⟨y₀, hy₀⟩

/-- In copy `b` at frame index `i`, the exponent triple is
`(c i - 3 * e b i, 0, e b i)`, giving the monomial section `θ^(c - 3e) (y θ^3)^e`. -/
def twelveMonomialDegrees {J : Type} (c : J → ℕ) (e : Fin 12 → J → ℕ)
    (x : J × Fin 12 × Unit) : ℕ × ℕ × ℕ :=
  (c x.1 - e x.2.1 x.1 * 3, 0, e x.2.1 x.1)

/-- The twelve-copy Taylor series of some `F`, read at `ιₚ`, is the product of the
`thetaProd` in each copy times the translated `Y` series at its frame forms to the
prescribed powers. The values of `F` at `finVec x` have norm at most one at `ιₚ`.
Its theta function transforms for the lattice `star (algebraMap P.K (P.E s) piBar) • idealLattice`. -/
lemma exists_integral_isThetaFunction_twelveTaylor_eq {P : Parameters} {p : ℕ} [Fact p.Prime]
    [PadicPlace p] {s M : ℕ} {piBar : 𝓞 P.K} (hlevel : IsSharpnessLevel P s M piBar)
    {J : Type} [Fintype J] {w : J → (P.E s)} {c : J → ℕ}
    (hw : IsTightFrame w c M) {e : Fin 12 → J → ℕ}
    (he : ∀ (b : Fin 12) (i : J), e b i * 3 ≤ c i) : ∃ F : 𝒮 (V₁₂ P s),
    ((twelveTaylorAt s piBar) F).map ιₚ = ∏ b : Fin 12, rename (copyEmbedding b)
      ((∏ i : J, (taylorVia ιₚ P.cmCurve.translatedY).subst
        (linearSeries (P.resolutionForms (p := p) s w i)) ^ e b i) *
        P.cmCurve.thetaProd (P.resolutionForms s w) c) ∧
    (∀ x : Fin 12 × Unit → 𝔸f (P.E s), ‖(ιₚ (F (finVec x)) : ℂ_[p])‖ ≤ 1) ∧
    IsThetaFunction (star (algebraMap P.K (P.E s) piBar) • idealLattice (P.E s) (Fin 12 × Unit))
      (Space.entireTheta F) := by
  -- `y ^ e θ ^ c = (y θ ^ 3) ^ e θ ^ (c - 3 e)` is a monomial section of degree `c`
  have h_area : P.cmCurve.area = ‖(P.cmPeriod : ℂ)‖ ^ 2 / M * M * √P.d / 2 := by
    simp [area_eq_of_eq_scaledIdeal latticeModule_cmCurve, hlevel.2.1]
  obtain ⟨F, hF, hF_int, h_periods⟩ := exists_isResolutionProduct_of_isTightFrame (V₁₂ P s)
    piBar hlevel.2.1 hlevel.mul_conj hw (twelveMonomialDegrees c e)
    (fun x ↦ Nat.sub_add_cancel (he x.2.1 x.1)) cmPeriod_mem_cmCurve_lattice h_area
  refine ⟨F, ?_, hF_int p, h_periods⟩
  have h_scale : P.cmPeriod / conj ↑piBar / P.areaScale *
      (conj ↑piBar * P.jetScale s) = P.periodFactor s := by
    have h_conj : conj (piBar : ℂ) ≠ 0 := (map_ne_zero _).2 hlevel.coe_ne_zero
    simp [jetScale, field]
  -- the form `μ_i` in the variables of copy `b`
  let copyForm : J × Fin 12 × Unit → P.Φ s × Fin 12 × Unit → ℂ :=
    resolutionFormCoeff (P.periodFactor s) w
  have h_taylor : (twelveTaylorAt s piBar) F = ∏ x : J × Fin 12 × Unit,
      (taylorAtZero (P.cmCurve.monomialSection (twelveMonomialDegrees c e x))).subst
        (linearSeries (copyForm x)) := by
    simpa [resolutionShift, h_scale] using hF.jetSeries_translate 0
      (conj ↑piBar * P.jetScale s)
  have h_monomial (x : J × Fin 12 × Unit) :
      taylorAtZero (P.cmCurve.monomialSection (twelveMonomialDegrees c e x)) =
      taylorAtZero P.cmCurve.translatedY ^ e x.2.1 x.1 * taylorAtZero P.cmCurve.θ ^ c x.1 := by
    simp (disch := fun_prop) [twelveMonomialDegrees, taylorAtZero_congr _ (monomialSection_eq _ _),
      Nat.sub_add_cancel (he x.2.1 x.1), mul_comm (taylorAtZero P.cmCurve.θ ^ c x.1)]
  have h_copy (f : ℂ → ℂ) (i : J) (b : Fin 12) :
      ((taylorAtZero f).subst (linearSeries (copyForm (i, b, ())))).map ιₚ =
        rename (copyEmbedding b)
          ((taylorVia ιₚ f).subst (linearSeries (P.resolutionForms (p := p) s w i))) :=
    AdmissibleData.map_subst_linearSeries_copy f (fun τ ↦ P.periodFactor s * conj (NumberFields.Φ τ (w i))) b
  have h_subst (x : J × Fin 12 × Unit) : PowerSeries.HasSubst (linearSeries (copyForm x)) :=
    .of_constantCoeff_zero (constantCoeff_linearSeries _)
  simp only [h_taylor, h_monomial, PowerSeries.subst_mul (h_subst _),
    PowerSeries.subst_pow (h_subst _), map_prod, map_mul, map_pow, prod_prod_type_right,
    Fintype.prod_unique, h_copy, thetaProd, prod_mul_distrib]

/-- Fourier inversion bounds the `p`-adic norm of `L F` times the vacuum value and
`M ^ (12 * card (P.Φ s))` by the maximum norm of `L` on the residue indicators at `𝔪`. -/
lemma norm_le_norm_indicatorDatumMax {P : Parameters} {p : ℕ} [Fact p.Prime] [PadicPlace p]
    {s M : ℕ} {piBar : 𝓞 P.K} (hlevel : IsSharpnessLevel P s M piBar)
    {F : 𝒮 (V₁₂ P s)}
    (hF_int : ∀ x : Fin 12 × Unit → 𝔸f (P.E s), ‖(ιₚ (F (finVec x)) : ℂ_[p])‖ ≤ 1)
    (h_periods : IsThetaFunction
      (star (algebraMap P.K (P.E s) piBar) • idealLattice (P.E s) (Fin 12 × Unit)) (Space.entireTheta F))
    {𝔪 : Modulus (P.E s)} (h𝔪 : 𝔪.ideal = .span {star (algebraMap (𝓞 P.K) (𝓞 (P.E s)) piBar)}) (L : 𝒮 (V₁₂ P s) →ₗ[ℂ] ℂ)
    (y : Fin 12 × Unit → 𝔸f (P.E s)) :
    ‖(ιₚ (M ^ (card (P.Φ s) * 12) * L F * (V₁₂ P s).vacElem (finVec y)) : ℂ_[p])‖ ≤
      indicatorDatumNormMax 𝔪 L := by
  -- Fourier inversion writes `M ^ (12 f) F = ∑ i, c i • ϱ(u i) vac` with `piBar_M u i` in `𝔞₀¹²`,
  -- where `ϱ(u i)` is the translation by the finite part of the rational vector `u i`.
  set v : ℂ := (V₁₂ P s).vacElem (finVec y)
  have h_integral : algebraMap (P.E s) (𝔸f (P.E s)) (algebraMap P.K (P.E s) piBar) ∈ Ô (P.E s) :=
    coe_mem_Ô (algebraMap (NumberField.RingOfIntegers P.K) _ piBar)
  have h_norm : algebraMap P.K (P.E s) piBar * star (algebraMap P.K (P.E s) piBar) = M :=
    (NumberFields.Φ (1 : P.Φ s)).injective (by simpa using hlevel.mul_conj)
  obtain ⟨Y, _, u, hu_reps⟩ := exists_isRepresentativeSystem_inv_smul (n := Fin 12 × Unit)
    h_integral hlevel.2.1 h_norm
  obtain ⟨Γ, _, γ, hγ⟩ := exists_isRepresentativeSystem_star_smul (n := Fin 12 × Unit)
    h_integral hlevel.2.1 h_norm
  let c (i : Y) := (V₁₂ P s).weilFourierCoefficient γ F (u i)
  have hu (i : Y) := (mem_inv_smul_idealLattice (ne_zero_of_mul_star_eq hlevel.2.1 h_norm)).1
    (hu_reps.mem i)
  obtain ⟨h_average, h_inversion⟩ :=
    (V₁₂ P s).weilFourierCoefficient_spec hu_reps hγ h_integral hlevel.2.1 h_norm h_periods
  -- The values of `c i • vac`, among them `c i * v`, are integral with those of `F`.
  have hc (i : Y) : ‖(ιₚ (c i * v) : ℂ_[p])‖ ≤ 1 :=
    (V₁₂ P s).norm_mul_vacElem_le_one_of_eq_sum hF_int (h_average i) y
  -- Use one section of reduction to evaluate the phases for every translate of the vacuum.
  obtain ⟨lift, h_lift⟩ := 𝔪.reduction_surjective.hasRightInverse
  have hu_int (i : Y) (k : Fin 12 × Unit) :
      algebraMap (P.E s) (𝔸f (P.E s)) (algebraMap P.K (P.E s) piBar) * finiteImage (u i) k ∈ Ô (P.E s) := by
    simpa [finiteImage, mul_left_comm, Algebra.smul_def] using mem_idealLattice.1 (hu i) k
  let z (i : Y) := finVecModDatumPhase 𝔪 (finiteImage (u i)) h𝔪 (hu_int i) lift
  have hz (i : Y) : (V₁₂ P s).ϱ (finVec (finiteImage (u i))) (V₁₂ P s).vacElem =
      ∑ y₀ : Matrix (Fin 12) Unit 𝔪.ResidueRing,
        stdLattice.selfDualAddChar (P.E s) (z i y₀) • indicatorDatumAt 𝔪 y₀ :=
    finVecModDatumPhase_spec _ _ h𝔪 (hu_int i) lift h_lift
  have h_sum : M ^ (card (P.Φ s) * 12) * L F * v = ∑ x : Y × Matrix (Fin 12) Unit 𝔪.ResidueRing,
      stdLattice.selfDualAddChar (P.E s) (z x.1 x.2) * (c x.1 * v) * L (indicatorDatumAt 𝔪 x.2) :=
    calc M ^ (card (P.Φ s) * 12) * L F * v
        = L ((M : ℂ) ^ card (P.Φ s × Fin 12 × Unit) • F) * v := by simp
      _ = ∑ i : Y, c i * (∑ y₀ : Matrix (Fin 12) Unit 𝔪.ResidueRing,
            stdLattice.selfDualAddChar (P.E s) (z i y₀) * L (indicatorDatumAt 𝔪 y₀)) * v := by
        simp only [← h_inversion, hz, c, map_sum, map_smul, smul_eq_mul, Finset.sum_mul]
      _ = _ := by
        simp only [Finset.mul_sum, Finset.sum_mul, sum_prod_type]
        exact sum_congr rfl fun i _ ↦ sum_congr rfl fun y₀ _ ↦ by ring
  have h_nonneg : 0 ≤ indicatorDatumNormMax 𝔪 L :=
    (norm_nonneg _).trans (norm_le_indicatorDatumNormMax L (0 : Matrix (Fin 12) Unit 𝔪.ResidueRing))
  rw [h_sum, map_sum]
  refine norm_sum_le_of_forall_le_of_nonneg h_nonneg fun x _ ↦ ?_
  grw [map_mul, map_mul, norm_mul, norm_mul, norm_map_selfDualAddChar, hc, one_mul, one_mul,
    norm_le_indicatorDatumNormMax L x.2]

/-- From a twelve-copy valuation bound `r` at degree `l`, obtain a residue-indicator jet
coefficient with degrees summing to `l` across copies at each place. Its norm after scaling by
`P.vacuumScale s ^ 12` is at least `p ^ (-r)` times the norm of the integral vacuum value
multiplied by `M ^ (12 * card (P.Φ s))`. All norms are taken at `ιₚ`. -/
lemma exists_le_norm_coeff_indicatorDatum {P : Parameters} {p : ℕ} [Fact p.Prime] [PadicPlace p]
    {s M : ℕ} {piBar : 𝓞 P.K} (hlevel : IsSharpnessLevel P s M piBar)
    {J : Type} [Fintype J] {w : J → (P.E s)} {c : J → ℕ}
    (hw : IsTightFrame w c M) {l : P.Φ s × Unit →₀ ℕ} (hc : ∀ i : J, l.degree * 3 ≤ c i) {r : ℝ}
    (h_val : P.cmCurve.LeastValLE (p := p) (P.resolutionForms s w) c 12 l r)
    {𝔪 : Modulus (P.E s)} (h𝔪 : 𝔪.ideal = .span {star (algebraMap (𝓞 P.K) (𝓞 (P.E s)) piBar)}) (y : Fin 12 × Unit → 𝔸f (P.E s)) :
    ∃ (γ : P.Φ s × Fin 12 × Unit →₀ ℕ) (y₀ : Matrix (Fin 12) Unit 𝔪.ResidueRing),
      (∀ σ : P.Φ s, ∑ b : Fin 12, γ (σ, b, ()) = l (σ, ())) ∧
      p ^ (-r) * ‖(ιₚ (M ^ (card (P.Φ s) * 12) * intVacuum (V₁₂ P s) (finVec y)) : ℂ_[p])‖ ≤
        ‖(ιₚ (P.vacuumScale s ^ 12 * coeff γ (twelveTaylorAt s piBar (indicatorDatumAt 𝔪 y₀))) :
          ℂ_[p])‖ := by
  -- Take twelve series `∏ y(μ_i z) ^ e b i * Θ` with `|e b| ≤ |l|` whose coefficients at exponents
  -- `α b` of sum `l` have a product of valuation at most `r`. Lift them to a vector and expand it.
  obtain ⟨α, e, rfl, he_deg, h_prod⟩ := h_val.exists_monomial
  have he (b : Fin 12) (i : J) : e b i * 3 ≤ c i := by grw [le_degree, he_deg, hc]
  obtain ⟨F, h_series, hF_int, h_periods⟩ :=
    exists_integral_isThetaFunction_twelveTaylor_eq hlevel (p := p) hw he
  let L := P.vacuumScale s ^ 12 • coeff (copyExponent α) ∘ₗ twelveTaylorAt s piBar
  have h_indicator_bound := norm_le_norm_indicatorDatumMax hlevel hF_int h_periods h𝔪 L y
  obtain ⟨y₀, h_y₀⟩ := exists_norm_eq_indicatorDatumNormMax (𝔪 := 𝔪) L
  rw [h_y₀] at h_indicator_bound
  refine ⟨copyExponent α, y₀, by simp [copyExponent_apply], ?_⟩
  set a : ℂ := coeff (copyExponent α) ((twelveTaylorAt s piBar) F) with ha
  have h_coeff : p ^ (-r) ≤ ‖(ιₚ a : ℂ_[p])‖ := by
    rwa [ha, ← coeff_map, h_series, coeff_prod_rename_copyEmbedding, norm_prod]
  have h_vac : a * (M ^ (card (P.Φ s) * 12) * intVacuum (V₁₂ P s) (finVec y)) =
      M ^ (card (P.Φ s) * 12) * (P.vacuumScale s ^ 12 * a) *
        (V₁₂ P s).vacElem (finVec y) := by
    rw [intVacuum, Space.smul_apply, Fintype.card_prod, Fintype.card_fin, Fintype.card_unique (α := Unit)]
    ring
  calc p ^ (-r) * ‖(ιₚ (M ^ (card (P.Φ s) * 12) * intVacuum (V₁₂ P s) (finVec y)) : ℂ_[p])‖
      ≤ ‖(ιₚ a : ℂ_[p])‖ *
        ‖(ιₚ (M ^ (card (P.Φ s) * 12) * intVacuum (V₁₂ P s) (finVec y)) : ℂ_[p])‖ := by gcongr
    _ = ‖(ιₚ (M ^ (card (P.Φ s) * 12) * (P.vacuumScale s ^ 12 * a) *
          (V₁₂ P s).vacElem (finVec y)) : ℂ_[p])‖ := by
      rw [← norm_mul, ← map_mul, h_vac]
    _ ≤ _ := h_indicator_bound


end ThetaFunction
