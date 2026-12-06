module

public import AutomorphicTheory.ThetaFunction.SpaceTheta.VacuumData

/-! # Galois conjugates of jets of theta translates -/

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule ThetaFunction UnitaryGroups Weil

@[expose] public section


noncomputable section

namespace ThetaFunction
end ThetaFunction
namespace CyclotomicTower.Parameters
open ThetaFunction

section ConjugateTranslates

open Real NeZero Space CMLattice Finset Submodule MvPowerSeries Fintype Set Notation Pointwise

/-- When the conjugate lattice has period area `|Ω|² √d / 2`, a number `u` satisfying the
Chowla–Selberg area equation at `σ` makes the squared norm of
`σ (vacuumRoot / u) / Ω * areaScale` equal to `(bigOmega P s)⁻¹`. -/
lemma norm_gal_vacuumRoot_div_period_mul_areaScale_sq (P : Parameters) (s : ℕ)
    {σ : Gal(ℂ/K P)} {Ω : ℂˣ} {u : ℂ}
    (h_area : (P.cmCurve.galConjugate σ).area = ‖Ω.val‖ ^ 2 * √P.d / 2)
    (h_unit_area : (P.cmCurve.galConjugate σ).area * ‖σ u‖ ^ 2 =
      π * rexp (chowlaSelbergConst P.d) * (2 * π / √P.d)) :
    ‖σ (P.vacuumRoot s / u) / Ω * P.areaScale‖ ^ 2 = (P.bigOmega s)⁻¹ := by
  -- Divide `‖σ vacuumRoot‖ ^ 2 * π = rootDiscr E / √d * π` by the formula of Chowla and Selberg.
  calc ‖σ (P.vacuumRoot s / u) / Ω * P.areaScale‖ ^ 2
    _ = ‖σ (P.vacuumRoot s)‖ ^ 2 * π /
          ((P.cmCurve.galConjugate σ).area * ‖σ u‖ ^ 2) := by
      simp [h_area, areaScale, pi_nonneg, field]
    _ = NumberField.rootDiscr (P.E s) / √P.d * π /
          (π * rexp (chowlaSelbergConst P.d) * (2 * π / √P.d)) := by
      rw [P.norm_gal_vacuumRoot s σ, h_unit_area]
    _ = (P.bigOmega s)⁻¹ := by
      rw [bigOmega]
      field [ne]

/-- Let `cmCurve` be the CM lattice `cmPeriod 𝓞_K` and `galConjugate σ` its conjugate by `σ`, with
`E = P.E s`, `K = K P` and `d = P.d`. If the period parallelogram of the conjugate lattice has the
area `|Ω|² √d / 2`, then the scale `σ periodFactor / Ω * areaScale` has the squared norm
`(bigOmega P s)⁻¹`. Here `bigOmega P s` is `exp (γ - Re L'/L(1, χ_K)) * 2π / rootDiscr E`, with `γ`
Euler's constant and `rootDiscr E` the root discriminant of `E`. Here `areaScale` is `√(2π / √d)`
and `periodFactor` is `vacuumRoot / chowlaSelbergUnit`. The denominator is the number chosen in the
formula of Chowla and Selberg for `cmCurve`. -/
lemma norm_gal_periodFactor_div_mul_areaScale_sq (P : Parameters) (s : ℕ) {σ : Gal(ℂ/K P)} {Ω : ℂˣ}
    (h_area : (P.cmCurve.galConjugate σ).area = ‖Ω.val‖ ^ 2 * √P.d / 2) :
    ‖σ (P.periodFactor s) / Ω * P.areaScale‖ ^ 2 = (P.bigOmega s)⁻¹ :=
  norm_gal_vacuumRoot_div_period_mul_areaScale_sq P s h_area (P.area_mul_norm_chowlaSelbergUnit_sq σ)

section FixedSpace

variable {P : Parameters} {s : ℕ} {n : Type} [Fintype n] {ε : n → ℤˣ} [DecidableEq n]

/-- Let `V` be a space and `F` a vector of `𝒮 V`. Suppose `c • vacElem`, with `c ≠ 0`, is a sum of
translates `finHeisenbergOp (a j) (ϱ(finVec b) F)`. Then the finite part `finitePart` (the span of
the vectors `finHeisenbergOp z vacElem`) is contained in the span of the translates `ϱ(finVec x) F`
over all finite adelic vectors `x`. -/
lemma finitePart_le_span_translates {V : Space (P.E s) n ε} {F : 𝒮 V} {c : ℂ} (hc_ne : c ≠ 0)
    {Γ : Type} [Fintype Γ] {a : Γ → n → 𝔸f (P.E s)} {b : n → 𝔸f (P.E s)}
    (hc : c • V.vacElem = ∑ j : Γ, V.finHeisenbergOp (a j) (V.ϱ (finVec b) F)) :
    V.finitePart ≤ span ℂ (Set.range fun x : n → 𝔸f (P.E s) ↦ V.ϱ (finVec x) F) := by
  rw [finitePart, span_le, range_subset_iff]
  intro z
  rw [(eq_inv_smul_iff₀ hc_ne).2 hc, map_smul, map_sum]
  refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun j _ ↦ ?_)
  simp only [finHeisenbergOp, _root_.smul_apply, map_smul, rho_finVec_rho_finVec,
    smul_smul]
  exact Submodule.smul_mem _ _ (subset_span (mem_range_self _))

/-- The series `zetaLinearSeries Ω c k j` is the linear form `Ω / q₁ / areaScale * c * ∑ w, conj (Φ
w ζᵏ) * z (w, j)` in the variables `z`, the sum being over the infinite places `w` of `E = P.E s`.
Here `ζ` is the root of unity that generates `E` over `K`, and `Φ w` is the complex embedding chosen
at `w`. An automorphism `σ` of `ℂ` over `K`, applied to the coefficients, takes this form for the
period `cmPeriod` and the scale `jetScale` to that for the period `Ω` and the scale
`σ periodFactor / Ω * areaScale`, up to the permutation `placePerm s σ` of the infinite places
induced by `σ`. Here `q₁` is the order of `ζ`, `areaScale = √(2π / √d)`,
`periodFactor = vacuumRoot / chowlaSelbergUnit` and
`jetScale = periodFactor * areaScale / cmPeriod`. -/
lemma map_zetaLinearSeries (σ : Gal(ℂ/K P)) (Ω : ℂˣ) (k : Fin (P.q₁ s)) (j : n) :
    (zetaLinearSeries P.cmPeriod (P.jetScale s) k j).map (σ : ℂ →+* ℂ) =
      (zetaLinearSeries Ω (σ (P.periodFactor s) / Ω * P.areaScale) k j).rename
        (Prod.map (placePerm s σ).symm id) := by
  -- The constant factors are `periodFactor / q₁` and its image under `σ`, and `σ` permutes the
  -- embeddings `Φ`.
  have h_left :
      P.cmPeriod.val / P.q₁ s / P.areaScale * P.jetScale s = P.periodFactor s / P.q₁ s := by
    simp [jetScale, field]
  have h_right : Ω.val / P.q₁ s / P.areaScale * (σ (P.periodFactor s) / Ω * P.areaScale) =
      σ (P.periodFactor s) / P.q₁ s := by simp [field]
  simp only [zetaLinearSeries, h_left, h_right, linearSeries, map_sum, smul_eq_C_mul, map_mul,
    map_C, map_X, rename_C, rename_X]
  exact Fintype.sum_equiv ((placePerm s σ).prodCongr 1) _ _ fun ⟨w, i⟩ ↦ by
    simp [← map_star_complex, apply_Phi_eq_Phi_placePerm, apply_ite σ, starRingEnd_apply]

/-- If `R x x'` holds for rational `x'` close enough to `β x`, a single rational multiplier
`a` preserves the translate by `β γ` and satisfies `R x (a * x)` for each frame coordinate
`x = zetaCoord s k (γ i)`. -/
lemma exists_rational_translate_eq_and_rel {V : Space (P.E s) n ε} {F : 𝒮 V}
    (hF_mem : F ∈ V.finitePart) {β : 𝔸f P.K} {R : P.K → P.K → Prop}
    (h_near : ∀ x : P.K, ∃ U ∈ nhds (β * algebraMap P.K (𝔸f P.K) x),
      ∀ x' : P.K, algebraMap P.K (𝔸f P.K) x' ∈ U → R x x') (γ : n → P.E s) :
    ∃ a : P.K, V.ϱ (finVec (finAdeleIncl P.K (P.E s) β • finiteImage γ)) F =
        V.ϱ (finVec (finiteImage (a • γ))) F ∧
      ∀ (k : Fin (P.q₁ s)) (i : n), R (P.zetaCoord s k (γ i)) (a * P.zetaCoord s k (γ i)) := by
  have h_lc : IsLocallyConstant
      fun β' : 𝔸f P.K ↦ V.ϱ (finVec (finAdeleIncl P.K (P.E s) β' • finiteImage γ)) F :=
    (isLocallyConstant_rho_finVec hF_mem).comp_continuous (by fun_prop)
  have h_coord : ∀ᶠ β' in nhds β, ∀ (k : Fin (P.q₁ s)) (i : n),
      ∀ x' : P.K, algebraMap P.K (𝔸f P.K) x' =
        β' * algebraMap P.K (𝔸f P.K) (P.zetaCoord s k (γ i)) →
        R (P.zetaCoord s k (γ i)) x' := by
    refine Filter.eventually_all.2 fun k ↦ Filter.eventually_all.2 fun i ↦ ?_
    obtain ⟨U, hU, h_rel⟩ := h_near (P.zetaCoord s k (γ i))
    filter_upwards [(continuous_mul_const _).continuousAt.preimage_mem_nhds hU] with β' hβ'
    intro x' hx'
    apply h_rel x'
    rw [hx']
    exact hβ'
  refine withNumberedIntegralBasis (E := P.K) fun _ basis ↦ ?_
  have h_nhds := (h_lc.eventually_eq β).and h_coord
  have h_product := (continuous_apply ()).continuousAt.preimage_mem_nhds (x := fun _ : Unit ↦ β) h_nhds
  let v := finAdeleVectorRepresentative basis (fun _ : Unit ↦ β) h_product
  have h_rep := finAdeleVectorRepresentative_spec basis (fun _ : Unit ↦ β) h_product
  obtain ⟨ha_translate, ha_coord⟩ := h_rep
  refine ⟨v (), ?_, fun k i ↦ ha_coord k i _ (map_mul _ _ _)⟩
  rw [← ha_translate, adeleMap_algebraMap, algebraMap_smul, ← map_smul, algebraMap_smul]

/-- Let `F` be a theta product for `cmCurve` with period `cmPeriod` and level `e`, and `F'` one for
the conjugate curve by `σ` with period `Ω` and level `e'`. The factors of a theta product at a
rational vector `γ` are the functions `zetaCoordThetaTranslate C Ω k (γ j)`, the twisted translates
of the theta function of `C` by `Ω` times the coordinate of `γ j` along `ζᵏ / q₁`. If `σ` takes the
Taylor series of the factors of `F` at `γ` to those of the factors of `F'` at `γ'`, then it takes
the jets of the translate of `F` by `γ` at the scale
`jetScale = periodFactor * areaScale / cmPeriod` to those of the translate of `F'` by `γ'` at the
scale `σ periodFactor / Ω * areaScale`, with the infinite places permuted by `σ`. -/
lemma IsThetaProduct.isJetConjugate_of_map_taylorAtZero_eq {V : Space (P.E s) n ε}
    {σ : Gal(ℂ/K P)} {Ω : ℂˣ} {e e' : ℕ+} {F F' : 𝒮 V}
    (hF : IsThetaProduct V P.cmCurve P.cmPeriod e F)
    (hF' : IsThetaProduct V (P.cmCurve.galConjugate σ) Ω e' F') {γ γ' : n → P.E s}
    (h_series : ∀ (k : Fin (P.q₁ s)) (j : n),
      MvPowerSeries.map (σ : ℂ →+* ℂ) (taylorAtZero
        (zetaCoordThetaTranslate P.cmCurve P.cmPeriod k (γ j))) =
        taylorAtZero (zetaCoordThetaTranslate (P.cmCurve.galConjugate σ) Ω k (γ' j))) :
    IsJetConjugate σ (placePerm s σ) (P.jetScale s) (σ (P.periodFactor s) / Ω * P.areaScale)
      (V.ϱ (finVec (finiteImage γ)) F) (V.ϱ (finVec (finiteImage γ')) F') := by
  -- Both series are products over the resolution of series in one variable composed with linear
  -- forms; compare factor by factor.
  simp only [IsJetConjugate, hF.jetSeries_translate, hF'.jetSeries_translate, map_prod, map_pow]
  refine prod_congr rfl fun k _ ↦ prod_congr rfl fun j _ ↦ congrArg (· ^ P.q₁ s) ?_
  have h_subst (Ω' : ℂˣ) (c : ℂ) : HasSubst fun _ : Unit ↦ zetaLinearSeries (s := s) Ω' c k j :=
    hasSubst_of_constantCoeff_zero fun _ ↦ by simp [zetaLinearSeries]
  rw [PowerSeries.subst, PowerSeries.subst, map_subst (h_subst _ _), h_series]
  -- The linear forms agree, up to the permutation of the places.
  simp only [map_zetaLinearSeries σ Ω k j, rename_eq_subst]
  rw [subst_comp_subst_apply (h_subst _ _) (hasSubst_of_constantCoeff_zero fun _ ↦ by simp)]

end FixedSpace

/-- The conjugate jet scale is `σ (P.periodFactor s) / Ω * P.areaScale` at the CM period `Ω`.
When the conjugate lattice has area `‖Ω.val‖ ^ 2 * √P.d / 2`, its squared norm is `(P.bigOmega s)⁻¹`
by `CyclotomicTower.Parameters.norm_gal_periodFactor_div_mul_areaScale_sq`. -/
noncomputable def conjugateJetScale (P : Parameters) (s : ℕ) (σ : Gal(ℂ/K P)) (Ω : ℂˣ) : ℂ :=
  σ (P.periodFactor s) / Ω * P.areaScale

/-- For fixed CM transport data at `σ`, the conjugate of the jets of the translate of `F` by
`x` is the jet series of the translate of the conjugate theta product by `β • x`, with `β`
included into the finite adeles of `P.E s`. The scales are `jetScale` and `conjugateJetScale`. -/
lemma IsThetaProduct.isJetConjugate_translates_of_taylorVia
    {P : Parameters} {s : ℕ} {n : Type} [Fintype n] [DecidableEq n]
    {ε : n → ℤˣ} {V : Space (P.E s) n ε}
    {σ : Gal(ℂ/K P)} {Ω : ℂˣ} {e e' : ℕ+} {F F' : 𝒮 V}
    (hF : IsThetaProduct V P.cmCurve P.cmPeriod e F)
    (hF' : IsThetaProduct V (P.cmCurve.galConjugate σ) Ω e' F') {β : 𝔸f P.K}
    (h_taylor : ∀ x : P.K, ∃ U ∈ nhds (β * algebraMap P.K (𝔸f P.K) x),
      ∀ x' : P.K, algebraMap P.K (𝔸f P.K) x' ∈ U →
        taylorVia σ (P.cmCurve.twistedTranslate 1 (x * P.cmPeriod) P.cmCurve.θ) =
          taylorAtZero ((P.cmCurve.galConjugate σ).twistedTranslate 1 (x' * Ω)
            (P.cmCurve.galConjugate σ).θ))
    (x : n → 𝔸f (P.E s)) :
    IsJetConjugate σ (placePerm s σ) (P.jetScale s) (P.conjugateJetScale s σ Ω)
      (V.ϱ (finVec x) F) (V.ϱ (finVec (finAdeleIncl P.K (P.E s) β • x)) F') := by
  let B : 𝔸f (P.E s) := finAdeleIncl P.K (P.E s) β
  let t := P.conjugateJetScale s σ Ω
  -- Both sides are locally constant in `y` and the rational points are dense, so let `y` be a
  -- rational point `γ`.
  have h_lc : IsLocallyConstant
      fun y : n → 𝔸f (P.E s) ↦ (V.ϱ (finVec y) F, V.ϱ (finVec (B • y)) F') :=
    (isLocallyConstant_rho_finVec hF.mem_finitePart).prodMk
      ((isLocallyConstant_rho_finVec hF'.mem_finitePart).comp_continuous (by fun_prop))
  refine denseRange_finiteImage.induction_on x
    ⟨h_lc {f | ¬IsJetConjugate σ (placePerm s σ) (P.jetScale s) t f.1 f.2}⟩ fun γ ↦ ?_
  obtain ⟨a, h_rational, h_coord⟩ :=
    exists_rational_translate_eq_and_rel hF'.mem_finitePart h_taylor γ
  rw [h_rational]
  refine hF.isJetConjugate_of_map_taylorAtZero_eq hF' fun k j ↦ ?_
  rw [zetaCoordThetaTranslate, zetaCoordThetaTranslate, Pi.smul_apply, zetaCoord_smul]
  exact h_coord k j

/-- For each automorphism `σ` of `ℂ` over `K` there is a finite adele `B σ` of `E` such that every
standard space `V` has a vector `F` of the finite part with `θ F = 1`, whose translates
`ϱ(finVec x) F` span the finite part, and, for each `σ`, a vector `F'` of the finite part and a
scale `t` with `|t|² = 1 / bigOmega` such that `σ` takes the jets of the translate of `F` by `x`, at
the scale `jetScale`, to those of the translate of `F'` by `B σ • x` at the scale `t`, with the
infinite places permuted by `σ`. Here `θ` is the theta functional of `V`, `finVec x` is the adelic
vector with finite part a fixed multiple of `x` and archimedean part zero, and `jetScale` and
`bigOmega` are the scale and the period constant attached to `P` and `s`. -/
lemma exists_isJetConjugate_translates (P : Parameters) (s : ℕ) :
    ∃ B : Gal(ℂ/K P) → 𝔸f (P.E s),
    ∀ {n : Type} [Fintype n] [DecidableEq n] {ε : n → ℤˣ} (V : Space (P.E s) n ε) [V.IsStd],
      ∃ F ∈ V.finitePart, V.θ F = 1 ∧
        V.finitePart ≤ span ℂ (Set.range fun x : n → 𝔸f (P.E s) ↦ V.ϱ (finVec x) F) ∧
        ∀ σ : Gal(ℂ/K P), ∃ t : ℂ, ∃ F' ∈ V.finitePart, ‖t‖ ^ 2 = (P.bigOmega s)⁻¹ ∧
          ∀ x : n → 𝔸f (P.E s), IsJetConjugate σ (placePerm s σ) (P.jetScale s) t
            (V.ϱ (finVec x) F) (V.ϱ (finVec (B σ • x)) F') := by
  -- Complex multiplication gives, for each `σ`, a number `Ω σ` with a multiple `Ω σ * e` in the
  -- conjugate lattice and an adele `β σ`: for `x'` in a neighbourhood `U σ x` of `β σ * x`, `σ`
  -- maps the Taylor series of `θ` translated by `x cmPeriod` to that of its conjugate translated by
  -- `x' * Ω σ`. The vectors `F`, `F'` are the theta products for the two lattices.
  let C (σ : Gal(ℂ/K P)) : CMLattice P.d := P.cmCurve.galConjugate σ
  choose 𝔠 γ β h_data using fun σ : Gal(ℂ/K P) ↦
    P.cmCurve.exists_complexMultiplicationData σ latticeModule_cmCurve
  let Ω (σ : Gal(ℂ/K P)) : ℂˣ := (C σ).squareIdealPeriod (𝔠 σ) (γ σ)
  have h_area (σ : Gal(ℂ/K P)) : (C σ).area = ‖(Ω σ).val‖ ^ 2 * √P.d / 2 :=
    (h_data σ).area_eq
  have h_multiple (σ : Gal(ℂ/K P)) : ∃ e : ℕ+, (Ω σ).val * e ∈ (C σ).latticeModule :=
    (h_data σ).exists_mul_mem_latticeModule
  refine ⟨fun σ ↦ finAdeleIncl P.K (P.E s) (β σ), fun {n _ _ ε} V _ ↦ ?_⟩
  obtain ⟨F, hF, c, hc_ne, Γ, _, a, b, -, hc⟩ :=
    exists_isThetaProduct_cmCurve_and_vacuumExpansion V
  refine ⟨F, hF.mem_finitePart, hF.theta_eq_one, finitePart_le_span_translates hc_ne hc, fun σ ↦ ?_⟩
  obtain ⟨e, he⟩ := h_multiple σ
  obtain ⟨F', hF'⟩ : ∃ F' : 𝒮 V, IsThetaProduct V (C σ) (Ω σ) e F' :=
    exists_isThetaProduct V he (h_area σ)
  exact ⟨P.conjugateJetScale s σ (Ω σ), F', hF'.mem_finitePart,
    P.norm_gal_periodFactor_div_mul_areaScale_sq s (h_area σ),
    hF.isJetConjugate_translates_of_taylorVia hF' (h_data σ).taylorVia_twistedTranslate_theta⟩

end ConjugateTranslates

end CyclotomicTower.Parameters
namespace ThetaFunction
end ThetaFunction

end
