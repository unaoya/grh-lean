module

public import Foundations.LinearAlgebra.General.Groups.UnitaryRepresentations
public import KeyTheorems.PoincareMap.AmplitudeBlocks.BesselTrace

/-!
# Near isometry after projection to good types

A bound on the missing share of types at each level prime controls the
loss of squared norm after both central projections.

## Relation to the literature

Source: new. Near isometry of the Poincaré map after projection to good types, shown for this proof.
-/

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields SchurModule ThetaFunction UnitaryGroups Weil

@[expose] public section

open PoincareMap

namespace PoincareMap.BesselSeriesData

open PoincareMap.Filling MatrixAlgebra.Filling NumberFields.Filling UnitaryGroups.Filling

section GoodForm

open Matrix Complex Module InnerProductSpace EuclideanSpace Finset Fintype

attribute [local instance low] Fintype.ofFinite

variable {E : Type} [Field E] [CMType E] {𝔰 : Shape} {S : BesselSeriesData E 𝔰} [ok : S.HasLevelAndSizeBounds]
  {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
  {ρ : Representation ℂ S.ResidueGL V} {P : EuclideanSpace ℂ (S.Classes × S.BesselCoord) →ₗ[ℂ] V}

open scoped Classical in
/-- **One prime.** Let `S` be admissible filling data (`BesselSeriesData`, `HasLevelAndSizeBounds`) for a unitary
group `G` over the CM field `E`, which carries Weil data (a primitive `5040`-th root of unity and a
splitting character, see `WeilData`), and let `Ḡ = S.ResidueGL` be the product of the general linear
groups over the residue fields at the chosen places above the two level primes `p₀`, `p₁`. The
source is the Euclidean space with coordinates `(c, i)`, where `c` is a class (a double coset of the
definite unitary group `U(X₀)` for the level) and `i` is a coordinate of the Bessel function `W` at
the infinite places. Let `ρ` be a unitary representation of `Ḡ` on `V` and `P` a linear map from the
source to `V`. Suppose `HasAmplitudeBlocks`: the block `(c, c')` of `P_s = P* ρ(s) P` is the
conjugate of `A(c, s, c') / ν`, where `ν = S.unipotentCovolume > 0` and `A(c, s, c')` is the sum,
over the rational `γ` in `G` such that `h_c⁻¹ γ h_c'` is integral with reduction `s`, of an integral
of `W(y) ⊗ W(γ⁻¹ y)^*` against cutoffs (`h_c` represents the class `c`). Let `x` be a central
idempotent (an idempotent whose coefficients form a class function; it is then self-adjoint) of the
group algebra of the factor of `Ḡ` above `p_i`, made of matrices indexed by the basis
`𝔰.BesselIndex` of the hermitian space, with `Re x(1) ≤ b⁻⁸ / 2`, where `b = S.b ≥ 1000` is the size
parameter of `S`. Then `‖x P‖² ≤ (b⁻⁴ + 3 b⁻²⁰) D_X` in Hilbert–Schmidt norm. Here `x` acts on
`V` through `ρ` and `D_X = S.sourceDim` is the dimension of the source. -/
lemma HasAmplitudeBlocks.hilbertSchmidtNorm_asAlgebraHom_comp_sq_le [WeilData E]
    (hP : S.HasAmplitudeBlocks ρ P)
    (hρ : ρ.IsUnitary) (i : Fin 2)
    {x : MonoidAlgebra ℂ (∀ w : S.chosenPlaces i, GL 𝔰.BesselIndex (ResField w.val))}
    (hx : IsCentralProj x) (hx_small : (x.coeff 1).re ≤ (S.b ^ 8)⁻¹ / 2) :
    hilbertSchmidtNorm
        (Representation.asAlgebraHom (ρ.comp (MonoidHom.mulSingle
          (fun j : Fin 2 ↦ ∀ w : S.chosenPlaces j, GL 𝔰.BesselIndex (ResField w.val)) i)) x ∘ₗ
          P) ^ 2 ≤
      ((S.b ^ 4)⁻¹ + 3 * (S.b ^ 20)⁻¹) * S.sourceDim := by
  set e : End ℂ V := Representation.asAlgebraHom (ρ.comp (.mulSingle _ i)) x with he_def
  have he : e.IsSymmetricProjection :=
    hx.isSymmetricProjection (ρ := ρ.comp (.mulSingle _ i)) fun _ ↦ hρ _
  set P' : End ℂ (EuclideanSpace ℂ (S.Classes × S.BesselCoord)) := ∑ t, x.coeff t •
    (P.adjoint ∘ₗ ρ (Pi.mulSingle i t) ∘ₗ P - S.besselTranslate (Pi.mulSingle i t)) with hP'
  -- `‖x P‖² = tr (P* x P) = tr r_ψ(x) + tr P'_x`, with `r_ψ(x) = ∑ x(t) r_ψ(t)`, `P'_x = P'`.
  have h_trace : hilbertSchmidtNorm (e ∘ₗ P) ^ 2 =
      (∑ t, x.coeff t * LinearMap.trace ℂ _ (S.besselTranslate (Pi.mulSingle i t))).re +
        (LinearMap.trace ℂ _ P').re := by
    have h_proj : (e ∘ₗ P).adjoint ∘ₗ e ∘ₗ P = P.adjoint ∘ₗ e ∘ₗ P := by
      rw [LinearMap.adjoint_comp, he.isSymmetric.adjoint_eq, LinearMap.comp_assoc,
        ← LinearMap.comp_assoc P e e, ← End.mul_eq_comp, he.isIdempotentElem.eq]
    have h_sum : P.adjoint ∘ₗ e ∘ₗ P =
        ∑ t, x.coeff t • (P.adjoint ∘ₗ ρ (Pi.mulSingle i t) ∘ₗ P) := by
      ext1 v
      simp [he_def, asAlgebraHom_eq_sum]
    rw [← ofReal_re (_ ^ 2), hilbertSchmidtNorm_sq_eq_trace, h_proj, h_sum, ← add_re, hP']
    simp [mul_sub]
  have h_bessel :
      (∑ t, x.coeff t * LinearMap.trace ℂ _ (S.besselTranslate (Pi.mulSingle i t))).re ≤
        (S.b ^ 4)⁻¹ * S.sourceDim :=
    S.re_sum_coeff_mul_trace_besselTranslate_le hx hx_small
  -- `|tr P'_x| ≤ ‖1‖ ‖P'_x‖`
  have h_rest : (LinearMap.trace ℂ _ P').re ≤ 3 * (S.b ^ 20)⁻¹ * S.sourceDim := by
    have h_inner : LinearMap.trace ℂ _ P' = ⟪hilbertSchmidtVector 1,
      hilbertSchmidtVector P'⟫_ℂ := by
      rw [inner_hilbertSchmidtVector, End.one_eq_id, LinearMap.adjoint_id, LinearMap.id_comp]
    rw [h_inner]
    refine (re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
    suffices h_sq : (‖hilbertSchmidtVector
      (1 : End ℂ (EuclideanSpace ℂ (S.Classes × S.BesselCoord)))‖ *
        ‖hilbertSchmidtVector P'‖) ^ 2 ≤ (3 * (S.b ^ 20)⁻¹ * S.sourceDim) ^ 2 from
      (abs_le_of_sq_le_sq' h_sq (by positivity)).2
    calc
      _ = S.sourceDim * hilbertSchmidtNorm P' ^ 2 := by
        rw [mul_pow, ← hilbertSchmidtNorm_one_sq_eq_sourceDim, hilbertSchmidtNorm,
          hilbertSchmidtNorm]
      _ ≤ S.sourceDim * ((3 * (S.b ^ 20)⁻¹) ^ 2 * S.sourceDim) := by
        grw [hP.hilbertSchmidtNorm_sum_smul_sub_besselTranslate_sq_le hρ i hx]
      _ = (3 * (S.b ^ 20)⁻¹ * S.sourceDim) ^ 2 := by ring
  linarith

variable {g : ∀ i : Fin 2,
  MonoidAlgebra ℂ (∀ w : S.chosenPlaces i, GL 𝔰.BesselIndex (ResField w.val))}

omit ok [FiniteDimensional ℂ V] in
/-- The source has dimension `D_X = S.sourceDim`. -/
lemma finrank_source_eq_sourceDim :
    (finrank ℂ (EuclideanSpace ℂ (S.Classes × S.BesselCoord)) : ℝ) = S.sourceDim := by
  simp [sourceDim]

/-- **Both primes.** Let `S` be admissible filling data (`BesselSeriesData`, `HasLevelAndSizeBounds`) for a unitary
group `G` over the CM field `E`, which carries Weil data (a primitive `5040`-th root of unity and a
splitting character, see `WeilData`), and let `Ḡ = S.ResidueGL` be the product of the general linear
groups over the residue fields at the chosen places above the two level primes `p₀`, `p₁`. The
source is the Euclidean space with coordinates `(c, i)`, where `c` is a class (a double coset of the
definite unitary group `U(X₀)` for the level) and `i` is a coordinate of the Bessel function `W` at
the infinite places. Let `ρ` be a unitary representation of `Ḡ` on `V` and `P` a linear map from the
source to `V`. Suppose `HasAmplitudeBlocks`: the block `(c, c')` of `P_s = P* ρ(s) P` is the
conjugate of `A(c, s, c') / ν`, where `ν = S.unipotentCovolume > 0` and `A(c, s, c')` is the sum,
over the rational `γ` in `G` such that `h_c⁻¹ γ h_c'` is integral with reduction `s`, of an integral
of `W(y) ⊗ W(γ⁻¹ y)^*` against cutoffs (`h_c` represents the class `c`). Let `g_i` be a central
idempotent (an idempotent whose coefficients form a class function; it is then self-adjoint) of the
group algebra of the factor of `Ḡ` above `p_i`, such that the coefficient of `1 - g_i` at `1` has
real part at most `b⁻⁸ / 2`, where `b = S.b ≥ 1000` is the size parameter of `S`. Let
`e₀ = piTensorElem g` be the tensor product `g₀ ⊗ g₁` in `ℂ[Ḡ]`, acting on `V` through `ρ`. Then
`‖(1 - e₀) P‖² ≤ 2 (b⁻⁴ + 3 b⁻²⁰) D_X` in Hilbert–Schmidt norm, where `D_X = S.sourceDim` is the
dimension of the source. -/
theorem HasAmplitudeBlocks.hilbertSchmidtNorm_one_sub_piTensorElem_comp_sq_le [WeilData E]
    (hP : S.HasAmplitudeBlocks ρ P) (hρ : ρ.IsUnitary)
    (hg : ∀ i : Fin 2, IsCentralProj (g i))
    (hg_small : ∀ i : Fin 2, ((1 - g i).coeff 1).re ≤ (S.b ^ 8)⁻¹ / 2) :
    hilbertSchmidtNorm ((1 - ρ.asAlgebraHom (piTensorElem g)) ∘ₗ P) ^ 2 ≤
      2 * ((S.b ^ 4)⁻¹ + 3 * (S.b ^ 20)⁻¹) * S.sourceDim := by
  let e (i : Fin 2) : End ℂ V := Representation.asAlgebraHom (ρ.comp (.mulSingle _ i)) (g i)
  have h_factor : ρ.asAlgebraHom (piTensorElem g) = e 0 * e 1 := by
    have h_split : g = Pi.mulSingle 0 (g 0) * Pi.mulSingle 1 (g 1) := by
      ext i : 1
      fin_cases i <;> simp
    rw [h_split, map_mul, map_mul, asAlgebraHom_piTensorElem_mulSingle,
      asAlgebraHom_piTensorElem_mulSingle]
  have h_proj : (e 0).IsSymmetricProjection :=
    (hg 0).isSymmetricProjection (ρ := ρ.comp (.mulSingle _ 0)) fun _ ↦ hρ _
  have h_prime (i : Fin 2) : hilbertSchmidtNorm ((1 - e i) ∘ₗ P) ^ 2 ≤ ((S.b ^ 4)⁻¹ + 3 * (S.b ^ 20)⁻¹) *
    S.sourceDim := by
    simpa [e] using hP.hilbertSchmidtNorm_asAlgebraHom_comp_sq_le hρ i (hg i).one_sub (hg_small i)
  rw [h_factor]
  calc hilbertSchmidtNorm ((1 - e 0 * e 1) ∘ₗ P) ^ 2
      ≤ hilbertSchmidtNorm ((1 - e 0) ∘ₗ P) ^ 2 + hilbertSchmidtNorm ((1 - e 1) ∘ₗ P) ^ 2 :=
        hilbertSchmidtNorm_one_sub_mul_comp_sq_le h_proj (e 1) P
    _ ≤ 2 * ((S.b ^ 4)⁻¹ + 3 * (S.b ^ 20)⁻¹) * S.sourceDim := by linarith [h_prime 0, h_prime 1]

/-- The sum of the error of `P* P` from the identity and the squared mass discarded by the
projection, each measured relative to the source dimension. -/
noncomputable def nearIsometryError (b : ℝ) : ℝ :=
  3 * (b ^ 20)⁻¹ + 2 * ((b ^ 4)⁻¹ + 3 * (b ^ 20)⁻¹)

/-- The inverse fourth power is bounded by the error of the projected map. -/
lemma inv_pow_four_le_nearIsometryError (b : ℝ) (hb : 0 < b) :
    (b ^ 4)⁻¹ ≤ nearIsometryError b := by
  have h_four : 0 ≤ (b ^ 4)⁻¹ := inv_nonneg.mpr (pow_nonneg hb.le _)
  have h_twenty : 0 ≤ (b ^ 20)⁻¹ := inv_nonneg.mpr (pow_nonneg hb.le _)
  unfold nearIsometryError
  linarith

/-- For the large size parameter, the unrounded error is bounded by the former coarse estimate. -/
lemma nearIsometryError_le (b : ℝ) (hb : 1000 ≤ b) :
    nearIsometryError b ≤ (b ^ 6)⁻¹ + 4 * (b ^ 4)⁻¹ := by
  have h_pos : 0 < b := by linarith
  have h_one : 1 ≤ b := by linarith
  have h_pow : 3 ≤ b ^ 14 :=
    (show 3 ≤ b by linarith).trans (le_self_pow₀ h_one (by norm_num))
  have h_remainder : 3 * (b ^ 20)⁻¹ ≤ (b ^ 6)⁻¹ := by
    rw [← div_eq_mul_inv]
    apply (div_le_iff₀ (by positivity : 0 < b ^ 20)).2
    rw [show b ^ 20 = b ^ 6 * b ^ 14 by rw [← pow_add]]
    rw [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ h_pos.ne'), one_mul]
    exact h_pow
  have h_other : (b ^ 6)⁻¹ ≤ (b ^ 4)⁻¹ :=
    (inv_le_inv₀ (pow_pos h_pos _) (pow_pos h_pos _)).2
      (pow_le_pow_right₀ h_one (by decide))
  unfold nearIsometryError
  linarith

/-- **Good forms.** Let `S` be admissible filling data (`BesselSeriesData`, `HasLevelAndSizeBounds`) for a unitary
group `G` over the CM field `E`, which carries Weil data (a primitive `5040`-th root of unity and a
splitting character, see `WeilData`), and let `Ḡ = S.ResidueGL` be the product of the general linear
groups over the residue fields at the chosen places above the two level primes `p₀`, `p₁`. The
source is the Euclidean space with coordinates `(c, i)`, where `c` is a class (a double coset of the
definite unitary group `U(X₀)` for the level) and `i` is a coordinate of the Bessel function `W` at
the infinite places. Let `ρ` be a unitary representation of `Ḡ` on `V` and `P` a linear map from the
source to `V`. Suppose `HasAmplitudeBlocks`: the block `(c, c')` of `P_s = P* ρ(s) P` is the
conjugate of `A(c, s, c') / ν`, where `ν = S.unipotentCovolume > 0` and `A(c, s, c')` is the sum,
over the rational `γ` in `G` such that `h_c⁻¹ γ h_c'` is integral with reduction `s`, of an integral
of `W(y) ⊗ W(γ⁻¹ y)^*` against cutoffs (`h_c` represents the class `c`). Let `g_i` be a central
idempotent (an idempotent whose coefficients form a class function; it is then self-adjoint) of the
group algebra of the factor of `Ḡ` above `p_i`, such that the coefficient of `1 - g_i` at `1` has
real part at most `b⁻⁸ / 2`, where `b = S.b ≥ 1000` is the size parameter of `S`. Let
`e₀ = piTensorElem g` be the tensor product `g₀ ⊗ g₁` in `ℂ[Ḡ]`, acting on `V` through `ρ`. Then
`e₀ P` is almost an isometry from below in mean square (`IsNearIsometry`) with error `3 b⁻²⁰ + 2 (b⁻⁴ + 3 b⁻²⁰)`:
`‖e₀ P pr_U‖² ≥ dim U - (3 b⁻²⁰ + 2 (b⁻⁴ + 3 b⁻²⁰)) D_X` in Hilbert–Schmidt norm for every
subspace `U` of the source, where `pr_U` is the orthogonal projection onto `U` and `D_X` is the dimension of the source. -/
theorem HasAmplitudeBlocks.isNearIsometry_piTensorElem_comp [WeilData E]
    (hP : S.HasAmplitudeBlocks ρ P)
    (hρ : ρ.IsUnitary)
    (hg : ∀ i : Fin 2, IsCentralProj (g i))
    (hg_small : ∀ i : Fin 2, ((1 - g i).coeff 1).re ≤ (S.b ^ 8)⁻¹ / 2) :
    IsNearIsometry (ρ.asAlgebraHom (piTensorElem g) ∘ₗ P) (nearIsometryError S.b) := by
  have h_isom : IsNearIsometry P (3 * (S.b ^ 20)⁻¹) := by
    refine isNearIsometry_of_hilbertSchmidtNorm_le (by positivity) ?_
    rw [finrank_source_eq_sourceDim]
    exact hP.hilbertSchmidtNorm_sub_one_sq_le
  have h_bad : hilbertSchmidtNorm ((1 - ρ.asAlgebraHom (piTensorElem g)) ∘ₗ P) ^ 2 ≤
      2 * ((S.b ^ 4)⁻¹ + 3 * (S.b ^ 20)⁻¹) * finrank ℂ (EuclideanSpace ℂ (S.Classes × S.BesselCoord)) := by
    rw [finrank_source_eq_sourceDim]
    exact hP.hilbertSchmidtNorm_one_sub_piTensorElem_comp_sq_le hρ hg hg_small
  have h_proj : (ρ.asAlgebraHom (piTensorElem g)).IsSymmetricProjection :=
    (IsCentralProj.piTensorElem hg).isSymmetricProjection hρ
  exact h_isom.proj_comp h_proj h_bad

end GoodForm

end PoincareMap.BesselSeriesData
