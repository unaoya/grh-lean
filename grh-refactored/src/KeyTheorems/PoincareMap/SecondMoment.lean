module

public import Foundations.LinearAlgebra.General.Groups.UnitaryRepresentations
public import KeyTheorems.PoincareMap.AmplitudeBlocks.Moments
public import KeyTheorems.PoincareMap.AmplitudeBlocks.FixerBounds
public import KeyTheorems.PoincareMap.AmplitudeBlocks.ClosedReductions
public import Foundations.LinearAlgebra.HilbertSchmidt
public import KeyTheorems.PoincareMap.DiscreteSeries.Bruhat.FloorBesselSubgroups

/-!
# The second moment of the Poincaré map

The amplitude block identities and the moment bounds control the squared
Hilbert–Schmidt norms of the translated operators.

## Relation to the literature

For the expansion of Petersson inner products of Poincaré series, see H. Petersson,
*Über die Entwicklungskoeffizienten der automorphen Formen*, Acta Math. 58 (1932).

Source: new. The second moment of the Poincaré map, shown for this proof.
-/

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section

open PoincareMap

namespace PoincareMap

open Matrix Complex Module InnerProductSpace EuclideanSpace Finset Fintype

attribute [local instance low] Fintype.ofFinite

variable {E : Type} [Field E] [CMType E] {𝔰 : Shape} {S : BesselSeriesData E 𝔰}

namespace BesselSeriesData

open PoincareMap.Filling MatrixAlgebra.Filling NumberFields.Filling UnitaryGroups.Filling

/-- The factor obtained by solving the inequality for the sum over the maximizing fixer.
Its open elements contribute at most `1 + 4 / b ^ 4` times the main term, while the non-open
elements contribute at most `b⁻⁴` times the sum over that fixer. -/
noncomputable def secondMomentFactor (b : ℝ) : ℝ :=
  (1 + 4 / b ^ 4) / (1 - (b ^ 4)⁻¹)

/-- The second moment when its singleton values have positive type and the identity controls the
scalar cosets. The remaining factor is the quotient from the open and non-open contributions. -/
theorem sum_secondMoment_le [S.HasLevelAndSizeBounds] {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [WeilData E] (h_bessel_bounds : S.HasBesselLocalBounds)
    (u : S.ResidueGL → V)
    (h_posType : ∀ a b : S.ResidueGL,
      ⟪u a, u b⟫_ℂ = (secondMoment (S.amplitudeSum .full Set.univ) {a⁻¹ * b} : ℝ))
    (h_scalar_bound : (S.M : ℝ) ^ Core.numInfPlaces E * Nat.card (S.reducedImage besselS) *
        secondMoment (S.amplitudeSum .full Set.univ) {1} ≤
      (S.b ^ (6 * 𝔰.k))⁻¹ ^ #(univ : Finset (S.chosenPlaces 0)) * S.mainSecondMoment / 2) :
    ∑ s : S.ResidueGL, secondMoment (S.amplitudeSum .full Set.univ) {s} ≤
      secondMomentFactor S.b * S.mainSecondMoment := by
  unfold secondMomentFactor
  classical
  -- Choose places and vectors maximizing `stabFactor ^ #places` times the sum over the fixer.
  -- Comparison with the empty set of places shows that it suffices to bound the sum for this
  -- choice.
  have hb : 1000 ≤ S.b := S.thousand_le_b
  have hden : 0 < 1 - (S.b ^ 4)⁻¹ :=
    sub_pos.mpr (inv_lt_one_of_one_lt₀ (one_lt_pow₀ (by linarith) (by norm_num)))
  have h_main_nonneg : 0 ≤ S.mainSecondMoment := mainSecondMoment_nonneg
  have h_one_le : 1 ≤ ((1 + 4 / S.b ^ 4) / (1 - (S.b ^ 4)⁻¹)) := by
    refine (le_div_iff₀ hden).2 ?_
    have h_inv : 0 ≤ (S.b ^ 4)⁻¹ := by positivity
    simp only [one_mul, div_eq_mul_inv]
    linarith
  let β (s : S.ResidueGL) : ℝ := secondMoment (S.amplitudeSum .full Set.univ) {s}
  have h_nonneg (s : S.ResidueGL) : 0 ≤ β s := secondMoment_nonneg
  set stabFactor : ℝ := S.b ^ (6 * 𝔰.k)
  let mass (places : Finset (S.chosenPlaces 0))
      (vectors : ∀ w : S.chosenPlaces 0, S.ResidueFrameVectorAtEitherPlace w) : ℝ :=
    ∑ s : S.ResidueGL with s ∈ S.frameVectorStabilizerAtPlaces places vectors, β s
  have : Nonempty (∀ w : S.chosenPlaces 0, S.ResidueFrameVectorAtEitherPlace w) := ⟨fun _ ↦ (true, ⟨1, one_ne_zero⟩)⟩
  obtain ⟨places, vectors, h_max⟩ : ∃ places vectors, ∀ places' vectors',
      stabFactor ^ #places' * mass places' vectors' ≤
        stabFactor ^ #places * mass places vectors := by
    simpa only [Prod.exists, Prod.forall, Function.uncurry_apply_pair] using Finite.exists_max
      (Function.uncurry fun places vectors ↦ stabFactor ^ #places * mass places vectors)
  suffices h_mass : mass places vectors ≤
      ((1 + 4 / S.b ^ 4) / (1 - (S.b ^ 4)⁻¹)) * (stabFactor⁻¹ ^ #places * S.mainSecondMoment) by
    calc _ = stabFactor ^ #(∅ : Finset (S.chosenPlaces 0)) * mass ∅ vectors := by
          simp [mass, β, mem_frameVectorStabilizerAtPlaces]
      _ ≤ stabFactor ^ #places * mass places vectors := h_max ∅ vectors
      _ ≤ stabFactor ^ #places *
          (((1 + 4 / S.b ^ 4) / (1 - (S.b ^ 4)⁻¹)) * (stabFactor⁻¹ ^ #places * S.mainSecondMoment)) := by gcongr
      _ = ((1 + 4 / S.b ^ 4) / (1 - (S.b ^ 4)⁻¹)) * S.mainSecondMoment := by
        rw [inv_pow]
        field
  obtain rfl | h_places := eq_or_ne places univ
  · calc _ = secondMoment (S.amplitudeSum .full Set.univ) (S.frameVectorStabilizerAtPlaces univ vectors) :=
          (secondMoment_eq_sum_secondMoment_singleton _
            (S.frameVectorStabilizerAtPlaces univ vectors : Set S.ResidueGL)).symm
      _ ≤ stabFactor⁻¹ ^ #univ * S.mainSecondMoment :=
          secondMoment_frameStabilizer_univ_le vectors
            ((sum_secondMoment_inScalarCoset_le (h_nonneg 1)
              (le_apply_one_of_inner_eq (β := β) h_posType)).trans h_scalar_bound)
      _ ≤ _ := le_mul_of_one_le_left (by positivity) h_one_le
  -- Take `w ∉ places`. Stabilizers of vectors at `w` are fixers for `insert w places`, so they are
  -- small by maximality.
  obtain ⟨w, hw⟩ : ∃ w : S.chosenPlaces 0, w ∉ places :=
    not_forall.1 (mt eq_univ_iff_forall.2 h_places)
  have mass_eq : mass places vectors = ∑ s : S.frameVectorStabilizerAtPlaces places vectors, β s.1 :=
    sum_subtype _ (by simp) β
  have h_stab (d : S.ResidueFrameVectorAtEitherPlace w) :
      ∑ s : S.frameVectorStabilizerAtPlaces places vectors with s.1 ∈ S.residueFrameVectorStabilizer w d, β s.1 ≤
        mass places vectors / stabFactor := by
    have h_le := h_max (insert w places) (Function.update vectors w d)
    rw [card_insert_of_notMem hw, pow_succ, mul_assoc, mul_le_mul_iff_right₀ (by positivity),
      ← le_div_iff₀' (by positivity)] at h_le
    rw [sum_subgroup_filter _ (· ∈ S.residueFrameVectorStabilizer w d)]
    simpa only [mass, mem_frameVectorStabilizerAtPlaces_insert hw] using h_le
  have h_other : ∑ s : S.frameVectorStabilizerAtPlaces places vectors with ¬S.HasNonzeroLeadingFrameMinorsAtSomePlace s.1, β s.1 ≤
      (S.b ^ 4)⁻¹ * mass places vectors := by
    rw [mass_eq] at h_stab ⊢
    exact sum_outsideOpenCell_le h_nonneg h_posType h_stab
  have h_open : ∑ s : S.frameVectorStabilizerAtPlaces places vectors with S.HasNonzeroLeadingFrameMinorsAtSomePlace s.1, β s.1 ≤
      (1 + 4 / S.b ^ 4) * (stabFactor⁻¹ ^ #places * S.mainSecondMoment) := by
    refine le_trans (le_of_eq ?_) (secondMoment_frameStabilizer_openCell_le h_bessel_bounds places vectors)
    rw [sum_subgroup_filter, secondMoment_eq_sum_secondMoment_singleton]
    congr!
  have h_split : mass places vectors ≤
      (1 + 4 / S.b ^ 4) * (stabFactor⁻¹ ^ #places * S.mainSecondMoment) + (S.b ^ 4)⁻¹ * mass places
        vectors := by
    grw [← h_open, ← h_other, sum_filter_add_sum_filter_not, mass_eq]
  rw [div_mul_eq_mul_div]
  exact (le_div_iff₀ hden).2 (by linarith only [h_split])

end BesselSeriesData

end PoincareMap

namespace PoincareMap.BesselSeriesData

open PoincareMap.Filling MatrixAlgebra.Filling NumberFields.Filling UnitaryGroups.Filling

section Moments

open Matrix Complex Module InnerProductSpace EuclideanSpace Finset Fintype

attribute [local instance low] Fintype.ofFinite

variable {E : Type} [Field E] [CMType E] {𝔰 : Shape} {S : BesselSeriesData E 𝔰} [ok : S.HasLevelAndSizeBounds]
  {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

variable [FiniteDimensional ℂ V] {ρ : Representation ℂ S.ResidueGL V}
  {P : EuclideanSpace ℂ (S.Classes × S.BesselCoord) →ₗ[ℂ] V}

omit ok in
/-- Let `S` be filling data (`BesselSeriesData`) for a unitary group `G` over the CM field `E`, and let
`Ḡ = S.ResidueGL` be the product of the general linear groups over the residue fields at the chosen
places above the two level primes `p₀`, `p₁`. The source is the Euclidean space with coordinates
`(c, i)`, where `c` is a class (a double coset of the definite unitary group `U(X₀)` for the level)
and `i` is a coordinate of the Bessel function `W` at the infinite places. Let `ρ` be a
representation of `Ḡ` on `V` and `P` a linear map from the source to `V`. Suppose
`HasAmplitudeBlocks`: the block `(c, c')` of `P_s = P* ρ(s) P` is the conjugate of
`A(c, s, c') / ν`, where `ν = S.unipotentCovolume > 0` and `A(c, s, c')` is the sum, over the
rational `γ` in `G` such that `h_c⁻¹ γ h_c'` is integral with reduction `s`, of an integral of
`W(y) ⊗ W(γ⁻¹ y)^*` against cutoffs (`h_c` represents the class `c`). Then the squared
Hilbert–Schmidt norm of `P_s` is `∑ ‖A(c, s, c')‖² / ν²` over pairs of classes, the second moment at
`s` of all terms (`.univ`) for the uncut function `W` (`.full`). -/
lemma HasAmplitudeBlocks.hilbertSchmidtNorm_sq_eq_secondMoment (hP : S.HasAmplitudeBlocks ρ P)
    (s : S.ResidueGL) :
    hilbertSchmidtNorm (P.adjoint ∘ₗ ρ s ∘ₗ P) ^ 2 =
      secondMoment (S.amplitudeSum .full .univ) {s} := by
  classical
  have h_entry (x y : S.Classes × S.BesselCoord) :
      ⟪(P.adjoint ∘ₗ ρ s ∘ₗ P) (.single y 1), .single x 1⟫_ℂ =
        S.amplitudeSum .full .univ x.1 s y.1 (x.2, y.2) / S.unipotentCovolume := by
    simpa [LinearMap.adjoint_inner_left] using hP s x y
  rw [hilbertSchmidtNorm_sq_eq_sum_entries (basisFun _ ℂ) (basisFun _ ℂ)]
  simp only [basisFun_apply, h_entry]
  simp [secondMoment, sum_filter, norm_sq_eq, sum_prod_type, sum_div, div_pow,
    sum_comm (α := S.Classes) (γ := S.BesselCoord)]

/-- Let `S` be admissible filling data (`BesselSeriesData`, `HasLevelAndSizeBounds`) for a unitary group `G` over the
CM field `E`, which contains a primitive `5040`-th root of unity, and let `Ḡ = S.ResidueGL` be the
product of the general linear groups over the residue fields at the chosen places above the two
level primes `p₀`, `p₁`. The source is the Euclidean space with coordinates `(c, i)`, where `c` is a
class (a double coset of the definite unitary group `U(X₀)` for the level) and `i` is a coordinate
of the Bessel function `W` at the infinite places. Let `ρ` be a representation of `Ḡ` on `V` and `P`
a linear map from the source to `V`. Suppose `HasAmplitudeBlocks`: the block `(c, c')` of
`P_s = P* ρ(s) P` is the conjugate of `A(c, s, c') / ν`, where `ν = S.unipotentCovolume > 0` and
`A(c, s, c')` is the sum, over the rational `γ` in `G` such that `h_c⁻¹ γ h_c'` is integral with
reduction `s`, of an integral of `W(y) ⊗ W(γ⁻¹ y)^*` against cutoffs (`h_c` represents the class
`c`). Then `‖P* P‖² ≤ (1 + 3 b⁻²⁰)² D_X` in Hilbert–Schmidt norm, where `D_X = S.sourceDim` is the dimension of
the source. -/
lemma HasAmplitudeBlocks.hilbertSchmidtNorm_adjoint_comp_sq_le [HasPrimitiveRoot5040 E]
    (hP : S.HasAmplitudeBlocks ρ P) :
    hilbertSchmidtNorm (P.adjoint ∘ₗ P) ^ 2 ≤ (1 + 3 * (S.b ^ 20)⁻¹) ^ 2 * S.sourceDim := by
  let one : End ℂ (EuclideanSpace ℂ (S.Classes × S.BesselCoord)) := 1
  have h_triangle : hilbertSchmidtNorm (P.adjoint ∘ₗ P) ≤ hilbertSchmidtNorm (P.adjoint ∘ₗ P - one)
    + hilbertSchmidtNorm one := by
    simpa [hilbertSchmidtNorm] using norm_add_le (hilbertSchmidtVector (P.adjoint ∘ₗ P - one))
      (hilbertSchmidtVector one)
  have h_error : hilbertSchmidtNorm (P.adjoint ∘ₗ P - one) ≤
      3 * (S.b ^ 20)⁻¹ * hilbertSchmidtNorm one := by
    have h_sq : hilbertSchmidtNorm (P.adjoint ∘ₗ P - one) ^ 2 ≤
        ((3 * (S.b ^ 20)⁻¹) * hilbertSchmidtNorm one) ^ 2 := by
      rw [mul_pow, hilbertSchmidtNorm_one_sq_eq_sourceDim]
      exact hP.hilbertSchmidtNorm_sub_one_sq_le
    exact (abs_le_of_sq_le_sq' h_sq
      (mul_nonneg (by positivity) (hilbertSchmidtNorm_nonneg _))).2
  calc hilbertSchmidtNorm (P.adjoint ∘ₗ P) ^ 2 ≤
      ((1 + 3 * (S.b ^ 20)⁻¹) * hilbertSchmidtNorm one) ^ 2 := by
        apply pow_le_pow_left₀ (hilbertSchmidtNorm_nonneg _) _ 2
        linarith
    _ = _ := by rw [mul_pow, hilbertSchmidtNorm_one_sq_eq_sourceDim]

/-- **Second moment.** Let `S` be admissible filling data (`BesselSeriesData`, `HasLevelAndSizeBounds`) for a unitary
group `G` over the CM field `E`, which carries Weil data (a primitive `5040`-th root of unity and a
splitting character, see `WeilData`), and let `Ḡ = S.ResidueGL` be the product of the general linear
groups over the residue fields at the chosen places above the two level primes `p₀`, `p₁`. The
source is the Euclidean space with coordinates `(c, i)`, where `c` is a class (a double coset of the
definite unitary group `U(X₀)` for the level) and `i` is a coordinate of the Bessel function `W` at
the infinite places. Let `ρ` be a unitary representation of `Ḡ` on `V` and `P` a linear map from the
source to `V`. Suppose `HasAmplitudeBlocks`: the block `(c, c')` of `P_s = P* ρ(s) P` is the
conjugate of `A(c, s, c') / ν`, where `ν = S.unipotentCovolume > 0` and `A(c, s, c')` is the sum,
over the rational `γ` in `G` such that `h_c⁻¹ γ h_c'` is integral with reduction `s`, of an integral
of `W(y) ⊗ W(γ⁻¹ y)^*` against cutoffs (`h_c` represents the class `c`). Then
`∑ ‖P_s‖² ≤ secondMomentFactor b · 𝒟_main` in Hilbert–Schmidt norm, the sum being over all `s` in `Ḡ`. Here
`b = S.b ≥ 1000` is the size parameter of `S`, and `𝒟_main = S.mainSecondMoment` is the square of
the dimension of the source divided by the product of `S.besselDegree` (the product of the degree
constants of the local Bessel systems) and `UnitaryGroups.mass` (the sum of `1 / #Aut` over the genus of the
standard lattice). -/
theorem HasAmplitudeBlocks.sum_hilbertSchmidtNorm_sq_le [WeilData E] (hP : S.HasAmplitudeBlocks ρ P)
    (h_bessel_bounds : S.HasBesselLocalBounds)
    (hρ : ρ.IsUnitary) :
    ∑ s : S.ResidueGL, hilbertSchmidtNorm (P.adjoint ∘ₗ ρ s ∘ₗ P) ^ 2 ≤
      secondMomentFactor S.b * S.mainSecondMoment := by
  -- The singleton values have positive type. The identity estimate bounds the scalar cosets.
  have h_gram (s t : S.ResidueGL) : ⟪hilbertSchmidtVector ((ρ s ∘ₗ P) ∘ₗ (ρ s ∘ₗ P).adjoint),
      hilbertSchmidtVector ((ρ t ∘ₗ P) ∘ₗ (ρ t ∘ₗ P).adjoint)⟫_ℂ =
        (secondMoment (S.amplitudeSum .full .univ) {s⁻¹ * t} : ℝ) := by
    rw [inner_hilbertSchmidtVector_translate hρ, hP.hilbertSchmidtNorm_sq_eq_secondMoment]
  have h_one : secondMoment (S.amplitudeSum .full .univ) {1} ≤
      (1 + 3 * (S.b ^ 20)⁻¹) ^ 2 * S.sourceDim := by
    rw [← hP.hilbertSchmidtNorm_sq_eq_secondMoment, map_one, End.one_eq_id (M := V),
      LinearMap.id_comp]
    exact hP.hilbertSchmidtNorm_adjoint_comp_sq_le
  have h_factor : (1 + 3 * (S.b ^ 20)⁻¹) ^ 2 ≤ 4 := by
    have h_pow : 3 ≤ S.b ^ 20 :=
      (show 3 ≤ S.b by linarith [S.thousand_le_b]).trans (le_self_pow₀ S.one_le_b (by decide))
    have h_small : 3 * (S.b ^ 20)⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv]
      exact (div_le_iff₀ (pow_pos S.b_pos _)).2 (by simpa using h_pow)
    calc
      _ ≤ (1 + 1 : ℝ) ^ 2 := by gcongr
      _ = _ := by norm_num
  have h_scalar_bound : (S.M : ℝ) ^ Core.numInfPlaces E * Nat.card (S.reducedImage besselS) *
        secondMoment (S.amplitudeSum .full Set.univ) {1} ≤
      (S.b ^ (6 * 𝔰.k))⁻¹ ^ #(univ : Finset (S.chosenPlaces 0)) * S.mainSecondMoment / 2 := by
    calc _ ≤ (S.M : ℝ) ^ Core.numInfPlaces E * Nat.card (S.reducedImage besselS) *
          ((1 + 3 * (S.b ^ 20)⁻¹) ^ 2 * S.sourceDim) := by gcongr
      _ = (1 + 3 * (S.b ^ 20)⁻¹) ^ 2 * S.M ^ Core.numInfPlaces E * S.identitySecondMoment := by
          rw [identitySecondMoment]
          ring
      _ ≤ 4 * S.M ^ Core.numInfPlaces E * S.identitySecondMoment := by
          gcongr
          exact identitySecondMoment_nonneg
      _ ≤ _ := by linarith [eight_mul_M_pow_mul_identitySecondMoment_le (S := S)]
  simpa [hP.hilbertSchmidtNorm_sq_eq_secondMoment] using
    sum_secondMoment_le h_bessel_bounds _ h_gram h_scalar_bound

end Moments

end PoincareMap.BesselSeriesData
