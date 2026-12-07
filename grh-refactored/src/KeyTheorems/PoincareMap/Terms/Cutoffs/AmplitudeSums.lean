module

public import KeyTheorems.PoincareMap.Terms.Cutoffs.BlockAmplitudeTransport
public import KeyTheorems.PoincareMap.RealPlace.Orthonormality
public import KeyTheorems.PoincareMap.DiscreteSeries.Bruhat.FloorBesselSubgroups

/-!
# The identity block of the amplitude sum

In the block with residue `1`, restrict to terms in the Bessel subgroup and use the full
Bessel functions. The matrix entry at coordinates `i, j` is
`S.unipotentCovolume` if the classes agree and `i = j`, and is zero otherwise.
The proof of `amplitudeSum_besselS_one_eq_ite` unfolds the class cutoff and uses
orthonormality at the infinite places.

## Relation to the literature

Source: new. The identity block of the amplitude sum of the Poincaré map estimate, shown for this
proof.
-/

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence MatrixAlgebra NumberFields ThetaFunction UnitaryGroups Weil

@[expose] public section

open PoincareMap

open NumberField MeasureTheory Measure Complex ENNReal Finset Fintype

namespace PoincareMap.BesselSeriesData

open PoincareMap.Filling MatrixAlgebra.Filling NumberFields.Filling UnitaryGroups.Filling

/-! ### The identity block -/

open scoped Classical in
/-- Let `E` contain a primitive 5040th root of unity and let `S` be admissible. Let `c`, `c'` be
classes, and let `i`, `j` be tuples of one coordinate index of the Bessel function at each infinite
place (`BesselCoord`). Sum, over the rational points `γ` of the Bessel subgroup `besselS` with h_c⁻¹
γ h_c' integral of reduction `1` (`termsOver`), the integrals
`∫ β_c(y) β_c'(γ⁻¹ y) W(y) ⊗ W(γ⁻¹ y)^* dy`, with `W` the full Bessel function and
`β_c = S.classCutoff c`. The `(i, j)` entry of this sum (`amplitudeSum`) is `S.unipotentCovolume`,
the covolume of `S.classUnipotent c` in the real unipotent group, if `c = c'` and `i = j`, and `0`
otherwise. -/
lemma amplitudeSum_besselS_one_eq_ite {E : Type} [Field E] [CMType E] {𝔰 : Shape} {S : BesselSeriesData E 𝔰}
    [S.HasLevelAndSizeBounds] [HasPrimitiveRoot5040 E] (c c' : S.Classes) (i j : S.BesselCoord) :
    S.amplitudeSum .full (S.ratMiddle E).besselS c 1 c' (i, j) =
      (if c = c' ∧ i = j then S.unipotentCovolume else 0 : ℝ) := by
  -- Only `γ ∈ S.classUnipotent c` with `c = c'` contribute
  -- (`eq_and_mem_classUnipotent_of_besselS`). By `hasSum_amplitudeSum_of_cutoff` the whole
  -- weight `classCutoff c` may be put on the one term `γ = 1`; unfolding over `besselU` at every
  -- place then leaves `unipotentCovolume` times the product of the local inner products on
  -- `𝖴 \ G₁`.
  obtain hne | rfl := ne_or_eq c c'
  · have : IsEmpty ↥(↑(S.ratMiddle E).besselS ∩ S.termsOver c 1 c') :=
      ⟨fun ⟨_, hγ, hγ_over⟩ ↦ hne (eq_and_mem_classUnipotent_of_besselS hγ hγ_over).1⟩
    simp [amplitudeSum, tsum_empty, hne]
  let φ (γ : S.G E) : (InfinitePlace E → 𝔰.G₁) → ℝ≥0∞ := if 1 = γ then S.classCutoff c else 0
  have φ_sum : ∀ γ ∈ ↑(S.ratMiddle E).besselS ∩ S.termsOver c 1 c,
      ∀ y : InfinitePlace E → 𝔰.G₁, ∑' u : S.classUnipotent c × S.classUnipotent c,
        φ (u.1 * γ * u.2⁻¹) (S.ratToInf u.1 * y) = 1 := by
    rintro γ ⟨hγ, hγ_over⟩ y
    lift γ to S.classUnipotent c using (eq_and_mem_classUnipotent_of_besselS hγ hγ_over).2
    simp only [φ]
    norm_cast
    rw [ENNReal.tsum_prod']
    simp only [ite_apply, ↓eq_mul_inv_iff_mul_eq, one_mul, Pi.zero_apply]
    refine (tsum_congr fun a ↦ ?_).trans (tsum_classCutoff_eq_one c y)
    rw [tsum_eq_single (a * γ)]
    · exact ite_eq_left rfl
    · intro b hb
      exact ite_eq_right hb
  have φ_meas (γ : S.G E) : Measurable (φ γ) := by measurability
  obtain ⟨hasSum, integrable, -⟩ :=
    hasSum_amplitudeSum_of_cutoff (side := .full) isStable_besselS c 1 c φ φ_sum φ_meas
  let F (v : InfinitePlace E) (y : 𝔰.G₁) : ℂ :=
    (S.besselSystem v).besselFn .full y (i v) * starRingEnd ℂ
      ((S.besselSystem v).besselFn .full y (j v))
  have ker_one (y : InfinitePlace E → 𝔰.G₁) :
      S.besselKernel .full 1 y (i, j) = ∏ v, F v (y v) := by
    simp [besselKernel, besselFn, F, prod_mul_distrib]
  -- The character by which `besselU` acts has modulus `1`, so it cancels in `F`.
  have F_mul (v : InfinitePlace E) (u : 𝔰.G₁) (hu : u ∈ besselU) (y : 𝔰.G₁) :
      F v (u * y) = F v y := by
    simp [F, ((S.besselSystem v).isCutPair.isBesselFunction _).map_unipotent_mul u hu, mul_conj',
      mul_mul_mul_comm _ _ (starRingEnd _ _)]
  have one_term : 1 ∈ ↑(S.ratMiddle E).besselS ∩ S.termsOver c 1 c :=
    ⟨besselS.one_mem, (S.classUnipotent c).one_mem.2⟩
  have others (γ : ↥(↑(S.ratMiddle E).besselS ∩ S.termsOver c 1 c)) (hγ : γ ≠ ⟨1, one_term⟩) :
      ∫ y, (φ γ.1 y).toReal • S.besselKernel .full γ y = 0 := by
    simp [φ, show 1 ≠ γ.1 from fun h ↦ hγ (Subtype.ext h.symm)]
  have h_int_prod : Integrable fun y : InfinitePlace E → 𝔰.G₁ ↦
      (S.classCutoff c y).toReal * ∏ v, F v (y v) := by
    simpa [φ, ker_one] using (integrable ⟨1, one_term⟩).eval_piLp (i, j)
  calc
    _ = ∫ y, (S.classCutoff c y).toReal * ∏ v, F v (y v) := by
      rw [hasSum.unique (hasSum_single ⟨1, one_term⟩ others),
        eval_integral_piLp (integrable ⟨1, one_term⟩).eval_piLp]
      simp [φ, ker_one]
    _ = ∫ x, S.unipotentCovolume * ∏ v, F v (x v) ∂.pi fun _ ↦ besselQuotMeasure := by
      rw [← (measurePreserving_pi_orbitMeasure 𝔰.besselHaar).integral_integral_comp h_int_prod]
      simp [Pi.mul_def, F_mul, integral_mul_const, integral_const_mul,
        integral_classCutoff_eq_unipotentCovolume]
    _ = S.unipotentCovolume * ∏ v, if i v = j v then 1 else 0 := by
      rw [integral_const_mul, integral_fintype_prod_eq_prod]
      exact congrArg _ (prod_congr rfl fun v _ ↦ (S.besselSystem v).orthonormal (i v) (j v))
    _ = _ := by simp [Fintype.prod_boole, funext_iff, apply_ite ofReal]

end PoincareMap.BesselSeriesData
