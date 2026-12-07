module

public import NumberTheory.NumberFields.Adelic.FiniteAdeles.FiniteAdeleTopology
public import Representations.UnitaryGroups.Adelic.Reduction.LatticeTransference
public import Representations.UnitaryGroups.Adelic.Reduction.FirstMinimumBounds
public import Representations.UnitaryGroups.Adelic.Reduction.FirstMinimumShortBases

/-!
# Effective approximation in the adeles

The different ideal and the covering radius of the integral lattice give an explicit
bound for approximation by a principal adele at each infinite place.
-/

open Analysis ClassField Existence MatrixAlgebra NumberFields UnitaryGroups

@[expose] public section

noncomputable section

/-!
## Effective approximation of adeles by elements of E

`UnitaryGroups.exists_principal_near_of_mem_differentIdeal`: every adele of the CM field `E` differs from an
element of `E` by an adele that is integral at the finite places and of explicitly bounded size at
the infinite ones. The bound comes from the covering radius of the dual of the lattice `𝓞 E`.
-/

section RationalNear

open NumberField UnitaryGroups.Space

/-- Let `d ≠ 0` lie in the different of the CM field `E`, and let `f = Core.numInfPlaces E` be the
number of infinite places. For every adele `(z, y)` there is `a` in `E` such that `y - a` lies
in the ring `Ô E` of integral finite adeles and `‖z w - Φ w a‖ ≤ (2 * f) ^ 2 * ‖Φ w d‖` at all
infinite places `w`, where `Φ w` is the chosen complex embedding at `w`. -/
lemma UnitaryGroups.exists_principal_near_of_mem_differentIdeal {E : Type} [Field E] [CMType E] {d : 𝓞 E}
    (hd : d ≠ 0) (hd_diff : d ∈ differentIdeal ℤ (𝓞 E)) (z : InfinitePlace E → ℂ) (y : 𝔸f E) :
    ∃ a : E,
      y - algebraMap E (𝔸f E) a ∈ Ô E ∧
      ∀ w : InfinitePlace E, ‖z w - Φ w a‖ ≤ (2 * Core.numInfPlaces E) ^ 2 * ‖Φ w d‖ := by
  obtain ⟨b, hr⟩ := exists_finAdeleResidueNumerator y
  let r := finAdeleResidueOfNumerator y b
  change y - algebraMap E (𝔸f E) r ∈ Ô E at hr
  -- Approximate `u = (z - r) / d` by `2 a / d` with `a` in the lattice of `stdSpace E Unit`, that
  -- is, an integer of `E`; then `r + 2 a` is close to `z`.
  let u : EuclideanSpace ℂ (InfinitePlace E × Unit) := .toLp 2 fun (w, _) ↦ (z w - Φ w r) / Φ w d
  obtain ⟨a, h_a⟩ := (stdSpace E Unit).exists_archApproximation hd hd_diff u
  obtain ⟨ha, h_near⟩ := h_a
  refine ⟨r + 2 * a (), ?_, fun w ↦ ?_⟩
  · rw [map_add, ← sub_sub]
    exact sub_mem hr (by simpa [vecAtPoint] using nsmul_mem ha 2 ())
  · -- This lattice has minimum at least `1`; read the bound at `w` and multiply by `‖Φ w d‖`.
    have h_min : 1 ≤ (stdSpace E Unit).firstMinimum := one_le_firstMinimum fun _ _ ↦ rfl
    grw [← h_min, ← PiLp.norm_apply_le _ (w, ())] at h_near
    have h_w : ‖(z w - Φ w r) / Φ w d - Φ w (2 / d * a ())‖ ≤ (2 * Core.numInfPlaces E) ^ 2 := by
      simpa [u, archCoords, vecAtPoint] using h_near
    simpa [div_mul_eq_mul_div, ← sub_div, hd, div_le_iff₀, sub_sub] using h_w

end RationalNear

end
