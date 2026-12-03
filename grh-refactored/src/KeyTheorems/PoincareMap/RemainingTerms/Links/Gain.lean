module

public import KeyTheorems.PoincareMap.RemainingTerms.Links.PairLatticeIndex

/-!
# The gain: a discriminant bound for the common lattice of two terms over one block

Take two terms `γ`, `γ'` over one block `(c, s, c')` whose `s` agrees. The square of the
discriminant of their common lattice `L₁₂` is at most the product of their values of `S.congruenceScaledGauge`,
divided by a power of `M / 2` if the links differ, and by the square of the norm of the places at
which `s` meets if the links are equal and `S.termDisc` does not vanish
(`PoincareMap.BesselSeriesData.pairDiscriminant_sq_le`). A block is a pair of classes `c`, `c'` with an element `s`
of the finite group `S.ResidueGL`. The element `s` agrees if the character `S.unipotentChar` takes
the same value on any two integral unipotents `u`, `u'` whose reductions satisfy `ū s = s ū'`.

The proof descends from the lattice `L⁺_γ` of each link in three steps.

* The congruence (`PoincareMap.BesselSeriesData.LinkComplementLattice.one_le_mul_linkDiscSq`): passing to the intersection of
  the two links gains a power of `M / 2`, as `γ γ'⁻¹` is `1` modulo `M` on `Λ`.
* The cut (`PoincareMap.BesselSeriesData.nonempty_linkComplementLattice`): passing to `commonLinkX₀Projection γ γ'`, the vectors of `X₀`
  that both links send to one vector of `X₀`. This gives
  `PoincareMap.BesselSeriesData.framePairSaturationIndex_mul_discriminant_leftTermLatticeInCommonLink_le`,
  a bound for the lattices `S.leftTermLatticeInCommonLink` cut out by the common link in
  the lattices of the two terms, with the torsion indices saved.
* The index (`PoincareMap.BesselSeriesData.submoduleIndex_pairLattice_dvd_framePairSaturationIndex`): passing to `L₁₂` costs at
  most the torsion index of the other term.

Here `A` is the span of `e₁, …, e_ϱ`, `Λ` is the lattice of the class `c`, `M` is the level and
`L_γ = S.termLattice c c' γ`. The lattice `L⁺_γ` consists of the vectors of the link of `γ` with an
integral lift whose part in `A` is divisible by `M` (`PoincareMap.BesselSeriesData.HasLevelLifts`). The space `X₀`
and the line `E z` make up the middle space of the frame, and `X₀ ⊥ E z⁺` is positive definite, with
`z⁺` of norm `S.N`. The torsion index of `γ` is `S.framePairSaturationIndex (S.translateByClassReps c c' γ)`.

Notions from other files:
* `link γ`: the pairs of classes in `A^⊥ / A` of `t` and `γ⁻¹ t`, for `t` orthogonal to `A + γ A`.
* `linkIsometry γ`: the isometry `Υ_γ` of `X₀ ⊥ E z⁺` that the link of `γ` determines.
* `S.termsOver c s c'`: the rational `γ` with `h_c⁻¹ γ h_c'` in the stabilizer of the lattice and
  reducing to `s`; this product is `S.translateByClassReps c c' γ`.
* `S.HasCellRank j γ`: `γ` has cell rank `j ≤ ϱ + 1`, the top one exactly if `S.termDisc γ ≠ 0`.
* `S.congruenceScaledGauge j c c' γ`: the gauge `𝗀*` of the term, a positive real bound for discriminants.

## Relation to the literature

Source: new. The gain for the common lattice of two terms over one block, shown for this proof.
-/

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence MatrixAlgebra NumberFields ThetaFunction UnitaryGroups Weil

@[expose] public section

open PoincareMap

namespace PoincareMap.BesselSeriesData

open PoincareMap.Filling MatrixAlgebra.Filling NumberFields.Filling UnitaryGroups.Filling

open NumberField Matrix Module Pointwise ComplexOrder

variable {E : Type} [Field E] [CMType E] [HasPrimitiveRoot5040 E] {𝔰 : Shape} {S : BesselSeriesData E 𝔰}
  {j j' : Fin (𝔰.ϱ + 2)} {c c' : S.Classes} {γ γ' : S.G E} {s : S.ResidueGL} {x : ℕ}

-- Keeps definitional checks from unfolding the finite sums.
/-- **Gain.** Let `γ`, `γ'` be rational terms of cell ranks `j`, `j'` over one block: two classes
`c`, `c'` and an element `s` of `S.ResidueGL` to which both reduce after translation to the lattices
of the classes. Let `s` agree and let `x` be at most `S.frameIntersectionPlaceNormProd s`, the product of the norms of the
places at which `s` meets (modulo such a place the spans of the frame and of its image under `s`
share a nonzero vector). The common lattice `S.pairLattice` is the part of `L_γ ∩ L_γ'` in
`commonLinkX₀Projection γ γ'`, the subspace of `X₀` common to the two links, for the lattices `L_γ`, `L_γ'` of
the terms. Its discriminant is at most `(2 / M) ^ (c⁺ f)` times the geometric mean of the gauges
`S.congruenceScaledGauge`, each the larger of `S.N ^ f * normalizedLeadingMinorNorm` and `termDiscNorm`, divided by the two
isotropic row indices, times `M ^ (2 min(ϱ, j) f)`, `j'` for `γ'`. Here `M = S.M` is the level,
`c⁺ = S.linkCorank γ γ'` is the codimension in each link of the intersection of the two, and `f` is
the number of infinite places. The bound may be divided by `x` if `c⁺ = 0` and `γ` has the top rank
`𝔰.ϱ < j`. The inequality is stated squared. -/
theorem pairDiscriminant_sq_le (h_agrees : S.Agrees s) (h_meet : x ≤ S.frameIntersectionPlaceNormProd s)
    (h_over : γ ∈ S.termsOver c s c') (h_over' : γ' ∈ S.termsOver c s c')
    (h_cell : S.HasCellRank j γ) (h_cell' : S.HasCellRank j' γ') :
    (S.pairDiscriminant c c' γ γ' *
        (if 𝔰.ϱ < j ∧ S.linkCorank γ γ' = 0 then x else 1 : ℕ)) ^ 2 ≤
      (2 / S.M) ^ (2 * S.linkCorank γ γ' * numInfPlaces E) *
        (S.congruenceScaledGauge j c c' γ * S.congruenceScaledGauge j' c c' γ') := by
  -- Bound the index of the common lattice once from each term; the torsion indices change places.
  have h_first : S.pairDiscriminant c c' γ γ' ≤
      discriminant (finrank E (commonLinkX₀Projection γ γ')) (S.leftTermLatticeInCommonLink c c' γ γ') *
        S.framePairSaturationIndex (S.translateByClassReps c c' γ') :=
    (isLatticeOfRank_and_pairDiscriminant_le h_agrees h_over h_over' h_cell h_cell').2
  have h_second : S.pairDiscriminant c c' γ' γ ≤
      discriminant (finrank E (commonLinkX₀Projection γ' γ)) (S.leftTermLatticeInCommonLink c c' γ' γ) *
        S.framePairSaturationIndex (S.translateByClassReps c c' γ) :=
    (isLatticeOfRank_and_pairDiscriminant_le h_agrees h_over' h_over h_cell' h_cell).2
  rw [pairDiscriminant_comm] at h_second
  have h_nonneg : 0 ≤ S.pairDiscriminant c c' γ γ' :=
    zero_le_one.trans (one_le_pairDiscriminant h_agrees h_over h_over' h_cell h_cell')
  refine le_trans ?_
    (framePairSaturationIndex_mul_discriminant_leftTermLatticeInCommonLink_le
      h_agrees h_meet h_over h_over' h_cell h_cell')
  rw [mul_pow, sq (S.pairDiscriminant c c' γ γ')]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  calc
    S.pairDiscriminant c c' γ γ' * S.pairDiscriminant c c' γ γ'
      ≤ (discriminant (finrank E (commonLinkX₀Projection γ γ')) (S.leftTermLatticeInCommonLink c c' γ γ') *
          S.framePairSaturationIndex (S.translateByClassReps c c' γ')) *
        (discriminant (finrank E (commonLinkX₀Projection γ' γ)) (S.leftTermLatticeInCommonLink c c' γ' γ) *
          S.framePairSaturationIndex (S.translateByClassReps c c' γ)) :=
      mul_le_mul h_first h_second h_nonneg (h_nonneg.trans h_first)
    _ = _ := by ring

/-! ### The gauge of a near term -/

/-- Let the data satisfy the standing hypotheses `S.HasLevelAndSizeBounds`. Let `γ` be a term of cell rank
`j` over a block. Let `γ` be near: some archimedean point `y` and `γ⁻¹ y` both lie in
`S.boxedPoints`, the reduced points of bounded Bessel length at every infinite place. Then the gauge
`S.congruenceScaledGauge`, the larger of `S.N ^ f * S.normalizedLeadingMinorNorm j γ` and `S.termDiscNorm γ`, divided by its two
isotropic row indices, times `M ^ (2 min(ϱ, j) f)`, is at most `S.discriminantBound = b ^ (n³ f)`.
Here `M` is the congruence level, `b = S.b` the size bound, `n = ϱ + 1` and `f` the number of
infinite places. -/
lemma HasBoxOverlap.congruenceScaledGauge_le [S.HasLevelAndSizeBounds]
    (h_near : S.HasBoxOverlap γ) (h_over : γ ∈ S.termsOver c s c')
    (h_cell : S.HasCellRank j γ) : S.congruenceScaledGauge j c c' γ ≤ S.discriminantBound := by
  -- The squares of the minors of the matrix of products are at most `b ^ (270 n²)` at every place;
  -- the powers of `M` and `N` are of lower order.
  have hb : 1 ≤ S.b := S.one_le_b
  have h_disc : S.termDiscNorm γ ≤ S.b ^ (270 * 𝔰.n ^ 2 * numInfPlaces E) := h_near.termDiscNorm_le
  have hN : (1 : ℝ) ≤ S.N := Nat.one_le_cast.2 S.N_prime.one_le
  have h_minor : S.normalizedLeadingMinorNorm j γ ≤ S.b ^ (270 * 𝔰.n ^ 2 * numInfPlaces E) := by
    rw [normalizedLeadingMinorNorm, abs_norm_eq_prod_norm_sq]
    exact (div_le_self (by positivity) (one_le_pow₀ hN)).trans (h_near.prod_norm_map_leadingMinor_sq_le j)
  have h_index : (1 : ℝ) ≤ S.leadingIsotropicRowsIndex j (S.translateByClassReps c c' γ) :=
    Nat.one_le_cast.2 (leadingIsotropicRowsIndex_pos h_over h_cell)
  have h_index_inv : (1 : ℝ) ≤ S.leadingIsotropicRowsIndex j (S.translateByClassReps c c' γ)⁻¹ :=
    Nat.one_le_cast.2 (leadingIsotropicRowsIndex_inv_pos h_over h_cell)
  have h_minor_pos : 0 < S.normalizedLeadingMinorNorm j γ := h_cell.normalizedLeadingMinorNorm_pos
  have h_max : S.termDiscNorm γ ⊔ S.N ^ numInfPlaces E * S.normalizedLeadingMinorNorm j γ ≤
      (S.b ^ (60 * 𝔰.n)) ^ numInfPlaces E * S.b ^ (270 * 𝔰.n ^ 2 * numInfPlaces E) := by
    refine sup_le ?_ ?_
    · exact h_disc.trans (le_mul_of_one_le_left (by positivity) (one_le_pow₀ (one_le_pow₀ hb)))
    · gcongr
      exact S.N_le
  have h_gauge : S.maxMinorGaugeAndDiscNorm j c c' γ ≤
      (S.b ^ (60 * 𝔰.n)) ^ numInfPlaces E * S.b ^ (270 * 𝔰.n ^ 2 * numInfPlaces E) := by
    -- The two indices in the denominator of the gauge are at least `1`.
    rw [h_cell.maxMinorGaugeAndDiscNorm_eq]
    exact (div_le_self (le_sup_of_le_right (by positivity))
      (one_le_mul_of_one_le_of_one_le h_index h_index_inv)).trans h_max
  have h_exponent : 23 * (2 * min 𝔰.ϱ j * numInfPlaces E) +
      (60 * 𝔰.n * numInfPlaces E + 270 * 𝔰.n ^ 2 * numInfPlaces E) ≤
        𝔰.n ^ 3 * numInfPlaces E := by
    have h_min : min 𝔰.ϱ j ≤ 𝔰.n := (min_le_left _ _).trans (Nat.le_succ _)
    have h_square : 𝔰.n ≤ 𝔰.n ^ 2 := Nat.le_self_pow two_ne_zero _
    have h_cube : 376 * 𝔰.n ^ 2 ≤ 𝔰.n ^ 3 := S.mul_sq_le_cube (by norm_num)
    calc
      _ = (46 * min 𝔰.ϱ j + 60 * 𝔰.n + 270 * 𝔰.n ^ 2) * numInfPlaces E := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (by linarith)
  calc
    S.congruenceScaledGauge j c c' γ ≤ (S.b ^ 23) ^ (2 * min 𝔰.ϱ j * numInfPlaces E) *
        ((S.b ^ (60 * 𝔰.n)) ^ numInfPlaces E * S.b ^ (270 * 𝔰.n ^ 2 * numInfPlaces E)) := by
      have h_pos : 0 < S.maxMinorGaugeAndDiscNorm j c c' γ := maxMinorGaugeAndDiscNorm_pos h_over h_cell
      rw [congruenceScaledGauge]
      gcongr
      exact S.M_le_b_pow
    _ ≤ S.discriminantBound := by
      rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
      exact pow_le_pow_right₀ hb h_exponent

end PoincareMap.BesselSeriesData
