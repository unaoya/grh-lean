module

public import New.NumberTheory.Levels.LevelN.Idele
public import New.ThetaLift.SingleLifts.DescentPairOfData
public import New.AutomorphicForm.FormSpaces.GoodProjection -- shake: keep
public import Foundations.LinearAlgebra.General.Groups.IndexOfProduct
public import New.BesselPoincare.FrameMass
public import KeyTheorems.PoincareMap.SiegelWeil.OneVector.ScaledSiegelConst
public import KeyTheorems.PoincareMap.SiegelWeil.OneVector.ClassFrameMass
public import KeyTheorems.PoincareMap.Series.FillingClassMass
public import KeyTheorems.PoincareMap.Series.FillingLevelIndex
public import KeyTheorems.PoincareMap.Series.PoincareSeries
public import KeyTheorems.PoincareMap.Terms.Contributing.ReducedGroups
public import New.AutomorphicForm.Spaces.LiftTowerGrading
public import New.NumberTheory.Levels.LevelM.ChosenIdeles
public import New.YoungDiagram.Grids.TargetParameter
public import New.AutomorphicForm.Spaces.GradedLiftSpaces
public import New.AutomorphicForm.FormSpaces.PrincipalForms
public import New.ThetaLift.LowerRow.RowLiftData
public import New.YoungDiagram.Indices.RowIndices
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelN.Residues
public import New.YoungDiagram.Indices.LiftRanks
public import New.AutomorphicForm.Levels.SourceLevel
public import New.AutomorphicForm.Levels.SourceForms
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelN.ScalarFinAtPlace
public import New.NumberTheory.Levels.LevelM.ChosenResidueGroupOrders
public import New.NumberTheory.Levels.LevelN.SplitPrimeValuations
public import New.NumberTheory.Twists.TameCharacters
public import New.NumberTheory.Levels.LevelM.ChosenPlaceFamily
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelN.MatrixReduction
public import Foundations.LinearAlgebra.General.LinearAlgebra.TensorChains
public import New.YoungDiagram.Weights.Weights
public import AutomorphicTheory.AutomorphicForm.Spaces.GradedLattices
public import Representations.UnitaryGroups.Weil.Periods.Grading
public import New.YoungDiagram.Grids.Parameters
public import New.AutomorphicForm.SourceForms.RamificationProjection

/-!
# Filling data for admissible data: fit to Y₀, Bessel bounds, standing hypotheses

For admissible data `D`, the file shows that the filling data `New.Data.filling` fit the space `Y₀`.
It also shows that they satisfy the standing hypotheses `PoincareMap.BesselSeriesData.HasLevelAndSizeBounds`, so that the
general filling theorem applies.

## Main definitions and results

* `New.Data.filling_fits`: the filling data `New.Data.filling` fit the space `Y₀`
  (`PoincareMap.BesselSeriesData.MatchesGradedSpace`).
* `PoincareMap.BesselSeriesData.MatchesGradedSpace.translatedSourceFormCoords`: source forms in
  coordinates after translation, indexed by pairs (class, Bessel coordinate).
* `New.Data.goodProjTranslate`: the map from forms of level `M` on `Y₀` to the image of the good
  idempotent `New.Data.e₀`. It is a translation followed by this idempotent, scaled by the order of
  the finite group `𝖦`.
* `PoincareMap.BesselSeriesData.card_besselCoord_le_pow_of_local_bound`: the Bessel system at one
  place has at most `b ^ (2 k)` coordinates, and their tensor product at most `b ^ (2 k f)`.
* `New.Data.log_filling_besselDegree_mem_Icc`: two-sided bounds for the logarithm of the degree of
  the Bessel systems.
* `PoincareMap.BesselSeriesData.card_mul_card_classes_mul_prod_le`,
  `PoincareMap.BesselSeriesData.card_sq_mul_mass_mul_prod_le`: two
  products built from group orders, class number, masses, dimensions and degrees are at most
  `(1 + b⁻⁹)` times `PoincareMap.BesselSeriesData.mainSecondMoment`.

Notions from other files:
* `New.Data.spaceY`: for an index `j`, the hermitian space `Y_j` with its adelic frame, hence its
  lattice `𝖬_j`, chosen as in `New.Data.exists_space_isStd_of_le_and_gram_eq_of_lt`. Only `j = 0`
  occurs in this file.
* `New.Data.chosenGL`: The finite group 𝖦 = ∏ GL_r(𝔽_w), over the chosen places w above p₀ and p₁.
* `SchurModule.targetParameterAt`: The entry i (from 0) of the target parameter at v: k/2 − 1 − i for
  i < k − 1, and Δ/2 − w_{i+2−k}(v) otherwise, where Δ/2 = `D.halfGap` and
  w_j(v) = `D.liftWeight j v`.
* `PoincareMap.BesselSeriesData.besselDegree`: The product over infinite places of the degrees of the Bessel systems.
* `Parameters.logLevelMin`: a number `λ`, built from the mean of the `log (D.weight v)`, from
  `log (M rootDisc / 2π)` and from `log b`, with `λ ≤ log N ≤ λ + √(log b)`.
-/

open New Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section

open PoincareMap

noncomputable section

/-! ## Fit to Y₀, source forms in coordinates and the projection to target forms -/

namespace New.Data

open Matrix Shape Unitary Units

variable {P : Parameters} (D : Data P)

/-- The lattice basis scaled on the string agrees with the scaled filling lattice basis. -/
private lemma gradedLatticeBasis_filling_eq :
    gradedLatticeBasis D.shape.besselIndexEquiv (NumberFields.divideByStarGeneratorIdele D.piM D.piM_ne_zero (fun _ h ↦ New.Data.IsChosen.not_star (D := D) h) WeilData.α) (Seesaw.principalIdeleOfNormEq D.piN_mul_star) (D.latticeScale 0) =
      (Unitary.toUnits (D.latticeScale 0) •
          (toBesselH D.shape (D.N : 𝔸f D.E) (scalarFin D.shape.κ (D.latticeScale 0))⁻¹).1 *
        D.filling.latticeBasis).1 := by
  let u : 𝔸f D.E := (D.latticeScale 0).1
  -- `u⁻¹ = star u` multiplies only the `X₀` rows of the lattice basis.
  have h_prod :
      (toBesselH D.shape (D.N : 𝔸f D.E) (scalarFin D.shape.κ (D.latticeScale 0))⁻¹).1.1 *
          D.filling.latticeBasis.1 =
        fromBlocks 1 0 0 (fromBlocks
          (fromBlocks (star u • Filling.scaleAt (star (Seesaw.principalIdeleOfNormEq D.piN_mul_star)⁻¹.1) D.shape.k₀) 0
            (of fun (_ : Unit) (j : D.shape.κ) ↦
              if j = D.shape.k₀ then ((Seesaw.principalIdeleOfNormEq D.piN_mul_star) * star (Seesaw.principalIdeleOfNormEq D.piN_mul_star))⁻¹.1 else 0) 1)
          0 0 1) := by
    have h_embed (a : Gf D.E D.shape.κ) : (toBesselH D.shape (D.N : 𝔸f D.E) a).1.1 =
        fromBlocks 1 0 0 (fromBlocks (fromBlocks a.1.1 0 0 1) 0 0 1) := rfl
    rw [h_embed, ← map_inv]
    simp [u, filling, besselLatticeBasis, fromBlocks_multiply, scalarFin,
      ← Unitary.star_eq_inv, smul_eq_diagonal_mul]
  have h_unit (c : 𝔸f D.E) : u * (star u * c) = c := by simp [u, ← mul_assoc]
  rw [Units.val_mul, Units.val_smul, smul_mul_assoc, h_prod]
  -- Compare the entries: equal indices give the scalars, by `h_unit`. Otherwise both are 0, as
  -- the string indices `a`, `ϱ`, `2 ϱ - b` for `a, b < ϱ` are different.
  simp [u, h_unit, ← ext_iff, besselIndexEquiv, gradedLatticeBasis, diagonal_apply, smul_def,
    fromBlocks_smul, Matrix.one_apply, Fin.ext_iff, Fin.val_rev]
  and_intros <;> grind

/-- The filling data of D fit the hermitian space Y₀ = `D.spaceY 0` in the sense of
`PoincareMap.BesselSeriesData.MatchesGradedSpace`. -/
lemma filling_fits :
    D.filling.MatchesGradedSpace (D.spaceY 0) D.paramW (columnCountsAt D.k D.t D.gap (D.liftWeight 1) (firstRowExcessAt D.aPlaces D.a)) (D.gradingY 0)
      (scalarFin D.shape.κ (D.latticeScale 0))⁻¹ (Unitary.toUnits (D.latticeScale 0))
      (D.spaceYFiniteChange 0 D.nat_le_of_hasLogBound) := by
  have h_point : (D.spaceY 0).xFin.val =
      gradedLatticeBasis D.shape.besselIndexEquiv (NumberFields.divideByStarGeneratorIdele D.piM D.piM_ne_zero (fun _ h ↦ New.Data.IsChosen.not_star (D := D) h) WeilData.α) (Seesaw.principalIdeleOfNormEq D.piN_mul_star) (D.latticeScale 0) *
        (D.spaceYFiniteChange 0 D.nat_le_of_hasLogBound).val :=
    D.spaceY_xFin_eq 0 D.nat_le_of_hasLogBound
  rw [D.gradedLatticeBasis_filling_eq] at h_point
  exact
    { isDiscreteSeriesBessel := D.isDiscreteSeriesBessel_filling_besselSystem
      index_eq := rfl
      isIdempotentKernel := D.isCuspKernel_typeKernel_paramW.1
      point_mem := D.spaceYFiniteChange_mem 0 D.nat_le_of_hasLogBound
      point_spec := fun i w ↦ D.spaceYFiniteChange_spec 0 D.nat_le_of_hasLogBound ⟨i, w⟩
      point_eq := Units.ext h_point
      central a := (Seesaw.commute_scalarFin a).inv_left }

end New.Data

/-!
## Bessel systems: number of coordinates, target parameter and degree

entry `i` of `SchurModule.targetParameterAt` at `v` is numbered from 0, and `f` is the number of
infinite places.
-/

section DegreeBounds

open Nat Finset Real

namespace SchurModule

/-- The gap between two entries of the target parameter lies between one and the weight
of the lift of the later entry. -/
lemma targetParameterAt_sub_mem_Icc {k weight halfGap i l : ℕ} (h_gap : k < halfGap) (hil : i < l) :
    (targetParameterAt k weight halfGap i - targetParameterAt k weight halfGap l : ℝ) ∈
      Set.Icc 1 (liftWeightAt weight halfGap (l + 2 - k) : ℝ) := by
  have h_anti := strictAnti_targetParameterAt k weight halfGap h_gap hil
  have h_lift := halfGap_le_liftWeightAt weight halfGap (l + 2 - k)
  rw [Set.mem_Icc]
  norm_cast
  grind [targetParameterAt_eq]

/-- Cancel the factorials in the degree formula and compare its logarithms at the
two ends of the range of lift weights. Rewritten from `New.Data.log_filling_besselDegree_mem_Icc`. -/
lemma log_degree_add_factorialSum_mem_Icc
    {T : Type} [Fintype T] {k r m halfGap : ℕ} {degree error : ℝ} (weight : T → ℕ)
    (h_k : 0 < k) (h_rank : r + 1 = k + m) (h_gap : k < halfGap)
    (h_weight : ∀ v, 0 < weight v)
    (h_log : ∀ v {j : ℕ}, j ≤ m →
      Real.log (liftWeightAt (weight v) halfGap j) ≤ Real.log (weight v) + error)
    (h_degree : degree = exp (∑ v : T, ∑ l ∈ Ico (k - 1) r,
      ((∑ i ∈ range l, Real.log (targetParameterAt k (weight v) halfGap i -
        targetParameterAt k (weight v) halfGap l)) - Real.log (Nat.factorial l)))) :
    Real.log degree + Fintype.card T * (∑ l ∈ Ico (k - 1) r, Real.log (Nat.factorial l)) ∈
      Set.Icc (∑ v : T, m * ((k - 1) * Real.log (weight v)))
        (∑ v : T, m * (r * (Real.log (weight v) + error))) := by
  have h_low (v : T) (l : ℕ) (hl : l ∈ Ico (k - 1) r) : (k - 1) * Real.log (weight v) ≤
      ∑ i ∈ range l, Real.log (targetParameterAt k (weight v) halfGap i -
        targetParameterAt k (weight v) halfGap l) := by
    -- Keep the initial entries, whose differences from the tail are at least the base weight.
    have h_diff (i : ℕ) (hi : i ∈ range (k - 1)) :
        (weight v : ℝ) ≤ targetParameterAt k (weight v) halfGap i -
          targetParameterAt k (weight v) halfGap l := by
      have h_head : i + 1 < k := by have := mem_range.1 hi; omega
      have h_tail : ¬ l + 1 < k := by have := (mem_Ico.1 hl).1; omega
      have h_step : 1 ≤ l + 2 - k := by omega
      have h_growth : (2 * halfGap : ℤ) ≤ (2 * (l + 2 - k : ℕ) : ℤ) * halfGap := by
        exact_mod_cast Nat.mul_le_mul_right halfGap (by omega : 2 ≤ 2 * (l + 2 - k))
      have h_position : -(k : ℤ) ≤ (k / 2 - 1 - i : ℤ) := by omega
      have h_gap_int : (k : ℤ) ≤ halfGap := by exact_mod_cast h_gap.le
      norm_cast
      rw [targetParameterAt_eq, targetParameterAt_eq, ite_eq_left h_head, ite_eq_right h_tail]
      simp only [liftWeightAt, shiftedWeightAt]
      push_cast at h_growth ⊢
      nlinarith [h_growth, h_position, h_gap_int]
    calc
      _ ≤ ∑ i ∈ range (k - 1), Real.log (targetParameterAt k (weight v) halfGap i -
          targetParameterAt k (weight v) halfGap l) := by
        simpa [Nat.cast_sub h_k] using
          sum_le_sum fun i hi ↦ log_le_log (Nat.cast_pos.2 (h_weight v)) (h_diff i hi)
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (range_mono (mem_Ico.1 hl).1) fun i hi _ ↦
        log_nonneg (targetParameterAt_sub_mem_Icc (weight := weight v) h_gap (mem_range.1 hi)).1
  have h_up (v : T) (l : ℕ) (hl : l ∈ Ico (k - 1) r) :
      ∑ i ∈ range l, Real.log (targetParameterAt k (weight v) halfGap i -
        targetParameterAt k (weight v) halfGap l) ≤ r * (Real.log (weight v) + error) := by
    have hj : l + 2 - k ≤ m := by have := (mem_Ico.1 hl).2; omega
    have h_compare := h_log v hj
    have h_halfGap : 1 ≤ halfGap := by omega
    have h_lift : (1 : ℝ) ≤ liftWeightAt (weight v) halfGap (l + 2 - k) := by
      exact_mod_cast h_halfGap.trans (halfGap_le_liftWeightAt _ _ _)
    calc
      _ ≤ ∑ i ∈ range l, Real.log (liftWeightAt (weight v) halfGap (l + 2 - k)) := sum_le_sum fun i hi ↦ by
        obtain ⟨h_one, h_upper⟩ := targetParameterAt_sub_mem_Icc (weight := weight v) h_gap (mem_range.1 hi)
        exact log_le_log (one_pos.trans_le h_one) h_upper
      _ = l * Real.log (liftWeightAt (weight v) halfGap (l + 2 - k)) := by simp
      _ ≤ l * (Real.log (weight v) + error) := mul_le_mul_of_nonneg_left h_compare (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.2 (mem_Ico.1 hl).2.le)
        ((log_nonneg h_lift).trans h_compare)
  have h_card : r - (k - 1) = m := by omega
  constructor
  · simpa [h_degree, h_card] using sum_le_sum (s := univ) fun (v : T) _ ↦ sum_le_sum (h_low v)
  · simpa [h_degree, h_card] using sum_le_sum (s := univ) fun (v : T) _ ↦ sum_le_sum (h_up v)

end SchurModule

namespace DiscreteSeries

/-- Order the Weyl factors by the target-parameter numbering. The initial entries
give factorials which cancel, and every remaining difference can be written as
the exponential of its logarithm. -/
lemma weylDimensionPoly_paramWAt_eq_exp_sum
    {I : Type} [Fintype I] {k r weight halfGap : ℕ} (number : I ≃ Fin r)
    (h_gap : k < halfGap) :
    weylDimensionPoly (paramWAt number (targetParameterAt k weight halfGap)) =
      exp (∑ l ∈ Ico (k - 1) r,
        ((∑ i ∈ range l,
          log (targetParameterAt k weight halfGap i - targetParameterAt k weight halfGap l)) -
            Real.log (Nat.factorial l))) := by
  classical
  have h_card : Fintype.card I = r := (Fintype.card_congr number).trans (Fintype.card_fin r)
  have h_order (a b : I) :
      paramWAt number (targetParameterAt k weight halfGap) a <
        paramWAt number (targetParameterAt k weight halfGap) b ↔ number b < number a :=
    paramWAt_lt_iff number (strictAnti_targetParameterAt k weight halfGap h_gap)
  push_cast [weylDimensionPoly, h_card, exp_sum, exp_sub, ↓h_order, paramWAt]
  -- Index the pairs by their numbers.
  suffices h_ranges : ∏ l ∈ range r, (∏ i ∈ range (min r l),
        (2 * (targetParameterAt k weight halfGap i : ℝ) -
          2 * targetParameterAt k weight halfGap l) / 2) / l ! =
      ∏ l ∈ Ico (k - 1) r,
        (∏ i ∈ range l, exp (log (targetParameterAt k weight halfGap i -
          targetParameterAt k weight halfGap l : ℝ))) /
          exp (log (l ! : ℝ)) by
    simpa [prod_comm, prod_filter, reindex_equiv number.symm, prod_fin_eq_prod_range,
      ← mem_range, ← prod_div_distrib] using h_ranges
  apply prod_congr_of_eq_on_inter
  · intro l hl hl'
    field_simp
    norm_cast
    have h_diff (i : ℕ) (hi : i ∈ range l) :
        targetParameterAt k weight halfGap i -
          targetParameterAt k weight halfGap l = (l - 1 - i : ℕ) + 1 := by
      grind [targetParameterAt_eq]
    simp [min_eq_right (mem_range.1 hl).le, prod_congr rfl h_diff,
      prod_range_reflect (fun i : ℕ ↦ (i : ℤ) + 1), ← prod_range_add_one_eq_factorial]
  · exact fun l hl hl' ↦ absurd (mem_range.2 (mem_Ico.1 hl).2) hl'
  · intro l hl _
    rw [min_eq_right (mem_range.1 hl).le, exp_log (mod_cast l.factorial_pos)]
    refine congrArg (· / (l ! : ℝ)) (prod_congr rfl fun i hi ↦ ?_)
    rw [exp_log (one_pos.trans_le
      (targetParameterAt_sub_mem_Icc (weight := weight) h_gap (mem_range.1 hi)).1)]
    ring

end DiscreteSeries

end DegreeBounds

/-!
## Number of classes, mean values and the standing hypotheses

The ratio of the main second moment to the second moment of the Bessel group is computed exactly
(`PoincareMap.BesselSeriesData.mainSecondMoment_div_identitySecondMoment_eq_of_sourceLevel`). The sizes of the degree, of the ratio of
the masses and of `N` then give the range of this ratio
(`New.Data.mainSecondMoment_div_identitySecondMoment_mem_Icc`).
-/

namespace PoincareMap.BesselSeriesData

open Finset Real Filling Subgroup MulAction Fintype Shape NumberField Seesaw

/-- The local coordinate bound for the column counts of a tower, whose only nonzero
count below the initial rank is at height one. -/
lemma IsDiscreteSeriesBessel.card_index_le_add_pow_of_columnCountAt
    {𝔰 : Shape} {ε : 𝔰.BesselIndex → ℤˣ} {b : ℝ} {f : ℕ}
    [PoincareMap.DiscreteSeries.UnitarySignFrame 𝔰 ε] {B : BesselSystem 𝔰 b f}
    {l : HCParam ε} {k t gap firstWeight firstRowExcess a : ℕ}
    (h : IsDiscreteSeriesBessel B l (columnCountAt k t gap firstWeight firstRowExcess))
    (h_rank : 𝔰.k = k) (hk : 1 < k) (h_excess : firstRowExcess ≤ a) :
    Fintype.card B.Index ≤ (k + a) ^ k := by
  subst k
  refine h.card_index_le_add_pow_of_oneRow hk (?_) fun i _ hi ↦ ?_
  · simpa only [columnCountAt_one] using h_excess
  · by_cases h_one : i = 1
    · simp [h_one]
    · simpa only [ite_eq_right h_one] using
        columnCountAt_eq_zero_of_lt_rank 𝔰.k t gap firstWeight firstRowExcess h_one hi

/-- The logarithmic comparison and the local coordinate counts bound the ratio of the
main and identity second moments. The split level gives positivity via the lattice index.
Rewritten from `New.Data.mainSecondMoment_div_identitySecondMoment_mem_Icc`. -/
lemma mainSecondMoment_div_identitySecondMoment_mem_Icc_of_splitSquarefree
    {E : Type} [Field E] [CMType E] {𝔰 : Shape} (S : BesselSeriesData E 𝔰)
    {Q : Finset (FinPlace E)} {a : ℕ}
    (h_source : S.sourceLevel = S.principalLevel.comap S.inclHFin)
    (h_split : IsSplitSquarefree Q (S.N : E) S.piN) (h_places : Q.card = Core.numInfPlaces E)
    (h_index : ∀ v, Fintype.card (S.besselSystem v).Index ≤ (𝔰.k + a) ^ 𝔰.k)
    (h_size : (𝔰.k + a : ℝ) * 𝔰.k ≤ √√S.b ^ 5)
    (h_log_ratio :
      |log (S.mainSecondMoment / S.identitySecondMoment) -
        (Core.numInfPlaces E * 𝔰.k * (log S.M - 15 / 2 * log S.b) +
          log (Fintype.card S.BesselCoord * (𝔰.k - 1).factorial ^ Core.numInfPlaces E))| ≤
      Core.numInfPlaces E * 𝔰.k * log S.b / 4) :
    S.mainSecondMoment / S.identitySecondMoment ∈
      Set.Icc (S.b ^ (11 * (𝔰.k * Core.numInfPlaces E)))
        ((S.M / S.b ^ 6) ^ (𝔰.k * Core.numInfPlaces E)) := by
  have hk : 0 < 𝔰.k := Fintype.card_pos_iff.2 ⟨𝔰.k₀⟩
  have hb : 0 < S.b := zero_lt_one.trans_le S.one_le_b
  have hM : (0 : ℝ) < S.M := (pow_pos hb 19).trans_le S.le_M
  have h_ratio_pos : 0 < S.mainSecondMoment / S.identitySecondMoment := by
    have h_order : 0 < S.unipotentOrder := by simp [← card_reducedImage_besselU]
    rw [S.mainSecondMoment_div_identitySecondMoment_eq_of_sourceLevel h_source,
      S.relIndex_latticeStabilizer_of_splitSquarefree h_split h_places]
    positivity [S.besselDegree_pos, mass_pos E 𝔰.k, mass_pos E 𝔰.r,
      natCast_pow_sub_one_pos_of_two_le S.N_prime.two_le hk]
  have h_factor_nonneg :
      0 ≤ log (Fintype.card S.BesselCoord * (𝔰.k - 1).factorial ^ Core.numInfPlaces E) :=
    mod_cast log_natCast_nonneg (Fintype.card S.BesselCoord * (𝔰.k - 1).factorial ^ Core.numInfPlaces E)
  have h_factor_le : log (Fintype.card S.BesselCoord * (𝔰.k - 1).factorial ^ Core.numInfPlaces E) ≤
      Core.numInfPlaces E * 𝔰.k * (5 / 4 * log S.b) := by
    refine (log_le_log (by positivity) (S.card_besselCoord_mul_factorial_le h_index h_size)).trans_eq ?_
    rw [log_pow, log_pow, log_pow, log_sqrt (sqrt_nonneg _), log_sqrt hb.le]
    ring
  have h_level : (Core.numInfPlaces E * 𝔰.k : ℝ) * (19 * log S.b) ≤
      Core.numInfPlaces E * 𝔰.k * log S.M := by
    gcongr
    have h_log := log_le_log (pow_pos hb 19) S.le_M
    rw [log_pow, Nat.cast_ofNat] at h_log
    exact h_log
  have h_scale : (0 : ℝ) ≤ Core.numInfPlaces E * 𝔰.k * log S.b :=
    mul_nonneg (by positivity) (log_nonneg S.one_le_b)
  obtain ⟨h_lower, h_upper⟩ := abs_le.1 h_log_ratio
  constructor
  · rw [← log_le_log_iff (pow_pos hb _) h_ratio_pos, log_pow]
    push_cast
    linarith
  · rw [← log_le_log_iff h_ratio_pos (by positivity), log_pow,
      log_div hM.ne' (pow_pos hb 6).ne', log_pow, Nat.cast_mul]
    linarith

/-- The logarithmic ratio of the two second moments, after the degree and the mass
comparison cancel all factorials except `(k - 1)!`.
Rewritten from `New.Data.abs_log_mainSecondMoment_div_identitySecondMoment_sub_le`. -/
lemma abs_log_mainSecondMoment_div_identitySecondMoment_sub_le_of_splitSquarefree
    {E : Type} [Field E] [CMType E] [WeilData E] {𝔰 : Shape}
    (S : BesselSeriesData E 𝔰) (weight : InfinitePlace E → ℕ) {Q : Finset (FinPlace E)}
    (h_source : S.sourceLevel = S.principalLevel.comap S.inclHFin)
    (h_split : IsSplitSquarefree Q (S.N : E) S.piN) (h_places : Q.card = Core.numInfPlaces E)
    (degreeError : ℝ)
    (h_fields : 8 * Core.numInfPlaces E ≤ 2 ^ 𝔰.ϱ)
    (h_mass_budget :
      ((𝔰.r : ℝ) - 𝔰.k) * (2 / 2 ^ 𝔰.ϱ) + 2 * (Core.numInfPlaces E * (2 / S.N)) ≤
        2 * S.b⁻¹ ^ 9 / (S.b⁻¹ ^ 9 + 2))
    (h_log_N :
      let f := Core.numInfPlaces E
      let m := 2 * 𝔰.ϱ + 2
      let lower := m * ((∑ v : InfinitePlace E, log (weight v)) / f) +
        (m - 1) * log (S.M * rootDiscr E / (2 * π)) - 15 / 2 * log S.b
      log S.N ∈ Set.Icc lower (lower + √(log S.b)))
    (h_degree :
      let f := Core.numInfPlaces E
      let m := 2 * 𝔰.ϱ + 2
      log S.besselDegree + f * ∑ l ∈ Finset.Ico (𝔰.k - 1) 𝔰.r, log l.factorial ∈
        Set.Icc (∑ v : InfinitePlace E, m * ((𝔰.k - 1) * log (weight v)))
          (∑ v : InfinitePlace E, m * (𝔰.r * (log (weight v) + degreeError))))
    (h_rest :
      let f := Core.numInfPlaces E
      let m := 2 * 𝔰.ϱ + 2
      |f * (m - 1) * (𝔰.ϱ * log (S.M * rootDiscr E / 2 / π) +
          log (√(rootDiscr E) / 2 / π)) -
        m * ∑ v : InfinitePlace E, log (weight v)| ≤
      f * 𝔰.k * log S.b / 4 -
        (log (1 + S.b⁻¹ ^ 9) +
          m * (m * ∑ v : InfinitePlace E, log (weight v) + f * 𝔰.r * degreeError) + f * 𝔰.k * √(log S.b))) :
    |log (S.mainSecondMoment / S.identitySecondMoment) -
      (Core.numInfPlaces E * 𝔰.k * (log S.M - 15 / 2 * log S.b) +
        log (Fintype.card S.BesselCoord * (𝔰.k - 1).factorial ^ Core.numInfPlaces E))| ≤
      Core.numInfPlaces E * 𝔰.k * log S.b / 4 := by
  let f := Core.numInfPlaces E
  let m := 2 * 𝔰.ϱ + 2
  have h_rank : 𝔰.r + 1 = 𝔰.k + m := by
    rw [𝔰.r_eq_k_add_two_mul_varrho_add_one]
    omega
  have k_le_r : 𝔰.k ≤ 𝔰.r := by omega
  have h_two_k : 2 ≤ 𝔰.k := by
    have := S.thousand_mul_le_k
    omega
  have k_pos : 0 < 𝔰.k := by omega
  have hN : (0 : ℝ) < S.N := Nat.cast_pos.2 S.N_prime.pos
  have pred_pos : (0 : ℝ) < S.N ^ 𝔰.k - 1 :=
    natCast_pow_sub_one_pos_of_two_le S.N_prime.two_le k_pos
  have M_pos : 0 < S.M :=
    Nat.mul_pos (S.levelPrime_prime_and_ne 0).1.pos (S.levelPrime_prime_and_ne 1).1.pos
  have deg_pos := S.besselDegree_pos
  have rd_pos := rootDiscr_pos E
  have hb : 0 < S.b := zero_lt_one.trans_le S.one_le_b
  have h_logb : 0 ≤ log S.b := log_nonneg S.one_le_b
  have dim_pos : 0 < Fintype.card S.BesselCoord := card_pos
  have mass_k_pos := mass_pos E 𝔰.k
  have mass_r_pos := mass_pos E 𝔰.r
  have h_order : (S.unipotentOrder : ℝ) =
      S.M ^ (f * (𝔰.ϱ * (2 * 𝔰.k + 2 * 𝔰.ϱ + 1))) := by
    simp only [unipotentOrder, Nat.cast_pow, f]
  -- The range of the level and the comparison with its predecessor.
  let lower := m * ((∑ v : InfinitePlace E, log (weight v)) / f) +
    (m - 1) * log (S.M * rootDiscr E / (2 * π)) - 15 / 2 * log S.b
  have log_N : (f * 𝔰.k) • log S.N ∈
      Set.Icc ((f * 𝔰.k) • lower) ((f * 𝔰.k) • (lower + √(log S.b))) :=
    (nsmul_right_mono _).mapsTo_Icc h_log_N
  have log_pred_le : f • log (S.N ^ 𝔰.k - 1) ≤ f • log (S.N ^ 𝔰.k) :=
    nsmul_le_nsmul_right (log_le_log pred_pos (sub_one_lt _).le) _
  have log_ratio : f • log (S.N ^ 𝔰.k / (S.N ^ 𝔰.k - 1)) ≤ f • (2 / S.N : ℝ) :=
    nsmul_le_nsmul_right (log_natCast_pow_div_pow_sub_one_le S.N_prime.two_le k_pos) _
  have mul_mean_log_weight_eq :
      𝔰.k * m * (f * ((∑ v : InfinitePlace E, log (weight v)) / f)) =
      𝔰.k * m * ∑ v : InfinitePlace E, log (weight v) := by
    rw [mul_div_cancel₀ _ (by positivity : (f : ℝ) ≠ 0)]
  dsimp only at h_degree h_rest
  have mass_ratio : |∑ i ∈ Ico 𝔰.k 𝔰.r, (log (mass E (i + 1)) - log (mass E i) -
      f * ((i + 1 / 2) * log (rootDiscr E) + log i.factorial - (i + 1) * log (2 * π)))| ≤
        log (1 + S.b⁻¹ ^ 9) - 2 * (f * (2 / S.N)) := by
    have h_mass_rank : 4 * 𝔰.ϱ + 12 ≤ 𝔰.k := by
      have := S.thousand_mul_le_k
      omega
    refine (abs_sum_log_mass_ratio_sub_le E 𝔰.k 𝔰.r 𝔰.ϱ h_fields h_mass_rank).trans ?_
    simpa only [sum_const, nsmul_eq_mul] using
      sum_Ico_const_le_log_one_add_sub k_le_r (by positivity) h_mass_budget
  have mass_telescope :
      (∑ i ∈ Ico 𝔰.k 𝔰.r, (log (mass E (i + 1)) - log (mass E i))) =
        log (mass E 𝔰.r) - log (mass E 𝔰.k) := by
    simp only [sum_Ico_eq_sub _ k_le_r, sum_range_sub (log <| mass E ·)]
    ring
  rw [sum_sub_distrib, mass_telescope] at mass_ratio
  have factorial_split :
      f * (∑ i ∈ Ico (𝔰.k - 1) 𝔰.r, log i.factorial) =
        f * (log (𝔰.k - 1).factorial + ∑ i ∈ Ico 𝔰.k 𝔰.r, log i.factorial) := by
    rw [← sum_Ico_consecutive (fun i : ℕ ↦ log i.factorial) (Nat.sub_le 𝔰.k 1) k_le_r,
      𝔰.k.Ico_pred_singleton k_pos, sum_singleton]
  have h_ratio := S.mainSecondMoment_div_identitySecondMoment_eq_of_sourceLevel h_source
  rw [S.relIndex_latticeStabilizer_of_splitSquarefree h_split h_places] at h_ratio
  rw [h_ratio, h_order]
  simp only [eq_tsub_of_add_eq h_rank] at *
  -- The common factorial sum cancels by `factorial_split`.
  simp (disch := intros; first | positivity | omega) only [log_div, log_mul, log_pow, log_sqrt,
    sum_add_distrib, sum_const, Finset.card_range, nsmul_eq_mul, sum_range_id, ← Nat.choose_two_right,
    card_univ, lower, abs_le, ↓sum_Ico_eq_sub, Set.mem_Icc, sum_sub_distrib, ← mul_sum,
    ← sum_mul, ← Nat.cast_sum _ (·)] at *
  have h_card : Fintype.card (InfinitePlace E) = Core.numInfPlaces E := rfl
  simp only [h_card] at h_degree
  push_cast (disch := omega) [Nat.cast_choose_two, ← add_assoc, m, f] at *
  constructor <;> linarith

/-- The split squarefree level and the bounds for the moments and local coordinates give
the standing hypotheses of the Bessel series. The same level index controls both the
relative-index lower bound and the frame-mass bound for the scaled Siegel constant. -/
lemma hasLevelAndSizeBounds_of_splitSquarefree
    {P : Parameters} {s : ℕ} {𝔰 : Shape} (S : BesselSeriesData (P.E s) 𝔰)
    {Q : Finset (FinPlace (P.E s))} {a : ℕ}
    (hδ : S.deltaE = P.deltaE s)
    (h_source : S.sourceLevel = S.principalLevel.comap S.inclHFin)
    (h_reduction : Function.Surjective S.reduction)
    (h_split : IsSplitSquarefree Q (S.N : P.E s) S.piN)
    (h_card : Q.card = Core.numInfPlaces (P.E s))
    (h_delta : ∀ v, ‖Φ v S.deltaE.val‖ ≤ S.b)
    (h_M : ∀ v, 1 ≤ |S.realM v| ∧ |S.realM v| ≤ S.b ^ 23)
    (h_level : log S.N ≤ (60 * 𝔰.n : ℕ) * log S.b)
    (h_energy : 0 < S.identitySecondMoment)
    (h_ratio : S.mainSecondMoment / S.identitySecondMoment ∈
      Set.Icc (S.b ^ (11 * (𝔰.k * Core.numInfPlaces (P.E s))))
        ((S.M / S.b ^ 6) ^ (𝔰.k * Core.numInfPlaces (P.E s))))
    (h_local : ∀ v, Fintype.card (S.besselSystem v).Index ≤ (𝔰.k + a) ^ 𝔰.k)
    (h_local_size : (𝔰.k + a : ℝ) ≤ S.b ^ 2) (h_b : 2 ≤ S.b)
    (h_places : 8 * Core.numInfPlaces (P.E s) ≤ 2 ^ 𝔰.ϱ)
    (h_rank : 4 * 𝔰.ϱ + 12 ≤ 𝔰.k)
    (h_budget : ((𝔰.r : ℝ) - 𝔰.k) * (2 / 2 ^ 𝔰.ϱ) +
      2 * (Core.numInfPlaces (P.E s) * (2 / S.N)) ≤ 2 * S.b⁻¹ ^ 9 / (S.b⁻¹ ^ 9 + 2)) :
    S.HasLevelAndSizeBounds := by
  have hb : 0 < S.b := zero_lt_one.trans_le S.one_le_b
  have h_index := S.relIndex_latticeStabilizer_of_splitSquarefree h_split h_card
  refine
    { sourceLevel_eq := h_source
      reduction_surjective := h_reduction
      norm_deltaE_le := h_delta
      one_le_abs_realM := fun v ↦ (h_M v).1
      abs_realM_le := fun v ↦ (h_M v).2
      N_le := ?_
      mul_identitySecondMoment_le := (le_div_iff₀ h_energy).1 h_ratio.1
      mainSecondMoment_le := (div_le_iff₀ h_energy).1 h_ratio.2
      card_besselCoord_le := ?_
      le_relIndex := ?_
      scaledSiegelConst_le := ?_ }
  · rw [← log_le_log_iff (Nat.cast_pos.2 S.N_prime.pos) (pow_pos hb _), log_pow]
    exact h_level
  · refine S.card_besselCoord_le_pow_of_local_bound fun v ↦ ?_
    calc (Fintype.card (S.besselSystem v).Index : ℝ)
      _ ≤ (𝔰.k + a : ℝ) ^ 𝔰.k := by exact_mod_cast h_local v
      _ ≤ (S.b ^ 2) ^ 𝔰.k := pow_le_pow_left₀ (by positivity) h_local_size _
      _ = S.b ^ (2 * 𝔰.k) := by rw [pow_mul]
  · rw [h_index]
    have hk : 0 < 𝔰.k := Fintype.card_pos_iff.2 ⟨𝔰.k₀⟩
    have h_pow : (2 : ℝ) ≤ S.N ^ 𝔰.k :=
      mod_cast S.N_prime.two_le.trans (Nat.le_self_pow hk.ne' _)
    exact pow_le_pow_left₀ (by positivity) (div_le_sub_one_of_two_le h_pow h_b) _
  · have h_bound := S.card_mul_card_classes_mul_prod_le hδ h_source
      h_index h_places h_rank h_budget
    let scale : ℝ := S.besselDegree * 𝔰.openCellConst ^ Core.numInfPlaces (P.E s) /
      volÔ (P.E s) ^ 𝔰.n * (S.unipotentCovolume * S.frameScaleProd / Fintype.card S.BesselCoord) ^ 2
    have h_vol : (0 : ℝ) < volÔ (P.E s) := by
      rw [volÔ_eq]
      positivity [rootDiscr_pos (P.E s)]
    have h_scale : 0 ≤ scale := by
      dsimp [scale]
      positivity [S.besselDegree_pos, 𝔰.openCellConst_pos]
    rw [S.scaledSiegelConst_eq_mul_prod_frameMass hδ]
    exact (mul_le_mul_of_nonneg_right h_bound h_scale).trans_eq (by dsimp [scale]; ring)

end PoincareMap.BesselSeriesData

/-! ## Standard data -/

namespace New.Data

open Finset Real Filling BesselSeriesData Subgroup MulAction Fintype Shape NeZero NumberField

variable {P : Parameters} (D : Data P)

/-- The degree `D.filling.besselDegree` of the Bessel systems of `D` is the exponential of the sum,
over the infinite places `v` and over `k - 1 ≤ l < r`, of `∑_{i<l} log (ς_i - ς_l) - log l!`. Here
`ς = targetParameterAt D.k (D.weight v) D.halfGap` is the sequence of `r = D.r` entries from which the Harish-Chandra
parameters at `v` are read off, and `k = D.k`. -/
lemma filling_besselDegree_eq_exp_sum :
    D.filling.besselDegree = exp (∑ v : D.Φ, ∑ l ∈ Ico (D.k - 1) D.r,
      ((∑ i ∈ range l,
        log (targetParameterAt D.k (D.weight v) D.halfGap i -
          targetParameterAt D.k (D.weight v) D.halfGap l)) - Real.log (Nat.factorial l))) := by
  have h_gap : D.k < D.halfGap := by have := D.k_add_t_add_one_le_halfGap; omega
  rw [BesselSeriesData.besselDegree, exp_sum]
  exact prod_congr rfl fun v _ ↦
    (D.filling_fits.isDiscreteSeriesBessel v).deg_eq.trans
      (DiscreteSeries.weylDimensionPoly_paramWAt_eq_exp_sum D.basisNumber h_gap)

/-- The logarithm of the degree of the Bessel systems of `D`, plus `f` times the sum of `log l!`
over `k − 1 ≤ l < r`, lies between `∑_v m (k − 1) log W_v` and `∑_v m r (log W_v + 1/x)`. Here `v`
runs over the `f` infinite places, `k` is the rank of `X₀`, `r` is the number of entries of the
target parameter, `m = r - k + 1`, `x` is the parameter `D.x` of the data and `W_v` is
`D.weight v`. -/
lemma log_filling_besselDegree_mem_Icc :
    Real.log D.filling.besselDegree + D.f * (∑ l ∈ Ico (D.k - 1) D.r, Real.log (Nat.factorial l)) ∈ Set.Icc
      (∑ v : D.Φ, D.m * ((D.k - 1) * Real.log (D.weight v)))
      (∑ v : D.Φ, D.m * (D.r * (Real.log (D.weight v) + D.x⁻¹))) := by
  refine log_degree_add_factorialSum_mem_Icc D.weight D.k_pos D.r_add_one
    (by have := D.k_add_t_add_one_le_halfGap; omega) (fun v ↦ ?_) (fun v {j} hj ↦ ?_)
    D.filling_besselDegree_eq_exp_sum
  · exact_mod_cast (HasLogBound.pos D : (0 : ℝ) < D.weight v)
  · exact D.log_liftWeight_le (by omega) v

/-- Up to a factor `b ^ (± k f / 4)`, the ratio of the main second moment to the identity second
moment is `(M b ^ (-15 / 2)) ^ (k f) d ((k - 1)!) ^ f`. Here `b` is the weight at the `b`-places of
the admissible data `D`, `M = p₀ p₁` is the principal level, `d` is the number of coordinates of the
tensor product of the Bessel systems, `k` is the rank of `X₀` and `f` is the number of infinite
places. The statement is for the logarithms, with `D.logB = log b`. -/
lemma abs_log_mainSecondMoment_div_identitySecondMoment_sub_le :
    |log (D.filling.mainSecondMoment / D.filling.identitySecondMoment) -
        (D.f * D.k * (log D.M - 15 / 2 * D.logB) +
          log (Fintype.card D.filling.BesselCoord * (D.k - 1).factorial ^ D.f))| ≤
      D.f * D.k * D.logB / 4 := by
  have h_rank : D.shape.k = D.k := card_columnBasisIndex_stage_zero D.t D.k_pos
  have h_r : D.shape.r = D.r := D.card_rowIndex
  have h_m : 2 * D.shape.ϱ + 2 = D.m := D.m_eq_two_mul_varrho_add_two.symm
  have h_b : D.filling.b = D.b := rfl
  have h_M : D.filling.M = D.M := rfl
  have h_N : D.filling.N = D.N := rfl
  have h_log_b : log D.filling.b = D.logB := by rw [h_b, log_exp]
  have h_mod := Parameters.modEq_one_of_q₂_sq (P := P) (s := D.towerExp) D.N_modEq_one_q₂_sq
  rw [← h_rank, ← h_M, ← h_log_b]
  refine D.filling.abs_log_mainSecondMoment_div_identitySecondMoment_sub_le_of_splitSquarefree
    D.weight D.levelX_zero_eq_comap
    (Seesaw.isSplitSquarefree_principalIdeleOfNormEq h_mod D.piN_mul_star)
    (card_placesDividingLevelGenerator h_mod D.piN_mul_star) D.x⁻¹ ?_ ?_ ?_ ?_ ?_
  · exact D.nat_le_of_hasLogBound
  · rw [h_r, h_rank, h_b, h_N]
    exact D.le_of_hasLogBound
  · simpa only [h_m, h_b, h_M, h_N, log_exp, Parameters.logLevelMin] using! D.log_N_mem
  · simpa only [h_m, h_r, h_rank] using D.log_filling_besselDegree_mem_Icc
  · simp only [h_m, h_r, h_rank, h_b, h_M, log_exp]
    exact le_sub_iff_add_le.mpr D.le_of_hasLogBound

/-- For admissible data `D`, the ratio of the main second moment to the identity second moment lies
between `b ^ (11 k f)` and `(M / b ^ 6) ^ (k f)`. Here `b = D.b` is the weight at the `b`-places,
`M = p₀ p₁` is the principal level, `k` the rank of `X₀` and `f` the number of infinite places. -/
theorem mainSecondMoment_div_identitySecondMoment_mem_Icc :
    D.filling.mainSecondMoment / D.filling.identitySecondMoment ∈
      Set.Icc (D.b ^ (11 * (D.k * D.f))) ((D.M / D.b ^ 6) ^ (D.k * D.f)) := by
  have h_rank : D.shape.k = D.k := card_columnBasisIndex_stage_zero D.t D.k_pos
  have h_b : D.filling.b = D.b := rfl
  have h_M : D.filling.M = D.M := rfl
  have h_mod := Parameters.modEq_one_of_q₂_sq (P := P) (s := D.towerExp) D.N_modEq_one_q₂_sq
  rw [← h_rank, ← h_b, ← h_M]
  refine D.filling.mainSecondMoment_div_identitySecondMoment_mem_Icc_of_splitSquarefree (a := D.a)
    D.levelX_zero_eq_comap (Seesaw.isSplitSquarefree_principalIdeleOfNormEq h_mod D.piN_mul_star)
    (card_placesDividingLevelGenerator h_mod D.piN_mul_star) ?_ ?_ ?_
  · intro v
    rw [h_rank]
    exact (D.filling_fits.isDiscreteSeriesBessel v).card_index_le_add_pow_of_columnCountAt h_rank
      (one_lt_rank_of_liftBounds D.ten_thousand_le_m D.hundred_mul_m_le_k)
      (by by_cases hv : v ∈ D.aPlaces <;> simp [firstRowExcessAt, hv])
  · rw [h_rank, h_b]
    exact D.le_of_hasLogBound
  · simpa only [h_rank, h_b, h_M, log_exp] using
      D.abs_log_mainSecondMoment_div_identitySecondMoment_sub_le

/-- The filling data of `D` satisfy the standing level and size hypotheses of the Bessel series. -/
instance : D.filling.HasLevelAndSizeBounds := by
  have h_rank : D.shape.k = D.k := card_columnBasisIndex_stage_zero D.t D.k_pos
  have h_varpi (v : InfinitePlace D.E) :
      ‖Φ v D.filling.deltaE.val‖ = v (P.deltaE D.towerExp).val := by
    rw [← InfinitePlace.apply, mk_Φ]
    rfl
  have h_kappa (v : InfinitePlace D.E) :
      |D.filling.realM v| = D.M * v (P.deltaE D.towerExp).val / (2 * π) := by
    rw [abs_realM_eq, ← h_varpi v]
    rfl
  have h_log : log D.N ≤ 30 * (2 * D.ϱ + 2) * D.logB := by
    have hm : 2 ≤ D.m := by linarith [D.ten_thousand_le_m]
    have h_min := P.logLevelMin_mem_Icc (s := D.towerExp) hm D.le_of_hasLogBound
      (fun τ ↦ ⟨D.le_of_hasLogBound, D.weight_le_b τ⟩) D.M_mem_Icc D.le_of_hasLogBound
    have h := NumberFields.log_level_mem_Icc_of_window h_min D.log_N_mem D.le_of_hasLogBound
    simpa [D.m_eq_two_mul_varrho_add_two] using h.2
  have h_b : D.filling.b = D.b := rfl
  have h_N : D.filling.N = D.N := rfl
  have h_M : D.filling.M = D.M := rfl
  have h_local (v : D.Φ) : Fintype.card (D.filling.besselSystem v).Index ≤ (D.shape.k + D.a) ^ D.shape.k := by
    have h_bound := (D.filling_fits.isDiscreteSeriesBessel v).card_index_le_add_pow_of_columnCountAt
      h_rank (one_lt_rank_of_liftBounds D.ten_thousand_le_m D.hundred_mul_m_le_k)
      (a := D.a) (by by_cases hv : v ∈ D.aPlaces <;> simp [firstRowExcessAt, hv])
    simpa only [h_rank] using h_bound
  have h_mod := Parameters.modEq_one_of_q₂_sq (P := P) (s := D.towerExp) D.N_modEq_one_q₂_sq
  refine D.filling.hasLevelAndSizeBounds_of_splitSquarefree (a := D.a) rfl D.levelX_zero_eq_comap
    D.filling_fits.reduction_surjective
    (Seesaw.isSplitSquarefree_principalIdeleOfNormEq h_mod D.piN_mul_star)
    (card_placesDividingLevelGenerator h_mod D.piN_mul_star)
    (fun v ↦ by rw [h_varpi, h_b]; exact D.le_of_hasLogBound)
    (fun v ↦ by rw [h_kappa, h_b]; exact ⟨D.le_of_hasLogBound, D.le_of_hasLogBound⟩)
    ?_ (mul_pos (Nat.cast_pos.2 Nat.card_pos) (Nat.cast_pos.2 D.filling_fits.finrank_levelSpace_eq_sourceDim.2.2))
    (by rw [h_rank, h_b, h_M]; exact D.mainSecondMoment_div_identitySecondMoment_mem_Icc)
    h_local (by rw [h_rank, h_b]; exact D.le_of_hasLogBound) (by rw [h_b]; exact D.le_of_hasLogBound)
    D.nat_le_of_hasLogBound (by simpa only [h_rank] using (D.nat_le_of_hasLogBound : 4 * D.ϱ + 12 ≤ D.k)) ?_
  · rw [h_N, h_b, log_exp]
    have h_rhs : (30 * (2 * D.ϱ + 2) * D.logB : ℝ) = (60 * D.shape.n : ℕ) * D.logB := by
      simp only [Shape.n, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]
      ring
    exact h_log.trans_eq h_rhs
  · have h_budget : ((D.r : ℝ) - D.k) * (2 / 2 ^ D.ϱ) + 2 * (D.f * (2 / D.N)) ≤
        2 * D.b⁻¹ ^ 9 / (D.b⁻¹ ^ 9 + 2) := D.le_of_hasLogBound
    simpa only [Shape.r, h_rank, D.card_rowIndex, h_N, h_b] using h_budget

end New.Data

end
