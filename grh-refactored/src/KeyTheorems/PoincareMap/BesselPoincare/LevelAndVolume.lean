module

public import AutomorphicTheory.AutomorphicForm.Spaces.GradedLattices
public import AutomorphicTheory.Weil.YoungDiagram.Grids.DescentCentres
public import AutomorphicTheory.Weil.YoungDiagram.Grids.GridCentres
public import Foundations.Analysis.General.Analysis.LogEstimates
public import KeyTheorems.PoincareMap.RealPlace.Basic.FrameLattice
public import KeyTheorems.PoincareMap.Series.FillingClassMass
public import KeyTheorems.PoincareMap.Series.FillingLevelIndex
public import KeyTheorems.PoincareMap.Series.PoincareSeries
public import KeyTheorems.PoincareMap.SiegelWeil.OneVector.FrameMass
public import Representations.SchurModule.YoungDiagram.Weights.WeightColumns

/-! # Bessel lattice, degree and split-level moment bounds -/

open Analysis AutomorphicForm DiscreteSeries MatrixAlgebra NumberFields SchurModule UnitaryGroups Weil

@[expose] public section

noncomputable section

/-! ## Comparing the graded and Bessel lattice bases -/

namespace PoincareMap

open Matrix Shape Unitary Units

/-- `gradedLatticeBasis 𝔰.besselIndexEquiv a π u = (u • H(u⁻¹) * Bπ).val`,
where `Bπ` is the Bessel lattice basis and `H` embeds the scalar action on the middle block. -/
lemma gradedLatticeBasis_eq_smul_toBesselH_mul_besselLatticeBasis
    {E I : Type} [Field E] [CMType E] [Fintype I] [DecidableEq I]
    (ϱ : ℕ) (a π : (𝔸f E)ˣ) (N : 𝔸f E) (u : unitary (𝔸f E)) :
    let 𝔰 : Shape := { ϱ := ϱ, κ := I ⊕ Unit, k₀ := Sum.inr () }
    gradedLatticeBasis 𝔰.besselIndexEquiv a π u =
      (Unitary.toUnits u • (toBesselH 𝔰 N (scalarFin 𝔰.κ u)⁻¹).1 * besselLatticeBasis 𝔰 π).1 := by
  intro 𝔰
  let c : 𝔸f E := u.val
  have h_prod :
      (toBesselH 𝔰 N (scalarFin 𝔰.κ u)⁻¹).1.1 * (besselLatticeBasis 𝔰 π).1 =
        fromBlocks 1 0 0 (fromBlocks
          (fromBlocks (star c • Filling.scaleAt (star π⁻¹.1) 𝔰.k₀) 0
            (of fun (_ : Unit) (j : 𝔰.κ) ↦ if j = 𝔰.k₀ then (π * star π)⁻¹.1 else 0) 1)
          0 0 1) := by
    have h_embed (g : Gf E 𝔰.κ) : (toBesselH 𝔰 N g).1.1 =
        fromBlocks 1 0 0 (fromBlocks (fromBlocks g.1.1 0 0 1) 0 0 1) := rfl
    rw [h_embed, ← map_inv]
    simp [c, besselLatticeBasis, fromBlocks_multiply, scalarFin,
      ← Unitary.star_eq_inv, smul_eq_diagonal_mul]
  have h_unit (x : 𝔸f E) : c * (star c * x) = x := by simp [c, ← mul_assoc]
  rw [Units.val_mul, Units.val_smul, smul_mul_assoc, h_prod]
  simp [c, 𝔰, h_unit, ← ext_iff, besselIndexEquiv, gradedLatticeBasis, diagonal_apply, smul_def,
    fromBlocks_smul, Matrix.one_apply, Fin.ext_iff, Fin.val_rev]
  and_intros <;> grind

end PoincareMap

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
two ends of the range of lift weights. -/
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
main and identity second moments. The split level gives positivity via the lattice index. -/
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

/-- If `log S.N ∈ Set.Icc lower (lower + η)`, the level window contributes `f * k * η` to
the absolute error in `log (S.mainSecondMoment / S.identitySecondMoment)`.
The mass, degree and remaining logarithmic errors add to it, and the degree and mass comparisons
cancel all factorials except `(k - 1)!`. -/
lemma abs_log_mainSecondMoment_div_identitySecondMoment_sub_le_of_splitSquarefree
    {E : Type} [Field E] [CMType E] [WeilData E] {𝔰 : Shape}
    (S : BesselSeriesData E 𝔰) (weight : InfinitePlace E → ℕ) {Q : Finset (FinPlace E)}
    (h_source : S.sourceLevel = S.principalLevel.comap S.inclHFin)
    (h_split : IsSplitSquarefree Q (S.N : E) S.piN) (h_places : Q.card = Core.numInfPlaces E)
    (degreeError lower η : ℝ)
    (h_fields : 8 * Core.numInfPlaces E ≤ 2 ^ 𝔰.ϱ)
    (h_mass_budget :
      ((𝔰.r : ℝ) - 𝔰.k) * (2 / 2 ^ 𝔰.ϱ) + 2 * (Core.numInfPlaces E * (2 / S.N)) ≤
        2 * S.b⁻¹ ^ 9 / (S.b⁻¹ ^ 9 + 2))
    (h_log_N : log S.N ∈ Set.Icc lower (lower + η))
    (h_degree :
      let f := Core.numInfPlaces E
      let m := 2 * 𝔰.ϱ + 2
      log S.besselDegree + f * ∑ l ∈ Finset.Ico (𝔰.k - 1) 𝔰.r, log l.factorial ∈
        Set.Icc (∑ v : InfinitePlace E, m * ((𝔰.k - 1) * log (weight v)))
          (∑ v : InfinitePlace E, m * (𝔰.r * (log (weight v) + degreeError)))) :
    let f := Core.numInfPlaces E
    let m := 2 * 𝔰.ϱ + 2
    |log (S.mainSecondMoment / S.identitySecondMoment) -
      (f * 𝔰.k * (log S.M + (lower - (m * ((∑ v : InfinitePlace E, log (weight v)) / f) +
        (m - 1) * log (S.M * rootDiscr E / (2 * π))))) +
        log (Fintype.card S.BesselCoord * (𝔰.k - 1).factorial ^ f))| ≤
      log (1 + S.b⁻¹ ^ 9) +
        m * (m * ∑ v : InfinitePlace E, log (weight v) + f * 𝔰.r * degreeError) +
        f * 𝔰.k * η +
        |f * (m - 1) * (𝔰.ϱ * log (S.M * rootDiscr E / 2 / π) +
            log (√(rootDiscr E) / 2 / π)) - m * ∑ v : InfinitePlace E, log (weight v)| := by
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
  have log_N : (f * 𝔰.k) • log S.N ∈
      Set.Icc ((f * 𝔰.k) • lower) ((f * 𝔰.k) • (lower + η)) :=
    (nsmul_right_mono _).mapsTo_Icc h_log_N
  have log_pred_le : f • log (S.N ^ 𝔰.k - 1) ≤ f • log (S.N ^ 𝔰.k) :=
    nsmul_le_nsmul_right (log_le_log pred_pos (sub_one_lt _).le) _
  have log_ratio : f • log (S.N ^ 𝔰.k / (S.N ^ 𝔰.k - 1)) ≤ f • (2 / S.N : ℝ) :=
    nsmul_le_nsmul_right (log_natCast_pow_div_pow_sub_one_le S.N_prime.two_le k_pos) _
  have mul_mean_log_weight_eq :
      𝔰.k * m * (f * ((∑ v : InfinitePlace E, log (weight v)) / f)) =
      𝔰.k * m * ∑ v : InfinitePlace E, log (weight v) := by
    rw [mul_div_cancel₀ _ (by positivity : (f : ℝ) ≠ 0)]
  let rest : ℝ := f * (m - 1) * (𝔰.ϱ * log (S.M * rootDiscr E / 2 / π) +
      log (√(rootDiscr E) / 2 / π)) - m * ∑ v : InfinitePlace E, log (weight v)
  have ⟨h_rest_lower, h_rest_upper⟩ := abs_le.mp (le_refl |rest|)
  dsimp only [rest] at h_rest_lower h_rest_upper
  dsimp only at h_degree ⊢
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
    card_univ, abs_le, ↓sum_Ico_eq_sub, Set.mem_Icc, sum_sub_distrib, ← mul_sum,
    ← sum_mul, ← Nat.cast_sum _ (·)] at *
  have h_card : Fintype.card (InfinitePlace E) = Core.numInfPlaces E := rfl
  simp only [h_card] at h_degree
  push_cast (disch := omega) [Nat.cast_choose_two, ← add_assoc, m, f] at *
  constructor <;> linarith

end PoincareMap.BesselSeriesData

end
