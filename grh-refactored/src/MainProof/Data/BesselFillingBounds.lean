module

public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelN.Idele
public import AutomorphicTheory.Weil.YoungDiagram.Grids.DescentCentres
public import MainProof.Data.GridCentres
public import MainProof.LowerBound.NormalizedChainVolume.IndexCounts
public import MainProof.Data.PrincipalForms
public import MainProof.Data.TwistLevelPlaces
public import MainProof.Data.GradedLiftSpaces
public import AutomorphicTheory.ThetaLift.DescentPair.AuxiliaryPair
public import AutomorphicTheory.ThetaLift.SingleLifts.SignedBlockDescentPair
public import AutomorphicTheory.ThetaLift.SingleLifts.DescentPairOfData
public import Representations.SchurModule.YoungDiagram.Weights.Weights
public import MainProof.Data.GoodProjection -- shake: keep
public import Foundations.LinearAlgebra.General.Groups.IndexOfProduct
public import KeyTheorems.PoincareMap.SiegelWeil.OneVector.FrameMass
public import MainProof.Data.LocalBesselSystems
public import KeyTheorems.PoincareMap.SiegelWeil.OneVector.ScaledSiegelConst
public import KeyTheorems.PoincareMap.SiegelWeil.OneVector.ClassFrameMass
public import KeyTheorems.PoincareMap.Series.FillingClassMass
public import KeyTheorems.PoincareMap.Series.FillingLevelIndex
public import KeyTheorems.PoincareMap.Series.PoincareSeries
public import KeyTheorems.PoincareMap.Terms.Contributing.ReducedGroups
public import MainProof.Data.LiftTowerGrading
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelM.ChosenIdeles
public import NumberTheory.NumberFields.Adelic.Adeles.Modulus
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelM.ChosenPlaceIdeal
public import MainProof.Data.ChosenResidueGroupOrders
public import AutomorphicTheory.ThetaLift.Kernels.ArithmeticScaleBounds
public import NumberTheory.ClassField.NumberTheory.Twists.TameTwists
public import MainProof.Data.Size
public import AutomorphicTheory.ThetaLift.Kernels.JetRowCosts
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelM.ChosenPlaceFamily
public import MainProof.Data.LevelMChosenPlaces
public import MainProof.Data.TargetParameter
public import MainProof.Data.RowLiftData
public import MainProof.Data.RowIndices
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelN.Residues
public import MainProof.Data.LiftRanks
public import MainProof.Data.SourceLevel
public import MainProof.Data.SourceFormSpace
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelN.ScalarFinAtPlace
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelN.SplitPrimeValuations
public import NumberTheory.CyclotomicTower.NumberTheory.Field.SplitPrimePlaces
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelN.MatrixReduction
public import Foundations.LinearAlgebra.General.LinearAlgebra.TensorChains
public import AutomorphicTheory.AutomorphicForm.Spaces.GradedLattices
public import Representations.UnitaryGroups.Weil.Periods.Grading
public import MainProof.LowerBound.SpanningAuxiliaryForms.Parameters
public import AutomorphicTheory.AutomorphicForm.General.ChosenPlaceLevel
public import MainProof.Data.LevelPrimes
public import AutomorphicTheory.AutomorphicForm.General.CentralTranslation
public import AutomorphicTheory.AutomorphicForm.General.CyclicAverages
public import AutomorphicTheory.AutomorphicForm.General.LocalScalingUnits
public import AutomorphicTheory.AutomorphicForm.Adelic.AutomorphicForms.HeckeEigenforms
public import MainProof.Data.Sizes.ScaleAndTowerBounds
public import AutomorphicTheory.AutomorphicForm.SourceForms.RamificationProjection
public import KeyTheorems.PoincareMap.BesselPoincare.LevelAndVolume

/-!
# Filling data for admissible data: fit to Y₀, Bessel bounds, standing hypotheses

For admissible data `D`, the file shows that the filling data `AdmissibleData.filling` fit the space `Y₀`.
It also shows that they satisfy the standing hypotheses `PoincareMap.BesselSeriesData.HasLevelAndSizeBounds`, so that the
general filling theorem applies.

## Main definitions and results

* `AdmissibleData.filling_fits`: the filling data `AdmissibleData.filling` fit the space `Y₀`
  (`PoincareMap.BesselSeriesData.MatchesGradedSpace`).
* `PoincareMap.BesselSeriesData.MatchesGradedSpace.translatedSourceFormCoords`: source forms in
  coordinates after translation, indexed by pairs (class, Bessel coordinate).
* `AdmissibleData.goodProjTranslate`: the map from forms of level `M` on `Y₀` to the image of the good
  idempotent `AdmissibleData.e₀`. It is a translation followed by this idempotent, scaled by the order of
  the finite group `𝖦`.
* `PoincareMap.BesselSeriesData.card_besselCoord_le_pow_of_local_bound`: the Bessel system at one
  place has at most `b ^ (2 k)` coordinates, and their tensor product at most `b ^ (2 k f)`.
* `AdmissibleData.log_filling_besselDegree_mem_Icc`: two-sided bounds for the logarithm of the degree of
  the Bessel systems.
* `PoincareMap.BesselSeriesData.card_mul_card_classes_mul_prod_le`,
  `PoincareMap.BesselSeriesData.card_sq_mul_mass_mul_prod_le`: two
  products built from group orders, class number, masses, dimensions and degrees are at most
  `(1 + b⁻⁹)` times `PoincareMap.BesselSeriesData.mainSecondMoment`.

| Notation | Meaning |
|---|---|
| `𝔰` | Shape giving the indices of the Bessel basis |
| `π` | Level generator as a finite idele |
| `a` | The idele used in the graded lattice basis |
| `u` | Norm-one scalar used to scale the graded basis |

Notions from other files:
* `AdmissibleData.spaceY`: for an index `j`, the hermitian space `Y_j` with its adelic frame, hence its
  lattice `𝖬_j`. The Gram matrix below the cutoff is given by `AdmissibleData.spaceY_gram_eq` and
  the finite basis by `AdmissibleData.spaceY_xFin_eq`. Only `j = 0` occurs in this file.
* `AdmissibleData.chosenGL`: The finite group 𝖦 = ∏ GL_r(𝔽_w), over the chosen places w above p₀ and p₁.
* `SchurModule.targetParameterAt`: The entry i (from 0) of the target parameter at v: k/2 − 1 − i for
  i < k − 1, and Δ/2 − w_{i+2−k}(v) otherwise, where Δ/2 = `D.halfGap` and
  w_j(v) = `D.liftWeight j v`.
* `PoincareMap.BesselSeriesData.besselDegree`: The product over infinite places of the degrees of the Bessel systems.
* `Parameters.logLevelMin`: a number `λ`, built from the mean of the `log (D.weight v)`, from
  `log (M rootDisc / 2π)` and from `log b`, with `λ ≤ log N ≤ λ + √(log b)`.
-/

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section

open Selmer

open PoincareMap

noncomputable section

/-! ## Fit to Y₀, source forms in coordinates and the projection to target forms -/

namespace AdmissibleData

open Matrix Shape Unitary Units

variable {P : Parameters} (D : AdmissibleData P)

/-- The filling data of D fit the hermitian space Y₀ = `D.spaceY 0` in the sense of
`PoincareMap.BesselSeriesData.MatchesGradedSpace`. -/
lemma filling_fits :
    D.filling.MatchesGradedSpace (D.spaceY 0) D.paramW (columnCountsAt D.k D.t D.gap (D.liftWeight 1) (firstRowExcessAt D.aPlaces D.a)) (D.gradingY 0)
      (scalarFin D.shape.κ (D.latticeScale 0))⁻¹ (Unitary.toUnits (D.latticeScale 0))
      (D.spaceYFiniteChange 0 D.nat_le_of_hasLogBound) := by
  have h_point : (D.spaceY 0).xFin.val =
      gradedLatticeBasis D.shape.besselIndexEquiv (NumberFields.divideByStarGeneratorIdele D.piM D.piM_ne_zero (fun _ h ↦ AdmissibleData.IsChosen.not_star (D := D) h) WeilData.α) (Seesaw.principalIdeleOfNormEq D.piN_mul_star) (D.latticeScale 0) *
        (D.spaceYFiniteChange 0 D.nat_le_of_hasLogBound).val :=
    D.spaceY_xFin_eq 0 D.nat_le_of_hasLogBound
  rw [gradedLatticeBasis_eq_smul_toBesselH_mul_besselLatticeBasis
    (I := D.InitIndex 0) D.shape.ϱ (N := (D.N : 𝔸f D.E))] at h_point
  exact
    { isDiscreteSeriesBessel := D.isDiscreteSeriesBessel_filling_besselSystem
      index_eq := rfl
      isIdempotentKernel := D.isCuspKernel_typeKernel_paramW.1
      point_mem := D.spaceYFiniteChange_mem 0 D.nat_le_of_hasLogBound
      point_spec := fun i w ↦ D.spaceYFiniteChange_spec 0 D.nat_le_of_hasLogBound ⟨i, w⟩
      point_eq := Units.ext h_point
      central a := (Seesaw.commute_scalarFin a).inv_left }

end AdmissibleData

/-!
## Number of classes, mean values and the standing hypotheses

The ratio of the main second moment to the second moment of the Bessel group is computed exactly
(`PoincareMap.BesselSeriesData.mainSecondMoment_div_identitySecondMoment_eq_of_sourceLevel`). The sizes of the degree, of the ratio of
the masses and of `N` then give the range of this ratio
(`AdmissibleData.mainSecondMoment_div_identitySecondMoment_mem_Icc`).
-/

namespace PoincareMap.BesselSeriesData

open Finset Real Filling Subgroup MulAction Fintype Shape NumberField Seesaw

/-- The split squarefree level gives the bound for `S.scaledSiegelConst` in terms of
`(1 + S.b⁻¹ ^ 9) * S.mainSecondMoment` and the frame normalization. -/
private lemma scaledSiegelConst_le_of_splitSquarefree
    {P : Parameters} {s : ℕ} {𝔰 : Shape} (S : BesselSeriesData (P.E s) 𝔰)
    {Q : Finset (FinPlace (P.E s))}
    (hδ : S.deltaE = P.deltaE s)
    (h_source : S.sourceLevel = S.principalLevel.comap S.inclHFin)
    (h_split : IsSplitSquarefree Q (S.N : P.E s) S.piN)
    (h_card : Q.card = Core.numInfPlaces (P.E s))
    (h_places : 8 * Core.numInfPlaces (P.E s) ≤ 2 ^ 𝔰.ϱ)
    (h_rank : 4 * 𝔰.ϱ + 12 ≤ 𝔰.k)
    (h_budget : ((𝔰.r : ℝ) - 𝔰.k) * (2 / 2 ^ 𝔰.ϱ) +
      2 * (Core.numInfPlaces (P.E s) * (2 / S.N)) ≤ 2 * S.b⁻¹ ^ 9 / (S.b⁻¹ ^ 9 + 2)) :
    S.scaledSiegelConst ≤
      (1 + S.b⁻¹ ^ 9) * S.mainSecondMoment * S.besselDegree *
        𝔰.openCellConst ^ Core.numInfPlaces (P.E s) / volÔ (P.E s) ^ 𝔰.n *
        (S.unipotentCovolume * S.frameScaleProd / Fintype.card S.BesselCoord) ^ 2 := by
  have h_bound := S.card_mul_card_classes_mul_prod_le hδ h_source
    (S.relIndex_latticeStabilizer_of_splitSquarefree h_split h_card) h_places h_rank h_budget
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

namespace AdmissibleData

open Finset Real Filling BesselSeriesData Subgroup MulAction Fintype Shape NeZero NumberField

variable {P : Parameters} (D : AdmissibleData P)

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
  have h_mod := Parameters.modEq_one_of_q₂_sq (P := P) (s := D.towerExp) D.N_modEq_one_q₂_sq
  let lower := P.logLevelMin D.towerExp D.m D.weight D.M D.logB
  have h_mass : ((D.shape.r : ℝ) - D.shape.k) * (2 / 2 ^ D.shape.ϱ) +
      2 * (D.f * (2 / D.filling.N)) ≤
        2 * D.filling.b⁻¹ ^ 9 / (D.filling.b⁻¹ ^ 9 + 2) := by
    rw [h_r, h_rank, h_b, h_N]
    exact D.le_of_hasLogBound
  have h_bound := D.filling.abs_log_mainSecondMoment_div_identitySecondMoment_sub_le_of_splitSquarefree
    D.weight D.levelX_zero_eq_comap
    (Seesaw.isSplitSquarefree_principalIdeleOfNormEq h_mod D.piN_mul_star)
    (card_placesDividingLevelGenerator h_mod D.piN_mul_star) D.x⁻¹ lower (√D.logB)
    D.nat_le_of_hasLogBound h_mass (by simpa only [h_N, lower, AdmissibleData.M] using D.log_N_mem)
    (by simpa only [h_m, h_r, h_rank] using D.log_filling_besselDegree_mem_Icc)
  dsimp only at h_bound
  have h_center :
      lower - ((2 * D.shape.ϱ + 2 : ℕ) *
        ((∑ v : D.Φ, log (D.weight v)) / D.f) +
        ((2 * D.shape.ϱ + 2 : ℕ) - 1) * log (D.filling.M * rootDiscr D.E / (2 * π))) =
          -(15 / 2 * D.logB) := by
    simp only [lower, Parameters.logLevelMin, h_m, h_M]
    ring
  rw [h_center, ← sub_eq_add_neg] at h_bound
  rw [← h_rank, ← h_M]
  refine h_bound.trans ?_
  simp only [h_m, h_r, h_rank, h_b, h_M]
  exact (add_comm _ _).le.trans D.le_of_hasLogBound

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
  have h_split := Seesaw.isSplitSquarefree_principalIdeleOfNormEq h_mod D.piN_mul_star
  have h_card := card_placesDividingLevelGenerator h_mod D.piN_mul_star
  have h_energy : 0 < D.filling.identitySecondMoment :=
    mul_pos (Nat.cast_pos.2 Nat.card_pos) (Nat.cast_pos.2 D.filling_fits.finrank_levelSpace_eq_sourceDim.2.2)
  have h_moments := D.mainSecondMoment_div_identitySecondMoment_mem_Icc
  rw [← h_rank, ← h_b, ← h_M] at h_moments
  refine
    { sourceLevel_eq := D.levelX_zero_eq_comap
      reduction_surjective := D.filling_fits.reduction_surjective
      norm_deltaE_le := fun v ↦ by rw [h_varpi, h_b]; exact D.le_of_hasLogBound
      one_le_abs_realM := fun v ↦ by rw [h_kappa]; exact D.le_of_hasLogBound
      abs_realM_le := fun v ↦ by rw [h_kappa, h_b]; exact D.le_of_hasLogBound
      N_le := ?_
      mul_identitySecondMoment_le := (le_div_iff₀ h_energy).1 h_moments.1
      mainSecondMoment_le := (div_le_iff₀ h_energy).1 h_moments.2
      card_besselCoord_le := ?_
      le_relIndex := ?_
      scaledSiegelConst_le := ?_ }
  · have hb : 0 < D.filling.b := zero_lt_one.trans_le D.filling.one_le_b
    rw [← log_le_log_iff (Nat.cast_pos.2 D.filling.N_prime.pos) (pow_pos hb _), log_pow,
      h_N, h_b, log_exp]
    have h_rhs : (30 * (2 * D.ϱ + 2) * D.logB : ℝ) = (60 * D.shape.n : ℕ) * D.logB := by
      simp only [Shape.n, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]
      ring
    exact h_log.trans_eq h_rhs
  · have h_size : (D.shape.k + D.a : ℝ) ≤ D.filling.b ^ 2 := by
      rw [h_rank, h_b]
      exact D.le_of_hasLogBound
    refine D.filling.card_besselCoord_le_pow_of_local_bound fun v ↦ ?_
    calc (Fintype.card (D.filling.besselSystem v).Index : ℝ)
      _ ≤ (D.shape.k + D.a : ℝ) ^ D.shape.k := by exact_mod_cast h_local v
      _ ≤ (D.filling.b ^ 2) ^ D.shape.k := pow_le_pow_left₀ (by positivity) h_size _
      _ = D.filling.b ^ (2 * D.shape.k) := by rw [pow_mul]
  · rw [D.filling.relIndex_latticeStabilizer_of_splitSquarefree h_split h_card]
    have h_pow : (2 : ℝ) ≤ D.filling.N ^ D.shape.k := by
      rw [h_rank]
      exact_mod_cast D.filling.N_prime.two_le.trans (Nat.le_self_pow D.k_pos.ne' _)
    have h_large : (2 : ℝ) ≤ D.filling.b := by rw [h_b]; exact D.le_of_hasLogBound
    exact pow_le_pow_left₀ (by positivity) (div_le_sub_one_of_two_le h_pow h_large) _
  · refine D.filling.scaledSiegelConst_le_of_splitSquarefree rfl D.levelX_zero_eq_comap h_split h_card
      D.nat_le_of_hasLogBound (by simpa only [h_rank] using
        (D.nat_le_of_hasLogBound : 4 * D.ϱ + 12 ≤ D.k)) ?_
    have h_budget : ((D.r : ℝ) - D.k) * (2 / 2 ^ D.ϱ) + 2 * (D.f * (2 / D.N)) ≤
        2 * D.b⁻¹ ^ 9 / (D.b⁻¹ ^ 9 + 2) := D.le_of_hasLogBound
    simpa only [Shape.r, h_rank, D.card_rowIndex, h_N, h_b] using h_budget

end AdmissibleData

end
