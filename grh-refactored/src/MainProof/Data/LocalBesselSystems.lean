module

public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelN.Idele
public import AutomorphicTheory.Weil.YoungDiagram.Grids.DescentCentres
public import Representations.SchurModule.YoungDiagram.Sizes.SourceColumnBounds
public import MainProof.Data.IndexCounts
public import KeyTheorems.PoincareMap.BesselSeriesData.BesselLocalBounds
public import KeyTheorems.PoincareMap.RealPlace.LocalAverageData
public import Representations.DiscreteSeries.Character.FormalDegree -- shake: keep
public import AutomorphicTheory.Weil.YoungDiagram.Grids.SteepNumbering
public import MainProof.Data.RowIndices
public import MainProof.Data.LiftRanks
public import MainProof.Data.SourceLevel
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelN.ScalarFinAtPlace
public import MainProof.Data.ColumnLiftData
public import MainProof.Data.ChosenLevel
public import MainProof.Data.ChosenPlaces
public import MainProof.Data.PrimeLosses
public import NumberTheory.ClassField.NumberTheory.Twists.TameTwists
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelM.ChosenPlaceFamily
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelN.MatrixReduction
public import Representations.SchurModule.YoungDiagram.Weights.Weights
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelN.SquarefreeIdeles
public import AutomorphicTheory.AutomorphicForm.Spaces.GradedLattices
public import Representations.UnitaryGroups.Weil.Periods.Grading
public import MainProof.Data.Parameters
public import KeyTheorems.PoincareMap.RealPlace.Basic.VolumeBounds
public import KeyTheorems.PoincareMap.RealPlace.CutTailBound
public import KeyTheorems.PoincareMap.RealPlace.SchurBound
public import KeyTheorems.PoincareMap.RealPlace.SchurCoordinates
public import KeyTheorems.PoincareMap.RealPlace.DiscreteSeriesKernel
public import KeyTheorems.PoincareMap.LocalDensities.RealPlace.RealBandLimits
public import KeyTheorems.PoincareMap.Terms.Contributing.BesselCharacterAgreement
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelM.ChosenIdeles
public import NumberTheory.NumberFields.Adelic.Adeles.Modulus
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelM.ChosenPlaceIdeal
public import AutomorphicTheory.ThetaLift.Kernels.ArithmeticScaleBounds
public import MainProof.Data.Sizes.LevelPrimes
public import AutomorphicTheory.ThetaLift.Kernels.JetRowCosts
public import MainProof.Data.TargetParameter -- shake: keep
public import MainProof.Data.GradedLiftSpaces
public import KeyTheorems.PoincareMap.BesselPoincare.LocalBesselSystems
public import KeyTheorems.PoincareMap.BesselPoincare.BesselSystemFromHCParam
public import MainProof.Data.Defs
public import MainProof.Data.GridNodes
public import MainProof.Data.Sizes.Field
public import MainProof.Data.Sizes.LiftIndices
public import MainProof.Data.Sizes.LogBound
public import MainProof.Data.Sizes.Ranks
public import MainProof.Data.Sizes.Scales
public import MainProof.Data.Sizes.Weights

/-!
# Filling data from admissible data, with Bessel systems at the real places

The filling theorem is stated for abstract data (`PoincareMap.BesselSeriesData`). This file builds such data from
admissible data D (`AdmissibleData`). At each real place it constructs a Bessel system of the type fixed
by D. It then assembles these systems, the relevant primes and places, and the level `D.levelX 0`
into the filling data. It identifies that level with the preimage of the level K(M) of
`PoincareMap.BesselSeriesData.principalLevel`: here M = p₀ p₁, and K(M) includes a congruence modulo π.

## Main definitions and results

* `AdmissibleData.besselSystemWithAverage`: the Bessel function at a real place, with its normalisation,
  Schur's bound, decay, cut and local bounds. That its coordinates are orthonormal is
  `PoincareMap.BesselSystem.orthonormal`, in `KeyTheorems.PoincareMap.RealPlace.Orthonormality`.
* `AdmissibleData.filling`: the prime `AdmissibleData.N`, the primes p₀, p₁ (field `levelPrime`) with their
  chosen places, the level `D.levelX 0` and a Bessel system at each infinite place.
* `AdmissibleData.levelX_zero_eq_comap`: the level `D.levelX 0` is the preimage of the principal
  congruence subgroup K(M), that is `PoincareMap.BesselSeriesData.principalLevel`.

Notions from other files:
* `Seesaw.principalIdeleOfNormEq D.piN_mul_star`: the principal finite idele of `π`, where `N = π π̄`; `AdmissibleData.piNPlaces` is
  the set of places dividing `π`.
* `AdmissibleData.piM`: the conjugate of the integer `D.piMBar` of norm `p₀ p₁`; the chosen places are its
  prime divisors.

## Congruence notation

| Notation | Meaning |
|---|---|
| `p` | Rational split prime |
| `a` | Integral generator selecting places above `p` |
| `c` | Cofactor in the equation `a * star a = p * c`, coprime to `p` |
| `r` | Integral finite adele |

## Relation to the literature

Source: undetermined.

At a real place, integrals of a Bessel function on an indefinite unitary group against its
translates have Fourier transforms decaying beyond a band; the bounds themselves are proved in the
imported files. These integrals replace Petersson's J-Bessel kernel in showing that few translates
almost span the target forms. Rank one is classical, and Bessel kernels are studied for GL(n) and
GSp(4).

Related work: Petersson, Über die Entwicklungskoeffizienten der automorphen Formen, 1932; NIST DLMF
§10.22; Baruch, Bessel distributions on the open cell, 2001–2004; Comtat et al., Effective Kuznetsov
trace formula for GSp(4), 2025.
-/

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil ThetaLift

@[expose] public section

open Selmer

open Exchange

open Exchange

open PoincareMap

namespace AdmissibleData

/-!
## Bessel systems at the real places

The Bessel function at each real place is built at a stationary point given by
`DiscreteSeries.IsSteep.stationaryBesselPoint`.
-/

section BesselSystemExists

open MeasureTheory Matrix Finset Fintype Filling BesselSeriesData RealPlace DiscreteSeries Norms.L2Operator CStarRing
  MatrixOrder ConjAct

variable {P : Parameters} (D : AdmissibleData P)

/-- An orthonormal frame with the signs of `Y₀`, using the order of its initial indices. -/
noncomputable instance unitarySignFrameY : UnitarySignFrame D.shape (D.signsY 0 ·) :=
  let orderX := finCongr (Fintype.card_fin (D.n 0 - 1)).symm
  have h_card : Exchange.negCount (D.signsY 0) = (2 * D.ϱ + 1 + 1) / 2 :=
    (D.negCount_gridSigns false 0 0).trans (by grind)
  unitarySignFrameOfGradedGram D.shape.besselIndexEquiv orderX h_card (by
    simp [← ext_iff, gradedGram, Shape.besselIndexEquiv, splitGram, middleGram, Fin.rev,
      Matrix.one_apply]
    lia)

/-- The real point at which the normalized Bessel average is formed. -/
noncomputable def besselAveragePoint (v : D.Φ) : D.shape.G₁ :=
  let columns := D.liftColumnCounts v
  let hu := besselValueParameter_spec D.shape columns
  let i := lowestKTypeIndex D.shape (hu.injective ())
  let direction := Equiv.swap (.inr ()) i
  (DiscreteSeries.isSteep_gridParamAt_origin (t := D.t) (weight := D.weight v)
      false D.basisNumber (by grind [D.n_apply_zero])
      (by have := D.k_pos; rw [D.n_apply_zero]; omega) D.k_even (by
        simp only [Bool.toNat_false, add_zero]
        have := D.r_add_one
        have := D.k_add_t_add_one_le_halfGap
        have := D.hundred_mul_m_le_k
        omega)
      D.k_add_t_add_one_le_halfGap D.r_odd D.t_odd
      (D.nat_le_of_hasLogBound : 2 * D.gap ≤ D.liftWeight 1 v)
      (D.nat_le_of_hasLogBound : D.gap ^ 2 ≤ D.liftWeight 0 v)).stationaryBesselPoint direction
    (u := toHCParam 1 (besselValueParameter D.shape columns ())) (a := columns 1)
    (ha := by
      have h_card : card D.shape.κ = D.k := card_columnBasisIndex_stage_zero D.t D.k_pos
      have hk : 1 < D.k := one_lt_rank_of_liftBounds D.ten_thousand_le_m D.hundred_mul_m_le_k
      simpa [direction, i, columns, liftColumnCounts, columnCountsAt] using (lowestKTypeIndex_spec_of_columnCountAt D.shape D.k D.t D.gap
        (D.liftWeight 1 v) (firstRowExcessAt D.aPlaces D.a v) hu h_card hk).1)
    (hB := (D.le_of_hasLogBound : (1 : ℝ) ≤ D.liftWeight 0 v))

section StationaryPointBounds

noncomputable local instance : SignFrame D.shape.J₁ (D.signsY 0 ·) :=
  D.unitarySignFrameY.toSignFrame

/-- The stationary Bessel point satisfies the length and volume bounds for normalization. -/
private lemma besselAveragePoint_length_and_volume_le (v : D.Φ)
    (h_gap : (toHCParam (D.signsY 0 ·) (D.paramW v)).HasLargeGap (D.r ^ 7))
    (h_abs : ∀ i, |D.paramW v i| ≤ (3 * D.a : ℕ)) :
    besselLength (D.besselAveragePoint v) ≤ D.b ^ (5 * D.shape.n) ∧
      besselBallVolume (ε := (D.signsY 0 ·)) (D.besselAveragePoint v) ≤
        .ofReal (D.b ^ (3 * (20 * (D.shape.r + D.shape.k) ^ 2))) *
          (.ofReal (toHCParam (D.signsY 0 ·) (D.paramW v)).formalDegree *
            ∫⁻ y : D.shape.G₁, ‖besselAverage (toHCParam (D.signsY 0 ·) (D.paramW v))
              (unitarySchurRep (𝔰 := D.shape) (fun _ : Unit ↦ D.liftColumnCounts v))
              (D.besselAveragePoint v)
              (unitarySchurVector (𝔰 := D.shape) (fun _ : Unit ↦ D.liftColumnCounts v)
                (besselValueParameter D.shape (D.liftColumnCounts v))) y‖ₑ ^ 2 ∂besselQuotMeasure) := by
  let l := toHCParam (D.signsY 0 ·) (D.paramW v)
  let columns := D.liftColumnCounts v
  let hu := besselValueParameter_spec D.shape columns
  have hu_gap : (toHCParam 1 (besselValueParameter D.shape columns ())).HasLargeGap (D.r ^ 7) :=
    hu.hasGap () _
  have h_card : D.shape.k = D.k := card_columnBasisIndex_stage_zero D.t D.k_pos
  have hk : 1 < D.k := one_lt_rank_of_liftBounds D.ten_thousand_le_m D.hundred_mul_m_le_k
  have h_first := firstRowExcessAt_le D.aPlaces D.a v
  have h_upper_rank : D.k ≤ D.a := D.nat_le_of_hasLogBound
  obtain ⟨hx, h_volume⟩ := PoincareMap.stationaryBesselPoint_spec_for_initialColumns (l := l)
    (DiscreteSeries.isSteep_gridParamAt_origin (t := D.t) (weight := D.weight v)
      false D.basisNumber (by grind [D.n_apply_zero])
      (by have := D.k_pos; rw [D.n_apply_zero]; omega) D.k_even (by
        simp only [Bool.toNat_false, add_zero]
        have := D.r_add_one
        have := D.k_add_t_add_one_le_halfGap
        have := D.hundred_mul_m_le_k
        omega)
      D.k_add_t_add_one_le_halfGap D.r_odd D.t_odd
      (D.nat_le_of_hasLogBound : 2 * D.gap ≤ D.liftWeight 1 v)
      (D.nat_le_of_hasLogBound : D.gap ^ 2 ≤ D.liftWeight 0 v)) (Equiv.refl _) D.k D.t D.gap
    (D.liftWeight 1 v) (firstRowExcessAt D.aPlaces D.a v) hu h_card hk
    (L := 3 * D.a) (b := D.b) (β := D.b ^ 3) (hK := by omega)
    (hB := (D.le_of_hasLogBound : (1 : ℝ) ≤ D.liftWeight 0 v))
    (hb := liftWeight_add_columnCountsAt_one_le D.k D.t D.gap D.a D.aPlaces
      (D.liftWeight 1) v (D.liftWeight 0 v) D.b D.le_of_hasLogBound)
    (hb_rank := D.le_of_hasLogBound)
    (hl := h_gap) (hu := hu_gap) (hL := h_abs)
    (hβ := D.le_of_hasLogBound) (h_rank := by
      rw [h_card]
      exact D.le_of_hasLogBound)
    (h_excess := by
      rw [h_card]
      exact D.le_of_hasLogBound)
  refine ⟨hx, ?_⟩
  rw [pow_mul]
  exact h_volume

end StationaryPointBounds

/-- The exponent in the stationary volume bound fits the normalization estimate. -/
private lemma besselAverageVolumeExponent_le :
    3 * (20 * (D.shape.r + D.shape.k) ^ 2) + 99 * D.shape.r ^ 2 ≤ 400 * D.shape.r ^ 2 := by
  have hk : D.shape.k ≤ D.shape.r :=
    (card_columnBasisIndex_stage_zero D.t D.k_pos).trans_le (D.k_le_r.trans D.card_rowIndex.ge)
  nlinarith

/-- The standard ranks and base supply the real-place size bounds. -/
private lemma besselRealPlaceSizes :
    Floors.RealPlaceSizes D.shape (D.b ^ (6 * D.shape.n + 2))
      (D.shape.k - (3 * D.shape.n + 6)) D.b :=
  have h_card : D.shape.k = D.k := card_columnBasisIndex_stage_zero D.t D.k_pos
  Floors.RealPlaceSizes.of_rank_bounds D.shape (b := D.b) D.le_of_hasLogBound
    (by rw [h_card]; exact D.nat_lt_of_hasLogBound)
    (h_card.ge.trans' D.nat_le_of_hasLogBound) D.nat_le_of_hasLogBound D.le_of_hasLogBound

/-- The Bessel system at the real place `v`, together with the stationary point, normalization and
value vector of its full Bessel average. -/
noncomputable def besselSystemWithAverage (v : D.Φ) :
    Σ B : BesselSystem D.shape D.b D.f, BesselAverageData B (D.paramW v) :=
  letI : IsHermitianInvolution D.shape.J₁ := isHermitianInvolution_J₁
  let ε : D.shape.BesselIndex → ℤˣ := (D.signsY 0 ·)
  letI : SignFrame D.shape.J₁ ε := D.unitarySignFrameY.toSignFrame
  let l : HCParam ε := toHCParam ε (D.paramW v)
  let h_abs := abs_paramWAt_le_of_liftWeight_le D.basisNumber D.k D.m (D.weight v) D.halfGap
      (3 * D.a) D.b D.r_add_one (by have := D.k_add_t_add_one_le_halfGap; omega)
      (D.liftWeight_le_two_mul_b le_rfl v) D.nat_le_of_hasLogBound
  let h_gap : l.HasLargeGap (D.r ^ 7) := (D.hasGap_signsY_paramW v).mono D.nat_le_of_hasLogBound
  let columns := D.liftColumnCounts v
  BesselSystem.ofHCParam (m := 3 * (20 * (D.shape.r + D.shape.k) ^ 2))
    l columns (D.besselAveragePoint v) h_gap h_abs
    (by exact (besselAveragePoint_length_and_volume_le D v h_gap h_abs).2)
    (by exact (besselAveragePoint_length_and_volume_le D v h_gap h_abs).1)
    (hb_large := D.le_of_hasLogBound) (hr := D.nat_le_of_hasLogBound)
    (hm := by exact besselAverageVolumeExponent_le D) (hL_le := D.le_of_hasLogBound)
    (hf := D.nat_le_of_hasLogBound) (h_schurScale := D.le_of_hasLogBound)
    (by exact besselRealPlaceSizes D) D.le_of_hasLogBound

end BesselSystemExists

section FillingData

open Real Parameters Nat

variable {P : Parameters} (D : AdmissibleData P)

instance : D.HasLogLower (ofNat(2) ^ D.ϱ) (10 * D.logB) where
  out := by
    refine PoincareMap.exp_le_two_pow_of_le_log_two_lower_bound ?_
    norm_num
    exact D.le_of_hasLogBound

/-- The filling data `PoincareMap.BesselSeriesData` attached to the admissible data D. They record the prime N, the
idele of π (in the field `piN`), the primes p₀, p₁ with chosen places, `deltaE`, and Bessel systems
constructed by `AdmissibleData.besselSystemWithAverage`. The type of these systems is stated in
`AdmissibleData.isDiscreteSeriesBessel_filling_besselSystem`. -/
noncomputable def filling : BesselSeriesData D.E D.shape :=
  let h_mod := D.N_modEq_one_conductor
  letI := isSplitLevel_placesDividingLevelGenerator h_mod D.piN_mul_star
  let h_split := Seesaw.isSplitSquarefree_principalIdeleOfNormEq h_mod D.piN_mul_star
  { N := D.N
    levelPrime := D.levelPrime
    piN := (Seesaw.principalIdeleOfNormEq D.piN_mul_star)
    deltaE := P.deltaE D.towerExp
    b := D.b
    chosenPlaces i := fun w ↦ D.piM ∈ w.1 ∧ ↑(D.levelPrime i) ∈ w.1
    fintypeChosen i := inferInstanceAs (Fintype (D.ChosenPlace i))
    sourceLevel := D.levelX 0
    classAut_eq_bot := D.classAut_levelX_zero_eq_bot
    besselSystem v := (D.besselSystemWithAverage v).1
    piN_mul_star := mod_cast h_split.algebraMap_eq_mul_star.symm
    N_prime := D.N_prime
    N_split := h_split.valuation_eq_one_or_q_eq_and_conj_valuation_eq_one
    piN_mem := coe_mem_Ô D.piN
    levelPrime_prime_and_ne i := ⟨D.levelPrime_prime i, D.nat_lt_of_hasLogBound.ne⟩
    le_levelPrime i := (D.levelPrime_mem i).1
    levelPrime_le i := (D.levelPrime_mem i).2
    chosenPlaces_q i w hw := D.q_eq_levelPrime hw.2
    chosenPlaces_injective := D.isConjApart_chosenPlace.1
    star_notMem_chosenPlaces hw hw' := IsChosen.not_star hw.1 hw'.1
    M_dvd_iff r := by
      -- The primes `D.levelPrime 0` and `D.levelPrime 1` are distinct, so their product divides `r`
      -- iff both do.
      have h_prod : ↑(D.levelPrime 0 * D.levelPrime 1) ∣ r ↔ ∀ i : Fin 2, ↑(D.levelPrime i) ∣ r := by
        have h_cop : (D.levelPrime 0).Coprime (D.levelPrime 1) := by grind [coprime_primes, AdmissibleData]
        simpa using ⟨fun h ↦ ⟨dvd_of_mul_right_dvd h, dvd_of_mul_left_dvd h⟩,
          fun ⟨h₀, h₁⟩ ↦ h_cop.cast.mul_dvd h₀ h₁⟩
      rw [h_prod, Sigma.forall]
      exact forall_congr' fun i ↦ by
        have h := NumberFields.mul_star_eq_prime_mul_coprime
          D.piM_mul_star D.levelPrime_prime D.levelPrime_injective i
        have hi := natCast_dvd_iff_valuation_lt_one_abovePrimeDividing
          (D.levelPrime_modEq_one i) h.1 h.2 r
        exact hi.trans (forall_congr' fun w ↦ by simp)
    card_chosenPlaces := D.card_chosenPlace
    star_deltaE := P.star_deltaE
    span_deltaE := P.differentIdeal_eq_span_deltaE
    -- The initial column rank identifies the rank of the Bessel shape in these logarithmic bounds.
    ten_pow_five_le_varrho := D.nat_le_of_hasLogBound
    half_pow_le_inv_pow_six := by
      rify [inv_pow]
      exact D.le_of_hasLogBound
    mul_finrank_le_pow := by
      rify [finrank_eq_two_mul_card_infinitePlace, pow_mul']
      exact D.le_of_hasLogBound
    pow_le_k := D.nat_le_of_hasLogBound.trans (card_columnBasisIndex_stage_zero D.t D.k_pos).ge
    thousand_mul_le_k := D.nat_le_of_hasLogBound.trans (card_columnBasisIndex_stage_zero D.t D.k_pos).ge
    k_le_f := (card_columnBasisIndex_stage_zero D.t D.k_pos).trans_le D.nat_le_of_hasLogBound
    mul_rootDiscr_pow_le := by
      rify [Shape.k, card_columnBasisIndex_stage_zero D.t D.k_pos]
      exact D.le_of_hasLogBound
    numInfPlaces_le_div := D.le_of_hasLogBound
    k_le_b := (Nat.cast_le.2 (card_columnBasisIndex_stage_zero D.t D.k_pos).le).trans D.le_of_hasLogBound
    rootDiscr_le_b := D.le_of_hasLogBound
    succ_le_b := D.le_of_hasLogBound
    thousand_le_b := D.le_of_hasLogBound
    one_le_b := D.le_of_hasLogBound
    M_le_b_pow := D.le_of_hasLogBound
    le_M := D.le_of_hasLogBound
    five_le_N := D.le_of_hasLogBound
    pow_chain := ⟨D.nat_le_of_hasLogBound, D.nat_le_of_hasLogBound,
      D.nat_le_of_hasLogBound.trans (card_columnBasisIndex_stage_zero D.t D.k_pos).ge⟩ }

/-- The Bessel system of `D.filling` at the infinite place `v` has type
`(D.paramW v, D.liftColumnCounts v)`: its full function is the Bessel function of the discrete series of
parameter `D.paramW v`, with values in the representation of U(X₀) of weight `D.liftColumnCounts v`. -/
lemma isDiscreteSeriesBessel_filling_besselSystem (v : D.Φ) :
    BesselSeriesData.IsDiscreteSeriesBessel (D.filling.besselSystem v) (D.paramW v) (D.liftColumnCounts v) := by
  have : IsHermitianInvolution D.shape.J₁ := PoincareMap.RealPlace.isHermitianInvolution_J₁
  let B := (D.besselSystemWithAverage v).1
  have h_rank : Fintype.card D.shape.BesselIndex = D.r := D.card_rowIndex
  exact BesselSeriesData.IsDiscreteSeriesBessel.of_unitarySchurAverage_at_grid_origin
    (𝔰 := D.shape) (b := D.b) (f := D.f) (k := D.k) (t := D.t)
    (weight := D.weight v) (halfGap := D.halfGap) (A := D.r ^ 7) D.basisNumber
    (frame := D.unitarySignFrameY) D.k_pos D.k_add_t_add_one_le_halfGap D.r_odd D.t_odd
    (D.nat_le_of_hasLogBound : 2 * D.gap ≤ D.liftWeight 1 v)
    (D.nat_le_of_hasLogBound : gapThreshold D.shape.BesselIndex (D.r ^ 7) ≤ D.gap)
    (by rw [h_rank]; exact D.nat_le_of_hasLogBound)
    (D.liftColumnCounts v)
    B.besselFn B.isCutPair B.hasSchurBound B.eight_mul_rank_le B.bandLimit
    (D.besselSystemWithAverage v).2 rfl

/-- The level of index `0`, `D.levelX 0`, is a level on the first hermitian space X₀ of the sequence
X_j of D. It is the preimage, under the embedding `inclHFin` of the finite adelic points of U(X₀) in
those of U(Y₀), of `PoincareMap.BesselSeriesData.principalLevel`, the level K(M) of the elements that satisfy the
congruence modulo π and reduce to 1 at the chosen places. -/
lemma levelX_zero_eq_comap :
    D.levelX 0 = D.filling.principalLevel.comap D.filling.inclHFin := by
  exact D.filling.levelOf_inf_congruenceGL_eq_comap_inclHFin

end FillingData

end AdmissibleData
