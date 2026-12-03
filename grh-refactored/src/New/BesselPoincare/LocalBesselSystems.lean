module

public import New.NumberTheory.Levels.LevelN.Idele
public import New.YoungDiagram.Grids.DescentCentres
public import New.YoungDiagram.Sizes.SourceColumnBounds
public import New.YoungDiagram.Indices.IndexCounts
public import KeyTheorems.PoincareMap.Data.BesselLocalBounds
public import Representations.DiscreteSeries.Character.FormalDegree -- shake: keep
public import New.YoungDiagram.Grids.SteepNumbering
public import New.YoungDiagram.Indices.RowIndices
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelN.Residues
public import New.YoungDiagram.Indices.LiftRanks
public import New.AutomorphicForm.Levels.SourceLevel
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelN.ScalarFinAtPlace
public import New.ThetaLift.UpperRow.ColumnLiftData
public import New.AutomorphicForm.Levels.ChosenLevel
public import New.NumberTheory.Levels.LevelM.ChosenResidueGroupOrders
public import New.NumberTheory.Twists.TameCharacters
public import New.NumberTheory.Levels.LevelM.ChosenPlaceFamily
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelN.MatrixReduction
public import New.YoungDiagram.Weights.Weights
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelN.SquarefreeIdeles
public import AutomorphicTheory.AutomorphicForm.Spaces.GradedLattices
public import Representations.UnitaryGroups.Weil.Periods.Grading
public import New.YoungDiagram.Grids.Parameters
public import KeyTheorems.PoincareMap.RealPlace.Basic.VolumeBounds
public import KeyTheorems.PoincareMap.RealPlace.CutTailBound
public import KeyTheorems.PoincareMap.RealPlace.SchurBound
public import KeyTheorems.PoincareMap.RealPlace.SchurCoordinates
public import KeyTheorems.PoincareMap.RealPlace.DiscreteSeriesKernel
public import KeyTheorems.PoincareMap.LocalDensities.RealPlace.RealBandLimits
public import KeyTheorems.PoincareMap.Terms.Contributing.BesselCharacterAgreement
public import New.NumberTheory.Levels.LevelM.ChosenIdeles
public import New.YoungDiagram.Grids.TargetParameter -- shake: keep
public import New.AutomorphicForm.Spaces.GradedLiftSpaces

/-!
# Filling data from admissible data, with Bessel systems at the real places

The filling theorem is stated for abstract data (`PoincareMap.BesselSeriesData`). This file builds such data from
admissible data D (`New.Data`). At each real place it constructs a Bessel system of the type fixed
by D. It then assembles these systems, the relevant primes and places, and the level `D.levelX 0`
into the filling data. It identifies that level with the preimage of the level K(M) of
`PoincareMap.BesselSeriesData.principalLevel`: here M = p₀ p₁, and K(M) includes a congruence modulo π.

## Main definitions and results

* `New.Data.besselSystem`: the Bessel function at a real place, with its normalisation,
  Schur's bound, decay, cut and local bounds. That its coordinates are orthonormal is
  `PoincareMap.BesselSystem.orthonormal`, in `KeyTheorems.PoincareMap.RealPlace.Orthonormality`.
* `New.Data.filling`: the prime `New.Data.N`, the primes p₀, p₁ (field `levelPrime`) with their
  chosen places, the level `D.levelX 0` and a Bessel system at each infinite place.
* `New.Data.levelX_zero_eq_comap`: the level `D.levelX 0` is the preimage of the principal
  congruence subgroup K(M), that is `PoincareMap.BesselSeriesData.principalLevel`.

Notions from other files:
* `New.Data.piNIdele`: the principal finite idele of `π`, where `N = π π̄`; `New.Data.piNPlaces` is
  the set of places dividing `π`.
* `New.Data.piM`: the conjugate of the integer `D.piMBar` of norm `p₀ p₁`; the chosen places are its
  prime divisors.

## Relation to the literature

At a real place, integrals of a Bessel function on an indefinite unitary group against its
translates have Fourier transforms decaying beyond a band; the bounds themselves are proved in the
imported files. These integrals replace Petersson's J-Bessel kernel in showing that few translates
almost span the target forms. Rank one is classical, and Bessel kernels are studied for GL(n) and
GSp(4).

Related work: Petersson, Über die Entwicklungskoeffizienten der automorphen Formen, 1932; NIST DLMF
§10.22; Baruch, Bessel distributions on the open cell, 2001–2004; Comtat et al., Effective Kuznetsov
trace formula for GSp(4), 2025.
-/

open New Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section

open Exchange

open PoincareMap

namespace New.Data

/-!
## Bessel systems at the real places

The Bessel function at each real place is built at a stationary point given by
`DiscreteSeries.IsSteep.stationaryBesselPoint`.
-/

section BesselSystemExists

open MeasureTheory Matrix Finset Fintype Filling BesselSeriesData RealPlace DiscreteSeries Norms.L2Operator CStarRing
  MatrixOrder ConjAct

variable {P : Parameters} (D : Data P)

/-- An orthonormal frame with the signs of `Y₀`, using the order of its initial indices. -/
noncomputable instance unitarySignFrameY : UnitarySignFrame D.shape (D.signsY 0 ·) :=
  let orderX := finCongr (Fintype.card_fin (D.n 0 - 1)).symm
  have h_card : Exchange.negCount (D.signsY 0) = (2 * D.ϱ + 1 + 1) / 2 :=
    (D.negCount_gridSigns false 0 0).trans (by grind)
  let p := Seesaw.gradedGramFrame D.shape.besselIndexEquiv orderX 1 h_card
  have hp := Seesaw.gradedGramFrame_spec D.shape.besselIndexEquiv orderX (RingHom.id ℂ) one_pos h_card
  { matrix := (.mkOfMulEqOne pᴴ p (hp.2 rfl))⁻¹
    gram_eq := by
      -- The two Gram matrices agree entry by entry.
      convert! hp.1
      simp [← ext_iff, gradedGram, Shape.besselIndexEquiv, splitGram, middleGram, Fin.rev,
        Matrix.one_apply]
      lia
    mem_unitary := ⟨hp.2 rfl, Units.inv_mul _⟩ }

/-- Let `u ()`, indexed by the basis `D.shape.κ` of X₀, list twice the Harish-Chandra parameter of
the weight on the compact group U(X₀) that has `D.columnCount v h` columns of height `h` for each
`h` below the rank. Then the highest weight `lowestKType` attached to `u ()` is `D.columnCount v 1`
at one index `i` and `0` at the others, and the entries of `u ()` have absolute value at most
`3 * D.a`. Here the natural number `D.a` is a size parameter of the data D, the product
`D.natX * D.natB`. -/
lemma lowestKTypeIndex_spec (v : D.Φ) {u : Unit → D.shape.κ → ℤ}
    (hu : IsHCParam (fun _ : Unit ↦ D.columnCount v) 0 u) :
    (∀ j : D.shape.κ, (toHCParam 1 (u ())).lowestKType j =
      ↑(if j = lowestKTypeIndex D.shape (hu.injective ()) then D.columnCount v 1 else 0 : ℕ)) ∧
    ∀ j : D.shape.κ, |u () j| ≤ ↑(3 * D.a) := by
  have h_card : card D.shape.κ = D.k := D.card_X₀
  let i := lowestKTypeIndex D.shape (hu.injective ())
  have hi : decreasingPosition (u ()) i = 0 := by
    rw [(decreasingPositionEquiv_spec (hu.injective ()) i).1]
    simp [i, lowestKTypeIndex]
  have hk : D.k ≤ D.a := D.nat_le_of_hasLogBound
  -- Of the heights above `p` and below `k`, only height 1 has columns; so the sum vanishes
  -- unless `p = 0`.
  have h_column (p : ℕ) :
      ∑ q ∈ Ioo p (card D.shape.κ), D.columnCount v q = if p = 0 then D.columnCount v 1 else 0 := by
    rw [sum_eq_ite 1] <;> grind [columnCount]
  refine ⟨fun j ↦ ?_, fun j ↦ ?_⟩
  · have h_position : decreasingPosition (u ()) j = 0 ↔ j = i := by
      refine ⟨fun hj ↦ hu.injective () ?_, fun h ↦ by simpa only [h] using hi⟩
      rw [hu.eq_hcParameter () j, hu.eq_hcParameter () i, hj, hi]
    rw [hu.lowestKType_eq, diagramWeight_apply, rankAt, h_column]
    simp [h_position, i]
  · -- The entry at `j` is the Harish-Chandra value at the position of `j`.
    rw [hu.eq_hcParameter () j, hcParameter, diagramWeight_apply, h_column, Pi.zero_apply]
    grind [columnCount, decreasingPosition]

/-- The real point at which the normalized Bessel average is formed. -/
noncomputable def besselAveragePoint (v : D.Φ) : D.shape.G₁ :=
  let hu := besselValueParameter_spec D.shape (D.columnCount v)
  let i := lowestKTypeIndex D.shape (hu.injective ())
  (D.steepNumbering_spec false v).stationaryBesselPoint (.swap (.inr ()) i)
    (u := toHCParam 1 (besselValueParameter D.shape (D.columnCount v) ())) (a := D.columnCount v 1)
    (ha := by simpa using (D.lowestKTypeIndex_spec v hu).1)
    (hB := D.le_of_hasLogBound)

lemma besselAveragePoint_spec (v : D.Φ) :
    let ε : D.shape.BesselIndex → ℤˣ := (D.signsY 0 ·)
    letI : SignFrame D.shape.J₁ ε := D.unitarySignFrameY.toSignFrame
    let l : HCParam ε := toHCParam ε (D.paramW v)
    let rep := unitarySchurRep (𝔰 := D.shape) (fun _ : Unit ↦ D.columnCount v)
    let e := unitarySchurVector (𝔰 := D.shape) (fun _ : Unit ↦ D.columnCount v)
      (besselValueParameter D.shape (D.columnCount v))
    let x := D.besselAveragePoint v
    besselLength x ≤ D.b ^ (5 * D.shape.n) ∧
      besselBallVolume (ε := ε) x ≤
        .ofReal (D.b ^ (3 * (20 * (D.shape.r + D.shape.k) ^ 2))) * (.ofReal l.formalDegree *
          ∫⁻ y : D.shape.G₁, ‖besselAverage l rep x e y‖ₑ ^ 2 ∂besselQuotMeasure) := by
  let ε : D.shape.BesselIndex → ℤˣ := (D.signsY 0 ·)
  let frame : SignFrame D.shape.J₁ ε := D.unitarySignFrameY.toSignFrame
  let hu := besselValueParameter_spec D.shape (D.columnCount v)
  let i := lowestKTypeIndex D.shape (hu.injective ())
  obtain ⟨h_weight, h_abs_u⟩ := D.lowestKTypeIndex_spec v hu
  have hu_gap : (toHCParam 1 (besselValueParameter D.shape (D.columnCount v) ())).HasLargeGap (D.r ^ 7) :=
    hu.hasGap () _
  let l : HCParam ε := toHCParam ε (D.paramW v)
  have h_gap : l.HasLargeGap (D.r ^ 7) :=
    (D.hasGap_signsY_paramW v).mono D.nat_le_of_hasLogBound
  have h_card : D.shape.k = D.k := D.card_X₀
  obtain ⟨hx, h_period⟩ := (D.steepNumbering_spec false v).stationaryBesselPoint_spec
    (β := D.b ^ 3)
    (.swap (.inr ()) i) (ha := by simpa using h_weight) (hB := D.le_of_hasLogBound)
    (hb := D.liftWeight_add_columnCount_le v) (hb_rank := D.le_of_hasLogBound)
    (hl := h_gap) (hu := hu_gap) (hL := D.abs_paramW_le v)
    (hK := h_abs_u) (hβ := D.le_of_hasLogBound) (h_rank := by
      rw [h_card]
      exact D.le_of_hasLogBound)
    (h_excess := by
      rw [h_card]
      exact D.le_of_hasLogBound)
  obtain ⟨_, _, h_cont, h_coef⟩ := unitarySchurRep_spec (𝔰 := D.shape) hu
  dsimp only
  refine ⟨hx, ?_⟩
  rw [pow_mul]
  exact besselBallVolume_le_of_period (D.besselAveragePoint v) h_cont
    h_gap (by positivity) h_coef h_period

-- Keeps definitional checks from unfolding the finite sums.
/-- The Bessel system at the real place `v`, formed from the normalized average at the stationary
point and its cut. -/
noncomputable def besselSystem (v : D.Φ) : BesselSystem D.shape D.b D.f :=
  letI : IsHermitianInvolution D.shape.J₁ := isHermitianInvolution_J₁
  let ε : D.shape.BesselIndex → ℤˣ := (D.signsY 0 ·)
  letI : SignFrame D.shape.J₁ ε := D.unitarySignFrameY.toSignFrame
  let l : HCParam ε := toHCParam ε (D.paramW v)
  let h_abs := D.abs_paramW_le v
  let h_gap : l.HasLargeGap (D.r ^ 7) := (D.hasGap_signsY_paramW v).mono D.nat_le_of_hasLogBound
  let h_deg_pos : 0 < l.formalDegree := formalDegree_pos h_gap
  let weight (_ : Unit) := D.columnCount v
  let rep := unitarySchurRep (𝔰 := D.shape) weight
  let h_rep := unitarySchurRep_spec (𝔰 := D.shape) (besselValueParameter_spec D.shape (D.columnCount v))
  let h_irred := h_rep.2.1
  let h_cont := h_rep.2.2.1
  let he := unitarySchurVector_norm (𝔰 := D.shape) (besselValueParameter_spec D.shape (D.columnCount v))
  let x := D.besselAveragePoint v
  let h_point := D.besselAveragePoint_spec v
  let hx := h_point.1
  let h_volume := h_point.2
  let I : Type := WeylIndex D.shape.κ weight
  let F := normalizedBesselAverage x h_cont he h_gap
  let h_norm := normalizedBesselAverage_spec h_gap h_abs D.f h_cont he h_volume hx
    (hb_large := D.le_of_hasLogBound) (hr := D.nat_le_of_hasLogBound)
    (hm := by
      have hk : D.shape.k ≤ D.shape.r := D.card_X₀.trans_le (D.k_le_r.trans D.card_rowIndex.ge)
      nlinarith) (hL_le := D.le_of_hasLogBound) (hf := D.nat_le_of_hasLogBound)
  let hF_fix := h_norm.1
  let h_tail := h_norm.2
  let hF : IsBesselFunction rep F := h_tail.isBesselFunction .full
  have hF_norm : ∫⁻ y : D.shape.G₁, ‖F y‖ₑ ^ 2 ∂besselQuotMeasure = card I :=
    h_tail.lintegral_sq_full_eq
  have h_schur (P : ℝ) (hP : D.b ^ 5 ≤ P) :
      HasSchurBound F rep P (.ofReal l.formalDegree⁻¹ * card I) := by
    rw [← hF_norm]
    exact hF.hasSchurBound_of_convolve_eq h_gap h_abs h_tail.integrable P hF_fix
      (D.le_of_hasLogBound.trans hP)
  have h_card : D.shape.k = D.k := D.card_X₀
  let h_sizes :=
    Floors.RealPlaceSizes.of_rank_bounds D.shape (b := D.b) D.le_of_hasLogBound
      (by rw [h_card]; exact D.nat_lt_of_hasLogBound)
      (h_card.ge.trans' D.nat_le_of_hasLogBound) D.nat_le_of_hasLogBound D.le_of_hasLogBound
  let J := Floors.cutBesselLocalCorrelation (F := besselCut D.b F) ⟨h_tail, h_sizes, h_irred⟩
  { Index := I, besselFn := FullOrCut.select F (besselCut D.b F),
    deg := l.formalDegree, deg_pos := h_deg_pos, rep := rep, isCutPair := h_tail,
    irreducible := h_irred, hasSchurBound := h_schur, eight_mul_rank_le := D.le_of_hasLogBound,
    bandLimit := J }

/-- The Bessel system at `v` has the specified discrete series and value weight. -/
lemma besselSystem_spec (v : D.Φ) :
    IsDiscreteSeriesBessel (D.besselSystem v) (D.paramW v) (D.columnCount v) := by
  have : IsHermitianInvolution D.shape.J₁ := isHermitianInvolution_J₁
  let weight (_ : Unit) := D.columnCount v
  let C := star (schurGramSqrt (𝔰 := D.shape) weight)
  let x := D.besselAveragePoint v
  let ε : D.shape.BesselIndex → ℤˣ := (D.signsY 0 ·)
  let frame : SignFrame D.shape.J₁ ε := D.unitarySignFrameY.toSignFrame
  let l : HCParam ε := toHCParam ε (D.paramW v)
  let rep := unitarySchurRep (𝔰 := D.shape) weight
  let e := unitarySchurVector (𝔰 := D.shape) weight (besselValueParameter D.shape (D.columnCount v))
  let he := unitarySchurVector_norm (𝔰 := D.shape) (besselValueParameter_spec D.shape (D.columnCount v))
  have h_gap : l.HasLargeGap (D.r ^ 7) := (D.hasGap_signsY_paramW v).mono D.nat_le_of_hasLogBound
  obtain ⟨hC, -, h_cont, -⟩ := unitarySchurRep_spec (𝔰 := D.shape) (besselValueParameter_spec D.shape (D.columnCount v))
  have h_deg : l.formalDegree = weylDimensionPoly (D.paramW v) :=
    (Orbital.harish_chandra_degree_and_orbital (h_gap.mono D.nat_le_of_hasLogBound)).1
  have hF_fix := convolve_normalizedBesselAverage (x := x) h_cont he h_gap
  exact {
    deg_eq := h_deg, exists_conj_rep_eq_schur := ⟨C.val, C⁻¹.val, C.mul_inv, C.inv_mul, hC⟩,
    exists_eq_besselAverage :=
      ⟨besselAverageNormalization l rep x e, x, e,
        fun y ↦ ⟨integrable_besselIntegrand x h_cont he h_gap y, rfl⟩⟩,
    integral_dsKernel_mul :=
      ((D.besselSystem v).isCutPair.isBesselFunction .full).integral_dsKernel_mul_eq_of_convolve_eq
        h_gap hF_fix }

/-- The cut of the normalized Bessel average satisfies the local bounds with the forms
`cutBesselLocalCorrelation` and the formal degree of the discrete series. -/
lemma besselSystem_hasLocalBounds (v : D.Φ) :
    HasLocalBounds D.b ((D.besselSystem v).besselFn .cut)
      (D.besselSystem v).deg (D.besselSystem v).bandLimit := by
  let B := D.besselSystem v
  let : IsHermitianInvolution D.shape.J₁ := isHermitianInvolution_J₁
  let ε : D.shape.BesselIndex → ℤˣ := (D.signsY 0 ·)
  let : SignFrame D.shape.J₁ ε := D.unitarySignFrameY.toSignFrame
  let l : HCParam ε := toHCParam ε (D.paramW v)
  have h_gap : l.HasLargeGap (D.r ^ 7) := (D.hasGap_signsY_paramW v).mono D.nat_le_of_hasLogBound
  have h_abs := D.abs_paramW_le v
  let h_cont := (unitarySchurRep_spec (𝔰 := D.shape) (besselValueParameter_spec D.shape (D.columnCount v))).2.2.1
  have hF_fix := convolve_normalizedBesselAverage (x := D.besselAveragePoint v) h_cont
    (unitarySchurVector_norm (𝔰 := D.shape) (besselValueParameter_spec D.shape (D.columnCount v))) h_gap
  have h_coeff : ∫⁻ g : D.shape.G₁,
      ‖Floors.quotientPairing (B.besselFn .full) (B.besselFn .full) g‖ₑ ^ 2 =
        .ofReal B.deg⁻¹ * card B.Index ^ 2 := by
    rw [← B.isCutPair.lintegral_sq_full_eq]
    exact (B.isCutPair.isBesselFunction .full).lintegral_enorm_sq_integral_inner_translate
      h_gap B.isCutPair.integrable hF_fix
  have h_const : B.deg * D.shape.scaledVolumeRatio ≤ D.b ^ (4 * D.shape.r ^ 2) := by
    calc B.deg * D.shape.scaledVolumeRatio
        = weylDimensionPoly (D.paramW v) * D.shape.scaledVolumeRatio := by
          rw [(D.besselSystem_spec v).deg_eq]
      _ ≤ _ := by
        have h_card : D.shape.r = D.r := D.card_rowIndex
        have h_rank : (D.shape.r : ℝ) ≤ D.b := by
          rw [h_card]
          exact D.le_of_hasLogBound
        have h_entries (i : D.shape.BesselIndex) : |(D.paramW v i : ℝ)| ≤ D.b ^ 2 := by
          have hi := h_abs i
          rify at hi
          exact hi.trans D.le_of_hasLogBound
        exact D.shape.weylDimensionPoly_mul_scaledVolumeRatio_le_pow (D.paramW v)
          D.le_of_hasLogBound h_rank D.le_of_hasLogBound h_entries
  have h_card : D.shape.k = D.k := D.card_X₀
  have h_sizes :=
    Floors.RealPlaceSizes.of_rank_bounds D.shape (b := D.b) D.le_of_hasLogBound
      (by rw [h_card]; exact D.nat_lt_of_hasLogBound)
      (h_card.ge.trans' D.nat_le_of_hasLogBound) D.nat_le_of_hasLogBound D.le_of_hasLogBound
  exact Floors.cutBesselLocalCorrelation_spec (F := B.besselFn .cut)
    ⟨B.isCutPair, h_sizes, B.irreducible⟩ B.deg_pos h_coeff.le h_const
    (fun _ ↦ formalDegree_mul_volume_ball_le h_gap h_abs D.le_of_hasLogBound D.le_of_hasLogBound)
    D.nat_le_of_hasLogBound

end BesselSystemExists

section FillingData

open Real Parameters Nat

variable {P : Parameters} (D : Data P)

/-- The prime `D.levelPrime i` divides an integral finite adele `r` (an element of `Ô D.E`) iff the
component of `r` has valuation less than 1 at each chosen place `w` above that prime (the type
`D.ChosenPlace i`) and at the conjugate place `star w`. -/
lemma natCast_levelPrime_dvd_iff (i : Fin 2) (r : Ô D.E) :
    ↑(D.levelPrime i) ∣ r ↔
      ∀ w : D.ChosenPlace i, Valued.v (r.1 w) < 1 ∧ Valued.v (r.1 (star w.1)) < 1 := by
  -- As the prime is unramified, it divides `r` iff `r` vanishes modulo every place above it.
  have h_red : ↑(D.levelPrime i) ∣ r ↔ ∀ w : FinPlace D.E,
    ↑(D.levelPrime i) ∈ w.1 → Valued.v (r.1 w) < 1 := by
    simpa using dvd_iff_reduceAt_eq_zero
      (intValuation_natCast_eq_exp_neg_one ·
        (not_dvd_q₁_mul_d_of_modEq_one (D.levelPrime_modEq_one i))) r
  refine h_red.trans ⟨fun h_vanish ⟨w, _, hw⟩ ↦ ⟨h_vanish w hw, h_vanish (star w) (by simpa)⟩,
    fun h_pairs w hw ↦ ?_⟩
  -- A place above the prime is chosen or is the conjugate of a chosen place.
  by_cases h_chosen : D.IsChosen w
  · exact (h_pairs ⟨w, h_chosen, hw⟩).1
  · have h_conj := (h_pairs ⟨star w, (isChosen_star_iff hw).2 h_chosen, by simpa⟩).2
    rwa [star_star] at h_conj

instance : D.HasLogLower (ofNat(2) ^ D.ϱ) (10 * D.logB) where
  out := by
    -- Take logarithms and replace log 2 by a rational lower bound, which `D.le_of_hasLogBound` can
    -- compare.
    suffices h : 10 * D.logB ≤ D.ϱ * Real.log 2 by simpa [← le_log_iff_exp_le] using h
    grw [← log_two_gt_d9]
    norm_num
    exact D.le_of_hasLogBound

/-- The filling data `PoincareMap.BesselSeriesData` attached to the admissible data D. They record the prime N, the
idele of π (in the field `piN`), the primes p₀, p₁ with chosen places, `deltaE`, and Bessel systems
constructed by `New.Data.besselSystem`. The type of these systems is stated in
`New.Data.isDiscreteSeriesBessel_filling_besselSystem`. -/
noncomputable def filling : BesselSeriesData D.E D.shape where
  N := D.N
  levelPrime := D.levelPrime
  piN := D.piNIdele
  deltaE := P.deltaE D.towerExp
  b := D.b
  chosenPlaces i := fun w ↦ D.piM ∈ w.1 ∧ ↑(D.levelPrime i) ∈ w.1
  fintypeChosen i := inferInstanceAs (Fintype (D.ChosenPlace i))
  sourceLevel := D.levelX 0
  classAut_eq_bot := D.classAut_levelX_zero_eq_bot
  besselSystem := D.besselSystem
  piN_mul_star := mod_cast D.isSplitSquarefree_piNIdele.algebraMap_eq_mul_star.symm
  N_prime := D.N_prime
  N_split w := by
    by_cases hw : w ∈ D.piNPlaces
    · refine .inr ⟨(isSplitLevel_placesDividingLevelGenerator (P := P) (s := D.towerExp) D.N_modEq_one D.piN_mul_star).q_eq w hw, ?_⟩
      rw [D.isSplitSquarefree_piNIdele.v_apply,
        ite_eq_right (D.isSplitSquarefree_piNIdele.star_notMem w hw)]
    · exact .inl (by rw [D.isSplitSquarefree_piNIdele.v_apply, ite_eq_right hw])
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
      have h_cop : (D.levelPrime 0).Coprime (D.levelPrime 1) := by grind [coprime_primes, Data]
      simpa using ⟨fun h ↦ ⟨dvd_of_mul_right_dvd h, dvd_of_mul_left_dvd h⟩,
        fun ⟨h₀, h₁⟩ ↦ h_cop.cast.mul_dvd h₀ h₁⟩
    rw [h_prod, Sigma.forall]
    exact forall_congr' fun i ↦ (D.natCast_levelPrime_dvd_iff i r).trans
      (forall_congr' fun w ↦ by simp)
  card_chosenPlaces := D.card_chosenPlace
  star_deltaE := P.star_deltaE
  span_deltaE := P.differentIdeal_eq_span_deltaE
  -- Each size inequality is compared on the logarithmic scale; `D.card_X₀` identifies the rank.
  ten_pow_five_le_varrho := D.nat_le_of_hasLogBound
  half_pow_le_inv_pow_six := by
                 rify [inv_pow]
                 exact D.le_of_hasLogBound
  mul_finrank_le_pow := by
             rify [finrank_eq_two_mul_card_infinitePlace, pow_mul']
             exact D.le_of_hasLogBound
  pow_le_k := D.nat_le_of_hasLogBound.trans D.card_X₀.ge
  thousand_mul_le_k := D.nat_le_of_hasLogBound.trans D.card_X₀.ge
  k_le_f := D.card_X₀.trans_le D.nat_le_of_hasLogBound
  mul_rootDiscr_pow_le := by
                 rify [Shape.k, card_X₀]
                 exact D.le_of_hasLogBound
  numInfPlaces_le_div := D.le_of_hasLogBound
  k_le_b := (Nat.cast_le.2 D.card_X₀.le).trans D.le_of_hasLogBound
  rootDiscr_le_b := D.le_of_hasLogBound
  succ_le_b := D.le_of_hasLogBound
  thousand_le_b := D.le_of_hasLogBound
  one_le_b := D.le_of_hasLogBound
  M_le_b_pow := D.le_of_hasLogBound
  le_M := D.le_of_hasLogBound
  five_le_N := D.le_of_hasLogBound
  pow_chain := ⟨D.nat_le_of_hasLogBound, D.nat_le_of_hasLogBound,
    D.nat_le_of_hasLogBound.trans D.card_X₀.ge⟩

/-- The Bessel system of `D.filling` at the infinite place `v` has type
`(D.paramW v, D.columnCount v)`: its full function is the Bessel function of the discrete series of
parameter `D.paramW v`, with values in the representation of U(X₀) of weight `D.columnCount v`. -/
lemma isDiscreteSeriesBessel_filling_besselSystem (v : D.Φ) :
    BesselSeriesData.IsDiscreteSeriesBessel (D.filling.besselSystem v) (D.paramW v) (D.columnCount v) :=
  D.besselSystem_spec v

/-- The level of index `0`, `D.levelX 0`, is a level on the first hermitian space X₀ of the sequence
X_j of D. It is the preimage, under the embedding `inclHFin` of the finite adelic points of U(X₀) in
those of U(Y₀), of `PoincareMap.BesselSeriesData.principalLevel`, the level K(M) of the elements that satisfy the
congruence modulo π and reduce to 1 at the chosen places. -/
lemma levelX_zero_eq_comap :
    D.levelX 0 = D.filling.principalLevel.comap D.filling.inclHFin := by
  -- Both sides say that `k` satisfies the congruence modulo `piN` and reduces to `1` at the chosen
  -- places; the left side also asks for `k ∈ stdLevel` (integrality), which the congruence
  -- contains.
  ext k
  -- The chosen places stay subtypes (`-Subtype.forall`), as the lemma on reductions is stated.
  simp [levelX, BesselSeriesData.principalLevel, levelOf, Subgroup.mem_comap, funext_iff, Sigma.forall,
    D.filling.reduction_inclHFin_eq_one_iff, D.filling.inclHFin_mem_latticeStabilizer_iff,
      -Subtype.forall]
  exact ⟨fun ⟨⟨_, h_red⟩, h_cong⟩ ↦ ⟨h_cong, h_red⟩,
    fun ⟨h_cong, h_red⟩ ↦ ⟨⟨h_cong.1, h_red⟩, h_cong⟩⟩

/-- The Bessel functions of the filling data satisfy the local bounds at every infinite place. -/
lemma filling_hasBesselLocalBounds : D.filling.HasBesselLocalBounds :=
  fun v ↦ D.besselSystem_hasLocalBounds v

end FillingData

end New.Data
