module

public import New.NumberTheory.Levels.LevelN.Idele
public import New.YoungDiagram.Grids.DescentCentres
public import New.YoungDiagram.Sizes.SourceColumnBounds
public import New.YoungDiagram.Indices.IndexCounts
public import KeyTheorems.PoincareMap.Data.BesselLocalBounds
public import KeyTheorems.PoincareMap.RealPlace.LocalAverageData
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

* `New.Data.besselSystemWithAverage`: the Bessel function at a real place, with its normalisation,
  Schur's bound, decay, cut and local bounds. That its coordinates are orthonormal is
  `PoincareMap.BesselSystem.orthonormal`, in `KeyTheorems.PoincareMap.RealPlace.Orthonormality`.
* `New.Data.filling`: the prime `New.Data.N`, the primes p₀, p₁ (field `levelPrime`) with their
  chosen places, the level `D.levelX 0` and a Bessel system at each infinite place.
* `New.Data.levelX_zero_eq_comap`: the level `D.levelX 0` is the preimage of the principal
  congruence subgroup K(M), that is `PoincareMap.BesselSeriesData.principalLevel`.

Notions from other files:
* `Seesaw.principalIdeleOfNormEq D.piN_mul_star`: the principal finite idele of `π`, where `N = π π̄`; `New.Data.piNPlaces` is
  the set of places dividing `π`.
* `New.Data.piM`: the conjugate of the integer `D.piMBar` of norm `p₀ p₁`; the chosen places are its
  prime divisors.

## Congruence notation

| Notation | Meaning |
|---|---|
| `p` | Rational split prime |
| `a` | Integral generator selecting places above `p` |
| `c` | Cofactor in the equation `a * star a = p * c`, coprime to `p` |
| `r` | Integral finite adele |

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

namespace PoincareMap.BesselSystem

open MeasureTheory Matrix Fintype RealPlace DiscreteSeries Norms.L2Operator

/-- A Bessel system fixed by the discrete-series convolution has local bounds for its
cut correlation under the parameter and size estimates. -/
lemma hasLocalBounds_cutBesselLocalCorrelation
    {𝔰 : Shape} {b : ℝ} {f A L : ℕ} {ε : 𝔰.BesselIndex → ℤˣ}
    [PoincareMap.DiscreteSeries.UnitarySignFrame 𝔰 ε]
    (B : BesselSystem 𝔰 b f) (l : HCParam ε)
    (h_gap : l.HasLargeGap A) (h_bound : ∀ i, |l i| ≤ L)
    (h_formal : B.deg = l.formalDegree) (h_weyl : B.deg = weylDimensionPoly l)
    (h_conv : convolve (B.besselFn .full) (fun g : 𝔰.G₁ ↦ l.formalDegree * l.dsCoeffInFrame g) =
      B.besselFn .full)
    (h_cut : Floors.IsCutBessel (B.besselFn .cut) B.rep
      (b ^ (6 * 𝔰.n + 2)) (𝔰.k - (3 * 𝔰.n + 6)) b (B.besselFn .full) f)
    (h_large : 2000 ≤ b) (h_rank : (𝔰.r : ℝ) ≤ b) (h_pi : Real.pi ≤ b)
    (h_entries : (L : ℝ) ≤ b ^ 2) (h_ball : 𝔰.r + L + 1 ≤ b ^ 4)
    (h_degree : 4000 * 𝔰.n ≤ f) :
    HasLocalBounds b (B.besselFn .cut) B.deg
      (Floors.cutBesselLocalCorrelation h_cut) := by
  have h_coeff : ∫⁻ g : 𝔰.G₁, ‖Floors.quotientPairing (B.besselFn .full) (B.besselFn .full) g‖ₑ ^ 2 =
      .ofReal B.deg⁻¹ * card B.Index ^ 2 := by
    rw [h_formal, ← B.isCutPair.lintegral_sq_full_eq]
    exact (B.isCutPair.isBesselFunction .full).lintegral_enorm_sq_integral_inner_translate
      h_gap B.isCutPair.integrable h_conv
  have h_const : B.deg * 𝔰.scaledVolumeRatio ≤ b ^ (4 * 𝔰.r ^ 2) := by
    rw [h_weyl]
    refine 𝔰.weylDimensionPoly_mul_scaledVolumeRatio_le_pow l (by linarith) h_rank h_pi fun i ↦ ?_
    have hi := h_bound i
    rify at hi
    exact hi.trans h_entries
  refine Floors.cutBesselLocalCorrelation_spec h_cut B.deg_pos h_coeff.le h_const (fun T hT ↦ ?_) h_degree
  rw [h_formal]
  exact formalDegree_mul_volume_ball_le h_gap h_bound h_large h_ball hT

end PoincareMap.BesselSystem

namespace SchurModule

/-- The additional first row is either the given length or zero. -/
lemma firstRowExcessAt_le {Φ : Type*} [DecidableEq Φ] (places : Finset Φ) (a : ℕ) (τ : Φ) :
    firstRowExcessAt places a τ ≤ a := by
  by_cases h : τ ∈ places <;> simp [firstRowExcessAt, h]

end SchurModule

namespace PoincareMap.BesselSeriesData

open Finset Fintype DiscreteSeries

/-- For a one-row weight, the lowest K-type is concentrated at the largest parameter
entry. The doubled parameter is bounded by twice the row length plus the last
position in the rank. -/
lemma lowestKTypeIndex_spec_of_oneRow
    (S : Shape) (columns : ℕ → ℕ) {u : Unit → S.κ → ℤ}
    (hu : IsHCParam (fun _ : Unit ↦ columns) 0 u) (h_rank : 1 < card S.κ)
    (h_rows : ∀ q : ℕ, 0 < q → q < card S.κ → q ≠ 1 → columns q = 0) :
    (∀ j : S.κ, (toHCParam 1 (u ())).lowestKType j =
      ↑(if j = lowestKTypeIndex S (hu.injective ()) then columns 1 else 0 : ℕ)) ∧
    ∀ j : S.κ, |u () j| ≤ (2 * columns 1 + card S.κ - 1 : ℤ) := by
  classical
  let i := lowestKTypeIndex S (hu.injective ())
  have hi : decreasingPosition (u ()) i = 0 := by
    rw [(decreasingPositionEquiv_spec (hu.injective ()) i).1]
    simp [i, lowestKTypeIndex]
  have h_column (p : ℕ) :
      ∑ q ∈ Ioo p (card S.κ), columns q = if p = 0 then columns 1 else 0 := by
    rw [sum_eq_ite 1]
    · simp [h_rank]
    · intro q hq h_one
      exact h_rows q ((Nat.zero_le p).trans_lt (mem_Ioo.1 hq).1) (mem_Ioo.1 hq).2 h_one
  refine ⟨fun j ↦ ?_, fun j ↦ ?_⟩
  · have h_position : decreasingPosition (u ()) j = 0 ↔ j = i := by
      refine ⟨fun hj ↦ hu.injective () ?_, fun h ↦ by simpa only [h] using hi⟩
      rw [hu.eq_hcParameter () j, hu.eq_hcParameter () i, hj, hi]
    rw [hu.lowestKType_eq, diagramWeight_apply, rankAt, h_column]
    simp [h_position, i]
  · have hp : decreasingPosition (u ()) j < card S.κ := by
      rw [(decreasingPositionEquiv_spec (hu.injective ()) j).1]
      exact (decreasingPositionEquiv (hu.injective ()) j).isLt
    rw [hu.eq_hcParameter () j, hcParameter, diagramWeight_apply, h_column, Pi.zero_apply]
    rw [abs_le]
    split <;> push_cast <;> omega

/-- Below the initial rank the column data give a single-row weight. Its first
row length and the rank bound the entries of the doubled parameter. -/
lemma lowestKTypeIndex_spec_of_columnCountAt
    (S : Shape) (k t gap firstWeight long : ℕ) {u : Unit → S.κ → ℤ}
    (hu : IsHCParam (fun _ : Unit ↦ columnCountAt k t gap firstWeight long) 0 u)
    (h_rank : card S.κ = k) (hk : 1 < k) :
    (∀ j : S.κ, (toHCParam 1 (u ())).lowestKType j =
      ↑(if j = lowestKTypeIndex S (hu.injective ()) then columnCountAt k t gap firstWeight long 1
        else 0 : ℕ)) ∧
    ∀ j : S.κ, |u () j| ≤ (2 * long + k - 1 : ℤ) := by
  have h_rows (q : ℕ) (_ : 0 < q) (hq : q < card S.κ) (h_one : q ≠ 1) :
      columnCountAt k t gap firstWeight long q = 0 := by
    rw [h_rank] at hq
    exact columnCountAt_eq_zero_of_lt_rank k t gap firstWeight long h_one hq
  simpa only [columnCountAt_one, h_rank] using
    lowestKTypeIndex_spec_of_oneRow S (columnCountAt k t gap firstWeight long) hu
      (h_rank.symm ▸ hk) h_rows

end PoincareMap.BesselSeriesData

namespace PoincareMap

open MeasureTheory Matrix Filling BesselSeriesData RealPlace DiscreteSeries

/-- The stationary point gives both a bound on its length and a lower bound on
the norm of the Bessel average of the highest Schur vector. -/
theorem stationaryBesselPoint_spec_for_schurAverage
    {𝔰 : Shape} {ε : 𝔰.BesselIndex → ℤˣ} [UnitarySignFrame 𝔰 ε]
    {X : Type} [Fintype X] {l : HCParam ε} {u : Unit → HCParam (n := 𝔰.κ) 1}
    {columns : Unit → ℕ → ℕ} (h_param : IsHCParam columns 0 u)
    {e : X ⊕ Fin (2 * 𝔰.ϱ + 2) ≃ 𝔰.BesselIndex} {B b β : ℝ}
    {a L excess : ℕ} (h_steep : IsSteep l B e) (τ : X ⊕ Unit ≃ 𝔰.κ)
    (ha : ∀ i : 𝔰.κ, (u ()).lowestKType i = if i = τ (Sum.inr ()) then (a : ℤ) else 0)
    (hB : 1 ≤ B) (hb : 3 * B + a ≤ b ^ 2) (hb_rank : 8 * 𝔰.n * 𝔰.r ≤ b)
    (hl : l.HasLargeGap excess) (hu : (u ()).HasLargeGap excess)
    (hL : ∀ i : 𝔰.BesselIndex, |l i| ≤ L) (hK : ∀ i : 𝔰.κ, |u () i| ≤ L)
    (hβ : 10 ^ 12 ≤ β) (h_rank : 𝔰.r + 𝔰.k + L ≤ β)
    (h_excess : 10 ^ 30 * ((𝔰.r + 𝔰.k) ^ 2 * β.log) ^ 3 ≤ excess) :
    let x := h_steep.stationaryBesselPoint τ ha hB
    besselLength x ≤ b ^ (5 * 𝔰.n) ∧
      besselBallVolume (ε := ε) x ≤ .ofReal (β ^ (20 * (𝔰.r + 𝔰.k) ^ 2)) *
        (.ofReal l.formalDegree *
          ∫⁻ y : 𝔰.G₁, ‖besselAverage l (unitarySchurRep (𝔰 := 𝔰) columns) x
            (unitarySchurVector (𝔰 := 𝔰) columns u) y‖ₑ ^ 2 ∂besselQuotMeasure) := by
  obtain ⟨hx, h_period⟩ := h_steep.stationaryBesselPoint_spec τ ha hB hb hb_rank
    hl hu hL hK hβ h_rank h_excess
  obtain ⟨_, _, h_cont, h_coef⟩ := unitarySchurRep_spec (𝔰 := 𝔰) h_param
  refine ⟨hx, ?_⟩
  exact besselBallVolume_le_of_period (h_steep.stationaryBesselPoint τ ha hB) h_cont
    hl (by positivity) h_coef h_period

/-- For the initial column counts, the single row determines the direction of
the stationary point and gives the bound on the compact parameter. -/
theorem stationaryBesselPoint_spec_for_initialColumns
    {𝔰 : Shape} {ε : 𝔰.BesselIndex → ℤˣ} [UnitarySignFrame 𝔰 ε]
    {X : Type} [Fintype X] {l : HCParam ε} {u : Unit → HCParam (n := 𝔰.κ) 1}
    {e : X ⊕ Fin (2 * 𝔰.ϱ + 2) ≃ 𝔰.BesselIndex} {B b β : ℝ} {L excess : ℕ}
    (h_steep : IsSteep l B e) (τ₀ : X ⊕ Unit ≃ 𝔰.κ)
    (k t gap firstWeight long : ℕ)
    (h_param : IsHCParam (fun _ : Unit ↦ columnCountAt k t gap firstWeight long) 0 u)
    (h_card : Fintype.card 𝔰.κ = k) (hk : 1 < k)
    (hK : (2 * long + k - 1 : ℤ) ≤ L)
    (hB : 1 ≤ B) (hb : 3 * B + columnCountAt k t gap firstWeight long 1 ≤ b ^ 2)
    (hb_rank : 8 * 𝔰.n * 𝔰.r ≤ b)
    (hl : l.HasLargeGap excess) (hu : (u ()).HasLargeGap excess)
    (hL : ∀ i : 𝔰.BesselIndex, |l i| ≤ L)
    (hβ : 10 ^ 12 ≤ β) (h_rank : 𝔰.r + 𝔰.k + L ≤ β)
    (h_excess : 10 ^ 30 * ((𝔰.r + 𝔰.k) ^ 2 * β.log) ^ 3 ≤ excess) :
    let i := lowestKTypeIndex 𝔰 (h_param.injective ())
    let τ := τ₀.trans (Equiv.swap (τ₀ (.inr ())) i)
    let x := h_steep.stationaryBesselPoint τ (u := u ()) (a := columnCountAt k t gap firstWeight long 1)
      (fun j ↦ by simpa [τ, i] using
        (lowestKTypeIndex_spec_of_columnCountAt 𝔰 k t gap firstWeight long h_param h_card hk).1 j) hB
    let columns := fun _ : Unit ↦ columnCountAt k t gap firstWeight long
    besselLength x ≤ b ^ (5 * 𝔰.n) ∧
      besselBallVolume (ε := ε) x ≤ .ofReal (β ^ (20 * (𝔰.r + 𝔰.k) ^ 2)) *
        (.ofReal l.formalDegree *
          ∫⁻ y : 𝔰.G₁, ‖besselAverage l (unitarySchurRep (𝔰 := 𝔰) columns) x
            (unitarySchurVector (𝔰 := 𝔰) columns u) y‖ₑ ^ 2 ∂besselQuotMeasure) := by
  intro i τ x columns
  have h_type := lowestKTypeIndex_spec_of_columnCountAt 𝔰 k t gap firstWeight long h_param h_card hk
  exact stationaryBesselPoint_spec_for_schurAverage h_param h_steep τ
    (fun j ↦ by simpa [τ, i] using h_type.1 j)
    hB hb hb_rank hl hu hL (fun j ↦ (h_type.2 j).trans hK) hβ h_rank h_excess

/-- A rational lower bound for `log 2` suffices to bound an exponential by a power of two. -/
lemma exp_le_two_pow_of_le_log_two_lower_bound {l : ℝ} {n : ℕ}
    (h : l ≤ n * 0.6931471803) : Real.exp l ≤ (2 : ℝ) ^ n := by
  have h_log : l ≤ n * Real.log 2 :=
    h.trans (mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le (by positivity))
  calc
    Real.exp l ≤ Real.exp (n * Real.log 2) := Real.exp_le_exp.mpr h_log
    _ = _ := by rw [Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)]

end PoincareMap

namespace PoincareMap.BesselSeriesData.IsDiscreteSeriesBessel

open MeasureTheory Matrix Fintype RealPlace DiscreteSeries Norms.L2Operator

/-- A Bessel average for a continuous representation with the Schur
coordinates has the prescribed discrete series when its parameter has the
required gaps and its value vector has norm one. -/
theorem of_besselAverageData
    {𝔰 : Shape} {b : ℝ} {f A : ℕ} {ε : 𝔰.BesselIndex → ℤˣ}
    [PoincareMap.DiscreteSeries.UnitarySignFrame 𝔰 ε] [IsHermitianInvolution 𝔰.J₁]
    {B : BesselSystem 𝔰 b f} {l : HCParam ε} {kw : ℕ → ℕ}
    (avg : BesselAverageData B l) (h_vector : ‖avg.vector‖ = 1)
    (h_cont : Continuous B.rep) (h_gap : l.HasLargeGap A)
    (h_degree_gap : l.HasLargeGap (10 * card 𝔰.BesselIndex ^ 5)) (h_degree : B.deg = l.formalDegree)
    (h_schur : let V := WeylIndex 𝔰.κ fun _ : Unit ↦ kw
      ∃ (C : Matrix V B.Index ℂ) (C' : Matrix B.Index V ℂ),
        C * C' = 1 ∧ C' * C = 1 ∧
        ∀ g : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ),
          C * (B.rep g).val = (schur (fun _ : Unit ↦ kw) fun _ ↦ (g : Matrix 𝔰.κ 𝔰.κ ℂ)ᵀ)ᵀ * C) :
    IsDiscreteSeriesBessel B l kw := by
  have h_value : B.besselFn .full =
      fun y ↦ avg.normalization • besselAverage l B.rep avg.point avg.vector y :=
    funext fun y ↦ (avg.spec y).2
  let K : 𝔰.G₁ → ℂ := fun g ↦ l.formalDegree * l.dsCoeffInFrame g
  have h_fixed : convolve (besselAverage l B.rep avg.point avg.vector) K =
      besselAverage l B.rep avg.point avg.vector :=
    PoincareMap.DiscreteSeries.convolve_besselAverage (x := avg.point) h_cont h_vector h_gap
  have h_conv : convolve (B.besselFn .full) K = B.besselFn .full := by
    rw [h_value]
    funext y
    calc
      _ = avg.normalization • convolve (besselAverage l B.rep avg.point avg.vector) K y := by
        simp [convolve, smul_comm _ avg.normalization, integral_smul]
      _ = _ := by rw [h_fixed]
  exact {
    deg_eq := h_degree.trans (Orbital.harish_chandra_degree_and_orbital h_degree_gap).1
    exists_conj_rep_eq_schur := h_schur
    exists_eq_besselAverage := ⟨avg.normalization, avg.point, avg.vector, avg.spec⟩
    integral_dsKernel_mul := (B.isCutPair.isBesselFunction .full).integral_dsKernel_mul_eq_of_convolve_eq
      h_gap h_conv }

/-- The normalized Schur vector for the specified column weight realizes a
Bessel system of the discrete series determined by the parameter at the grid origin. -/
theorem of_unitarySchurAverage_at_grid_origin
    {𝔰 : Shape} {b : ℝ} {f r k t weight halfGap A : ℕ}
    (number : 𝔰.BesselIndex ≃ Fin r)
    [frame : PoincareMap.DiscreteSeries.UnitarySignFrame 𝔰 (gridSignsAt number k t 0 false 0 0)]
    [IsHermitianInvolution 𝔰.J₁]
    (hk : 0 < k) (h_sizes : k + t + 1 ≤ halfGap) (h_r : Odd r) (h_t : Odd t)
    (h_weight : 2 * (2 * halfGap) ≤ liftWeightAt weight halfGap 1)
    (h_rank_gap : gapThreshold 𝔰.BesselIndex A ≤ 2 * halfGap)
    (h_degree_gap : 10 * card 𝔰.BesselIndex ^ 5 ≤ A) (columns : ℕ → ℕ) :
    let l := toHCParam (n := 𝔰.BesselIndex) (gridSignsAt number k t 0 false 0 0)
      (gridParamAt number t 0 false 0 0 (targetParameterAt k weight halfGap)
        (liftWeightAt weight halfGap))
    let h_gap : l.HasLargeGap A :=
      (hasGap_gridParamAt number hk h_sizes h_r h_t h_weight).mono h_rank_gap
    let cw := fun _ : Unit ↦ columns
    let I := WeylIndex 𝔰.κ cw
    let rep := unitarySchurRep (𝔰 := 𝔰) cw
    ∀ (F : FullOrCut → C(𝔰.G₁, EuclideanSpace ℂ I)) (h_cut : IsCutPair b f rep F)
      (h_bound : ∀ P ≥ b ^ 5, HasSchurBound (F .full) rep P
        (ENNReal.ofReal l.formalDegree⁻¹ * card I))
      (hb : 8 * 𝔰.r ≤ b) (J : ℕ → (ℕ → ℂˣ) → (ℕ → ℂˣ) → ℂ),
      let B : BesselSystem 𝔰 b f :=
        { Index := I
          besselFn := F
          deg := l.formalDegree
          deg_pos := formalDegree_pos h_gap
          rep := rep
          isCutPair := h_cut
          irreducible := (unitarySchurRep_spec (𝔰 := 𝔰) (besselValueParameter_spec 𝔰 columns)).2.1
          hasSchurBound := h_bound
          eight_mul_rank_le := hb
          bandLimit := J }
      ∀ (avg : BesselAverageData B l),
        avg.vector = unitarySchurVector (𝔰 := 𝔰) cw (besselValueParameter 𝔰 columns) →
        IsDiscreteSeriesBessel B l columns := by
  intro l h_gap cw I rep F h_cut h_bound hb J B avg h_vector
  let C := star (schurGramSqrt (𝔰 := 𝔰) cw)
  have h_value := besselValueParameter_spec 𝔰 columns
  obtain ⟨hC, -, h_cont, -⟩ := unitarySchurRep_spec (𝔰 := 𝔰) h_value
  have h_deg : B.deg = l.formalDegree := rfl
  exact of_besselAverageData avg (by rw [h_vector]; exact unitarySchurVector_norm h_value)
    h_cont h_gap (h_gap.mono (Nat.add_le_add_left h_degree_gap _)) h_deg
    ⟨C.val, C⁻¹.val, C.mul_inv, C.inv_mul, hC⟩

end PoincareMap.BesselSeriesData.IsDiscreteSeriesBessel

namespace UnitaryGroups

open NumberField

/-- Divisibility by a squarefree integer can be tested on chosen places and
their conjugates if the prime divisors are closed under conjugation and
the conjugate of each unchosen divisor is chosen. -/
theorem dvd_iff_valuation_lt_one_at_conjugate_pairs
    {E : Type} [Field E] [CMType E] {a : RingOfIntegers E} (chosen : FinPlace E → Prop)
    (h_val : ∀ {u : FinPlace E}, a ∈ u.asIdeal → u.intValuation a = WithZero.exp (-1))
    (h_star : ∀ u : FinPlace E, a ∈ u.asIdeal → a ∈ (star u).asIdeal)
    (h_chosen : ∀ u : FinPlace E, a ∈ u.asIdeal → ¬ chosen u → chosen (star u))
    (r : Ô E) :
    algebraMap (RingOfIntegers E) (Ô E) a ∣ r ↔
      ∀ i : {u : FinPlace E // chosen u ∧ a ∈ u.asIdeal},
        Valued.v (r.val i.val) < 1 ∧ Valued.v (r.val (star i.val)) < 1 := by
  rw [dvd_iff_reduceAt_eq_zero h_val]
  simp only [reduceAt_eq_zero]
  refine ⟨fun h i ↦ ⟨h i.val i.prop.2, h (star i.val) (h_star i.val i.prop.2)⟩, fun h u hu ↦ ?_⟩
  by_cases hcu : chosen u
  · exact (h ⟨u, hcu, hu⟩).1
  · exact (congrArg (fun w : FinPlace E ↦ Valued.v (r.val w) < 1) (star_star u)).mp
      (h ⟨star u, h_chosen u hu hcu, h_star u hu⟩).2

end UnitaryGroups

namespace CyclotomicTower.Parameters

open NumberField

/-- `↑p ∣ r` iff the components of `r` at the places above `p` dividing `a` and at
their conjugates have valuation less than one, for a split prime `p` dividing
the norm of `a` exactly once. -/
lemma natCast_dvd_iff_valuation_lt_one_abovePrimeDividing
    {P : Parameters} {s : ℕ} {a : 𝓞 (P.E s)} {p c : ℕ} [Fact p.Prime]
    (h_split : p ≡ 1 [MOD P.q₁ s * P.d])
    (h_norm : a * star a = p * c) (h_coprime : p.Coprime c) (r : Ô (P.E s)) :
    (p : Ô (P.E s)) ∣ r ↔
      ∀ w : FinPlace.AbovePrimeDividing a p,
        Valued.v (r.1 w) < 1 ∧ Valued.v (r.1 (star w.1)) < 1 := by
  rw [← map_natCast (algebraMap (𝓞 (P.E s)) (Ô (P.E s)))]
  exact UnitaryGroups.dvd_iff_valuation_lt_one_at_conjugate_pairs
    (a := (p : 𝓞 (P.E s))) (fun w ↦ a ∈ w.asIdeal)
    (fun hw ↦ intValuation_natCast_eq_exp_neg_one hw (not_dvd_q₁_mul_d_of_modEq_one h_split))
    (fun _ hw ↦ by simpa using hw) (fun _ hw ↦ (divides_star_iff h_split h_norm h_coprime hw).2) r

end CyclotomicTower.Parameters

namespace PoincareMap.BesselSeriesData

open Matrix NumberField

/-- In the middle unitary group, the principal level is cut out by the
congruence at the level generator and trivial reductions at the chosen places. -/
theorem levelOf_inf_congruenceGL_eq_comap_inclHFin
    {E : Type} [Field E] [CMType E] {𝔰 : Shape} (S : BesselSeriesData E 𝔰) :
    levelOf (n := 𝔰.κ) (fun x : Σ i : Fin 2, S.chosenPlaces i ↦ x.2.val) ⊥ ⊓
      (congruenceGL (Ô E ∙ S.piN.val) fun _ : Unit ↦ 𝔰.k₀).subgroupOf (U 1) =
      S.principalLevel.comap S.inclHFin := by
  ext k
  -- The congruence already implies integrality in the middle group.
  simp [BesselSeriesData.principalLevel, levelOf, Subgroup.mem_comap, funext_iff, Sigma.forall,
    S.reduction_inclHFin_eq_one_iff, S.inclHFin_mem_latticeStabilizer_iff, -Subtype.forall]
  exact ⟨fun ⟨⟨_, h_red⟩, h_cong⟩ ↦ ⟨h_cong, h_red⟩,
    fun ⟨h_cong, h_red⟩ ↦ ⟨⟨h_cong.1, h_red⟩, h_cong⟩⟩

end PoincareMap.BesselSeriesData

/-! ## Standard data -/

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

/-- The real point at which the normalized Bessel average is formed. -/
noncomputable def besselAveragePoint (v : D.Φ) : D.shape.G₁ :=
  let hu := besselValueParameter_spec D.shape ((columnCountsAt D.k D.t D.gap (D.liftWeight 1) (firstRowExcessAt D.aPlaces D.a)) v)
  let i := lowestKTypeIndex D.shape (hu.injective ())
  (D.steepNumbering_spec false v).stationaryBesselPoint (.swap (.inr ()) i)
    (u := toHCParam 1 (besselValueParameter D.shape ((columnCountsAt D.k D.t D.gap (D.liftWeight 1) (firstRowExcessAt D.aPlaces D.a)) v) ())) (a := (columnCountsAt D.k D.t D.gap (D.liftWeight 1) (firstRowExcessAt D.aPlaces D.a)) v 1)
    (ha := by
      have h_card : card D.shape.κ = D.k := card_columnBasisIndex_stage_zero D.t D.k_pos
      have hk : 1 < D.k := one_lt_rank_of_liftBounds D.ten_thousand_le_m D.hundred_mul_m_le_k
      simpa [i, columnCountsAt] using (lowestKTypeIndex_spec_of_columnCountAt D.shape D.k D.t D.gap
        (D.liftWeight 1 v) (firstRowExcessAt D.aPlaces D.a v) hu h_card hk).1)
    (hB := D.le_of_hasLogBound)

lemma besselAveragePoint_spec (v : D.Φ) :
    let ε : D.shape.BesselIndex → ℤˣ := (D.signsY 0 ·)
    letI : SignFrame D.shape.J₁ ε := D.unitarySignFrameY.toSignFrame
    let l : HCParam ε := toHCParam ε (D.paramW v)
    let rep := unitarySchurRep (𝔰 := D.shape) (fun _ : Unit ↦ (columnCountsAt D.k D.t D.gap (D.liftWeight 1) (firstRowExcessAt D.aPlaces D.a)) v)
    let e := unitarySchurVector (𝔰 := D.shape) (fun _ : Unit ↦ (columnCountsAt D.k D.t D.gap (D.liftWeight 1) (firstRowExcessAt D.aPlaces D.a)) v)
      (besselValueParameter D.shape ((columnCountsAt D.k D.t D.gap (D.liftWeight 1) (firstRowExcessAt D.aPlaces D.a)) v))
    let x := D.besselAveragePoint v
    besselLength x ≤ D.b ^ (5 * D.shape.n) ∧
      besselBallVolume (ε := ε) x ≤
        .ofReal (D.b ^ (3 * (20 * (D.shape.r + D.shape.k) ^ 2))) * (.ofReal l.formalDegree *
          ∫⁻ y : D.shape.G₁, ‖besselAverage l rep x e y‖ₑ ^ 2 ∂besselQuotMeasure) := by
  let ε : D.shape.BesselIndex → ℤˣ := (D.signsY 0 ·)
  let frame : SignFrame D.shape.J₁ ε := D.unitarySignFrameY.toSignFrame
  let hu := besselValueParameter_spec D.shape ((columnCountsAt D.k D.t D.gap (D.liftWeight 1) (firstRowExcessAt D.aPlaces D.a)) v)
  have hu_gap : (toHCParam 1 (besselValueParameter D.shape ((columnCountsAt D.k D.t D.gap (D.liftWeight 1) (firstRowExcessAt D.aPlaces D.a)) v) ())).HasLargeGap (D.r ^ 7) :=
    hu.hasGap () _
  let l : HCParam ε := toHCParam ε (D.paramW v)
  have h_gap : l.HasLargeGap (D.r ^ 7) :=
    (D.hasGap_signsY_paramW v).mono D.nat_le_of_hasLogBound
  have h_card : D.shape.k = D.k := card_columnBasisIndex_stage_zero D.t D.k_pos
  have hk : 1 < D.k := one_lt_rank_of_liftBounds D.ten_thousand_le_m D.hundred_mul_m_le_k
  have h_first := firstRowExcessAt_le D.aPlaces D.a v
  have h_upper_rank : D.k ≤ D.a := D.nat_le_of_hasLogBound
  obtain ⟨hx, h_volume⟩ := PoincareMap.stationaryBesselPoint_spec_for_initialColumns (l := l)
    (D.steepNumbering_spec false v) (Equiv.refl _) D.k D.t D.gap
    (D.liftWeight 1 v) (firstRowExcessAt D.aPlaces D.a v) hu h_card hk
    (L := 3 * D.a) (b := D.b) (β := D.b ^ 3) (hK := by omega) (hB := D.le_of_hasLogBound)
    (hb := liftWeight_add_columnCountsAt_one_le D.k D.t D.gap D.a D.aPlaces
      (D.liftWeight 1) v (D.liftWeight 0 v) D.b D.le_of_hasLogBound)
    (hb_rank := D.le_of_hasLogBound)
    (hl := h_gap) (hu := hu_gap) (hL := abs_paramWAt_le_of_liftWeight_le D.basisNumber D.k D.m (D.weight v) D.halfGap
      (3 * D.a) D.b D.r_add_one (by have := D.k_add_t_add_one_le_halfGap; omega)
      (D.liftWeight_le_two_mul_b le_rfl v) D.nat_le_of_hasLogBound)
    (hβ := D.le_of_hasLogBound) (h_rank := by
      rw [h_card]
      exact D.le_of_hasLogBound)
    (h_excess := by
      rw [h_card]
      exact D.le_of_hasLogBound)
  dsimp only
  refine ⟨hx, ?_⟩
  rw [pow_mul]
  exact h_volume

-- Keeps definitional checks from unfolding the finite sums.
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
  let h_deg_pos : 0 < l.formalDegree := formalDegree_pos h_gap
  let weight (_ : Unit) := (columnCountsAt D.k D.t D.gap (D.liftWeight 1) (firstRowExcessAt D.aPlaces D.a)) v
  let rep := unitarySchurRep (𝔰 := D.shape) weight
  let h_rep := unitarySchurRep_spec (𝔰 := D.shape) (besselValueParameter_spec D.shape ((columnCountsAt D.k D.t D.gap (D.liftWeight 1) (firstRowExcessAt D.aPlaces D.a)) v))
  let h_irred := h_rep.2.1
  let h_cont := h_rep.2.2.1
  let I : Type := WeylIndex D.shape.κ weight
  let e : EuclideanSpace ℂ I :=
    unitarySchurVector (𝔰 := D.shape) weight (besselValueParameter D.shape ((columnCountsAt D.k D.t D.gap (D.liftWeight 1) (firstRowExcessAt D.aPlaces D.a)) v))
  let he : ‖e‖ = 1 := unitarySchurVector_norm (𝔰 := D.shape) (besselValueParameter_spec D.shape ((columnCountsAt D.k D.t D.gap (D.liftWeight 1) (firstRowExcessAt D.aPlaces D.a)) v))
  let x := D.besselAveragePoint v
  let h_point := D.besselAveragePoint_spec v
  let hx := h_point.1
  let h_volume := h_point.2
  let F := normalizedBesselAverage x h_cont he h_gap
  let h_norm := normalizedBesselAverage_spec h_gap h_abs D.f h_cont he h_volume hx
    (hb_large := D.le_of_hasLogBound) (hr := D.nat_le_of_hasLogBound)
    (hm := by
      have hk : D.shape.k ≤ D.shape.r := (card_columnBasisIndex_stage_zero D.t D.k_pos).trans_le (D.k_le_r.trans D.card_rowIndex.ge)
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
  have h_card : D.shape.k = D.k := card_columnBasisIndex_stage_zero D.t D.k_pos
  let h_sizes :=
    Floors.RealPlaceSizes.of_rank_bounds D.shape (b := D.b) D.le_of_hasLogBound
      (by rw [h_card]; exact D.nat_lt_of_hasLogBound)
      (h_card.ge.trans' D.nat_le_of_hasLogBound) D.nat_le_of_hasLogBound D.le_of_hasLogBound
  let J := Floors.cutBesselLocalCorrelation (F := besselCut D.b F) ⟨h_tail, h_sizes, h_irred⟩
  let B : BesselSystem D.shape D.b D.f :=
    { Index := I
      besselFn := FullOrCut.select F (besselCut D.b F)
      deg := l.formalDegree
      deg_pos := h_deg_pos
      rep := rep
      isCutPair := h_tail
      irreducible := h_irred
      hasSchurBound := h_schur
      eight_mul_rank_le := D.le_of_hasLogBound
      bandLimit := J }
  ⟨B,
    { point := x
      normalization := besselAverageNormalization l rep x e
      vector := e
      spec := fun y ↦ ⟨integrable_besselIntegrand x h_cont he h_gap y, rfl⟩ }⟩

end BesselSystemExists

section FillingData

open Real Parameters Nat

variable {P : Parameters} (D : Data P)

instance : D.HasLogLower (ofNat(2) ^ D.ϱ) (10 * D.logB) where
  out := by
    refine PoincareMap.exp_le_two_pow_of_le_log_two_lower_bound ?_
    norm_num
    exact D.le_of_hasLogBound

/-- The filling data `PoincareMap.BesselSeriesData` attached to the admissible data D. They record the prime N, the
idele of π (in the field `piN`), the primes p₀, p₁ with chosen places, `deltaE`, and Bessel systems
constructed by `New.Data.besselSystemWithAverage`. The type of these systems is stated in
`New.Data.isDiscreteSeriesBessel_filling_besselSystem`. -/
noncomputable def filling : BesselSeriesData D.E D.shape where
  N := D.N
  levelPrime := D.levelPrime
  piN := (Seesaw.principalIdeleOfNormEq D.piN_mul_star)
  deltaE := P.deltaE D.towerExp
  b := D.b
  chosenPlaces i := fun w ↦ D.piM ∈ w.1 ∧ ↑(D.levelPrime i) ∈ w.1
  fintypeChosen i := inferInstanceAs (Fintype (D.ChosenPlace i))
  sourceLevel := D.levelX 0
  classAut_eq_bot := D.classAut_levelX_zero_eq_bot
  besselSystem v := (D.besselSystemWithAverage v).1
  piN_mul_star := mod_cast (Seesaw.isSplitSquarefree_principalIdeleOfNormEq (Parameters.modEq_one_of_q₂_sq (P := P) (s := D.towerExp) D.N_modEq_one_q₂_sq) D.piN_mul_star).algebraMap_eq_mul_star.symm
  N_prime := D.N_prime
  N_split w := by
    by_cases hw : w ∈ D.piNPlaces
    · refine .inr ⟨(isSplitLevel_placesDividingLevelGenerator (P := P) (s := D.towerExp) (Parameters.modEq_one_of_q₂_sq (P := P) (s := D.towerExp) D.N_modEq_one_q₂_sq) D.piN_mul_star).q_eq w hw, ?_⟩
      rw [(Seesaw.isSplitSquarefree_principalIdeleOfNormEq (Parameters.modEq_one_of_q₂_sq (P := P) (s := D.towerExp) D.N_modEq_one_q₂_sq) D.piN_mul_star).v_apply,
        ite_eq_right ((Seesaw.isSplitSquarefree_principalIdeleOfNormEq (Parameters.modEq_one_of_q₂_sq (P := P) (s := D.towerExp) D.N_modEq_one_q₂_sq) D.piN_mul_star).star_notMem w hw)]
    · exact .inl (by rw [(Seesaw.isSplitSquarefree_principalIdeleOfNormEq (Parameters.modEq_one_of_q₂_sq (P := P) (s := D.towerExp) D.N_modEq_one_q₂_sq) D.piN_mul_star).v_apply, ite_eq_right hw])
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
    D.nat_le_of_hasLogBound.trans (card_columnBasisIndex_stage_zero D.t D.k_pos).ge⟩

/-- The Bessel system of `D.filling` at the infinite place `v` has type
`(D.paramW v, (columnCountsAt D.k D.t D.gap (D.liftWeight 1) (firstRowExcessAt D.aPlaces D.a)) v)`: its full function is the Bessel function of the discrete series of
parameter `D.paramW v`, with values in the representation of U(X₀) of weight `(columnCountsAt D.k D.t D.gap (D.liftWeight 1) (firstRowExcessAt D.aPlaces D.a)) v`. -/
lemma isDiscreteSeriesBessel_filling_besselSystem (v : D.Φ) :
    BesselSeriesData.IsDiscreteSeriesBessel (D.filling.besselSystem v) (D.paramW v) ((columnCountsAt D.k D.t D.gap (D.liftWeight 1) (firstRowExcessAt D.aPlaces D.a)) v) := by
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
    ((columnCountsAt D.k D.t D.gap (D.liftWeight 1) (firstRowExcessAt D.aPlaces D.a)) v)
    B.besselFn B.isCutPair B.hasSchurBound B.eight_mul_rank_le B.bandLimit
    (D.besselSystemWithAverage v).2 rfl

/-- The level of index `0`, `D.levelX 0`, is a level on the first hermitian space X₀ of the sequence
X_j of D. It is the preimage, under the embedding `inclHFin` of the finite adelic points of U(X₀) in
those of U(Y₀), of `PoincareMap.BesselSeriesData.principalLevel`, the level K(M) of the elements that satisfy the
congruence modulo π and reduce to 1 at the chosen places. -/
lemma levelX_zero_eq_comap :
    D.levelX 0 = D.filling.principalLevel.comap D.filling.inclHFin := by
  exact D.filling.levelOf_inf_congruenceGL_eq_comap_inclHFin

open MeasureTheory Matrix Finset Fintype Filling BesselSeriesData RealPlace DiscreteSeries Norms.L2Operator CStarRing in
/-- The Bessel functions of the filling data satisfy the local bounds at every infinite place. -/
lemma filling_hasBesselLocalBounds : D.filling.HasBesselLocalBounds := by
  intro v
  let B := (D.besselSystemWithAverage v).1
  let ε : D.shape.BesselIndex → ℤˣ := (D.signsY 0 ·)
  let l : HCParam ε := toHCParam ε (D.paramW v)
  have h_gap : l.HasLargeGap (D.r ^ 7) := (D.hasGap_signsY_paramW v).mono D.nat_le_of_hasLogBound
  have h_abs := abs_paramWAt_le_of_liftWeight_le D.basisNumber D.k D.m (D.weight v) D.halfGap
      (3 * D.a) D.b D.r_add_one (by have := D.k_add_t_add_one_le_halfGap; omega)
      (D.liftWeight_le_two_mul_b le_rfl v) D.nat_le_of_hasLogBound
  let h_cont := (unitarySchurRep_spec (𝔰 := D.shape) (besselValueParameter_spec D.shape ((columnCountsAt D.k D.t D.gap (D.liftWeight 1) (firstRowExcessAt D.aPlaces D.a)) v))).2.2.1
  have hF_fix := convolve_normalizedBesselAverage (x := D.besselAveragePoint v) h_cont
    (unitarySchurVector_norm (𝔰 := D.shape) (besselValueParameter_spec D.shape ((columnCountsAt D.k D.t D.gap (D.liftWeight 1) (firstRowExcessAt D.aPlaces D.a)) v))) h_gap
  have h_card : D.shape.k = D.k := card_columnBasisIndex_stage_zero D.t D.k_pos
  have h_sizes :=
    Floors.RealPlaceSizes.of_rank_bounds D.shape (b := D.b) D.le_of_hasLogBound
      (by rw [h_card]; exact D.nat_lt_of_hasLogBound)
      (h_card.ge.trans' D.nat_le_of_hasLogBound) D.nat_le_of_hasLogBound D.le_of_hasLogBound
  have h_r : D.shape.r = D.r := D.card_rowIndex
  exact B.hasLocalBounds_cutBesselLocalCorrelation l h_gap h_abs rfl
    (D.isDiscreteSeriesBessel_filling_besselSystem v).deg_eq hF_fix ⟨B.isCutPair, h_sizes, B.irreducible⟩ D.le_of_hasLogBound (by rw [h_r]; exact D.le_of_hasLogBound)
    D.le_of_hasLogBound D.le_of_hasLogBound D.le_of_hasLogBound D.nat_le_of_hasLogBound

end FillingData

end New.Data
