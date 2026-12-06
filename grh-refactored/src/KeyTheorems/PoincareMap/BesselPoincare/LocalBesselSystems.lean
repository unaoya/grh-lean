module

public import AutomorphicTheory.Weil.YoungDiagram.Grids.DescentCentres
public import AutomorphicTheory.Weil.YoungDiagram.Grids.Parameters
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelM.ChosenResidueGroupOrders
public import NumberTheory.CyclotomicTower.NumberTheory.Field.PrimeDecomposition
public import NumberTheory.NumberFields.General.NumberTheory.LevelGeneratorPlaces
public import Foundations.PowerSeries.General.Algebra.PolynomialOperators
public import Representations.SchurModule.YoungDiagram.Sizes.SourceColumnBounds
public import KeyTheorems.PoincareMap.BesselSeriesData.BesselLocalBounds
public import KeyTheorems.PoincareMap.RealPlace.LocalAverageData
public import Representations.DiscreteSeries.Character.FormalDegree -- shake: keep
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelN.ScalarFinAtPlace
public import NumberTheory.ClassField.NumberTheory.Twists.TameTwists
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelN.MatrixReduction
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelN.SquarefreeIdeles
public import AutomorphicTheory.AutomorphicForm.Spaces.GradedLattices
public import Representations.UnitaryGroups.Weil.Periods.Grading
public import KeyTheorems.PoincareMap.RealPlace.Basic.VolumeBounds
public import KeyTheorems.PoincareMap.RealPlace.CutTailBound
public import KeyTheorems.PoincareMap.RealPlace.SchurBound
public import KeyTheorems.PoincareMap.RealPlace.SchurCoordinates
public import KeyTheorems.PoincareMap.RealPlace.DiscreteSeriesKernel
public import KeyTheorems.PoincareMap.LocalDensities.RealPlace.RealBandLimits
public import KeyTheorems.PoincareMap.Terms.Contributing.BesselCharacterAgreement

/-!
# Local Bessel averages, kernels and filling data

The constructions give the real-place bounds and the level comparisons used for Bessel filling data.

## Relation to the literature

Source: undetermined.
-/

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries MatrixAlgebra
  NumberFields SchurModule UnitaryGroups Weil

@[expose] public section

open Exchange PoincareMap

namespace PoincareMap.BesselAverageData

open MeasureTheory Matrix Fintype RealPlace PoincareMap.DiscreteSeries Norms.L2Operator

/-- The discrete-series kernel reproduces the full Bessel function represented by the average. -/
lemma convolve_full {𝔰 : Shape} {b : ℝ} {f A : ℕ} {ε : 𝔰.BesselIndex → ℤˣ}
    [PoincareMap.DiscreteSeries.UnitarySignFrame 𝔰 ε]
    {B : BesselSystem 𝔰 b f} {l : HCParam ε}
    (avg : BesselAverageData B l) (h_cont : Continuous B.rep)
    (h_vector : ‖avg.vector‖ = 1) (h_gap : l.HasLargeGap A) :
    convolve (B.besselFn .full) (fun g : 𝔰.G₁ ↦ l.formalDegree * l.dsCoeffInFrame g) =
      B.besselFn .full := by
  have h_value : B.besselFn .full =
      fun y ↦ avg.normalization • besselAverage l B.rep avg.point avg.vector y :=
    funext fun y ↦ (avg.spec y).2
  let K : 𝔰.G₁ → ℂ := fun g ↦ l.formalDegree * l.dsCoeffInFrame g
  have h_fixed : convolve (besselAverage l B.rep avg.point avg.vector) K =
      besselAverage l B.rep avg.point avg.vector :=
    PoincareMap.DiscreteSeries.convolve_besselAverage (x := avg.point) h_cont h_vector h_gap
  change convolve (B.besselFn .full) K = B.besselFn .full
  rw [h_value]
  funext y
  calc
    _ = avg.normalization • convolve (besselAverage l B.rep avg.point avg.vector) K y := by
      simp [convolve, smul_comm _ avg.normalization, integral_smul]
    _ = _ := by rw [h_fixed]

end PoincareMap.BesselAverageData

namespace PoincareMap.BesselSystem

open MeasureTheory Matrix Fintype RealPlace PoincareMap.DiscreteSeries Norms.L2Operator

/-- The cut correlation has `HasLocalBounds b` when the Bessel function is fixed by
the discrete-series convolution and the parameter entries satisfy `|l i| ≤ b ^ 2`. -/
lemma hasLocalBounds_cutBesselLocalCorrelation
    {𝔰 : Shape} {b : ℝ} {f A : ℕ} {ε : 𝔰.BesselIndex → ℤˣ}
    [PoincareMap.DiscreteSeries.UnitarySignFrame 𝔰 ε]
    (B : BesselSystem 𝔰 b f) (l : HCParam ε)
    (h_gap : l.HasLargeGap A) (h_bound : ∀ i, |(l i : ℝ)| ≤ b ^ 2)
    (h_formal : B.deg = l.formalDegree) (h_weyl : B.deg = weylDimensionPoly l)
    (h_conv : convolve (B.besselFn .full) (fun g : 𝔰.G₁ ↦ l.formalDegree * l.dsCoeffInFrame g) =
      B.besselFn .full)
    (h_cut : Floors.IsCutBessel (B.besselFn .cut) B.rep
      (b ^ (6 * 𝔰.n + 2)) (𝔰.k - (3 * 𝔰.n + 6)) b (B.besselFn .full) f)
    (h_large : 2000 ≤ b) (h_rank : (𝔰.r : ℝ) ≤ b) (h_pi : Real.pi ≤ b)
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
    exact 𝔰.weylDimensionPoly_mul_scaledVolumeRatio_le_pow l (by linarith) h_rank h_pi h_bound
  refine Floors.cutBesselLocalCorrelation_spec h_cut B.deg_pos h_coeff.le h_const (fun T hT ↦ ?_) h_degree
  rw [h_formal]
  have h_entries (i : 𝔰.BesselIndex) : |l i| ≤ (⌊b ^ 2⌋₊ : ℤ) := by
    have hi : (l i).natAbs ≤ ⌊b ^ 2⌋₊ := Nat.le_floor (by simpa using h_bound i)
    simpa only [Int.natCast_natAbs] using (Int.ofNat_le.mpr hi)
  have h_ball : (𝔰.r : ℝ) + ⌊b ^ 2⌋₊ + 1 ≤ b ^ 4 := by
    have h_floor := Nat.floor_le (sq_nonneg b)
    have h_square : 4 ≤ b ^ 2 := by nlinarith
    have h_linear : b + 1 ≤ b ^ 2 := by nlinarith [sq_nonneg (b - 1)]
    nlinarith [mul_nonneg (sq_nonneg b) (sub_nonneg.mpr h_square)]
  exact formalDegree_mul_volume_ball_le h_gap h_entries h_large h_ball hT

/-- A full Bessel function realized by an average gives local bounds for its cut correlation. -/
lemma hasLocalBounds_cutBesselLocalCorrelation_of_average
    {𝔰 : Shape} {b : ℝ} {f A : ℕ} {ε : 𝔰.BesselIndex → ℤˣ}
    [PoincareMap.DiscreteSeries.UnitarySignFrame 𝔰 ε]
    {B : BesselSystem 𝔰 b f} {l : HCParam ε}
    (avg : BesselAverageData B l) (h_cont : Continuous B.rep)
    (h_vector : ‖avg.vector‖ = 1)
    (h_gap : l.HasLargeGap A) (h_bound : ∀ i, |(l i : ℝ)| ≤ b ^ 2)
    (h_formal : B.deg = l.formalDegree) (h_weyl : B.deg = weylDimensionPoly l)
    (h_cut : Floors.IsCutBessel (B.besselFn .cut) B.rep
      (b ^ (6 * 𝔰.n + 2)) (𝔰.k - (3 * 𝔰.n + 6)) b (B.besselFn .full) f)
    (h_large : 2000 ≤ b) (h_rank : (𝔰.r : ℝ) ≤ b) (h_pi : Real.pi ≤ b)
    (h_degree : 4000 * 𝔰.n ≤ f) :
    HasLocalBounds b (B.besselFn .cut) B.deg (Floors.cutBesselLocalCorrelation h_cut) :=
  B.hasLocalBounds_cutBesselLocalCorrelation l h_gap h_bound h_formal h_weyl
    (avg.convolve_full h_cont h_vector h_gap) h_cut h_large h_rank h_pi h_degree

end PoincareMap.BesselSystem

namespace SchurModule

/-- The additional first row is either the given length or zero. -/
lemma firstRowExcessAt_le {Φ : Type*} [DecidableEq Φ] (places : Finset Φ) (a : ℕ) (τ : Φ) :
    firstRowExcessAt places a τ ≤ a := by
  by_cases h : τ ∈ places <;> simp [firstRowExcessAt, h]

end SchurModule

namespace PoincareMap.BesselSeriesData

open Finset Fintype PoincareMap.DiscreteSeries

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
    rw [hu.lowestKType_eq, diagramWeight_apply, FormalSeries.rankAt, h_column]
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

open MeasureTheory Matrix Filling BesselSeriesData RealPlace PoincareMap.DiscreteSeries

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

open MeasureTheory Matrix Fintype RealPlace PoincareMap.DiscreteSeries Norms.L2Operator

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
  exact {
    deg_eq := h_degree.trans (Orbital.harish_chandra_degree_and_orbital h_degree_gap).1
    exists_conj_rep_eq_schur := h_schur
    exists_eq_besselAverage := ⟨avg.normalization, avg.point, avg.vector, avg.spec⟩
    integral_dsKernel_mul := (B.isCutPair.isBesselFunction .full).integral_dsKernel_mul_eq_of_convolve_eq
      h_gap (avg.convolve_full h_cont h_vector h_gap) }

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

namespace PoincareMap.DiscreteSeries

open Matrix Fintype

/-- For `J₁ = gradedGram e 1`, the graded frame puts `J₁` into the signs
`ε` and is unitary. -/
@[instance_reducible]
noncomputable def unitarySignFrameOfGradedGram
    {𝔰 : Shape} {X : Type} [Fintype X] [DecidableEq X]
    {ε : 𝔰.BesselIndex → ℤˣ}
    (e : (X ⊕ Unit) ⊕ Fin (2 * 𝔰.ϱ + 1) ≃ 𝔰.BesselIndex)
    (orderX : X ≃ Fin (card X))
    (h_card : Exchange.negCount ε = (2 * 𝔰.ϱ + 1 + 1) / 2)
    (h_gram : 𝔰.J₁ = gradedGram e (1 : ℂ)) : UnitarySignFrame 𝔰 ε :=
  let p := Seesaw.gradedGramFrame e orderX 1 h_card
  have hp := Seesaw.gradedGramFrame_spec e orderX (RingHom.id ℂ) one_pos h_card
  { matrix := (.mkOfMulEqOne pᴴ p (hp.2 rfl))⁻¹
    gram_eq := by
      convert! hp.1
      ext i j
      simp only [h_gram, Matrix.map_apply, RingHom.id_apply, Nat.cast_one]
    mem_unitary := ⟨hp.2 rfl, Units.inv_mul _⟩ }

end PoincareMap.DiscreteSeries

namespace PoincareMap.BesselAverageData

open Matrix PoincareMap.DiscreteSeries

/-- The full part of a Bessel system supplies average data when it is
the normalized average of a unit vector against the local representation. -/
noncomputable def ofNormalizedBesselAverage
    {𝔰 : Shape} {ε : 𝔰.BesselIndex → ℤˣ} [UnitarySignFrame 𝔰 ε]
    [IsHermitianInvolution 𝔰.J₁] {b : ℝ} {f A : ℕ}
    (B : BesselSystem 𝔰 b f) {l : _root_.DiscreteSeries.HCParam ε} (x : 𝔰.G₁)
    {v : EuclideanSpace ℂ B.Index} (h_cont : Continuous B.rep) (hv : ‖v‖ = 1)
    (h_gap : l.HasLargeGap A)
    (h_full : ∀ y, B.besselFn .full y = normalizedBesselAverage x h_cont hv h_gap y) :
    BesselAverageData B l where
  point := x
  normalization := besselAverageNormalization l B.rep x v
  vector := v
  spec y :=
    ⟨PoincareMap.DiscreteSeries.integrable_besselIntegrand x h_cont hv h_gap y, h_full y⟩

end PoincareMap.BesselAverageData

namespace AutomorphicForm.Seesaw.IsSplitSquarefree

open NumberField Valued

/-- At level places the residue cardinality is `N` and the conjugate
valuation is one. At other places the chosen idele has valuation one. -/
lemma valuation_eq_one_or_q_eq_and_conj_valuation_eq_one {E : Type} [Field E] [CMType E]
    {places : Finset (FinPlace E)} {N : ℕ} [IsSplitLevel places N] {π : (𝔸f E)ˣ}
    (h : IsSplitSquarefree places (N : E) π) (w : FinPlace E) :
    v (π.val w) = 1 ∨ w.q = N ∧ v (π.val (star w)) = 1 := by
  classical
  by_cases hw : w ∈ places
  · exact .inr ⟨(inferInstance : IsSplitLevel places N).q_eq w hw, by
      rw [h.v_apply, ite_eq_right (h.star_notMem w hw)]⟩
  · exact .inl (by rw [h.v_apply, ite_eq_right hw])

end AutomorphicForm.Seesaw.IsSplitSquarefree
