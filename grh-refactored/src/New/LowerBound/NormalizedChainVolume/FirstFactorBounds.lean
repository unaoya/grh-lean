module

public import KeyTheorems.ChainVolume.CarrierForms.FirstFactorBounds
import all KeyTheorems.ChainVolume.CarrierForms.FirstFactorBounds
public import New.LowerBound.NormalizedChainVolume.LineCoordinateIntegrality

/-! # Standard first-factor bounds for the comparison -/

open New Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section

open _root_.Exchange (CarrierIndex FirstFactorIndex AddedIndex)

noncomputable section

/-! ## Standard data -/

namespace New.Data

open Real Matrix Finset Rows MvPolynomial Ideal ComplexConjugate Sum Fintype NeZero RingHom

variable {P : Parameters} {D : Data P} {ϑ : (ClassField.TameChar D.E (D.M * D.N))}

/-- The left-side series is scaled by `g² c₂ H c₀ conj(c₁) c`: `g` is the common stabiliser
multiple, `c₀`, `c₁`, `c₂` are the three theta kernel scales, `H` is the determinant denominator,
and `c` is the phase for conjugating the kernel of `E^j` and `V″`. -/
noncomputable abbrev leftSideSeriesScale (j : D.LiftIndex) : ℂ :=
  Exchange.leftSideSeriesScaleAt (n := D.RowIndex) P D.towerExp D.m j (stackedMinorDegree j)
    (D.M ^ 2) D.chosenGroupOrder (stackedMinorDenominator j)

/-- The normalization of the first-factor series is nonzero because the three kernel scales,
the polynomial denominator, and the conjugation phase are nonzero. -/
lemma leftSideSeriesScale_ne_zero (j : D.LiftIndex) : leftSideSeriesScale j ≠ 0 := by
  exact (Exchange.leftSideSeriesScale_modKernelScales (n := D.RowIndex)
    P D.towerExp D.m j (stackedMinorDegree j) (δ := D.M ^ 2) (g := D.chosenGroupOrder)
    (H := stackedMinorDenominator j) (pow_ne_zero _ (NeZero.ne D.M))
    (NeZero.ne _) (stackedMinorDenominator_bounds j).1.ne').1

/-- `D.posRank j < card (FirstFactorIndex D.RowIndex D.m j)` leaves room for the
positive columns in the first-factor index set. -/
lemma posRank_lt_card_firstFactorIndex (j : D.LiftIndex) :
    D.posRank j < card (FirstFactorIndex D.RowIndex D.m j) := by
  have h_stage := j.property.2
  rw [Exchange.card_firstFactorIndex h_stage, D.card_rowIndex]
  have hk := D.k_le_r
  unfold Data.posRank DiscreteSeries.positiveRankAt
  omega

/-- The first-factor kernel has `r + 11*m + 1` rows, so the row count times
`(M^4)^2` is at most `M^9`. -/
lemma firstFactorRowCount_mul_radius_sq_le (j : D.LiftIndex) :
    (card (Fin (2 * D.m) ⊕ FirstFactorIndex D.RowIndex D.m j) : ℝ) *
      ((D.M : ℝ) ^ 4) ^ 2 ≤ (D.M : ℝ) ^ 9 := by
  have h_rows : card (Fin (2 * D.m) ⊕ FirstFactorIndex D.RowIndex D.m j) =
      D.r + 11 * D.m + 1 := by
    rw [Fintype.card_sum, Fintype.card_fin, Exchange.card_firstFactorIndex j.property.2, D.card_rowIndex]
    omega
  rw [h_rows]
  exact D.le_of_hasLogBound

/-- `D.M ^ 4` bounds the jet radius at level `D.M ^ 2` for `d ≤ D.M`. The radius
uses the tower degree parameter `P.d` and the jet scale `P.bigOmega D.towerExp`. -/
lemma isKernelPolydiscRadius_M_sq {d : ℕ} (hd : d ≤ D.M) :
    IsKernelPolydiscRadius P D.towerExp (D.M ^ 2) d (D.M ^ 4) := by
  refine ⟨pow_pos (by exact_mod_cast NeZero.pos D.M) _, ?_⟩
  push_cast
  have hΩ : 0 < P.bigOmega D.towerExp := Parameters.bigOmega_pos
  grw [hd]
  exact D.le_of_hasLogBound

/-- At degree `d ≤ D.M` and level containing `D.M ^ 2`, the conjugate kernel bound
is at most `exp D.x₁` when each rank is at most `D.gap`. -/
lemma modKernelConjugateBound_le_exp_x₁ {L N : Type}
    [Fintype L] [DecidableEq L] [Fintype N] [DecidableEq N]
    {d : ℕ} {𝔪 : Modulus D.E} (hL : card L ≤ D.gap) (hN : card N ≤ D.gap)
    (hd : d ≤ D.M) (h𝔪 : ↑(D.M ^ 2) ∈ 𝔪.ideal) :
    modKernelConjugateBound L N P D.towerExp (D.M ^ 2) d 𝔪 ≤ rexp D.x₁ :=
  M_pow_mul_card_mul_exp_le hL hN hd h𝔪 D.le_of_hasLogBound

end New.Data

end
