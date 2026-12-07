module

public import KeyTheorems.ChainVolume.CarrierForms.FirstFactorBounds
public import MainProof.LowerBound.NormalizedChainVolume.LineCoordinateIntegrality
public import MainProof.Data.Sizes.Field
public import MainProof.Data.Sizes.LevelPrimes
public import MainProof.Data.Sizes.LogBound
public import MainProof.Data.Sizes.Ranks
public import MainProof.Data.Sizes.Scales
public import MainProof.Data.HermitianSpaces
public import MainProof.Data.LevelsAndForms

/-! # Standard first-factor bounds for the comparison -/

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil ThetaLift ChainVolume

@[expose] public section

open Selmer

open Exchange

open Exchange

open ThetaLift.Rows Rows

open ThetaLift.Rows

open _root_.Exchange (CarrierIndex FirstFactorIndex AddedIndex)

noncomputable section

/-! ## Standard data -/

namespace AdmissibleData

open Real Matrix Finset Rows MvPolynomial Ideal ComplexConjugate Sum Fintype NeZero RingHom

variable {P : Parameters} {D : AdmissibleData P} {ϑ : (ClassField.TameChar D.E (D.M * D.N))}

/-- The left-side series is scaled by `g² c₂ H c₀ conj(c₁) c`: `g` is the common stabiliser
multiple, `c₀`, `c₁`, `c₂` are the three theta kernel scales, `H` is the determinant denominator,
and `c` is the phase for conjugating the kernel of `E^j` and `V″`. -/
noncomputable abbrev leftSideSeriesScale (j : D.LiftIndex) : ℂ :=
  Exchange.leftSideSeriesScaleAt (n := D.RowIndex) P D.towerExp D.m j (stackedMinorDegree j)
    (D.M ^ 2) D.chosenGroupOrder (stackedMinorDenominator j)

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

end AdmissibleData

end
