module

public import AutomorphicTheory.Weil.YoungDiagram.Grids.Parameters
public import Representations.DiscreteSeries.YoungDiagram.General.RowBasis
public import Representations.SchurModule.YoungDiagram.Indices.TargetParameter

/-! # Gap bounds for the doubled row parameter -/

open MatrixAlgebra SchurModule Weil

@[expose] public section


noncomputable section

namespace DiscreteSeries

/-- With at least six lift steps, the hyperbolic rank lies between one fourth
of the number of steps and the number of steps. -/
lemma rowHyperbolicRank_mem_Icc {m : ℕ} (hm : 6 ≤ m) :
    (rowHyperbolicRank m : ℝ) ∈ Set.Icc (m / 4 : ℝ) m := by
  have h_nat : m ≤ 4 * rowHyperbolicRank m ∧ rowHyperbolicRank m ≤ m := by
    simp only [rowHyperbolicRank]
    omega
  simpa [field] using mod_cast h_nat

/-- At stage `j`, the centre at minus the lift weight separates the
opposite signs of the row parameter by the required gap. -/
lemma hasGap_paramWAt
    {I : Type} [Fintype I] {r k t weight halfGap : ℕ} (number : I ≃ Fin r)
    (hk : 0 < k) (h_sizes : k + t + 1 ≤ halfGap) (h_r : Odd r) (h_t : Odd t)
    (h_weight : 2 * (2 * halfGap) ≤ liftWeightAt weight halfGap 1)
    (j : ℕ) (h_lift : 2 * halfGap ≤ liftWeightAt weight halfGap j) :
    (toHCParam (signsWAt number k j) (paramWAt number (targetParameterAt k weight halfGap))).HasGap
      (2 * halfGap) :=
  { hasGap_gridParamAt (z := false) (o := 0) (i := 0) (j := 0)
      number hk h_sizes h_r h_t h_weight with
    gap := by
      have h_far (p : ℕ) := targetParameterAt_add_liftWeightAt_gap hk (by omega) h_lift p
      grind [paramWAt, signsWAt] }

end DiscreteSeries

end
