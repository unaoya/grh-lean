module

public import New.YoungDiagram.Grids.Parameters
public import New.YoungDiagram.Indices.LiftRanks

/-!
# Gap bounds for the target parameter

The doubled target parameter has gap `D.gap` for the signs of both the initial `Y` space and `W_j`.
-/

open New Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields SchurModule ThetaFunction ThetaLift UnitaryGroups Weil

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

/-! ## Standard data -/

namespace New.Data

open Ideal

variable {P : Parameters} (D : Data P) (ϑ : (ClassField.TameChar D.E (D.M * D.N))) (j : ℕ) {s : D.RowIndex → ℤˣ}
  (V : Space D.E D.RowIndex s) {w : FinPlace D.E}

/-- The number ϱ lies between m/4 and m, so that `exp (logX / 2 - 4) ≤ ϱ ≤ exp (logX / 2 + 2)`;
`u` chooses between the upper and the lower bound. -/
instance {u : Bool} : D.HasLogBound u D.ϱ (D.logX / 2 + (if u then 2 else -4)) := by
  exact .of_mem_Icc (D.m / 4) D.m
    (rowHyperbolicRank_mem_Icc ((by decide : 6 ≤ 10000).trans D.ten_thousand_le_m))
    (by cases u <;> grind [D.scale_inequalities])

end New.Data

namespace New.Data

section RowKernel

variable {P : Parameters} (D : Data P) (j : ℕ) (v : D.Φ)

grind_pattern targetParameter_add_liftWeight_gap => targetParameterAt D.k (D.weight τ) D.halfGap p, D.liftWeight j τ

/-- At each infinite place, the doubled target parameter 2ς is a parameter of gap h for the signs
`New.Data.signsY` of Y₀. -/
instance hasGap_signsY_paramW :
    (toHCParam (n := D.RowIndex) (D.signsY 0) (D.paramW v)).HasGap D.gap :=
  hasGap_gridParamAt (z := false) (o := 0) (i := 0) (j := 0)
    D.basisNumber D.k_pos D.k_add_t_add_one_le_halfGap D.r_odd D.t_odd
    (D.nat_le_of_hasLogBound : 2 * D.gap ≤ D.liftWeight 1 v)

/-- At each infinite place, the doubled target parameter 2ς is a parameter of gap h for the signs
`New.Data.signsW` of W_j. -/
instance hasGap_paramW : (toHCParam (D.signsW j) (D.paramW v)).HasGap D.gap :=
  hasGap_paramWAt (t := D.t) (weight := D.weight v) D.basisNumber D.k_pos
    D.k_add_t_add_one_le_halfGap D.r_odd D.t_odd
    (D.nat_le_of_hasLogBound : 2 * D.gap ≤ D.liftWeight 1 v) j
    (D.nat_le_of_hasLogBound : D.gap ≤ D.liftWeight j v)

variable {s : D.RowIndex → ℤˣ}

end RowKernel

end New.Data

end
