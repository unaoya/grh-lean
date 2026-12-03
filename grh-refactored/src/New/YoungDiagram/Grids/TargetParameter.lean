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

namespace New.Data

open Ideal

variable {P : Parameters} (D : Data P) (ϑ : D.TameChar) (j : ℕ) {s : D.RowIndex → ℤˣ}
  (V : Space D.E D.RowIndex s) {w : FinPlace D.E}

/-- The number ϱ lies between m/4 and m, so that `exp (logX / 2 - 4) ≤ ϱ ≤ exp (logX / 2 + 2)`;
`u` chooses between the upper and the lower bound. -/
instance {u : Bool} : D.HasLogBound u D.ϱ (D.logX / 2 + (if u then 2 else -4)) := by
  have h_mem : (D.ϱ : ℝ) ∈ Set.Icc (D.m / 4 : ℝ) D.m := by
    have h_nat : D.m ≤ 4 * D.ϱ ∧ D.ϱ ≤ D.m := by grind [ten_thousand_le_m]
    simpa [field] using mod_cast h_nat
  exact .of_mem_Icc (D.m / 4) D.m h_mem (by cases u <;> grind [D.scale_inequalities])

end New.Data

namespace New.Data

section RowKernel

variable {P : Parameters} (D : Data P) (j : ℕ) (v : D.Φ)

grind_pattern targetParameter_add_liftWeight_gap => D.targetParameter τ p, D.liftWeight j τ

/-- At each infinite place, the doubled target parameter 2ς is a parameter of gap h for the signs
`New.Data.signsY` of Y₀. -/
instance hasGap_signsY_paramW :
    (toHCParam (n := D.RowIndex) (D.signsY 0) (D.paramW v)).HasGap D.gap :=
  D.hasGap_gridParam v false 0 0 0

/-- At each infinite place, the doubled target parameter 2ς is a parameter of gap h for the signs
`New.Data.signsW` of W_j. -/
instance hasGap_paramW : (toHCParam (D.signsW j) (D.paramW v)).HasGap D.gap :=
  { D.hasGap_signsY_paramW v with
    gap := by
      -- Entries of `targetParameter` at indices of opposite sign lie on either side of `-w_j`, at
      -- least `D.halfGap` from it.
      have h_far (p : ℕ) :
          if p < D.posRank j then D.halfGap ≤ D.targetParameter v p + D.liftWeight j v
          else D.targetParameter v p + D.liftWeight j v ≤ -D.halfGap :=
        D.targetParameter_add_liftWeight_gap j v p
      grind [paramW, signsW] }

variable {s : D.RowIndex → ℤˣ}

end RowKernel

end New.Data

end
