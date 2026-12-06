module

public import MainProof.Data.Sizes.Magnitudes
public import Representations.DiscreteSeries.YoungDiagram.General.RowBasis

/-!
# Stage indices and the number of lifts

The basis of `X_j` contains `D.n j` indices, including a distinguished last index.
-/

open Analysis ClassField CyclotomicTower Existence FormalSeries MatrixAlgebra NumberFields ThetaFunction UnitaryGroups Weil

@[expose] public section

open Selmer

namespace AdmissibleData

variable {P : Parameters} (D : AdmissibleData P)

open Set in
/-- The natural numbers j with 1 ≤ j ≤ m, for the number m of the data; they index the lifts. -/
abbrev LiftIndex : Set ℕ := Icc 1 D.m

variable (j : ℕ)

/-- The number ϱ = ⌊m/2⌋ − 1 of hyperbolic planes of Y₀, where m is the number of lifts. -/
abbrev ϱ : ℕ := DiscreteSeries.rowHyperbolicRank D.m

/-- The basis indices of X_j other than the last: a set with n_j − 1 elements. -/
abbrev InitIndex : Type := Fin (D.n j - 1)

/-- The basis index set of X_j: n_j − 1 indices together with one extra point for the last basis
vector. -/
abbrev X : Type := DiscreteSeries.ColumnBasisIndex (D.n j)

/-- The number of lifts satisfies m = 2ϱ + 2, where ϱ = `AdmissibleData.ϱ` is ⌊m/2⌋ − 1 truncated at
zero; so m is even and at least 2. -/
@[grind! .]
lemma m_eq_two_mul_varrho_add_two : D.m = 2 * D.ϱ + 2 := by
  have hm := D.two_le_m
  have he := Nat.even_iff.1 D.m_even
  simp only [ϱ, DiscreteSeries.rowHyperbolicRank]
  omega

end AdmissibleData
