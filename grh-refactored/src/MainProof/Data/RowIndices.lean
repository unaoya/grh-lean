module

public import Representations.SchurModule.YoungDiagram.Indices.TargetParameter
public import MainProof.Data.Sizes.Ranks
public import NumberTheory.ClassField.NumberTheory.Twists.TameTwists
public import Representations.DiscreteSeries.YoungDiagram.General.RowBasis
public import Representations.DiscreteSeries.YoungDiagram.General.GridParameters
public import MainProof.Data.Defs
public import MainProof.Data.Sizes.LogBound

/-!
# Index types of the hermitian spaces in the lift tower

For admissible data D, this file gives the basis index types and signs of X_j, Y_j and W_j.

## Main definitions and results

* `AdmissibleData.X`, `AdmissibleData.RowIndex`, `AdmissibleData.Y`: the basis indices of X_j (rank `AdmissibleData.n`), of
  Y_0 (rank r, `AdmissibleData.card_rowIndex`) and of Y_j (`AdmissibleData.RowIndex` and j blocks of size
  `AdmissibleData.t`).

Notions from other files:
* `AdmissibleData`: the data D, with m lifts, block size t and ranks k, n_j = k + j (t + 1) and
  r = k + m − 1.
-/

open Analysis ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields SchurModule ThetaFunction UnitaryGroups Weil

@[expose] public section

open Selmer

noncomputable section

/-!
## Basis indices and signs of the hermitian spaces
For admissible data D, the spaces X_j, Y_j and W_j (`AdmissibleData.spaceY`, `AdmissibleData.spaceW`; W_j has
rank r) are hermitian spaces whose bases are indexed by the types defined here.
-/

section IndexTypes

open Fintype

section

namespace AdmissibleData

variable {P : Parameters} (D : AdmissibleData P) (j : ℕ) (τ : D.Φ) (i : Fin 2)

/-! ### Index types -/

/-- The shape of Y₀: ϱ = `AdmissibleData.ϱ` hyperbolic planes, the basis indices of X₀, and the last
of them as distinguished index. -/
abbrev shape : Shape := rowBasisShape (D.n 0) D.m

/-- The basis index set of Y₀: e₁, …, e_ϱ, the indices of X₀, the middle vector z, and e*₁, …,
e*_ϱ. -/
abbrev RowIndex : Type := RowBasisIndex (D.n 0) D.m

/-- The basis index set of Y_j: `AdmissibleData.RowIndex` followed by j blocks of t indices each. -/
abbrev Y : Type := RowStageIndex (D.n 0) D.t D.m j

/-- The index set `AdmissibleData.RowIndex` of the basis of the hermitian space Y₀ over E has `r = D.r`
elements. For the admissible data `D`, Y₀ is the first space of the chain of `m = D.m` theta lifts
from U(Y₀) to U(Y_m). -/
lemma card_rowIndex : card D.RowIndex = D.r := by
  have hk : 0 < D.n 0 := by simpa only [D.n_apply_zero] using D.k_pos
  calc
    card D.RowIndex = D.n 0 + D.m - 1 := card_rowBasisIndex hk D.two_le_m D.m_even
    _ = D.r := by
      have hr := D.r_add_one
      rw [D.n_apply_zero]
      omega

/-- A logarithmic bound on the rank `r` (`AdmissibleData.HasLogBound`: `r ≤ exp l` if `u` is `true`,
`exp l ≤ r` if `u` is `false`) also holds for the number of basis indices of Y₀, which is `r`. -/
instance {u : Bool} {l : ℝ} [D.HasLogBound u D.r l] : D.HasLogBound u (card D.RowIndex) l := by
  rwa [D.card_rowIndex]

/-! ### Parameters and signs -/

/-- Number the basis indices of Y₀ from 0 to r − 1. -/
def basisNumber : D.RowIndex ≃ Fin D.r :=
  (rowBasisNumber (D.n 0) D.m).trans (finCongr D.card_rowIndex)

/-- Twice the entry numbered `D.basisNumber i` of the target parameter `SchurModule.targetParameterAt` at
the place τ: the doubled parameter on W_j and on Y₀. The entries of the target parameter at τ are
k/2 − 1, k/2 − 2, … (k − 1 of them), then h₂ − w₁(τ), …, h₂ − w_m(τ), with
w_a = `AdmissibleData.liftWeight` a the weights of the lifts and h₂ = `D.halfGap` half the gap between
consecutive weights. -/
def paramW (i : D.RowIndex) : ℤ := paramWAt D.basisNumber (targetParameterAt D.k (D.weight τ) D.halfGap) i

/-- The signs ±1 of W_j on the indices i in `AdmissibleData.RowIndex`: −1 when the number
`D.basisNumber i` in {0, …, r − 1} is at least `D.posRank j` = k + j − 1, and +1 otherwise. -/
def signsW (i : D.RowIndex) : ℤˣ := signsWAt D.basisNumber D.k j i

end AdmissibleData

end

end IndexTypes

end
