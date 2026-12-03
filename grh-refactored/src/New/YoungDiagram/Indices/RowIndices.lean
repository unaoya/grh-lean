module

public import New.YoungDiagram.Indices.TargetParameter
public import New.Setting.Sizes.LiftIndices
public import New.NumberTheory.Twists.TameCharacters
public import New.YoungDiagram.General.RowBasis
public import New.YoungDiagram.General.GridParameters

/-!
# Index types of the hermitian spaces in the lift tower

For admissible data D, this file gives the basis index types and signs of X_j, Y_j and W_j.

## Main definitions and results

* `New.Data.X`, `New.Data.RowIndex`, `New.Data.Y`: the basis indices of X_j (rank `New.Data.n`), of
  Y_0 (rank r, `New.Data.card_rowIndex`) and of Y_j (`New.Data.RowIndex` and j blocks of size
  `New.Data.t`).

Notions from other files:
* `New.Data`: the data D, with m lifts, block size t and ranks k, n_j = k + j (t + 1) and
  r = k + m − 1.
-/

open New Analysis ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields SchurModule ThetaFunction UnitaryGroups Weil

@[expose] public section

noncomputable section

/-!
## Basis indices and signs of the hermitian spaces
For admissible data D, the spaces X_j, Y_j and W_j (`New.Data.spaceY`, `New.Data.spaceW`; W_j has
rank r) are hermitian spaces whose bases are indexed by the types defined here.
-/

section IndexTypes

open Fintype

namespace New

namespace Data

variable {P : Parameters} (D : Data P) (j : ℕ) (τ : D.Φ) (i : Fin 2)

/-! ### Index types -/

/-- The shape of Y₀: ϱ = `New.Data.ϱ` hyperbolic planes, the basis indices of X₀, and the last
of them as distinguished index. -/
abbrev shape : Shape where
  ϱ := D.ϱ
  κ := D.X 0
  k₀ := Sum.inr ()

/-- The standard initial row shape is `rowBasisShape D.k D.m`. -/
lemma shape_eq_rowBasisShape : D.shape = rowBasisShape D.k D.m := by
  rw [← D.n_apply_zero]
  rfl

/-- The basis index set of Y₀: e₁, …, e_ϱ, the indices of X₀, the middle vector z, and e*₁, …,
e*_ϱ. -/
@[reducible]
def RowIndex : Type := D.shape.BesselIndex
  deriving DecidableEq, Fintype

/-- The basis index set of Y_j: `New.Data.RowIndex` followed by j blocks of t indices each. -/
abbrev Y : Type := BlockIndex D.RowIndex (Fin D.t) j

/-- The standard initial row basis is indexed by `RowBasisIndex D.k D.m`. -/
lemma rowIndex_eq_rowBasisIndex : D.RowIndex = RowBasisIndex D.k D.m := by
  rw [← D.n_apply_zero]
  rfl

/-- The standard basis of `Y_j` is indexed by `RowStageIndex D.k D.t D.m j`. -/
lemma Y_eq_rowStageIndex : D.Y j = RowStageIndex D.k D.t D.m j := by
  rw [← D.n_apply_zero]
  rfl

/-- The index set `New.Data.RowIndex` of the basis of the hermitian space Y₀ over E has `r = D.r`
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

/-- A logarithmic bound on the rank `r` (`New.Data.HasLogBound`: `r ≤ exp l` if `u` is `true`,
`exp l ≤ r` if `u` is `false`) also holds for the number of basis indices of Y₀, which is `r`. -/
instance {u : Bool} {l : ℝ} [D.HasLogBound u D.r l] : D.HasLogBound u (card D.RowIndex) l := by
  rwa [D.card_rowIndex]

/-! ### Parameters and signs -/

/-- Number the basis indices of Y₀ from 0 to r − 1. -/
def basisNumber : D.RowIndex ≃ Fin D.r :=
  (rowBasisNumber (D.n 0) D.m).trans (finCongr D.card_rowIndex)

/-- The standard numbering of the initial row basis is `rowBasisNumber (D.n 0) D.m` with
its range identified with `Fin D.r`. -/
lemma basisNumber_eq_rowBasisNumber :
    D.basisNumber = (rowBasisNumber (D.n 0) D.m).trans (finCongr D.card_rowIndex) :=
  rfl

/-- Twice the entry numbered `D.basisNumber i` of the target parameter `New.Data.targetParameter` at
the place τ: the doubled parameter on W_j and on Y₀. The entries of the target parameter at τ are
k/2 − 1, k/2 − 2, … (k − 1 of them), then h₂ − w₁(τ), …, h₂ − w_m(τ), with
w_a = `New.Data.liftWeight` a the weights of the lifts and h₂ = `D.halfGap` half the gap between
consecutive weights. -/
def paramW (i : D.RowIndex) : ℤ := 2 * D.targetParameter τ (D.basisNumber i)

/-- The doubled parameter on the standard row basis uses `D.basisNumber` and `D.targetParameter τ`. -/
lemma paramW_eq_paramWAt (x : D.RowIndex) :
    D.paramW τ x = paramWAt D.basisNumber (D.targetParameter τ) x :=
  rfl

/-- The signs ±1 of W_j on the indices i in `New.Data.RowIndex`: −1 when the number
`D.basisNumber i` in {0, …, r − 1} is at least `D.posRank j` = k + j − 1, and +1 otherwise. -/
def signsW (i : D.RowIndex) : ℤˣ := if D.posRank j ≤ D.basisNumber i then (-1 : ℤˣ) else 1

/-- The signs on the standard row basis use the positive rank `D.k + j - 1`. -/
lemma signsW_eq_signsWAt (x : D.RowIndex) :
    D.signsW j x = signsWAt D.basisNumber D.k j x :=
  rfl

end Data

end New

end IndexTypes

end
