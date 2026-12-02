module

public import New.YoungDiagram.Indices.TargetParameter
public import New.Setting.LiftIndices
public import New.NumberTheory.Fields.LiftWeightsLevelsAndTwists
public import New.YoungDiagram.General.BlockIndex
public import New.YoungDiagram.General.Signs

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

/-- The basis index set of Y₀: e₁, …, e_ϱ, the indices of X₀, the middle vector z, and e*₁, …,
e*_ϱ. -/
@[reducible]
def RowIndex : Type := D.shape.BesselIndex
  deriving DecidableEq, Fintype

/-- The basis index set of Y_j: `New.Data.RowIndex` followed by j blocks of t indices each. -/
abbrev Y : Type := BlockIndex D.RowIndex (Fin D.t) j

/-- The index set `New.Data.RowIndex` of the basis of the hermitian space Y₀ over E has `r = D.r`
elements. For the admissible data `D`, Y₀ is the first space of the chain of `m = D.m` theta lifts
from U(Y₀) to U(Y_m). -/
lemma card_rowIndex : card D.RowIndex = D.r := by
  -- The basis of Y₀ consists of two times ϱ vectors, the n₀ basis vectors of X₀, and z.
  have h_card : card D.RowIndex = D.ϱ + (D.n 0 - 1 + 1 + 1 + D.ϱ) := by simp
  -- Here ϱ = m/2 - 1 for an even m ≥ 2, and n₀ = k > 0.
  grind [ϱ, n, D.m_even, D.k_pos]

/-- A logarithmic bound on the rank `r` (`New.Data.HasLogBound`: `r ≤ exp l` if `u` is `true`,
`exp l ≤ r` if `u` is `false`) also holds for the number of basis indices of Y₀, which is `r`. -/
instance {u : Bool} {l : ℝ} [D.HasLogBound u D.r l] : D.HasLogBound u (card D.RowIndex) l := by
  rwa [D.card_rowIndex]

/-! ### Parameters and signs -/

/-- Number the basis indices of Y₀ from 0 to r − 1. -/
def basisNumber : D.RowIndex ≃ Fin D.r :=
  let x := ((Equiv.refl (D.InitIndex 0)).sumCongr finOneEquiv.symm).trans finSumFinEquiv
  let middle := (x.sumCongr finOneEquiv.symm).trans finSumFinEquiv
  let tail := (middle.sumCongr (Equiv.refl (Fin D.ϱ))).trans finSumFinEquiv
  let e := ((Equiv.refl (Fin D.ϱ)).sumCongr tail).trans finSumFinEquiv
  e.trans (finCongr (by
    simpa only [Fintype.card_fin] using (Fintype.card_congr e).symm.trans D.card_rowIndex))

/-- The first block consists of the indices of the isotropic basis vectors. -/
lemma basisNumber_inl_val (i : Fin D.ϱ) : (D.basisNumber (.inl i)).val = i := by
  simp [basisNumber]

/-- The initial indices of the source basis follow the first isotropic block. -/
lemma basisNumber_indexX₀_init_val (i : D.InitIndex 0) :
    (D.basisNumber (D.shape.indexX₀ (.inl i))).val = D.ϱ + i := by
  simp [basisNumber]

/-- The distinguished source index follows all the initial source indices. -/
lemma basisNumber_indexX₀_last_val :
    (D.basisNumber (D.shape.indexX₀ (.inr ()))).val = D.ϱ + (D.n 0 - 1) := by
  simp [basisNumber]

/-- The middle vector follows all the source basis indices. -/
lemma basisNumber_z_val : (D.basisNumber D.shape.z).val = D.ϱ + (D.n 0 - 1 + 1) := by
  simp [basisNumber]

/-- The last isotropic block follows the source basis and the middle vector. -/
lemma basisNumber_inr_inr_val (i : Fin D.ϱ) :
    (D.basisNumber (.inr (.inr i))).val = D.ϱ + (D.n 0 - 1 + 1 + 1 + i) := by
  simp [basisNumber]

/-- Twice the entry numbered `D.basisNumber i` of the target parameter `New.Data.targetParameter` at
the place τ: the doubled parameter on W_j and on Y₀. The entries of the target parameter at τ are
k/2 − 1, k/2 − 2, … (k − 1 of them), then h₂ − w₁(τ), …, h₂ − w_m(τ), with
w_a = `New.Data.liftWeight` a the weights of the lifts and h₂ = `D.halfGap` half the gap between
consecutive weights. -/
def paramW (i : D.RowIndex) : ℤ := 2 * D.targetParameter τ (D.basisNumber i)

/-- The signs ±1 of W_j on the indices i in `New.Data.RowIndex`: −1 when the number
`D.basisNumber i` in {0, …, r − 1} is at least `D.posRank j` = k + j − 1, and +1 otherwise. -/
def signsW (i : D.RowIndex) : ℤˣ := if D.posRank j ≤ D.basisNumber i then (-1 : ℤˣ) else 1

end Data

end New

end IndexTypes

end
