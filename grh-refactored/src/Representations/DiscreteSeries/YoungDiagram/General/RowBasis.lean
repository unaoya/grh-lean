module

public import Foundations.LinearAlgebra.General.Groups.BesselGroups
public import Representations.DiscreteSeries.YoungDiagram.General.BlockIndex
public import Representations.DiscreteSeries.YoungDiagram.General.ColumnBasis

/-!
# Basis indices of the row spaces

The initial row space has `m / 2 - 1` hyperbolic pairs, the basis of the initial column space
of rank `k`, and one middle vector. The row space at stage `j` adds `j` blocks of length `t`.

## Relation to the literature

Source: undetermined.
-/

open DiscreteSeries MatrixAlgebra

@[expose] public section


namespace DiscreteSeries

open Finset Fintype

/-- The number of hyperbolic planes of the initial row space with `m` lifts, denoted by
`AdmissibleData.ϱ` for the standard tower. -/
def rowHyperbolicRank (m : ℕ) : ℕ := m / 2 - 1

/-- The shape of the initial row space, with `m / 2 - 1` hyperbolic planes and column basis
`Fin (k - 1) ⊕ Unit`. The last column vector is distinguished. -/
abbrev rowBasisShape (k m : ℕ) : Shape where
  ϱ := rowHyperbolicRank m
  κ := ColumnBasisIndex k
  k₀ := Sum.inr ()

/-- The basis of the initial row space is `(rowBasisShape k m).BesselIndex`. -/
abbrev RowBasisIndex (k m : ℕ) : Type := (rowBasisShape k m).BesselIndex

/-- Equality of two initial row indices is decidable. -/
instance instDecidableEqRowBasisIndex (k m : ℕ) : DecidableEq (RowBasisIndex k m) :=
  inferInstanceAs (DecidableEq (rowBasisShape k m).BesselIndex)

/-- The initial row basis is finite. -/
instance instFintypeRowBasisIndex (k m : ℕ) : Fintype (RowBasisIndex k m) :=
  inferInstanceAs (Fintype (rowBasisShape k m).BesselIndex)

/-- The basis of the row space at stage `j` is `RowBasisIndex k m` followed by `j` blocks of
`Fin t`. -/
abbrev RowStageIndex (k t m j : ℕ) : Type := BlockIndex (RowBasisIndex k m) (Fin t) j

/-- With positive initial column rank and even `m ≥ 2`, the initial row space has dimension
`k + m - 1`. -/
lemma card_rowBasisIndex {k m : ℕ} (hk : 0 < k) (hm : 2 ≤ m) (he : Even m) :
    card (RowBasisIndex k m) = k + m - 1 := by
  have hcard : card (RowBasisIndex k m) =
      rowHyperbolicRank m + (k - 1 + 1 + 1 + rowHyperbolicRank m) := by
    simp [RowBasisIndex, rowBasisShape]
  have hparity := Nat.even_iff.1 he
  rw [hcard, rowHyperbolicRank]
  omega

/-- With positive initial column rank and even `m ≥ 2`, the row space at stage `j` has dimension
`k + m - 1 + j * t`. -/
lemma card_rowStageIndex {k m : ℕ} (hk : 0 < k) (hm : 2 ≤ m) (he : Even m) (t j : ℕ) :
    card (RowStageIndex k t m j) = k + m - 1 + j * t := by
  unfold RowStageIndex
  rw [BlockIndex.card, card_rowBasisIndex hk hm he, Fintype.card_fin]

/-- A row stage at or before the last stage fits in the budget of the initial column
rank plus one added row and one block per stage. -/
lemma card_rowStageIndex_le {k m t j : ℕ} (hk : 0 < k) (hm : 2 ≤ m) (he : Even m)
    (hj : j ≤ m) : card (RowStageIndex k t m j) ≤ k + m * (t + 1) := by
  rw [card_rowStageIndex hk hm he, Nat.mul_succ]
  have h_added := Nat.mul_le_mul_right t hj
  omega

/-- Number the initial row basis by `Fin (card (RowBasisIndex k m))`, listing the first
isotropic block, the column basis, the middle vector, and the last isotropic block in order. -/
def rowBasisNumber (k m : ℕ) : RowBasisIndex k m ≃ Fin (Fintype.card (RowBasisIndex k m)) :=
  let x := ((Equiv.refl (Fin (k - 1))).sumCongr finOneEquiv.symm).trans finSumFinEquiv
  let middle := (x.sumCongr finOneEquiv.symm).trans finSumFinEquiv
  let tail := (middle.sumCongr (Equiv.refl (Fin (rowHyperbolicRank m)))).trans finSumFinEquiv
  let e := ((Equiv.refl (Fin (rowHyperbolicRank m))).sumCongr tail).trans finSumFinEquiv
  e.trans (finCongr (by
    simpa only [Fintype.card_fin] using (Fintype.card_congr e).symm))

/-- If a predicate selects exactly those indices numbered in `[a, b)`, where `b ≤ r`,
then it selects `b - a` elements of a finite type numbered by `Fin r`. -/
lemma card_filter_of_equiv_fin_mem_Ico {I : Type*} [Fintype I] {r : ℕ}
    (number : I ≃ Fin r) {q : I → Prop} [DecidablePred q] (a b : ℕ)
    (hq : ∀ x : I, q x ↔ ↑(number x) ∈ Ico a b) (hb : b ≤ r) :
    #{x : I | q x} = b - a := by
  have h_lt : ∀ p ∈ Ico a b, p < r := fun p hp ↦ (mem_Ico.1 hp).right.trans_le hb
  calc #{x : I | q x}
    _ = #((Ico a b).attachFin h_lt) := card_equiv number (by simp [hq])
    _ = b - a := by rw [card_attachFin, Nat.card_Ico]

/-- Split the numbering of a finite type into two consecutive intervals of sizes
`a` and `b`. -/
def splitNumbering {I : Type*} {a b r : ℕ} (number : I ≃ Fin r) (h : a + b = r) :
    Fin a ⊕ Fin b ≃ I :=
  finSumFinEquiv.trans ((finCongr h).trans number.symm)

/-- Invert the numbering at `min i last.val` so the index never exceeds the supplied
last number. -/
def indexOfCappedNumber {I : Type*} {r : ℕ} (number : I ≃ Fin r) (last : Fin r)
    (i : ℕ) : I :=
  number.symm ⟨min i last.val, (min_le_right i last.val).trans_lt last.isLt⟩

end DiscreteSeries
