module

public import Mathlib.Algebra.Ring.Int.Units
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Logic.Equiv.Sum

/-!
# Indices and signs in the carrier exchange

## Relation to the literature

Source: undetermined.
-/

@[expose] public section

namespace Exchange

open Equiv Matrix

/-- The two blocks of the carrier space of signature `(2m, m)`.
Formerly `AdmissibleData.CarrierIndex`. -/
abbrev CarrierIndex (m : ℕ) := Fin (2 * m) ⊕ Fin m

/-- The indices of the definite space added to the padded rows.
Formerly `AdmissibleData.FlatIndex`. -/
abbrev FlatIndex (m : ℕ) := Fin (6 * m + 1)

/-- The negative and positive padding at stage `j` of a chain of length `m`.
Formerly `AdmissibleData.PadIndex`. -/
abbrev PadIndex (m j : ℕ) := Fin j ⊕ Fin (2 * m + (m - j))

/-- The original rows, their padding, and the indices of the added definite space.
Formerly `AdmissibleData.FirstFactorIndex`. -/
abbrev FirstFactorIndex (R : Type*) (m j : ℕ) := (R ⊕ PadIndex m j) ⊕ FlatIndex m

/-- The positive padding, the added definite space, and the carrier.
Formerly `AdmissibleData.AddedIndex`. -/
abbrev AddedIndex (m j : ℕ) := Fin (2 * m + (m - j)) ⊕ FlatIndex m ⊕ CarrierIndex m

/-- The carrier occupies the initial segment of the definite summand of the first factor.
Formerly `Rows.carrierIndexToFlatFirstFactor`. -/
def carrierIndexToFlatFirstFactor (R : Type*) (m j : ℕ) :
    CarrierIndex m ↪ FirstFactorIndex R m j :=
  (finSumFinEquiv.toEmbedding.trans
    (Fin.castLEEmb (by omega : 2 * m + m ≤ 6 * m + 1))).trans Function.Embedding.inr

/-- Keep the original rows first, then number the padding, the definite summand, and the
second factor consecutively. This gives the index equivalence of the standard divided splitting. -/
def carrierSplittingEquiv {R : Type*} {r : ℕ} (rowNumber : R ≃ Fin r)
    (m j tail total : ℕ)
    (h : (j + (2 * m + (m - j))) + ((6 * m + 1) + (r + tail)) = total) :
    FirstFactorIndex R m j ⊕ (R ⊕ Fin tail) ≃ R ⊕ Fin total :=
  let numberSecond : R ⊕ Fin tail ≃ Fin (r + tail) :=
    (sumCongr rowNumber (Equiv.refl _)).trans finSumFinEquiv
  let numberWithFlat : FlatIndex m ⊕ (R ⊕ Fin tail) ≃ Fin ((6 * m + 1) + (r + tail)) :=
    (sumCongr (Equiv.refl _) numberSecond).trans finSumFinEquiv
  let numberTail : PadIndex m j ⊕ FlatIndex m ⊕ (R ⊕ Fin tail) ≃ Fin total :=
    (sumCongr finSumFinEquiv numberWithFlat).trans (finSumFinEquiv.trans (finCongr h))
  calc
    FirstFactorIndex R m j ⊕ (R ⊕ Fin tail) ≃ (R ⊕ PadIndex m j) ⊕ FlatIndex m ⊕ (R ⊕ Fin tail) :=
      sumAssoc ..
    _ ≃ R ⊕ PadIndex m j ⊕ FlatIndex m ⊕ (R ⊕ Fin tail) := sumAssoc ..
    _ ≃ R ⊕ Fin total := sumCongr (Equiv.refl _) numberTail

/-- Number the second factor's original rows first, by exchanging the two blocks indexed by
the original rows before applying `carrierSplittingEquiv`. -/
def carrierSplittingSecondRowsFirst {R : Type*} {r : ℕ} (rowNumber : R ≃ Fin r)
    (m j tail total : ℕ)
    (h : (j + (2 * m + (m - j))) + ((6 * m + 1) + (r + tail)) = total) :
    FirstFactorIndex R m j ⊕ (R ⊕ Fin tail) ≃ R ⊕ Fin total :=
  let moveRows : FirstFactorIndex R m j ⊕ (R ⊕ Fin tail) ≃
      (R ⊕ R) ⊕ (PadIndex m j ⊕ FlatIndex m) ⊕ Fin tail :=
    (sumCongr (sumAssoc ..) (Equiv.refl _)).trans (sumSumSumComm ..)
  moveRows.trans <| (sumCongr (sumComm R R) (Equiv.refl _)).trans <|
    moveRows.symm.trans (carrierSplittingEquiv rowNumber m j tail total h)

/-- The original rows of the second factor land in the first block. -/
theorem carrierSplittingSecondRowsFirst_apply_row {R : Type*} {r : ℕ}
    (rowNumber : R ≃ Fin r) (m j tail total : ℕ)
    (h : (j + (2 * m + (m - j))) + ((6 * m + 1) + (r + tail)) = total) (i : R) :
    carrierSplittingSecondRowsFirst rowNumber m j tail total h (.inr (.inl i)) = .inl i :=
  rfl

/-- Extend the original signs by `-1` on the first padding block and `1` on the second.
Formerly `AdmissibleData.padSigns`. -/
abbrev padSigns {R : Type*} (m j : ℕ) (s : R → ℤˣ) : R ⊕ PadIndex m j → ℤˣ :=
  s ⊕ᵥ (-1 ⊕ᵥ 1)

theorem padSigns_eq_sum {R : Type*} (m j : ℕ) (s : R → ℤˣ) :
    padSigns m j s = s ⊕ᵥ (-1 ⊕ᵥ 1) :=
  rfl

theorem padSigns_inl {R : Type*} (m j : ℕ) (s : R → ℤˣ) (a : R) :
    padSigns m j s (.inl a) = s a :=
  rfl

theorem padSigns_inr_inl {R : Type*} (m j : ℕ) (s : R → ℤˣ) (a : Fin j) :
    padSigns m j s (.inr (.inl a)) = -1 :=
  rfl

theorem padSigns_inr_inr {R : Type*} (m j : ℕ) (s : R → ℤˣ)
    (a : Fin (2 * m + (m - j))) : padSigns m j s (.inr (.inr a)) = 1 :=
  rfl

/-- Move the carrier to the front of the sum and group the other indices as the
first factor. Formerly `AdmissibleData.regroupEquiv`. -/
def regroupEquiv (R : Type*) (m j : ℕ) :
    R ⊕ Fin j ⊕ AddedIndex m j ≃ CarrierIndex m ⊕ FirstFactorIndex R m j :=
  ((sumComm ..).trans ((sumAssoc ..).trans
    ((sumAssoc ..).trans (sumCongr (Equiv.refl R) (sumAssoc ..))))).symm

/-- Number the original rows together with the negative padding. Split these numbers
between the positive columns and the negative carrier block. The other blocks move to
their positions in the sum without changing their internal order. Formerly `AdmissibleData.posEquiv`. -/
def positiveColumnEquiv {R : Type*} {r : ℕ} (rowNumber : R ≃ Fin r)
    (m j positive : ℕ) (h : r + j = positive + m) :
    Fin (2 * m) ⊕ FirstFactorIndex R m j ≃ Fin positive ⊕ AddedIndex m j :=
  let A := Fin (2 * m)
  let Q := Fin (2 * m + (m - j))
  let F := FlatIndex m
  let splitRows : R ⊕ Fin j ≃ Fin positive ⊕ Fin m :=
    (rowNumber.sumCongr (Equiv.refl _)).trans
      (finSumFinEquiv.trans ((finCongr h).trans finSumFinEquiv.symm))
  calc
    A ⊕ ((R ⊕ (Fin j ⊕ Q)) ⊕ F) ≃ A ⊕ ((R ⊕ Fin j) ⊕ (Q ⊕ F)) :=
      sumCongr (Equiv.refl A)
        ((sumCongr (sumAssoc R (Fin j) Q).symm (Equiv.refl F)).trans (sumAssoc ..))
    _ ≃ (R ⊕ Fin j) ⊕ ((Q ⊕ F) ⊕ A) :=
      (sumComm ..).trans (sumAssoc ..)
    _ ≃ (Fin positive ⊕ Fin m) ⊕ ((Q ⊕ F) ⊕ A) :=
      sumCongr splitRows (Equiv.refl _)
    _ ≃ Fin positive ⊕ (Fin m ⊕ ((Q ⊕ F) ⊕ A)) :=
      sumAssoc ..
    _ ≃ Fin positive ⊕ (Q ⊕ F ⊕ (A ⊕ Fin m)) :=
      sumCongr (Equiv.refl _) ((sumComm ..).trans ((sumAssoc ..).trans (sumAssoc ..)))

/-- List the original positive rows and the added rows before the negative rows.
The first `j` negative rows are padding; the rest are the original rows after the positive block.
Formerly `AdmissibleData.signOrder`. -/
def signedBasisEquiv {R : Type*} {r : ℕ} (rowNumber : R ≃ Fin r)
    (m j positive : ℕ) (hj : j ≤ m) (hr : r + j = positive + m) :
    (Fin positive ⊕ AddedIndex m j) ⊕ Fin m ≃
      CarrierIndex m ⊕ FirstFactorIndex R m j :=
  let A := AddedIndex m j
  let splitNegative : Fin m ≃ Fin j ⊕ Fin (m - j) :=
    (finCongr (by omega)).trans finSumFinEquiv.symm
  let originalRows : Fin positive ⊕ Fin (m - j) ≃ R :=
    finSumFinEquiv.trans ((finCongr (by omega)).trans rowNumber.symm)
  calc
    (Fin positive ⊕ A) ⊕ Fin m ≃ (Fin positive ⊕ Fin m) ⊕ A :=
      (sumAssoc ..).trans ((sumCongr (Equiv.refl _) (sumComm ..)).trans (sumAssoc ..).symm)
    _ ≃ (Fin positive ⊕ (Fin j ⊕ Fin (m - j))) ⊕ A :=
      sumCongr (sumCongr (Equiv.refl _) splitNegative) (Equiv.refl _)
    _ ≃ ((Fin positive ⊕ Fin (m - j)) ⊕ Fin j) ⊕ A :=
      sumCongr ((sumCongr (Equiv.refl _) (sumComm ..)).trans (sumAssoc ..).symm) (Equiv.refl _)
    _ ≃ (R ⊕ Fin j) ⊕ A :=
      sumCongr (sumCongr originalRows (Equiv.refl _)) (Equiv.refl _)
    _ ≃ R ⊕ Fin j ⊕ A := sumAssoc ..
    _ ≃ CarrierIndex m ⊕ FirstFactorIndex R m j := regroupEquiv R m j

theorem signedBasisEquiv_apply_pos {R : Type*} {r m j positive : ℕ}
    (number : R ≃ Fin r) (hj : j ≤ m) (hr : r + j = positive + m) (i : Fin positive) :
    signedBasisEquiv number m j positive hj hr (.inl (.inl i)) =
      regroupEquiv R m j (.inl (number.symm ⟨i, by omega⟩)) := by
  rfl

theorem signedBasisEquiv_apply_added {R : Type*} {r m j positive : ℕ}
    (number : R ≃ Fin r) (hj : j ≤ m) (hr : r + j = positive + m) (i : AddedIndex m j) :
    signedBasisEquiv number m j positive hj hr (.inl (.inr i)) =
      regroupEquiv R m j (.inr (.inr i)) := by
  rfl

theorem signedBasisEquiv_apply_neg_of_lt {R : Type*} {r m j positive : ℕ}
    (number : R ≃ Fin r) (hj : j ≤ m) (hr : r + j = positive + m) (i : Fin m) (hi : (i : ℕ) < j) :
    signedBasisEquiv number m j positive hj hr (.inr i) =
      regroupEquiv R m j (.inr (.inl ⟨i, hi⟩)) := by
  have h_size : m = j + (m - j) := by omega
  have h_split : finSumFinEquiv.symm (i.cast h_size) = Sum.inl (⟨i, hi⟩ : Fin j) :=
    finSumFinEquiv_symm_apply_castAdd (n := m - j) ⟨i, hi⟩
  simp [signedBasisEquiv, h_split, sumAssoc, sumComm]

theorem signedBasisEquiv_apply_neg_of_le {R : Type*} {r m j positive : ℕ}
    (number : R ≃ Fin r) (hj : j ≤ m) (hr : r + j = positive + m) (i : Fin m) (hi : j ≤ (i : ℕ)) :
    signedBasisEquiv number m j positive hj hr (.inr i) =
      regroupEquiv R m j (.inl (number.symm ⟨positive + ((i : ℕ) - j), by omega⟩)) := by
  have h_size : m = j + (m - j) := by omega
  let tail : Fin (m - j) := ⟨(i : ℕ) - j, by omega⟩
  have h_cast : i.cast h_size = tail.natAdd j := Fin.ext (Nat.add_sub_of_le hi).symm
  have h_split : finSumFinEquiv.symm (i.cast h_size) = Sum.inr tail := by
    rw [h_cast, finSumFinEquiv_symm_apply_natAdd]
  simp [signedBasisEquiv, h_split, sumAssoc, sumComm]
  rfl

/-- Select the negative row of number `i` after padding. The first `j` rows are in the negative
padding block, and the others are numbered `k + i - 1` in the original basis. Formerly
`AdmissibleData.negIndex`. -/
def paddedNegativeRow {R : Type*} (m j k : ℕ) (rowAt : ℕ → R) (i : Fin m) :
    R ⊕ PadIndex m j :=
  if hi : (i : ℕ) < j then Sum.inr (Sum.inl ⟨i, hi⟩)
  else Sum.inl (rowAt (k + i - 1))

/-- Select a row of the minor starting at height `h`. Use the original positive rows until their
rank is reached, then use the positive padding block. Formerly `AdmissibleData.posRowIndex`. -/
def paddedPositiveRow {R : Type*} (m j positive : ℕ) (rowAt : ℕ → R)
    (h : ℕ) (i : Fin (2 * m)) : R ⊕ PadIndex m j :=
  if h + (i : ℕ) < positive then Sum.inl (rowAt (h + i))
  else Sum.inr (Sum.inr (i.castAdd (m - j)))

/-- Put a unit row in column `h + a` when that column is below the positive rank.
Otherwise put the row in the positive padding block. Formerly `AdmissibleData.constantRowUnitColumn`. -/
def constantRowUnitColumn (m j positive : ℕ) (h : Fin positive) (a : Fin (2 * m)) :
    Fin positive ⊕ AddedIndex m j :=
  if ha : (h + a : ℕ) < positive then Sum.inl ⟨h + a, ha⟩
  else Sum.inr (Sum.inl (a.castAdd (m - j)))

end Exchange
