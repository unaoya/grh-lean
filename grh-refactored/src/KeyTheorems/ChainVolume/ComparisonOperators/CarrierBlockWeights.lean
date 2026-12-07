module

public import KeyTheorems.ChainVolume.ComparisonOperators.ProductsSpan
public import KeyTheorems.ChainVolume.ComparisonGeometry.ComparisonData

/-!
# Block weights in the carrier coefficient

## Relation to the literature

Source: undetermined.
-/

open Finset Fintype Matrix

@[expose] public section

namespace Exchange

/-- The negative entry of the antiholomorphic weight is the number of padded minor
factors plus the carrier rank parameter `m`. -/
lemma carrierAntiholomorphicWeight_eq_factorCount {m : ℕ} (detCount rowCount : ℕ) :
    carrierBlockWeight (m := m) 0 (detCount + rowCount + 2 * m) =
      fun i ↦ if (1 ⊕ᵥ -1 : CarrierIndex m → ℤˣ) i = 1 then 0
        else (detCount + rowCount + m : ℕ) + (m : ℤ) := by
  ext i
  cases i with
  | inl i => simp [carrierBlockWeight]
  | inr i =>
    simp [carrierBlockWeight]
    ring

/-- The antiholomorphic carrier weight is the sum of the carrier, flat, and
holomorphic weights. The first-factor rank includes the padding and flat blocks. -/
lemma carrierAntiholomorphicWeight_eq_add {R : Type} [Fintype R] {m j : ℕ}
    (hj : j ≤ m) (δ detCount : ℕ) :
    carrierBlockWeight (m := m) 0 (detCount + card (FirstFactorIndex R m j) + 2 * m) =
      (0 ⊕ᵥ 3 * m : CarrierIndex m → ℤ) +
        carrierBlockWeight (m := m) (-δ) (6 * m + 1) +
        carrierBlockWeight (m := m) δ (detCount + card R + 2 * m) := by
  ext i
  cases i with
  | inl i => simp [carrierBlockWeight]
  | inr i =>
    simp [carrierBlockWeight, card_firstFactorIndex (R := R) hj]
    omega

/-- The holomorphic carrier weight is the signed column sum plus the determinant
count. The negative entry uses the rank of the padded rows minus the carrier rank. -/
lemma carrierHolomorphicWeight_eq_signedColumns {R : Type} [Fintype R] {m j rank : ℕ}
    (hj : j ≤ m) (δ : ℕ) (c : Fin rank → ℕ) :
    carrierBlockWeight (m := m) δ (card (DetIndex c δ) + card R + 2 * m) =
      fun i ↦ if (1 ⊕ᵥ -1 : CarrierIndex m → ℤˣ) i = 1 then
        -(∑ k : Fin rank, c k : ℕ) + (card (DetIndex c δ) : ℤ)
      else (card (R ⊕ PadIndex m j) - m : ℕ) + (card (DetIndex c δ) : ℤ) := by
  ext i
  cases i with
  | inl i => simp [carrierBlockWeight]
  | inr i =>
    simp [carrierBlockWeight, Fintype.card_sum]
    omega

end Exchange
