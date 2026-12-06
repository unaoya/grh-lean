module

public import KeyTheorems.ChainVolume.ComparisonGeometry.ComparisonData
public import KeyTheorems.Exchange.DefiniteSpace.CarrierHeckeIndices

/-! # Dimension bounds for the third carrier exchange -/

@[expose] public section

open ChainVolume

open ThetaLift

open Exchange

open Exchange

open ThetaLift.Rows

namespace Exchange

open Fintype

/-- For a row of length `k + m - 1`, the carrier and the first factor have the
dimension difference at the main evaluation point. The sum of their dimensions
and the tail length meet the rank bounds for the third exchange. -/
theorem thirdExchange_rank_bounds
    {R : Type} [Fintype R] {m k j tail : ℕ}
    (h_row : card R + 1 = k + m) (hm : 0 < m) (hj : j ≤ m)
    (h_even_m : Even m) (h_even_k : Even k)
    (h_length : 11 * m ≤ k) (h_tail : k < tail) :
    (card (FirstFactorIndex R m j) = card (CarrierIndex m) + 2 * mainPairPoint m k) ∧
    (2 * card (Fin m) + 2 ≤ card (CarrierIndex m ⊕ FirstFactorIndex R m j)) ∧
    11 * m + 1 ≤ tail := by
  have h_first := card_firstFactorIndex (R := R) hj
  have h_carrier : card (CarrierIndex m) = 2 * m + m := by
    simp only [CarrierIndex, card_sum, card_fin]
  refine ⟨?_, ?_, by omega⟩
  · rw [h_first, h_carrier, mainPairPoint]
    obtain ⟨m', hm'⟩ := h_even_m
    obtain ⟨k', hk'⟩ := h_even_k
    omega
  · rw [card_fin, card_sum, h_carrier, h_first]
    omega

end Exchange
