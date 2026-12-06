module

public import Representations.DiscreteSeries.StationaryPeriod
public import Representations.UnitaryGroups.Adelic.Unitary.Defs

/-!
# The archimedean stationary point of a restriction

The stationary points for the two Harish-Chandra parameters at each infinite place give a point
of the larger real unitary group.
-/

open DiscreteSeries Matrix MatrixAlgebra MeasureTheory NumberField NumberFields UnitaryGroups
open ComplexConjugate Finset Fintype U Norms.L2Operator

@[expose] public section


namespace UnitaryGroups

/-- Form the archimedean point from the stationary positions for the actual parameters on the
smaller group and its sum with a positive line. -/
noncomputable def stationaryRestrictionPoint {E n X : Type} [Field E] [CMType E]
    [Fintype n] [DecidableEq n] [Nonempty n] [Fintype X] {s : n → ℤˣ}
    {l : InfinitePlace E → HCParam s} {l' : InfinitePlace E → HCParam (Sum.elim s (1 : Unit → ℤˣ))}
    {B : InfinitePlace E → ℝ} {M h : ℕ} {e : X ⊕ Fin M ≃ n}
    {e' : X ⊕ Fin (M + 1) ≃ n ⊕ Unit} (hM : Even M)
    (h_steep : ∀ w, IsSteep (l w) (B w) e) (h_steep' : ∀ w, IsSteep (-(l' w)) (B w) e')
    (hB : ∀ w, 1 ≤ B w) (hl : ∀ w, (l w).HasLargeGap h) : GInf E (Sum.elim s (1 : Unit → ℤˣ)) :=
  fun w ↦ (h_steep w).stationaryPeriodPoint hM (h_steep' w) (hB w) (hl w)

/-- Each component of the stationary restriction point satisfies the norm bound and the local
pairing lower bound at its infinite place. -/
theorem stationaryRestrictionPoint_spec {E n X : Type} [Field E] [CMType E]
    [Fintype n] [DecidableEq n] [Nonempty n] [Fintype X] {s : n → ℤˣ}
    {l : InfinitePlace E → HCParam s} {l' : InfinitePlace E → HCParam (Sum.elim s (1 : Unit → ℤˣ))}
    {B : InfinitePlace E → ℝ} {M L h : ℕ} {β : ℝ} {e : X ⊕ Fin M ≃ n}
    {e' : X ⊕ Fin (M + 1) ≃ n ⊕ Unit} (hM : Even M)
    (h_steep : ∀ w, IsSteep (l w) (B w) e) (h_steep' : ∀ w, IsSteep (-(l' w)) (B w) e')
    (hB : ∀ w, 1 ≤ B w) (hl : ∀ w, (l w).HasLargeGap h) (hl' : ∀ w, (l' w).HasLargeGap h)
    (hL : ∀ (w : InfinitePlace E) (i : n), |l w i| ≤ L)
    (hL' : ∀ (w : InfinitePlace E) (i : n ⊕ Unit), |l' w i| ≤ L) (hβ : 10 ^ 12 ≤ β)
    (hn : card (n ⊕ Unit) + card n + L ≤ β)
    (h_size : ∀ w, card (n ⊕ Unit) ^ 4 * (6 * B w) ^ (2 * M + 2) ≤ β)
    (hh : 10 ^ 30 * ((card (n ⊕ Unit) + card n) ^ 2 * β.log) ^ 3 ≤ h) :
    let ω := stationaryRestrictionPoint hM h_steep h_steep' hB hl
    ∀ w, ‖(ω w : Matrix (n ⊕ Unit) (n ⊕ Unit) ℂ)‖ ^ 2 ≤ β ∧
      volume.real {r : USign s | ‖(r : Matrix n n ℂ) - 1‖ ≤ 1} ≤
        β ^ (20 * (card (n ⊕ Unit) + card n) ^ 2) *
          ‖∫ r : USign s, (l w).dsCoeff r *
            conj ((l' w).dsCoeff ((ω w)⁻¹ * inl s 1 r * ω w : USign (s ⊕ᵥ 1)))‖ := by
  intro ω w
  exact (h_steep w).stationaryPeriodPoint_spec hM (h_steep' w) (hB w) (hl w) (hl' w)
    (hL w) (hL' w) hβ hn (h_size w) hh

end UnitaryGroups

end
