module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Trace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing

/-!
# Dimension retained by commuting projections

The codimension lost by the product of two commuting projections is at most the
sum of the two codimensions.
-/

@[expose] public section

namespace MatrixAlgebra

open LinearMap Module

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]

/-- The product of two commuting projections retains at least the fraction
`1 - ε₀ - ε₁` of the dimension if the complements discard fractions at most `ε₀` and `ε₁`. -/
theorem le_finrank_range_mul_of_commuting_projections
    (e : Fin 2 → End ℂ V) (h_idem : ∀ i, IsIdempotentElem (e i))
    (h_comm : Commute (e 0) (e 1)) (ε : Fin 2 → ℝ)
    (h_loss : ∀ i, (finrank ℂ (1 - e i).range : ℝ) ≤ ε i * finrank ℂ V) :
    (1 - ε 0 - ε 1) * finrank ℂ V ≤ (finrank ℂ (e 0 * e 1).range : ℝ) := by
  have h_compl_comm : Commute (1 - e 0) (1 - e 1) :=
    (Commute.one_right _).sub_right ((Commute.one_left _).sub_left h_comm)
  have h_overlap := IsIdempotentElem.mul_of_commute h_compl_comm
    (h_idem 0).one_sub (h_idem 1).one_sub
  have h_expand : e 0 * e 1 = 1 - (1 - e 0) - (1 - e 1) + (1 - e 0) * (1 - e 1) := by
    noncomm_ring
  have h_trace := congrArg (fun T ↦ (LinearMap.trace ℂ V T).re) h_expand
  rw [(IsIdempotentElem.mul_of_commute h_comm (h_idem 0) (h_idem 1)).isProj_range.trace] at h_trace
  simp only [map_add, map_sub, trace_one, Complex.add_re, Complex.sub_re, Complex.natCast_re,
    (h_idem 0).one_sub.isProj_range.trace, (h_idem 1).one_sub.isProj_range.trace,
    h_overlap.isProj_range.trace] at h_trace
  have h_nonneg : (0 : ℝ) ≤ (finrank ℂ ((1 - e 0) * (1 - e 1)).range : ℝ) :=
    Nat.cast_nonneg _
  nlinarith only [h_trace, h_loss 0, h_loss 1, h_nonneg]

/-- A nonzero space retains positive dimension under two commuting projections whose loss
fractions sum to less than one. -/
theorem finrank_range_mul_pos_of_commuting_projections
    (e : Fin 2 → End ℂ V) (h_idem : ∀ i, IsIdempotentElem (e i))
    (h_comm : Commute (e 0) (e 1)) (ε : Fin 2 → ℝ)
    (h_loss : ∀ i, (finrank ℂ (1 - e i).range : ℝ) ≤ ε i * finrank ℂ V)
    (h_total_loss : ε 0 + ε 1 < 1) (h_dim : 0 < finrank ℂ V) :
    0 < finrank ℂ (e 0 * e 1).range := by
  have h_dim_pos : (0 : ℝ) < finrank ℂ V := Nat.cast_pos.2 h_dim
  have h_fraction : 0 < 1 - ε 0 - ε 1 := by linarith only [h_total_loss]
  exact Nat.cast_pos.1 ((mul_pos h_fraction h_dim_pos).trans_le
    (le_finrank_range_mul_of_commuting_projections e h_idem h_comm ε h_loss))

end MatrixAlgebra

end
