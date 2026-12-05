module

public import Mathlib.LinearAlgebra.Lagrange

/-!
# Polynomial divisibility from common roots

## Relation to the literature

Source: known. A polynomial with degree smaller than the number of distinct zeros is zero.
The proof applies Mathlib's indexed polynomial determination theorem to a monic remainder.
-/

@[expose] public section

namespace Polynomial

open scoped Finset

/-- A monic polynomial divides any polynomial vanishing on a set of its distinct roots whose
cardinality is at least the degree of the monic polynomial. -/
lemma Monic.dvd_of_eval_index_eq_zero {R ι : Type*} [CommRing R] [IsDomain R]
    {P D : R[X]} (hP : P.Monic) (s : Finset ι) {v : ι → R} (h_inj : Set.InjOn v s)
    (h_card : P.degree ≤ #s) (hP_root : ∀ i ∈ s, P.eval (v i) = 0)
    (hD_root : ∀ i ∈ s, D.eval (v i) = 0) : P ∣ D := by
  rw [← modByMonic_eq_zero_iff_dvd hP]
  refine eq_zero_of_degree_lt_of_eval_index_eq_zero s h_inj
    ((degree_modByMonic_lt D hP).trans_le h_card) ?_
  intro i hi
  exact (eval₂_modByMonic_eq_self_of_root (f := RingHom.id R) (p := D)
    (hP_root i hi)).trans (hD_root i hi)

end Polynomial

end
