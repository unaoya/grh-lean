module

public import AutomorphicTheory.AutomorphicForm.General.GaugeBounds

/-!
# Gauges on sums of source submodules

## Relation to the literature

Source: known.
-/

open NumberFields UnitaryGroups

@[expose] public section


namespace AutomorphicForm.GaugeLe

open NumberField Submodule

/-- For a linear map on the source, the gauge exponent on a sum of two submodules is
bounded by the larger of their two exponents. -/
lemma rpow_of_mem_sup
    {E n V R : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n]
    [AddCommGroup V] [Module ℂ V] [Semiring R] [Module R V]
    {κ : InfinitePlace E → ℕ → ℕ} {e : InfinitePlace E → ℤ}
    {p : ℕ} [Fact p.Prime] [PadicPlace p] {d : Gf E n}
    (F : V →ₗ[ℂ] AlgForm (E := E) n κ e) {M N : Submodule R V} {a b : ℝ} {v : V}
    (hM : ∀ x ∈ M, GaugeLe d ((p : ℝ) ^ a) (F x))
    (hN : ∀ x ∈ N, GaugeLe d ((p : ℝ) ^ b) (F x))
    (hv : v ∈ M ⊔ N) : GaugeLe d ((p : ℝ) ^ max a b) (F v) := by
  obtain ⟨x, hx, y, hy, rfl⟩ := mem_sup.1 hv
  rw [map_add]
  exact ((hM x hx).rpow_mono (le_max_left a b)).add ((hN y hy).rpow_mono (le_max_right a b))

end AutomorphicForm.GaugeLe

end
