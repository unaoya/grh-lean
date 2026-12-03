module

public import Foundations.LinearAlgebra.Base

/-!
# Twisted norms in monoids and groups

The twisted norm multiplies the initial iterates of a map in order. The lemmas describe
its first and last factors, its naturality under monoid homomorphisms, and twisted conjugation.
-/

open MatrixAlgebra

@[expose] public section

namespace MatrixAlgebra

section TwistedNorm

variable {G R n M Γ : Type*} [Group G] [Monoid M] [Monoid Γ] [CommRing R] [Fintype n]
  [DecidableEq n] (τ : M →* M) (σ : R →+* R) (p : ℕ) [StarRing R]

/-- The twisted norm `δ · τ(δ) ⋯ τ^{p−1}(δ)` of `δ` in a monoid `M`: the product, in order, of the
first `p` iterates `τ^[i] δ`. Here `τ : M → M` is any map. -/
@[local simp]
def twistedNorm (τ : M → M) (p : ℕ) (δ : M) : M := ((List.range p).map fun i ↦ τ^[i] δ).prod

lemma twistedNorm_succ (τ : M → M) (p : ℕ) (δ : M) :
    twistedNorm τ (p + 1) δ = twistedNorm τ p δ * τ^[p] δ := by
  simp [twistedNorm, List.range_add]

/-- For a group endomorphism `τ` and an element `y` with `τ^[p] y = y`, the twisted conjugate
`y⁻¹ * δ * τ y` of `δ` has twisted norm `y⁻¹ * twistedNorm τ p δ * y`. -/
lemma twistedNorm_conj (τ : G →* G) (p : ℕ) {y : G} (hy : τ^[p] y = y) (δ : G) :
    twistedNorm τ p (y⁻¹ * δ * τ y) = y⁻¹ * twistedNorm τ p δ * y := by
  -- The product telescopes: its `i`-th factor is `(τ^[i] y)⁻¹ * τ^[i] δ * τ^[i + 1] y`.
  have h_partial (k : ℕ) :
      twistedNorm τ k (y⁻¹ * δ * τ y) = y⁻¹ * twistedNorm τ k δ * τ^[k] y := by
    induction k with
    | zero => simp [twistedNorm]
    | succ k ih =>
      have h_factor : τ^[k] (y⁻¹ * δ * τ y) = (τ^[k] y)⁻¹ * τ^[k] δ * τ^[k + 1] y := by
        rw [iterate_map_mul, iterate_map_mul, iterate_map_inv, Function.iterate_succ_apply]
      rw [twistedNorm_succ, twistedNorm_succ, ih, h_factor]
      group
  rw [h_partial, hy]

/-- If `τ` maps the subgroup `K` into itself, then the twisted norm of every `δ ∈ K` lies in `K`. -/
lemma twistedNorm_mem {K : Subgroup G} (τ : G → G) (p : ℕ) (hK : ∀ k ∈ K, τ k ∈ K) {δ : G}
    (hδ : δ ∈ K) : twistedNorm τ p δ ∈ K := by
  -- Every factor `τ^[i] δ` of the product lies in `K`, as `τ` and its iterates map `K` into `K`.
  show ((List.range p).map fun i ↦ τ^[i] δ).prod ∈ K
  refine Subgroup.list_prod_mem _ fun x hx ↦ ?_
  obtain ⟨i, -, rfl⟩ := List.mem_map.mp hx
  exact Set.MapsTo.iterate hK i hδ

/-- A monoid homomorphism `e` that intertwines `τ` on `Γ` with `σ` on `M` (`e (τ δ) = σ (e δ)`)
carries twisted norms for `τ` to twisted norms for `σ`. -/
lemma map_twistedNorm {σ : M → M} {τ : Γ → Γ} (e : Γ →* M)
    (h_comm : ∀ δ : Γ, e (τ δ) = σ (e δ)) (p : ℕ) :
    ∀ δ : Γ, e (twistedNorm τ p δ) = twistedNorm σ p (e δ) := by
  intro δ
  -- `e` intertwines every iterate of the two maps, hence each factor of the product.
  have h_iterate (i : ℕ) : e (τ^[i] δ) = σ^[i] (e δ) := Function.Semiconj.iterate_right h_comm i δ
  simp only [twistedNorm, map_list_prod, List.map_map, Function.comp_def, h_iterate]

/-- Splitting off the first factor of the twisted norm, for the monoid endomorphism `τ`. -/
lemma twistedNorm_succ' (δ : M) : twistedNorm τ (p + 1) δ = δ * τ (twistedNorm τ p δ) := by
  -- The factors after `δ` form the twisted norm of `τ δ`, which is `τ` of the twisted norm of `δ`.
  have h_tail : twistedNorm τ (p + 1) δ = δ * twistedNorm τ p (τ δ) := by
    simp [twistedNorm, List.range_succ_eq_map, Function.comp_def, Function.iterate_succ_apply]
  rw [h_tail, map_twistedNorm τ (fun x : M ↦ rfl) p δ]

end TwistedNorm

end MatrixAlgebra
