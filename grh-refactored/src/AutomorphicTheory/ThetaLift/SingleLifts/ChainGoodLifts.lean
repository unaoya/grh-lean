module

public import Foundations.LinearAlgebra.General.Groups.CharacterTheory

/-!
# Composition on good form spaces

Intertwining maps preserve the group algebra action and compare the images of its restrictions.

## Relation to the literature

Source: undetermined.
-/

@[expose] public section



open Finset Module

attribute [local instance low] Fintype.ofFinite

noncomputable section

namespace LinearMap

variable {G U V : Type*} [Group G] [AddCommGroup U] [Module ℂ U]
  [AddCommGroup V] [Module ℂ V]

/-- A linear map that intertwines two representations of a finite group also intertwines
their group algebra actions. -/
lemma map_asAlgebraHom_apply_of_intertwines [Finite G]
    (lift : U →ₗ[ℂ] V) (ρ : Representation ℂ G U) (σ : Representation ℂ G V)
    (h_equiv : ∀ g y, lift (ρ g y) = σ g (lift y))
    (a : MonoidAlgebra ℂ G) (y : U) :
    lift (ρ.asAlgebraHom a y) = σ.asAlgebraHom a (lift y) := by
  rw [MatrixAlgebra.asAlgebraHom_eq_sum, MatrixAlgebra.asAlgebraHom_eq_sum]
  simp [h_equiv]

/-- `range (σ.asAlgebraHom a ∘ₗ lift) = range (lift.domRestrict (ρ.asAlgebraHom a).range)`
when `lift` intertwines the representations `ρ` and `σ`. -/
lemma range_comp_asAlgebraHom_eq_range_domRestrict [Finite G]
    (lift : U →ₗ[ℂ] V) (ρ : Representation ℂ G U) (σ : Representation ℂ G V)
    (h_equiv : ∀ g y, lift (ρ g y) = σ g (lift y)) (a : MonoidAlgebra ℂ G) :
    (σ.asAlgebraHom a ∘ₗ lift).range = (lift.domRestrict (ρ.asAlgebraHom a).range).range := by
  have h_comp : σ.asAlgebraHom a ∘ₗ lift = lift ∘ₗ ρ.asAlgebraHom a := by
    ext y
    exact (lift.map_asAlgebraHom_apply_of_intertwines ρ σ h_equiv a y).symm
  rw [h_comp, range_comp, range_domRestrict]

/-- Suppose submodules `parts p` span the source and each term in a sum of group algebra
operators sends `parts p` into the intersection of `parts p` with the range of the sum.
To bound the range of an intertwining map restricted to the range of the sum, it suffices to
bound its values on elements of these intersections whose lifts lie in the range of a term. -/
lemma range_domRestrict_sum_asAlgebraHom_le [Finite G] {ι α : Type*}
    (lift : U →ₗ[ℂ] V) (ρ : Representation ℂ G U) (σ : Representation ℂ G V)
    (parts : ι → Submodule ℂ U) (labels : Finset α) (term : α → MonoidAlgebra ℂ G)
    (h_equiv : ∀ g y, lift (ρ g y) = σ g (lift y))
    (h_top : ⨆ p, parts p = ⊤)
    (a : MonoidAlgebra ℂ G) (h_sum : ∑ c ∈ labels, term c = a)
    (h_pres : ∀ p y, y ∈ parts p → ∀ c ∈ labels,
      ρ.asAlgebraHom (term c) y ∈ (ρ.asAlgebraHom a).range ⊓ parts p)
    {N : Submodule ℂ V}
    (h_eval : ∀ p y, y ∈ (ρ.asAlgebraHom a).range ⊓ parts p →
      ∀ c ∈ labels, lift y ∈ (σ.asAlgebraHom (term c)).range → lift y ∈ N) :
    (lift.domRestrict (ρ.asAlgebraHom a).range).range ≤ N := by
  suffices h_top_le : ⊤ ≤ N.comap (lift ∘ₗ ρ.asAlgebraHom a) by
    rintro _ ⟨⟨_, y, rfl⟩, rfl⟩
    exact h_top_le (Submodule.mem_top (x := y))
  rw [← h_top]
  refine iSup_le fun p y hy ↦ ?_
  rw [Submodule.mem_comap, LinearMap.comp_apply, ← h_sum]
  simp only [map_sum, LinearMap.coe_sum, Finset.sum_apply]
  refine sum_mem fun c hc ↦ h_eval p _ (h_pres p y hy c hc) c hc ?_
  exact ⟨lift y, (lift.map_asAlgebraHom_apply_of_intertwines ρ σ h_equiv (term c) y).symm⟩

end LinearMap

end
