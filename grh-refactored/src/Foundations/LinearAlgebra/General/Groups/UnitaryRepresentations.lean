module

public import Mathlib.RepresentationTheory.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint

@[expose] public section

/-! # Unitary representations

The action of each element of a unitary representation preserves the inner product.
-/

open scoped InnerProductSpace

namespace Representation

/-- A representation is unitary if each operator preserves the inner product.
If Mathlib adds `Representation.IsUnitary`, align this definition with Mathlib. -/
abbrev IsUnitary {𝕜 M V : Type*} [RCLike 𝕜] [Monoid M] [NormedAddCommGroup V]
    [InnerProductSpace 𝕜 V] (ρ : Representation 𝕜 M V) : Prop :=
  ∀ (g : M) (x y : V), ⟪ρ g x, ρ g y⟫_𝕜 = ⟪x, y⟫_𝕜

/-- Restricting the action along a monoid homomorphism preserves unitarity. -/
theorem IsUnitary.comp {𝕜 M N V : Type*} [RCLike 𝕜] [Monoid M] [Monoid N]
    [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] {ρ : Representation 𝕜 M V}
    (hρ : ρ.IsUnitary) (e : N →* M) : Representation.IsUnitary (ρ.comp e) :=
  fun g ↦ hρ (e g)

variable {𝕜 G V : Type*} [RCLike 𝕜] [Group G] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
  {ρ : Representation 𝕜 G V}

/-- The adjoint of the action of an element is the action of its inverse. -/
theorem IsUnitary.adjoint_eq [FiniteDimensional 𝕜 V] (hρ : ρ.IsUnitary) (g : G) :
    (ρ g).adjoint = ρ g⁻¹ := by
  refine ((LinearMap.eq_adjoint_iff _ _).2 fun x y ↦ ?_).symm
  rw [← hρ g, ρ.self_inv_apply]

end Representation
