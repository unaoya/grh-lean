module

public import Foundations.LinearAlgebra.General.Groups.UnitaryRepresentations
public import Foundations.LinearAlgebra.General.Groups.CharacterTheory

/-!
# Central orthogonal projections

A central idempotent acts as an orthogonal projection in a unitary
representation. Its squared coefficient norm is its coefficient at one.

## Relation to the literature

Source: undetermined. General facts on central idempotents in unitary representations; no reference
is recorded here.
-/

open MatrixAlgebra

namespace MatrixAlgebra.IsCentralProj
end MatrixAlgebra.IsCentralProj

@[expose] public section


namespace PoincareMap

open InnerProductSpace Finset Complex

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

open MatrixAlgebra.IsCentralProj in
/-- In a unitary representation `ρ` of a finite group, a central idempotent `z` of the group algebra
(an idempotent whose coefficients form a class function) acts as an orthogonal projection. -/
lemma _root_.MatrixAlgebra.IsCentralProj.isSymmetricProjection {H : Type} [Group H] [Finite H]
    {ρ : Representation ℂ H V} (hρ : ρ.IsUnitary)
    {z : MonoidAlgebra ℂ H} (hz : IsCentralProj z) :
    (ρ.asAlgebraHom z).IsSymmetricProjection :=
  have h_idem : IsIdempotentElem z := hz.1
  ⟨h_idem.map ρ.asAlgebraHom, hz.self_adjoint ρ 1 (innerₛₗ ℂ) hρ⟩

namespace Filling

open scoped Classical in
/-- For a finite group `G` and a central idempotent `x` of the complex group algebra
`MonoidAlgebra ℂ G` (`IsCentralProj x`), `∑ s, ‖x.coeff s‖² = (x.coeff 1).re`. -/
lemma sum_norm_sq_coeff_of_isCentralProj {G : Type*} [Group G] [Fintype G] {x : MonoidAlgebra ℂ G}
    (hx : IsCentralProj x) :
    ∑ s : G, ‖x.coeff s‖ ^ 2 = (x.coeff 1).re := by
  -- `x s⁻¹ = conj (x s)` as `|G| x` is a character; compare the coefficients of `1` in `x * x = x`.
  have h_inv (s : G) : x.coeff s⁻¹ = starRingEnd ℂ (x.coeff s) := by
    simpa using hx.isChar_card_mul_coeff.apply_inv s
  simpa [h_inv, x.coeff_mul_apply_left, Complex.sq_norm, Finsupp.sum_fintype, mul_conj] using
    congr_arg (fun y ↦ (y.coeff 1).re) hx.1

end Filling

end PoincareMap
