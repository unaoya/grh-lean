module

public import New.ThetaLift.SingleLifts.DescentPairOfData
public import New.ThetaLift.SingleLifts.LiftHeckePolynomials -- shake: keep
public import New.ThetaLift.SingleLifts.TwistGoodLifts
public import New.ThetaLift.DescentPair.FalseLifts

/-!
# Composition on good form spaces

Compatibility of the individual good lifts with maps on their Hecke eigenspaces.
-/

@[expose] public section

noncomputable section

namespace New.Data

open Finset LinearMap Module

attribute [local instance low] Fintype.ofFinite

section

variable {U V : Type*} [NormedAddCommGroup U] [InnerProductSpace ℂ U]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [Module.Finite ℂ V]

variable {P : Parameters} (D : Data P)

open scoped Classical in
/-- Let `f` be a representation of the group algebra of `D.chosenGL`, the product of the finite
general linear groups at the chosen places, on a complex inner product space `U`. Let `c` be a good
tuple family: one of the finitely many admissible labellings of the chosen places by polynomials
over their residue fields. Then the range of the idempotent `tupleIdem D.RowIndex c` under `f` lies
in the range of `New.Data.e₀`, the sum of these idempotents over all good tuple families. -/
lemma range_tupleIdem_le {f : MonoidAlgebra ℂ D.chosenGL →ₐ[ℂ] End ℂ U}
    {c : (x : Σ i : Fin 2, D.ChosenPlace i) → Polynomial (ResField (D.chosenPlace x))}
    (hc : c ∈ D.goodTupleFamilies) :
    (f (tupleIdem D.RowIndex c)).range ≤ (f D.e₀).range := by
  -- the idempotent of `c` is its product with the central idempotent `e₀`
  have h_mul : D.e₀ * tupleIdem D.RowIndex c = tupleIdem D.RowIndex c := by
    rw [← (D.isCentralProj_e₀.2 : IsClassFunction D.e₀.coeff).commute]
    exact tupleIdem_orthogonal.mul_sum_of_mem hc
  rw [← h_mul, map_mul]
  exact range_comp_le_range _ _

-- Keeps definitional checks from unfolding the finite sums.
seal Finset.univ in
/-- The theta lift `D.singleLift ϑ j`, for a tame character `ϑ` and `1 ≤ j ≤ m`, commutes with the
group algebra of `D.chosenGL`, the product of the groups `GL_r` over the residue fields of the
chosen places. An element `x` acts through `principalRep` on `PrincipalForm`, the forms on the
hermitian space `W_j = D.spaceW j` fixed by the principal level at the chosen places. It acts by
`groupAlgAction` on the forms on the larger space of `D.descentPair ϑ j`, the datum of the lift. -/
lemma singleLift_asAlgebraHom {ϑ : D.TameChar} {j : D.LiftIndex} {x : MonoidAlgebra ℂ D.chosenGL}
    (y : D.PrincipalForm (D.spaceW j)) :
    D.singleLift ϑ j ((D.principalRep (D.spaceW j)).asAlgebraHom x y) =
      (D.descentPair ϑ j).groupAlgAction x (D.singleLift ϑ j y) := by
  -- Both sides are sums over the group, and `singleLift` commutes with each group element.
  have h_sum : (D.descentPair ϑ j).groupAlgAction x (D.singleLift ϑ j y) =
      ∑ g : D.chosenGL, x.coeff g • (D.descentPair ϑ j).formAction g (D.singleLift ϑ j y) :=
    -- A term, as `rw` does not see that `D.chosenGL` is the group acting on the forms.
    (LinearMap.congr_fun (asAlgebraHom_eq_sum (D.descentPair ϑ j).formAction) _).trans
      (LinearMap.sum_apply ..)
  rw [h_sum, asAlgebraHom_eq_sum]
  simp [singleLift_principalRep]

open scoped Classical in
/-- Let `ϑ` be a tame character and `1 ≤ j ≤ m`. The range of `D.goodLift ϑ j`, the lift
`singleLift` restricted to the good forms on `W_j = D.spaceW j`, is spanned by the lifts of good
eigenforms whose lifts lie in the range of the idempotent of a good tuple family. A good tuple
family `c` is one of the finitely many admissible labellings of the chosen places by polynomials
over their residue fields. `tupleIdem D.RowIndex c` is the tensor product of the idempotents
labelled by these polynomials in the group algebra of the finite groups at the chosen places, which
acts on forms by `groupAlgAction`. A good form is a form of principal level at the chosen places
that lies in the image of `e₀`, the sum of these idempotents over all good tuple families.
Precisely, let a subspace `N` of the forms `FormV` on the larger space of the pair
`D.descentPair ϑ j` contain the lift `singleLift ϑ j y` for every good form `y` in `eigenPart p`
whose lift lies in the range of some `tupleIdem D.RowIndex c`. Here `eigenPart p` is the joint
eigenspace of the Hecke operators for a system `p`. Then `N` contains the range of
`goodLift ϑ j`. -/
lemma range_goodLift_le {ϑ : D.TameChar} {j : D.LiftIndex}
    {N : Submodule ℂ (D.descentPair ϑ j).FormV}
    (h_eigen : ∀ p : FinPlace D.E × ℕ → ℂ,
      ∀ y ∈ D.GoodForm (D.spaceW j) ⊓ D.eigenPart (D.spaceW j) p, ∀ c ∈ D.goodTupleFamilies,
      D.singleLift ϑ j y ∈ (DescentPair.groupAlgAction (D.descentPair ϑ j)
        (tupleIdem D.RowIndex c)).range →
      D.singleLift ϑ j y ∈ N) :
    (D.goodLift ϑ j).range ≤ N := by
  -- Good forms are the values of `e₀`, and Hecke eigenforms span; so it suffices to lift `e₀ y`
  -- with `y` an eigenform. Split `e₀` into the idempotents of the good tuples `c`: each piece of
  -- `y` is a good eigenform, and its lift lies in the range of the same idempotent
  -- (`singleLift_asAlgebraHom`).
  suffices h_top_le : ⊤ ≤ N.comap
      (D.singleLift ϑ j ∘ₗ (D.principalRep (D.spaceW j)).asAlgebraHom D.e₀) by
    rintro _ ⟨⟨_, y, rfl⟩, rfl⟩
    exact h_top_le (Submodule.mem_top (x := y))
  rw [← D.iSup_eigenPart_eq_top]
  refine iSup_le fun p y hy ↦ ?_
  change D.singleLift ϑ j ((D.principalRep (D.spaceW j)).asAlgebraHom D.e₀ y) ∈ N
  simp only [e₀, map_sum, LinearMap.coe_sum, Finset.sum_apply]
  refine sum_mem fun c hc ↦ ?_
  -- The piece of `y` at `c` is a good eigenform.
  refine h_eigen p _ ⟨D.range_tupleIdem_le hc ⟨y, rfl⟩, principalRep_mem_eigenPart _ _ hy _⟩ c hc ?_
  exact ⟨D.singleLift ϑ j y, (D.singleLift_asAlgebraHom y).symm⟩

end

end New.Data

end
