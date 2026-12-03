module

public import AutomorphicTheory.AutomorphicForm.Adelic.TraceFormula.LevelAlgebra

/-!
# Spherical Hecke actions on fixed vectors
-/

open Analysis AutomorphicForm MatrixAlgebra NumberFields

@[expose] public section

noncomputable section

namespace AutomorphicForm

open MonoidAlgebra Representation

variable {G I : Type*} [Group G] (H J : Subgroup G)
  {W : I → Type} [∀ i, AddCommGroup (W i)] [∀ i, Module ℂ (W i)]
  (ρ : ∀ i, Representation ℂ G (W i))

/-- The elements of the group algebra of `H` that preserve `J`-fixed vectors
in every representation of `G`. -/
def sphericalAlgebraAtLevel : Subalgebra ℂ ℂ[H] :=
  (universalLevelAlgebra J).comap (mapDomainAlgHom ℂ ℂ H.subtype)

/-- The action of the spherical group algebra on the fixed vectors of one representation. -/
def sphericalHeckeActionOn {M : Type} [AddCommGroup M] [Module ℂ M]
    (π : Representation ℂ G M) :
    sphericalAlgebraAtLevel H J →ₐ[ℂ] Module.End ℂ (levelSpace π J) :=
  (levelAction π J).comp
    (((mapDomainAlgHom ℂ ℂ H.subtype).comp (sphericalAlgebraAtLevel H J).val).codRestrict
      (levelAlgebra π J) (fun a ↦ universalLevelAlgebra_le _ _ a.2))

/-- A spherical group algebra element acts on the fixed vectors of each representation. -/
def sphericalHeckeActionAtLevel :
    sphericalAlgebraAtLevel H J →ₐ[ℂ] (∀ i, Module.End ℂ (levelSpace (ρ i) J)) :=
  AlgHom.pi fun i ↦ sphericalHeckeActionOn H J (ρ i)

/-- The simultaneous image of the spherical group algebra on this family of fixed spaces. -/
def sphericalHeckeAlgebra :
    Subalgebra ℂ (∀ i, Module.End ℂ (levelSpace (ρ i) J)) :=
  (sphericalHeckeActionAtLevel H J ρ).range

end AutomorphicForm

end
