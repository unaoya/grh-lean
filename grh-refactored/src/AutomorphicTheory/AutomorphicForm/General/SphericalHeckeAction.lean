module

public import AutomorphicTheory.AutomorphicForm.Adelic.TraceFormula.LevelAlgebra
public import AutomorphicTheory.AutomorphicForm.Adelic.AutomorphicForms.Basic

/-!
# Spherical Hecke actions on fixed vectors
-/

open Analysis AutomorphicForm MatrixAlgebra NumberFields UnitaryGroups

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

/-- The spherical group algebra acts simultaneously on forms of the given parameter fixed by
the level, for every Hermitian space with the given basis indices. -/
def sphericalHeckeActionOnForms {E n : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n]
    (H J : Subgroup (Gf E n)) (l : NumberField.InfinitePlace E → n → ℤ) :
    sphericalAlgebraAtLevel H J →ₐ[ℂ]
      (∀ {s : n → ℤˣ} (V : Space E n s), Module.End ℂ (V.levelFormSubmodule (typeKernel l s) J 1)) :=
  AlgHom.pi fun s ↦ sphericalHeckeActionAtLevel H J
    (fun V : Space E n s ↦ V.formRep (typeKernel l s))

end AutomorphicForm

end
