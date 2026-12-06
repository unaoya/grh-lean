module

public import AutomorphicTheory.ThetaLift.SingleLifts.AdjointThetaLift
public import KeyTheorems.ChainVolume.ChainDeterminants.RestrictedRallisOperators

/-! # Injectivity and the Gram operator of a principal-level lift -/

open ClassField NumberFields ThetaLift UnitaryGroups Weil

@[expose] public section


open ThetaLift

open Exchange

open Rows

namespace ThetaLift.DescentPair

open Fintype Module NumberField SiegelWeil

/-- In the stable range a lift identified with the principal-level theta lift
for a sharp datum is injective and its Gram operator has separate factors
from the infinite and chosen places and from the twisting places. -/
theorem injective_and_adjoint_comp_eq_of_eq_thetaLiftAtPrincipalLevel
    {E r n : Type} [Field E] [CMType E] [WeilData E]
    [Fintype r] [DecidableEq r] [Nonempty r] [Fintype n] [DecidableEq n]
    (O : DescentPair E r n) {l : InfinitePlace E → r → ℤ}
    [Module.Finite ℂ (O.PrincipalFormW l)] [Module.Finite ℂ O.FormV]
    (h_fit : O.FitsParams l) (h_stable : 2 * card r < card n)
    (h_sharp : IsSharp O.charV (O.levelModulus 1).places.conjClosure O.blockDatum.val
      (levelOf O.chosenPlace ⊥) O.blockMass)
    {u : O.PrincipalFormW l →ₗ[ℂ] O.FormV} (h_lift : u = O.thetaLiftAtPrincipalLevel h_fit) :
    Function.Injective u ∧ u.adjoint ∘ₗ u =
      (O.rallisGramFactorAtChosenPlaces l * O.twistFactor) • O.rallisOperator l h_stable h_sharp := by
  subst u
  refine ⟨O.thetaLiftAtPrincipalLevel_injective_of_isSharp h_fit h_stable h_sharp, ?_⟩
  rw [O.adjoint_thetaLiftAtPrincipalLevel_comp_eq h_fit h_stable h_sharp,
    O.rallisGramFactor_eq_chosen_mul_twist]

/-- The restriction of a principal-level lift to an invariant subspace is
injective. A common series for the source and reference algebra actions
computes the restricted Gram form and identifies the two determinants. -/
theorem restrict_thetaLiftAtPrincipalLevel_spec_of_hasSumInner
    {E r n : Type} [Field E] [CMType E] [WeilData E]
    [Fintype r] [DecidableEq r] [Nonempty r] [Fintype n] [DecidableEq n]
    (O : DescentPair E r n) {l : InfinitePlace E → r → ℤ}
    [Module.Finite ℂ (O.PrincipalFormW l)] [Module.Finite ℂ O.FormV]
    (h_fit : O.FitsParams l) (h_stable : 2 * card r < card n)
    (h_sharp : IsSharp O.charV (O.levelModulus 1).places.conjClosure O.blockDatum.val
      (levelOf O.chosenPlace ⊥) O.blockMass)
    {u : O.PrincipalFormW l →ₗ[ℂ] O.FormV} (h_lift : u = O.thetaLiftAtPrincipalLevel h_fit)
    {A U I : Type*} [Semiring A] [Algebra ℂ A]
    [NormedAddCommGroup U] [InnerProductSpace ℂ U] [Module.Finite ℂ U]
    (ρ : A →ₐ[ℂ] End ℂ U) (σ : A →ₐ[ℂ] End ℂ (O.PrincipalFormW l)) (terms : I → A)
    (R : End ℂ U) (F : Submodule ℂ U) (F' : Submodule ℂ (O.PrincipalFormW l))
    (h_preserve : ∀ a y, y ∈ F → ρ a y ∈ F)
    (h_preserve' : ∀ a y, y ∈ F' → σ a y ∈ F')
    (h_sum : ∀ x y, HasSum (fun i ↦ inner ℂ x (ρ (terms i) y)) (inner ℂ x (R y)))
    (h_sum' : ∀ x y, HasSum (fun i ↦ inner ℂ x (σ (terms i) y))
      (inner ℂ x (O.rallisOperator l h_stable h_sharp y)))
    (h_det : ∀ a, ((ρ a).restrict (h_preserve a)).det = ((σ a).restrict (h_preserve' a)).det) :
    let K := LinearMap.restrictOfHasSumInner ρ terms R F h_preserve h_sum
    let K' := LinearMap.restrictOfHasSumInner σ terms (O.rallisOperator l h_stable h_sharp)
      F' h_preserve' h_sum'
    Function.Injective (fun x : F' ↦ u x) ∧
      (∀ x y : F', inner ℂ (u x) (u y) =
        (O.rallisGramFactorAtChosenPlaces l * O.twistFactor) * inner ℂ x (K' y)) ∧
      K'.det = K.det := by
  obtain ⟨h_injective, h_gram⟩ :=
    O.injective_and_adjoint_comp_eq_of_eq_thetaLiftAtPrincipalLevel h_fit h_stable h_sharp h_lift
  exact ⟨h_injective.comp Subtype.val_injective,
    LinearMap.restrictOfHasSumInner_gram_and_det ρ σ terms R _ F F' h_preserve h_preserve'
      h_sum h_sum' h_det u h_gram⟩

end ThetaLift.DescentPair
