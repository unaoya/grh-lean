module

public import KeyTheorems.GoodTwists.RegularFamily.PrincipalLiftHeckePolynomials
public import AutomorphicTheory.AutomorphicForm.FormSpaces.HeckeEigensystems
public import AutomorphicTheory.ThetaLift.SingleLifts.LiftHeckePolynomials -- shake: keep
public import AutomorphicTheory.ThetaLift.DescentPair.FalseLifts
public import AutomorphicTheory.ThetaLift.DescentPair.RallisOperator
public import AutomorphicTheory.ThetaLift.SingleLifts.ChainGoodLifts

/-!
# Hecke eigensystems after principal projection
-/

open AutomorphicForm ClassField NumberFields Weil

@[expose] public section


open Rows

namespace GoodTwists.Selmer

open NumberField UnitaryGroups Submodule

/-- The principal lift of `im ρ(e)` is contained in the span of forms in `im O(e)`
that have Hecke polynomials, for a chosen-place group algebra element `e`. -/
theorem range_projectedPrincipalLift_le_span_hasLiftHeckePolynomial
    {E : Type} [Field E] [CMType E] [WeilData E] [EmbeddedNumberField E]
    {r n : Type} [Fintype r] [DecidableEq r] [Nonempty r] [Fintype n] [DecidableEq n]
    (O : ThetaLift.DescentPair E r n) [_chosenDecEq : DecidableEq O.ChosenIndex]
    {l : InfinitePlace E → r → ℤ} (h_fit : O.FitsParams l) [Module.Finite ℂ (O.PrincipalFormW l)]
    (e : MonoidAlgebra ℂ (O.ChosenGL r)) :
    ((O.thetaLiftAtPrincipalLevel h_fit).domRestrict ((O.principalSourceRep l).asAlgebraHom e).range).range ≤ span ℂ
      {y | y ∈ (O.groupAlgAction e).range ∧
        ∃ b : FinPlace E → ℕ → ℂ, O.HasLiftHeckePolynomial y b} := by
  let S : Submodule ℂ O.FormV := span ℂ
    {y | y ∈ (O.groupAlgAction e).range ∧
      ∃ b : FinPlace E → ℕ → ℂ, O.HasLiftHeckePolynomial y b}
  suffices h_span : ⊤ ≤ S.comap (O.thetaLiftAtPrincipalLevel h_fit ∘ₗ (O.principalSourceRep l).asAlgebraHom e) by
    rintro _ ⟨⟨_, y, rfl⟩, rfl⟩
    exact h_span (mem_top (x := y))
  rw [← iSup_iInf_eigenspace_heckeOperatorAtChosenLevel_eq_top O.chosenPlace l O.W]
  refine iSup_le fun b y hy ↦ ?_
  rw [Submodule.mem_comap, LinearMap.comp_apply]
  refine subset_span ⟨?_, ⟨fun w i ↦ b (w, i), ?_⟩⟩
  · refine ⟨O.thetaLiftAtPrincipalLevel h_fit y, ?_⟩
    exact ((O.thetaLiftAtPrincipalLevel h_fit).map_asAlgebraHom_apply_of_intertwines
      (O.principalSourceRep l) O.formAction (fun g z ↦ O.thetaLift_formRep h_fit _
        (reduceFamily_liftResidue (w := O.chosenPlace) g) z.val) e y).symm
  · let _ : IsConjApart O.chosenPlace := O.isConjApart_chosenPlace
    have hz := levelRep_bot_apply_mem_iInf_eigenspace_heckeOperatorAtChosenLevel
      O.chosenPlace l O.W hy e
    exact O.hasLiftHeckePolynomial_of_mem_principalEigenspace h_fit hz

end GoodTwists.Selmer
