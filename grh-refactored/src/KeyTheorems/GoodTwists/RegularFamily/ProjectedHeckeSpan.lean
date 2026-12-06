module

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
    (lift : O.PrincipalFormW l →ₗ[ℂ] O.FormV) (h_lift : lift = O.thetaLiftAtPrincipalLevel h_fit)
    (e : MonoidAlgebra ℂ (O.ChosenGL r)) :
    let ρ := levelRep (w := O.chosenPlace) (H := ⊥) (O.W.formRep (typeKernel l O.signs)) 1
      (MonoidHom.id (O.ChosenGL r)) (by simp)
    (lift.domRestrict (ρ.asAlgebraHom e).range).range ≤ span ℂ
      {y | y ∈ (O.groupAlgAction e).range ∧
        ∃ b : FinPlace E → ℕ → ℂ, O.HasLiftHeckePolynomial y b} := by
  subst lift
  intro ρ
  let S : Submodule ℂ O.FormV := span ℂ
    {y | y ∈ (O.groupAlgAction e).range ∧
      ∃ b : FinPlace E → ℕ → ℂ, O.HasLiftHeckePolynomial y b}
  suffices h_span : ⊤ ≤ S.comap (O.thetaLiftAtPrincipalLevel h_fit ∘ₗ ρ.asAlgebraHom e) by
    rintro _ ⟨⟨_, y, rfl⟩, rfl⟩
    exact h_span (mem_top (x := y))
  rw [← iSup_iInf_eigenspace_heckeOperatorAtChosenLevel_eq_top O.chosenPlace l O.W]
  refine iSup_le fun b y hy ↦ ?_
  rw [Submodule.mem_comap, LinearMap.comp_apply]
  refine subset_span ⟨?_, ⟨fun w i ↦ b (w, i), ?_⟩⟩
  · refine ⟨O.thetaLiftAtPrincipalLevel h_fit y, ?_⟩
    exact ((O.thetaLiftAtPrincipalLevel h_fit).map_asAlgebraHom_apply_of_intertwines
      ρ O.formAction (fun g z ↦ O.thetaLift_formRep h_fit _
        (reduceFamily_liftResidue (w := O.chosenPlace) g) z.val) e y).symm
  · let _ : IsConjApart O.chosenPlace := O.isConjApart_chosenPlace
    have hz := levelRep_bot_apply_mem_iInf_eigenspace_heckeOperatorAtChosenLevel
      O.chosenPlace l O.W hy e
    apply O.hasLiftHeckePolynomial_thetaLift h_fit
    intro w hw h_off
    have h_sub : Set.range O.chosenPlace ⊆ O.places := fun _ ⟨i, hi⟩ ↦ ⟨.inl i, hi⟩
    have h_chosen : w ∉ (Set.range O.chosenPlace).conjClosure :=
      fun h ↦ h_off (h.imp (fun hw ↦ h_sub hw) (fun hw ↦ h_sub hw))
    exact hasHeckePolynomial_of_mem_iInf_eigenspace_heckeOperatorAtChosenLevel O.chosenPlace l O.W
      hz ⟨hw, h_chosen⟩

end GoodTwists.Selmer
