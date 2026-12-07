module

public import AutomorphicTheory.AutomorphicForm.FormSpaces.HeckeEigensystems
public import AutomorphicTheory.ThetaLift.DescentPair.RallisOperator
public import AutomorphicTheory.ThetaLift.SingleLifts.LiftHeckePolynomials

/-!
# Hecke polynomials of principal-level theta lifts
-/

open AutomorphicForm ClassField NumberField NumberFields UnitaryGroups Weil

@[expose] public section

namespace ThetaLift.DescentPair

variable {E r n : Type} [Field E] [CMType E] [Fintype r] [DecidableEq r]
  [Fintype n] [DecidableEq n]

/-- The representation on principal source forms induced by the finite residue groups at the
chosen places. -/
noncomputable abbrev principalSourceRep (O : DescentPair E r n) (l : InfinitePlace E → r → ℤ) :
    Representation ℂ (O.ChosenGL r) (O.PrincipalFormW l) :=
  levelRep (w := O.chosenPlace) (H := ⊥) (O.W.formRep (typeKernel l O.signs)) 1
    (MonoidHom.id (O.ChosenGL r)) (by simp)

/-- A principal source eigenform gives a lift with the corresponding Hecke polynomials
at split places away from the descent pair's level. -/
lemma hasLiftHeckePolynomial_of_mem_principalEigenspace [WeilData E] [Nonempty r]
    (O : DescentPair E r n) {l : InfinitePlace E → r → ℤ} (h_fit : O.FitsParams l)
    {q : FinPlace E × ℕ → ℂ} {y : O.PrincipalFormW l}
    (hy : y ∈ ⨅ x : FinPlace E × ℕ, ((heckeOperatorAtChosenLevel O.chosenPlace l x).val O.W).eigenspace (q x)) :
    O.HasLiftHeckePolynomial (O.thetaLiftAtPrincipalLevel h_fit y) (fun w i ↦ q (w, i)) := by
  apply O.hasLiftHeckePolynomial_thetaLift h_fit
  intro w hw h_off
  have h_sub : Set.range O.chosenPlace ⊆ O.places := fun _ ⟨i, hi⟩ ↦ ⟨.inl i, hi⟩
  have h_chosen : w ∉ (Set.range O.chosenPlace).conjClosure :=
    fun h ↦ h_off (h.imp (fun hw ↦ h_sub hw) (fun hw ↦ h_sub hw))
  exact hasHeckePolynomial_of_mem_iInf_eigenspace_heckeOperatorAtChosenLevel O.chosenPlace l O.W
    hy ⟨hw, h_chosen⟩

end ThetaLift.DescentPair
