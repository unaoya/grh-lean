module

public import AutomorphicTheory.ThetaLift.DescentPair.ThetaLift
public import AutomorphicTheory.ThetaLift.DescentPair.LiftPairings

/-!
# Hecke polynomials of a single lift

The Hecke polynomials transfer along a theta lift. An eigensystem decomposition of
the source then shows that the Hecke operator at the lift root kills the image.
-/

open AutomorphicForm ClassField NumberFields UnitaryGroups Weil

@[expose] public section

namespace ThetaLift.DescentPair

variable {E r n : Type} [Field E] [CMType E] [WeilData E]
  [Fintype r] [DecidableEq r] [Fintype n] [DecidableEq n]

/-- If a form on the source has the Hecke polynomials of `p` at the split places off the level,
its theta lift has the lift polynomials of `p`. The former name
`hasLiftHeckePolynomial_singleLift` referred to the lift at principal level. -/
lemma hasLiftHeckePolynomial_thetaLift [Nonempty r] (O : DescentPair E r n)
    {l : NumberField.InfinitePlace E → r → ℤ} (hfit : O.FitsParams l)
    {p : FinPlace E → ℕ → ℂ} {y : O.FormW l}
    (h_eigen : ∀ (w : FinPlace E) (hw : star w ≠ w), w ∉ O.places.conjClosure →
      HasHeckePolynomial (O.W.formRep (FormKernel.ofHC l O.signs)) hw (heckePolyEval r w (p w)) y) :
    O.HasLiftHeckePolynomial (O.thetaLift hfit y) p :=
  fun w hw hw_off ↦ O.hasHeckePolynomial_thetaLift hfit hw hw_off (h_eigen w hw hw_off)

/-- If the source is spanned by subspaces whose lifts have the Hecke polynomials of their
eigensystems, the Hecke polynomial at the lift root kills the whole image. The former name
`heckePolyOnForms_liftHeckeRoot_singleLift_eq_zero` referred to the lift at principal level. -/
lemma heckePolyOnForms_liftHeckeRoot_eq_zero_of_iSup_eq_top
    (O : DescentPair E r n) {V : Type} [AddCommGroup V] [Module ℂ V]
    {w : FinPlace E} (hw : star w ≠ w) (hw_off : w ∉ O.places.conjClosure)
    (lift : V →ₗ[ℂ] O.FormV) (eigen : (FinPlace E × ℕ → ℂ) → Submodule ℂ V)
    (h_top : ⨆ p, eigen p = ⊤)
    (h_poly : ∀ p (y : V), y ∈ eigen p → O.HasLiftHeckePolynomial (lift y) (fun w i ↦ p (w, i)))
    (y : V) :
    O.heckePolyOnForms hw hw_off (O.liftHeckeRoot w) (lift y) = 0 := by
  let comp := O.heckePolyOnForms hw hw_off (O.liftHeckeRoot w) ∘ₗ lift
  have h_eigen (p : FinPlace E × ℕ → ℂ) : eigen p ≤ LinearMap.ker comp :=
    fun x hx ↦ heckePolyOnForms_liftHeckeRoot_eq_zero hw hw_off (h_poly p x hx)
  exact h_top.ge.trans (iSup_le h_eigen) Submodule.mem_top

end ThetaLift.DescentPair
