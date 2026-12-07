module

public import AutomorphicTheory.AutomorphicForm.Adelic.AutomorphicForms.AutomorphicAsAlgebraic
public import AutomorphicTheory.AutomorphicForm.General.ShortForms
public import Representations.UnitaryGroups.Adelic.Reduction.FirstMinimumShortBases

/-!
# Short forms in an analytic level space

The algebraic form equivalence transports the spanning result for short algebraic
forms to the corresponding analytic level space.

## Relation to the literature

Source: undetermined.
-/

open AutomorphicForm DiscreteSeries NumberField NumberFields SchurModule ThetaFunction

@[expose] public section


noncomputable section

namespace UnitaryGroups.Space

/-- On a standard unitary space with free level, the analytic forms whose algebraic
forms have integral values and bounded conjugate squared Weyl norms span the level
space. The bounds are those of the short bases on the free level. -/
lemma span_isIntegralAndWeylNormSqLe_levelSpace
    {E n : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n] [Nonempty n]
    {κ : InfinitePlace E → ℕ → ℕ} {e : InfinitePlace E → ℤ}
    {l : InfinitePlace E → n → ℤ} {s : n → ℤˣ}
    (V : Space E n s) [V.IsStd] (h : IsHCParam (n := n) κ e l)
    {K : Subgroup (Gf E n)} [IsLevel K]
    (h_free : ∀ g : Gf E n, classAut stdRatPoints K g = ⊥)
    {N M : ℕ} [NeZero N] (hN : ↑N ∈ differentIdeal ℤ (𝓞 E))
    (hM : Fintype.card n * Fintype.card (InfinitePlace E) +
      boxes κ (Fintype.card n) ≤ M)
    {B : ℝ} (hB : (shortBasisConst E n N : ℝ) ^ (6 * M) ≤ B) :
    Submodule.span ℂ {y : levelSpace (V.formRep (FormKernel.ofWeight (s := s) κ e h)) K |
      IsIntegralAndWeylNormSqLe B ((V.algFormEquiv h K).symm y).1} = ⊤ := by
  let equiv := V.algFormEquiv h K
  have h_alg := AutomorphicForm.span_isShort_eq_top (κ := κ) (e := e) h_free hN hM hB
  rw [← equiv.range, equiv.range_eq_map, ← h_alg, Submodule.map_span, LinearEquiv.coe_coe,
    equiv.image_eq_preimage_symm]
  simp only [Set.preimage_ofPred_eq, equiv]

end UnitaryGroups.Space

end
