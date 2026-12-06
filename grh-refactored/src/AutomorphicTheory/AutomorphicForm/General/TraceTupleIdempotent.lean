module

public import AutomorphicTheory.AutomorphicForm.Adelic.TraceFormula.CuspidalComparison
public import AutomorphicTheory.AutomorphicForm.Adelic.TraceFormula.CuspidalType
public import Mathlib.LinearAlgebra.PID

/-!
# Trace comparison for a lifted tuple idempotent
-/

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields SchurModule ThetaFunction UnitaryGroups Weil

@[expose] public section


open FiniteGL

noncomputable section

namespace AutomorphicForm

open NumberField LinearMap MonoidAlgebra Module

/-- If `e` is idempotent and `T` preserves its range, the trace of `T` on that range is the
trace of `T * e` on the whole space. -/
theorem trace_restrict_range_eq_trace_mul_of_isIdempotentElem {𝕜 U : Type*} [Field 𝕜]
    [AddCommGroup U] [Module 𝕜 U] [Module.Finite 𝕜 U] {e : End 𝕜 U}
    (he : IsIdempotentElem e) (T : End 𝕜 U) (hT : ∀ y ∈ e.range, T y ∈ e.range) :
    trace 𝕜 e.range (T.restrict hT) = trace 𝕜 U (T * e) := by
  have h_maps (y : U) : (T * e) y ∈ e.range := hT (e y) (mem_range_self e y)
  have h_restrict : T.restrict hT = (T * e).restrict fun y _ ↦ h_maps y := by
    ext y : 2
    simp [End.mul_apply, he.mem_range_iff.mp y.prop]
  rw [h_restrict, trace_restrict_eq_of_forall_mem _ _ h_maps]

variable {E n : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n]

/-- For an irreducible label at one chosen place, the product with the lifted tuple idempotent
has the same trace at the two signatures. -/
theorem trace_eq_of_mul_lift_tupleIdem [HasPrimitiveRoot5040 E] {I : Type} [Fintype I] [DecidableEq I]
    {w : I → FinPlace E} [IsConjApart w]
    (h_even : Even (Core.numInfPlaces E)) (h_rank : 2 ≤ Fintype.card n)
    {s t : n → ℤˣ} (V : Space E n s) (V' : Space E n t) {l : InfinitePlace E → n → ℤ}
    (h_gap : ∀ v, (toHCParam s (l v)).HasLargeGap (10 * Fintype.card n ^ 5))
    (h_gap' : ∀ v, (toHCParam t (l v)).HasLargeGap (10 * Fintype.card n ^ 5))
    (a : ℂ[Gf E n]) {c : ∀ i, Polynomial (ResField (w i))} {x : I}
    (h_label : IsLabel (Fintype.card n) (c x)) (h_irr : Irreducible (c x)) :
    let K := levelOf w (⊥ : Subgroup (∀ i, GL n (ResField (w i))))
    let f := a * mapDomain (fun g : ∀ i, GL n (ResField (w i)) ↦ (liftResidue g).val) (tupleIdem n c)
    f ∈ universalLevelAlgebra K →
    ∀ {T : End ℂ (levelSpace (V.formRep (FormKernel.ofHC l s)) K)}
      {T' : End ℂ (levelSpace (V'.formRep (FormKernel.ofHC l t)) K)},
      (∀ y : levelSpace (V.formRep (FormKernel.ofHC l s)) K,
        (T y).val = (V.formRep (FormKernel.ofHC l s)).asAlgebraHom f y.val) →
      (∀ y : levelSpace (V'.formRep (FormKernel.ofHC l t)) K,
        (T' y).val = (V'.formRep (FormKernel.ofHC l t)).asAlgebraHom f y.val) →
      trace ℂ _ T = trace ℂ _ T' := by
  intro K f h_mem T T' hT hT'
  let : Nonempty n := Fintype.card_pos_iff.mp (zero_lt_two.trans_le h_rank)
  let : IsLevel K := by
    change IsLevel (levelOf w (⊥ : Subgroup (∀ i, GL n (ResField (w i)))))
    infer_instance
  have hw : (w x).IsSplit := IsConjApart.star_ne (w := w) x x
  have h_cusp : IsCuspidalAt hw
      (convIndicator (IsLevel.isOpen (K := K)) (IsLevel.isCompact (K := K)) f) :=
    isCuspidalAt_convIndicator_tupleIdem (w := w) (c := c) (x := x) h_label h_irr a
  exact trace_eq_of_isCuspidalAt (l := l) (K := K) (a := f) (w := w x) (T := T) (T' := T')
    h_even h_rank V V' h_gap h_gap' h_mem hw h_cusp hT hT'

end AutomorphicForm

end
