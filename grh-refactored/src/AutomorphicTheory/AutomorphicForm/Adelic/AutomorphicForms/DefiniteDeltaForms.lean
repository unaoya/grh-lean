module

public import AutomorphicTheory.AutomorphicForm.Adelic.AutomorphicForms.AutomorphicAsAlgebraic
public import AutomorphicTheory.AutomorphicForm.Adelic.AutomorphicForms.HeckeEigenforms

/-!
# Delta forms on standard definite spaces

The delta algebraic form at a finite point and a vector gives an automorphic form
by the standard algebraic equivalence. Applying that equivalence recovers the
algebraic delta form with its prescribed level.

## Relation to the literature
Source: known.
-/

open AutomorphicForm DiscreteSeries NumberField NumberFields SchurModule

@[expose] public section


namespace UnitaryGroups.Space

variable {E n : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n]
  {κ : InfinitePlace E → ℕ → ℕ} {e : InfinitePlace E → ℤ}
  {l : InfinitePlace E → n → ℤ} {s : n → ℤˣ}

/-- The automorphic form associated with the delta form constructed from `x` and the vector `v`
and trivial character on the level `K`. -/
noncomputable def automorphicDeltaForm (V : Space E n s) [hV : V.IsStd]
    (h : IsHCParam (n := n) κ e l) (K : Subgroup (Gf E n))
    [HasFiniteType (stdEmbFin (E := E) (n := n)).range K]
    (x : Gf E n) (v : WeylIndex n κ → ℂ) : V.Form (FormKernel.ofWeight (s := s) κ e h) :=
  (V.toAlgForm h).symm
    (AutomorphicForm.deltaForm (K := K) stdEmbFin ((stdSpace E n).weightRep κ e) 1 x v).val

/-- The algebraic form of the automorphic delta form is the delta form on the
specified class. -/
lemma toAlgForm_automorphicDeltaForm (V : Space E n s) [hV : V.IsStd]
    (h : IsHCParam (n := n) κ e l) (K : Subgroup (Gf E n))
    [HasFiniteType (stdEmbFin (E := E) (n := n)).range K]
    (x : Gf E n) (v : WeylIndex n κ → ℂ) :
    V.toAlgForm h (V.automorphicDeltaForm h K x v) =
      (AutomorphicForm.deltaForm (K := K) stdEmbFin ((stdSpace E n).weightRep κ e) 1 x v).val :=
  (V.toAlgForm h).apply_symm_apply _

end UnitaryGroups.Space
