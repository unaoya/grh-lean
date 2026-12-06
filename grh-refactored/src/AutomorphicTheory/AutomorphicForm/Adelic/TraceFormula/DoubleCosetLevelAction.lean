module

public import AutomorphicTheory.AutomorphicForm.Adelic.TraceFormula.LevelAlgebra
public import AutomorphicTheory.AutomorphicForm.Adelic.TraceFormula.LineStabiliser

/-!
# Double coset sums acting on fixed vectors

The sum of representatives of the right cosets in a double coset preserves the
vectors fixed by a compact open subgroup.

## Relation to the literature

Source: undetermined. The proof uses the level-preserving action of a Hecke function.
-/

open NumberFields

@[expose] public section


namespace AutomorphicForm

/-- The sum of representatives of a double coset of a compact open subgroup keeps
that subgroup's fixed vectors in every representation. -/
lemma doubleCosetSum_mem_universalLevelAlgebra
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (K : Subgroup G) (hK_compact : IsCompact (K : Set G))
    (hK_open : IsOpen (K : Set G)) (g : G) :
    doubleCosetSum K g ∈ universalLevelAlgebra K := by
  let : CompactSpace K := isCompact_iff_compactSpace.1 hK_compact
  have h := isHeckeFunction_doubleCoset (A := ℂ) (K := K) hK_open g
  refine mem_universalLevelAlgebra.2 fun M _ _ ρ ↦ mem_levelAlgebra.2 fun y hy ↦ ?_
  rw [asAlgebraHom_doubleCosetSum h.1]
  exact h.heckeFun_mem hy

end AutomorphicForm
