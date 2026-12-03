module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Trace

/-!
# Trace on a subspace stable under an eigenspace projection
-/

@[expose] public section

namespace MatrixAlgebra

open Module Submodule LinearMap

/-- If the eigenspaces span the ambient space, the trace on a stable subspace of the projection
onto one eigenspace is the dimension of their intersection. -/
theorem trace_restrict_eq_finrank_inf_of_eigenspaceProjection
    {I W : Type*} [DecidableEq I] [AddCommGroup W] [Module ℂ W] [Module.Finite ℂ W]
    (eigenspace : I → Submodule ℂ W) (h_span : ⨆ i, eigenspace i = ⊤)
    (S : Submodule ℂ W) (T : End ℂ W)
    (h_stable : ∀ x ∈ S, T x ∈ S) (q : I)
    (h_proj : ∀ i, ∀ x ∈ eigenspace i, T x = if i = q then x else 0) :
    trace ℂ S (T.restrict h_stable) = finrank ℂ (S ⊓ eigenspace q : Submodule ℂ W) := by
  have h_le : ⨆ i, eigenspace i ≤ (eigenspace q).comap T := by
    refine iSup_le fun i y hy ↦ ?_
    rw [mem_comap, h_proj i y hy]
    split_ifs with hi
    · exact hi ▸ hy
    · exact zero_mem _
  have h_restrict : IsProj ((S ⊓ eigenspace q).comap S.subtype) (T.restrict h_stable) := by
    refine ⟨fun y ↦ mem_inf.2 ⟨(T.restrict h_stable y).prop, h_le (h_span.ge mem_top)⟩,
      fun y ⟨_, hy⟩ ↦ Subtype.ext ?_⟩
    exact (h_proj q y hy).trans (ite_eq_left rfl)
  rw [h_restrict.trace, (comapSubtypeEquivOfLe inf_le_left).finrank_eq]

end MatrixAlgebra

end
