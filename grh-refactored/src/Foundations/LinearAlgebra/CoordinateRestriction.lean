module

public import Foundations.LinearAlgebra.Base

/-!
# Dimension bounds by coordinate restriction

Injectivity of restriction bounds the dimension of a space of functions.
-/

open MatrixAlgebra

@[expose] public section

namespace MatrixAlgebra

open Finset Module Function

/-- If every nonzero vector of a subspace `S` of functions on `ι` is nonzero at some point of a
finite set `s`, then `dim S ≤ #s`. -/
lemma finrank_le_card_of_forall_exists_ne_zero {K ι : Type*} [Field K]
    {S : Submodule K (ι → K)} {s : Finset ι} (hS : ∀ F ∈ S, F ≠ 0 → ∃ β ∈ s, F β ≠ 0) :
    finrank K S ≤ #s := by
  rw [← Fintype.card_coe, ← finrank_fintype_fun_eq_card K]
  let res : S →ₗ[K] s → K := (LinearMap.funLeft K K ((↑) : s → ι)).domRestrict S
  refine res.finrank_le_finrank_of_injective
    ((injective_iff_map_eq_zero res).2 fun F hF ↦ Subtype.ext ?_)
  by_contra h_ne
  obtain ⟨β, hβ, h_value⟩ := hS F F.property h_ne
  exact h_value (by simpa [res] using congrFun hF ⟨β, hβ⟩)

end MatrixAlgebra

end
