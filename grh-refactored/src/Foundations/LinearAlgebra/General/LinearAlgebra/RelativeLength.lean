module

public import Mathlib.RingTheory.Length

/-! # Relative length of submodules -/

@[expose] public section

noncomputable section

namespace NumberFields

open Module Submodule LinearMap

variable {A : Type*} [Ring A]
  {M M' : Type*} [AddCommGroup M] [Module A M] [AddCommGroup M'] [Module A M']
  (S T : Submodule A M) (f : M →ₗ[A] M')

/-- The length of S/(S ∩ T) as an A-module, for submodules S, T of M. -/
def relLength : ℕ∞ := length A (S ⧸ T.submoduleOf S)

lemma relLength_ker : relLength S f.ker = length A (S.map f) := by
  rw [← f.range_domRestrict S]
  exact (f.domRestrict S).quotKerEquivRange.length_eq

lemma relLength_eq_length_map_mkQ : relLength S T = length A (S.map T.mkQ) := by
  simp [← relLength_ker]

end NumberFields

end
