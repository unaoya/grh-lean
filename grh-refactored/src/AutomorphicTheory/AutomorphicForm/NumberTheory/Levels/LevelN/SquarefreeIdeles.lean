module

public import NumberTheory.NumberFields.Adelic.FiniteAdeles.FiniteAdeleCompletions
public import NumberTheory.NumberFields.Adelic.FiniteAdeles.FiniteAdeleTopology

/-!
# Split squarefree ideles

A split squarefree idele of level `N` has product with its conjugate equal to `N` and specified local valuations.
-/

open Analysis MatrixAlgebra NumberFields

@[expose] public section


noncomputable section

section LatticeAndTorsionDefs

open Matrix Valued

namespace AutomorphicForm

variable {E : Type*} [Field E] [CMType E]

namespace Seesaw

open scoped Classical in
/-- The element `N` of `E` factors as `π π̄` for the finite idele `π`, which is a uniformiser at the
places of `P` and a unit at all other places, and no place of `P` has its conjugate in `P`. -/
structure IsSplitSquarefree (P : Finset (FinPlace E)) (N : E) (π : (𝔸f E)ˣ) : Prop where
  /-- In the finite adeles `N = π π̄`. -/
  algebraMap_eq_mul_star : algebraMap E (𝔸f E) N = π * star (π : 𝔸f E)
  /-- The idele `π` is a uniformiser at the places of `P` and a unit at the others. -/
  v_apply (w : FinPlace E) : v ((π : 𝔸f E) w) = if w ∈ P then WithZero.exp (-1) else 1
  /-- No place of `P` has its conjugate in `P`. -/
  star_notMem : ∀ w ∈ P, star w ∉ P

end Seesaw

end AutomorphicForm

end LatticeAndTorsionDefs

end
