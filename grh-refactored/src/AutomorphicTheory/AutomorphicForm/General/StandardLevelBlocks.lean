module

public import Representations.UnitaryGroups.Adelic.UnitaryArithmetic.CongruenceLevels

/-! # Block sums in the standard level and their reduction -/

open Analysis ClassField Existence MatrixAlgebra NumberFields UnitaryGroups

namespace AutomorphicForm.Rows
end AutomorphicForm.Rows

@[expose] public section


namespace AutomorphicForm.Rows
open MatrixAlgebra.Rows

open Matrix NumberField

variable {E n N m : Type} [Field E] [NumberField E] [IsCMField E]
  [Fintype n] [DecidableEq n] [Fintype N] [Fintype m]

/-- Integrality of the two blocks is preserved by their block sum. -/
lemma block_mem_stdLevel [DecidableEq m] [DecidableEq N] (ε : N ⊕ m ≃ n)
    (k : stdLevel E N) (l : stdLevel E m) : U.block ε (k.val, l.val) ∈ stdLevel E n := by
  apply mem_stdLevel.2
  simp [mem_stdLevel.1, reindex_equiv ε]

/-- Reduction acts on the blocks separately. -/
lemma map_stdLevel_block [DecidableEq m] [DecidableEq N] {R : Type*} [CommRing R] (f : Ô E →+* R)
    (ε : N ⊕ m ≃ n) (k : stdLevel E N) (l : stdLevel E m) :
    stdLevel.map (S := R) n f ⟨U.block ε (k, l), block_mem_stdLevel ε k l⟩ =
      reindexGL ε (blockGL (stdLevel.map N f k, stdLevel.map m f l)) := by
  simp [Units.ext_iff, ← ext_iff, reindex_equiv ε, ← ZeroMemClass.zero_def]

end AutomorphicForm.Rows
