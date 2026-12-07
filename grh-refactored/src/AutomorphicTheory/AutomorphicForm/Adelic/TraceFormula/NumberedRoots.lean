module

public import NumberTheory.NumberFields.General.NumberTheory.CMBase

/-! # A finite indexing of the roots of a characteristic polynomial -/

open MatrixAlgebra NumberFields

namespace AutomorphicForm.Variety
end AutomorphicForm.Variety

@[expose] public section


noncomputable section

namespace AutomorphicForm.Variety
open NumberFields.Variety

open Polynomial Cardinal

variable {E : Type} [Field.{0} E] [CMBase E] {n : Type} [Fintype.{0} n] [DecidableEq n]

omit [Fintype n] [DecidableEq n] in
/-- A finite type embeds in ℂ. -/
lemma nonempty_embedding_complex [Finite n] : Nonempty (n ↪ ℂ) :=
  (Cardinal.le_def n ℂ).mp (mk_le_aleph0.trans (aleph0_le_mk ℂ))

/-- A chosen injection `n ↪ ℂ` that lists the roots of `t(P)` when these, counted with
multiplicity, are `|n|` distinct numbers (`roots_map_eq_map_numberedRoots`). Otherwise it is an
arbitrary injection. -/
def numberedRoots (t : E →+* ℂ) (P : E[X]) : n ↪ ℂ :=
  have : Nonempty (n ↪ ℂ) := nonempty_embedding_complex
  Classical.epsilon fun r : n ↪ ℂ ↦ (P.map t).roots = Finset.univ.val.map r

omit [CMBase E] [DecidableEq n] in
/-- If some injection `n ↪ ℂ` lists the roots of `t(P)`, then `numberedRoots t P` does. -/
lemma roots_map_eq_map_numberedRoots {t : E →+* ℂ} {P : E[X]}
    (h_exists : ∃ r : n ↪ ℂ, (P.map t).roots = Finset.univ.val.map r) :
    (P.map t).roots = Finset.univ.val.map (numberedRoots t P : n ↪ ℂ) :=
  Classical.epsilon_spec h_exists

end AutomorphicForm.Variety

end
