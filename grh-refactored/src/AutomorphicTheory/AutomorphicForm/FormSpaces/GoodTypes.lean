module

public import Foundations.LinearAlgebra.General.NumberTheory.FiniteFieldCharacters
public import NumberTheory.NumberFields.Adelic.FiniteAdeles.FiniteAdeleCompletions
public import Representations.FiniteGL.Labels

/-! # Finite general linear groups and products of character idempotents -/

open MatrixAlgebra NumberField NumberFields

@[expose] public section


noncomputable section

namespace FiniteGL

open Finset

/-- The tensor product of the group algebra elements annihilates the sum of
label idempotents when one component is a hyperplane sum and all labels there
exclude the character's name as a root. -/
theorem piTensorElem_mul_sum_tupleIdem_eq_zero_of_hyperplaneSum
    {I n : Type} [Fintype I] [DecidableEq I] [Fintype n] [DecidableEq n]
    {k : I → Type} [∀ v : I, Field (k v)] [∀ v : I, Finite (k v)]
    {x : ∀ v : I, MonoidAlgebra ℂ (GL n (k v))}
    (S : Finset ((v : I) → Polynomial (k v))) (v : I) {M : ℕ}
    {χ : MulChar (k v) ℂ} {l : n → k v} (hχ : χ ^ M = 1) (hl : l ≠ 0)
    (hx : x v = hyperplaneSum χ l)
    (h_allowed : ∀ c ∈ S, IsAllowedPolynomial M (Fintype.card n) (c v)) :
    piTensorElem x * (∑ c ∈ S, tupleIdem n c) = 0 := by
  rw [mul_sum]
  refine sum_eq_zero fun c hc ↦ ?_
  rw [tupleIdem]
  refine piTensorElem_mul_eq_zero v ?_
  rw [hx]
  exact hyperplaneSum_mul_labelIdem ((h_allowed c hc).not_isRoot (charName_pow_eq_one hχ)) hl

end FiniteGL

namespace Fintype

open scoped Classical in
/-- Membership in a dependent product of finite sets can be checked one block
at a time after uncurrying the entries. -/
lemma mem_piFinset_map_piCurry_symm
    {I : Type*} [Fintype I] [DecidableEq I] {J : I → Type*} {A : (i : I) → J i → Type*}
    (sets : ∀ i, Finset (∀ j, A i j)) {c : ∀ x : Sigma J, A x.1 x.2} :
    c ∈ (piFinset sets).map (Equiv.piCurry A).symm.toEmbedding ↔
      ∀ i, (fun j ↦ c ⟨i, j⟩) ∈ sets i := by
  rw [Finset.mem_map_equiv, mem_piFinset]
  rfl

end Fintype

namespace AutomorphicForm

/-- The product of general linear groups over the residue fields at the specified
finite places. -/
abbrev residueLinearGroup {E I : Type*} [Field E] [NumberField E]
    (n : Type*) [Fintype n] [DecidableEq n] (w : I → FinPlace E) : Type _ :=
  ∀ i : I, GL n (ResField (w i))

end AutomorphicForm

end
