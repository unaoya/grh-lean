module

public import AutomorphicTheory.AutomorphicForm.Adelic.TraceFormula.PoincareRestrictionEstimate

/-!
# A kernel bound for deep-level restriction
-/

open AutomorphicForm DiscreteSeries Matrix MatrixAlgebra UnitaryGroups

@[expose] public section



open Rows

open U Norms.L2Operator

section DeepLevelTest

variable {n : Type} [Fintype n] [DecidableEq n] [Nonempty n]
  {s : n → ℤˣ} {A : ℕ} {β : ℝ}

/-- Let the parameter `l` have large gaps for `4 * A` (`HasLargeGap`), let `16 ≤ β` and
`‖ω‖ ^ 2 ≤ β`. Then the norm of the kernel `dsKernel l r`, times
`(2 (‖inl s 1 r * ω‖ ‖ω‖)²) ^ A * 16 ^ A`, is at most
`l.formalDegree * (2 / ‖r‖) ^ (2 A) * (2 β) ^ (3 A)`. Here `inl s 1 r = diag(r, 1)`. -/
lemma Exchange.norm_dsKernel_mul_pow_le {l : HCParam s} (h_gap : l.HasLargeGap (4 * A))
    (hβ : 16 ≤ β) {ω : USign (s ⊕ᵥ (1 : Unit → ℤˣ))}
    (hω : ‖(ω : Matrix (n ⊕ Unit) (n ⊕ Unit) ℂ)‖ ^ 2 ≤ β) (r : USign s) :
    ‖dsKernel l r‖ *
      ((2 * (‖((inl s 1 r * ω : USign (s ⊕ᵥ 1)) : Matrix (n ⊕ Unit) (n ⊕ Unit) ℂ)‖ *
        ‖(ω : Matrix (n ⊕ Unit) (n ⊕ Unit) ℂ)‖) ^ 2) ^ A * 16 ^ A) ≤
      l.formalDegree * (2 / ‖(r : Matrix n n ℂ)‖) ^ (2 * A) * (2 * β) ^ (3 * A) :=
  AutomorphicForm.norm_dsKernel_mul_pow_le h_gap hβ hω r

end DeepLevelTest
