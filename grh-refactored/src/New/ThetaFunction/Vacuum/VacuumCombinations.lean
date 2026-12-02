module

public import New.ThetaFunction.Vacuum.IntegralVacuum

/-! # Bounded combinations of vacuum translates -/

@[expose] public section

namespace New

open Finset Space

variable (P : Parameters) {s : ℕ}

/-- `P.IsVacuumCombination V B f` says that `f = ∑ r x • V.finHeisenbergOp x (intVacuum V)` is a
finite combination of Heisenberg translates of the integral vacuum by finite adelic vectors `x`,
with `∑ ‖σ (r x)‖ ≤ B` for every field automorphism `σ` of `ℂ`. The operator
`V.finHeisenbergOp x` is `V.ϱ (finVec x)` times the root of unity `stdLattice.semichar x`. -/
def Parameters.IsVacuumCombination {n : Type*} [Fintype n] [DecidableEq n] {ε : n → ℤˣ}
    (V : Space (P.E s) n ε) (B : ℝ) (f : 𝒮 V) : Prop :=
  ∃ r : (n → 𝔸f (P.E s)) →₀ ℂ, (∀ σ : ℂ ≃+* ℂ, ∑ x ∈ r.support, ‖σ (r x)‖ ≤ B) ∧
    f = ∑ x ∈ r.support, r x • V.finHeisenbergOp x (intVacuum V)

/-- A single Heisenberg translate `V.finHeisenbergOp x (intVacuum V)` of the integral vacuum is a
vacuum combination with coefficient bound `1`. -/
lemma Parameters.isVacuumCombination_finHeisenbergOp {n : Type*} [Fintype n] [DecidableEq n]
    {ε : n → ℤˣ} (V : Space (P.E s) n ε) (x : n → 𝔸f (P.E s)) :
    P.IsVacuumCombination V 1 (V.finHeisenbergOp x (intVacuum V)) :=
  ⟨.single x 1, by simp, by simp⟩

end New
