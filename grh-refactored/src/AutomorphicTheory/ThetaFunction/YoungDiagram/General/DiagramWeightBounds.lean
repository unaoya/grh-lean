module

public import Representations.SchurModule.YoungDiagram.General.ColumnCounts

/-! # Bounds on the weights of columns and boxes -/

open Analysis ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields SchurModule ThetaFunction UnitaryGroups Weil

@[expose] public section

open Finset

/-- The term of the deduction, in units of `v(π)`, for a place `σ`, a partner `σ'` and an exponent
`e`, when `κ σ h` is the number of columns of height `h` at `σ`, counted only for `h < n'`, and
`ev` is the set of marked places. Let `t σ` be the number of columns of height one (`0` if `σ` is
marked), `r σ` the number of columns of height other than one, and `B σ` the sum of their heights,
that is, their number of boxes. The term is the real number
`min (t σ / p ^ e) (r σ' + t σ') + r σ / p ^ e + min (B σ / p ^ e) (B σ')`.
The former name `deductionTerm` referred to the term's role in the total valuation deduction. -/
noncomputable def ThetaFunction.columnBoxOverlapBound {Φ : Type*} [DecidableEq Φ] (p : ℕ) (κ : Φ → ℕ → ℕ) (n' : ℕ)
    (ev : Finset Φ) (σ σ' : Φ) (e : ℕ) : ℝ :=
  let t (σ : Φ) : ℕ := SchurModule.heightOneColumns (SchurModule.eraseHeightOne κ ev) n' σ
  let r (σ : Φ) : ℕ := SchurModule.lowColumnCount κ n' σ
  let B (σ : Φ) : ℕ := SchurModule.lowBoxCount κ n' σ
  min (t σ / p ^ e : ℝ) (r σ' + t σ') + r σ / p ^ e + min (B σ / p ^ e : ℝ) (B σ')

namespace ThetaFunction

open Finset Real Nat

variable {Φ : Type} [Fintype Φ] [DecidableEq Φ]

/-- The columns of height one lie at `A`. The lower and upper weights are `a / x₁` and `a`.
The low columns and low boxes approximate `W` and `k W`, with allowance `ε`. -/
def DiagramWeightBounds (κ : Φ → ℕ → ℕ) (W : Φ → ℕ) (A : Finset Φ)
    (N k a : ℕ) (x₁ ε : ℝ) : Prop :=
  (∀ τ, heightOneColumns κ N τ = if τ ∈ A then a else 0) ∧
  (∀ τ, a / x₁ ≤ (W τ : ℝ) ∧ (W τ : ℝ) ≤ a) ∧
  (∀ τ, (lowColumnCount κ N τ : ℝ) ≤ W τ + ε) ∧
  (∀ τ, (k * W τ : ℝ) ≤ lowBoxCount κ N τ ∧
    (lowBoxCount κ N τ : ℝ) ≤ k * W τ + ε)

end ThetaFunction
