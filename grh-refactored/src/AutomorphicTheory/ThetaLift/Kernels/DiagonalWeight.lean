module

public import AutomorphicTheory.AutomorphicForm.Adelic.AutomorphicForms.PAdicGauge
public import NumberTheory.CyclotomicTower.Setting.Parameters.FieldsAndPlaces

/-! # Weights of diagonal matrices on Weyl indices -/

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields SchurModule ThetaFunction UnitaryGroups Weil

@[expose] public section


open Exchange

open Matrix Fintype

variable {P : Parameters} {s : ℕ} {n : Type} [Fintype n] [DecidableEq n]
  {κ : NumberField.InfinitePlace (P.E s) → ℕ → ℕ}

/-- The weight of the row `i` for diagonal matrices `u τ` over `ℂ_[p]` and exponents `e τ`: the
product over the places `τ` of `‖det (diagonal (u τ))‖ ^ e τ` and of the `‖u τ b‖` over the boxes of
the filling `i τ`, where `b` is the index in the box. -/
noncomputable def ThetaLift.diagonalWeight {p : ℕ} [Fact p.Prime]
    (e : NumberField.InfinitePlace (P.E s) → ℤ)
    (u : NumberField.InfinitePlace (P.E s) → n → ℂ_[p]) (i : WeylIndex n κ) : ℝ :=
  ∏ τ : NumberField.InfinitePlace (P.E s),
    (∏ b : n, ‖u τ b‖) ^ e τ *
      ∏ h : Fin (card n), ∏ j : Fin (κ τ h), ∏ t : Fin h, ‖u τ ((i τ).val h j t)‖

omit [DecidableEq n] in
lemma ThetaLift.diagonalWeight_one {p : ℕ} [Fact p.Prime]
    (e : NumberField.InfinitePlace (P.E s) → ℤ) (i : WeylIndex n κ) :
    diagonalWeight e (1 : NumberField.InfinitePlace (P.E s) → n → ℂ_[p]) i = 1 := by
  simp [diagonalWeight]
