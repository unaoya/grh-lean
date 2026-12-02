module

public import Lib.Adelic.AutomorphicForms.PAdicGauge
public import New.Setting.Parameters.FieldsAndPlaces

/-! # Weights of diagonal matrices on Weyl indices -/

@[expose] public section

open New Matrix Fintype

variable {P : Parameters} {s : ℕ} {n : Type} [Fintype n] [DecidableEq n]
  {κ : NumberField.InfinitePlace (P.E s) → ℕ → ℕ}

/-- The weight of the row `i` for diagonal matrices `u τ` over `ℂ_[p]` and exponents `e τ`: the
product over the places `τ` of `‖det (diagonal (u τ))‖ ^ e τ` and of the `‖u τ b‖` over the boxes of
the filling `i τ`, where `b` is the index in the box. -/
noncomputable def New.diagonalWeight {p : ℕ} [Fact p.Prime]
    (e : NumberField.InfinitePlace (P.E s) → ℤ)
    (u : NumberField.InfinitePlace (P.E s) → n → ℂ_[p]) (i : WeylIndex n κ) : ℝ :=
  ∏ τ : NumberField.InfinitePlace (P.E s),
    (∏ b : n, ‖u τ b‖) ^ e τ *
      ∏ h : Fin (card n), ∏ j : Fin (κ τ h), ∏ t : Fin h, ‖u τ ((i τ).val h j t)‖

lemma New.diagonalWeight_nonneg {p : ℕ} [Fact p.Prime]
    (e : NumberField.InfinitePlace (P.E s) → ℤ)
    (u : NumberField.InfinitePlace (P.E s) → n → ℂ_[p]) (i : WeylIndex n κ) :
    0 ≤ diagonalWeight e u i := by
  unfold diagonalWeight
  positivity

lemma New.diagonalWeight_one {p : ℕ} [Fact p.Prime]
    (e : NumberField.InfinitePlace (P.E s) → ℤ) (i : WeylIndex n κ) :
    diagonalWeight e (1 : NumberField.InfinitePlace (P.E s) → n → ℂ_[p]) i = 1 := by
  simp [diagonalWeight]
