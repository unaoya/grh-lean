module

public import Representations.SchurModule.General.LinearAlgebra.SchurModule.GramMatrix
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Bounds for Weyl frames

## Relation to the literature

Source: undetermined.
-/

open Finset FormalSeries Real

@[expose] public section


namespace SchurModule

/-- If the ranks are at most `t` and at every height there are at most `g` columns,
the total number of boxes is at most `card Φ * t * t * g`. -/
lemma sum_mul_columns_le_of_rank_and_columns_le
    {Φ : Type} [Fintype Φ] {n : Φ → Type} [∀ τ : Φ, Fintype (n τ)]
    {κ : Φ → ℕ → ℕ} {t g : ℕ} (h_rank : ∀ τ : Φ, rankAt n τ ≤ t)
    (h_columns : ∀ (τ : Φ) (h : ℕ), κ τ h ≤ g) :
    ∑ τ : Φ, ∑ h ∈ range (rankAt n τ), h * κ τ h ≤ Fintype.card Φ * (t * (t * g)) := by
  have h_term (τ : Φ) (h : ℕ) (hh : h ∈ range (rankAt n τ)) : h * κ τ h ≤ t * g :=
    Nat.mul_le_mul ((mem_range_le hh).trans (h_rank τ)) (h_columns τ h)
  calc
    _ ≤ ∑ τ : Φ, rankAt n τ * (t * g) :=
      sum_le_sum fun τ _ ↦ by simpa using sum_le_card_nsmul _ _ _ (h_term τ)
    _ ≤ ∑ _τ : Φ, t * (t * g) :=
      sum_le_sum fun τ _ ↦ Nat.mul_le_mul_right _ (h_rank τ)
    _ = _ := by simp

/-- If the ranks are at most `t ≥ 1` and the diagrams have at most `L` boxes in total, the product
of the number of column fillings and the squared hook number is at most `exp (L t + 6 L²)`. -/
lemma card_columnFilling_mul_hookNumber_sq_le_exp
    {Φ : Type} [Fintype Φ] {n : Φ → Type} [∀ τ : Φ, Fintype (n τ)]
    {κ : Φ → ℕ → ℕ} {t L : ℕ} (ht : 1 ≤ t) (h_rank : ∀ τ : Φ, rankAt n τ ≤ t)
    (h_degree : ∑ τ : Φ, ∑ h ∈ range (rankAt n τ), h * κ τ h ≤ L) :
    (Nat.card (ColumnFilling n κ) : ℝ) * (hookNumber κ (rankAt n) : ℝ) ^ 2 ≤
      exp ((L : ℝ) * t + 6 * (L * L)) := by
  have h_hook : hookNumber κ (rankAt n) ≤ ((L : ℤ) ^ L) ^ 3 := hookNumber_le h_degree
  have h_hook_exp : (hookNumber κ (rankAt n) : ℝ) ≤ exp (3 * (L * L)) := calc
    _ ≤ ((L : ℝ) ^ L) ^ 3 := mod_cast h_hook
    _ ≤ _ := by
      refine le_exp_of_log_le ?_
      grw [log_pow, log_pow, log_le_self (Nat.cast_nonneg L), Nat.cast_ofNat]
  have h_card : Nat.card (ColumnFilling n κ) ≤ t ^ L := GL.card_columnFilling_le ht h_rank h_degree
  have h_card_exp : (Nat.card (ColumnFilling n κ) : ℝ) ≤ exp ((L : ℝ) * t) := by
    grw [h_card]
    refine le_exp_of_log_le ?_
    grw [Nat.cast_pow, log_pow, log_le_self (Nat.cast_nonneg t)]
  have h_hook_pos : (0 : ℝ) < hookNumber κ (rankAt n) := Int.cast_pos.2 hookNumber_pos
  calc
    _ ≤ exp ((L : ℝ) * t) * exp (3 * (L * L)) ^ 2 := by gcongr
    _ = _ := by
      rw [← exp_nat_mul, ← exp_add]
      congr 1
      ring

/-- Bound the size of a frame of tuples from separate bounds on the number of components and on
the column fillings weighted by the squared hook number. -/
lemma card_mul_card_prod_mul_hookNumber_sq_le_exp
    {Φ I : Type} [Fintype Φ] [DecidableEq Φ] [Fintype I] {n : Φ → Type} [∀ τ : Φ, Fintype (n τ)]
    {κ : Φ → ℕ → ℕ} {a : ℕ} {x y : ℝ} (ha : 1 ≤ a)
    (h_classes : ((Fintype.card I : ℝ) * a) ^ 2 ≤ exp x)
    (h_fillings : (Nat.card (ColumnFilling n κ) : ℝ) * (hookNumber κ (rankAt n) : ℝ) ^ 2 ≤ exp y) :
    (Fintype.card I : ℝ) *
      ((Fintype.card (I × ColumnFilling n κ) : ℝ) * (a * (hookNumber κ (rankAt n) : ℝ) ^ 2)) ^ 2 ≤
        exp (x / 2 + x + 2 * y) := by
  let N : ℝ := Fintype.card I
  have h_root : N * a ≤ exp (x / 2) := by
    refine le_of_sq_le_sq ?_ (exp_pos _).le
    rwa [← exp_nat_mul, Nat.cast_two, mul_div_cancel₀ _ two_ne_zero]
  have h_card : N ≤ exp (x / 2) :=
    (le_mul_of_one_le_right (Nat.cast_nonneg _) (Nat.one_le_cast.2 ha)).trans h_root
  calc
    _ = N * (N * a) ^ 2 *
        ((Nat.card (ColumnFilling n κ) : ℝ) * (hookNumber κ (rankAt n) : ℝ) ^ 2) ^ 2 := by
      rw [Fintype.card_prod, Nat.card_eq_fintype_card, Nat.cast_mul]
      dsimp [N]
      ring
    _ ≤ exp (x / 2) * exp x * exp y ^ 2 := by grw [h_classes, h_card, h_fillings]
    _ = _ := by simp [← exp_nat_mul, ← exp_add]

end SchurModule
