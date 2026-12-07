module

public import Foundations.Analysis.General.Analysis.FiniteFourier
public import KeyTheorems.Exchange.Squares.SquareLaw

/-!
# The square law after Fourier transform in a column

The column transform of the old data gives the matched functions to which the
finite square law applies for each row.
-/

open Finset Matrix MatrixAlgebra

@[expose] public section

namespace Exchange

variable {R lo hi W B T J : Type} [CommRing R] [Fintype R]
  [Fintype B] [DecidableEq B] [Fintype T] [DecidableEq T]

/-- At fixed `y`, take the Fourier transform of the function of the line's column. -/
noncomputable abbrev lineColumnFourier (ψ : AddChar R ℂ)
    (Ψ' : Matrix (W ⊕ B) lo R → Matrix B T R → ℂ)
    (v' : Matrix T B R) (y : Matrix (W ⊕ B) lo R) : ℂ :=
  Analysis.Exchange.matrixFourier ψ (Ψ' y) v'

/-- The trace pairing of a row with each column gives the Fourier coefficient. -/
theorem lineColumnFourier_apply (ψ : AddChar R ℂ)
    (Ψ' : Matrix (W ⊕ B) lo R → Matrix B T R → ℂ)
    (v' : Matrix T B R) (y : Matrix (W ⊕ B) lo R) :
    lineColumnFourier ψ Ψ' v' y = ∑ v : Matrix B T R, ψ (v' * v).trace * Ψ' y v := by
  simp only [lineColumnFourier, Analysis.Exchange.matrixFourier, mul_comm]

variable [Fintype lo] [DecidableEq lo] [Fintype hi] [DecidableEq hi]
  [Fintype W] [DecidableEq W]

/-- Apply the square law at each row after taking the Fourier transform over columns. -/
theorem sum_eq_of_squareLaw_and_lineColumnFourier
    (ε : lo ⊕ hi ≃ W ⊕ B) (χ : MulChar R ℂ) (ψ : AddChar R ℂ)
    {Ψ : Matrix hi (W ⊕ B) R → Matrix T B R → ℂ}
    {Ψ' : Matrix (W ⊕ B) lo R → Matrix B T R → ℂ}
    {C : ℂ} {L : J → Matrix hi (W ⊕ B) R → ℂ}
    {L' : J → Matrix (W ⊕ B) lo R → ℂ} (j : Matrix T B R → J)
    (h_match : ∀ v', AreMatched ⊤ ε χ (fun x ↦ Ψ x v') (lineColumnFourier ψ Ψ' v'))
    (h_law : ∀ i, SquareLaw χ ε C (L i) (L' i)) :
    (∑ y, ∑ v, Ψ' y v * ∑ v' : Matrix T B R, ψ (v' * v).trace * L' (j v') y) =
      C * ∑ v', ∑ x, Ψ x v' * L (j v') x := by
  calc
    _ = ∑ v', ∑ y, lineColumnFourier ψ Ψ' v' y * L' (j v') y := by
      simp only [lineColumnFourier_apply, mul_sum, sum_mul]
      rw [sum_comm_cycle]
      simp only [mul_assoc, mul_left_comm (Ψ' _ _)]
    _ = ∑ v', C * ∑ x, Ψ x v' * L (j v') x :=
      sum_congr rfl fun v' _ ↦ (h_law (j v')).sum_eq_of_areMatched _ _ (h_match v')
    _ = _ := (mul_sum ..).symm

omit [Fintype lo] [DecidableEq W] in
/-- A nonzero Fourier coefficient inherits the left-invertible block of a nonzero summand. -/
private theorem lineColumnFourier_hasLeftInv_block
    {ψ : AddChar R ℂ} {Ψ' : Matrix (W ⊕ B) lo R → Matrix B T R → ℂ}
    (h_support : ∀ y v, Ψ' y v ≠ 0 → HasLeftInv y.toRows₁ ∨ HasLeftInv y.toRows₂)
    {v' : Matrix T B R} {y : Matrix (W ⊕ B) lo R} (hy : lineColumnFourier ψ Ψ' v' y ≠ 0) :
    HasLeftInv y.toRows₁ ∨ HasLeftInv y.toRows₂ := by
  rw [lineColumnFourier_apply] at hy
  obtain ⟨v, -, hv⟩ := exists_ne_zero_of_sum_ne_zero hy
  exact h_support y v (right_ne_zero_of_mul hv)

omit [Fintype W] [DecidableEq W] in
/-- Right multiplication in the old matrix preserves the character law under the column transform. -/
private theorem lineColumnFourier_right_mul
    {χ : MulChar R ℂ} {ψ : AddChar R ℂ} {Ψ' : Matrix (W ⊕ B) lo R → Matrix B T R → ℂ}
    (h_right : ∀ (y : Matrix (W ⊕ B) lo R) (k : GL lo R) v,
      χ k.val.det * Ψ' (y * k.val) v = Ψ' y v)
    (v' : Matrix T B R) (y : Matrix (W ⊕ B) lo R) (k : GL lo R) :
    χ k.val.det * lineColumnFourier ψ Ψ' v' (y * k.val) = lineColumnFourier ψ Ψ' v' y := by
  simp only [lineColumnFourier_apply, mul_sum]
  refine sum_congr rfl fun v _ ↦ ?_
  rw [mul_left_comm, h_right y k v]

omit [DecidableEq hi] in
/-- Left-invertible support and right equivariance give a match for a Fourier row of the old data. -/
theorem areMatched_matchOf_lineColumnFourier
    (split : ValuationPairOps (⊤ : Subring R)) (ε : lo ⊕ hi ≃ W ⊕ B)
    (χ : MulChar R ℂ) (ψ : AddChar R ℂ)
    {Ψ' : Matrix (W ⊕ B) lo R → Matrix B T R → ℂ}
    (h_support : ∀ y v, Ψ' y v ≠ 0 → HasLeftInv y.toRows₁ ∨ HasLeftInv y.toRows₂)
    (h_right : ∀ (y : Matrix (W ⊕ B) lo R) (k : GL lo R) v,
      χ k.val.det * Ψ' (y * k.val) v = Ψ' y v)
    (v' : Matrix T B R) :
    AreMatched ⊤ ε χ (matchOf χ ε (lineColumnFourier ψ Ψ' v')) (lineColumnFourier ψ Ψ' v') := by
  refine areMatched_matchOf (fun y hy ↦ ?_) (lineColumnFourier_right_mul h_right v')
  exact exists_eq_firstCols split.isValuationPair ε
    (lineColumnFourier_hasLeftInv_block h_support hy) (some split)

end Exchange

end
