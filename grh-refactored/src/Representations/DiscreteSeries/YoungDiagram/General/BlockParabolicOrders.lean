module

public import Foundations.LinearAlgebra.General.Groups.BesselGroups
public import Representations.DiscreteSeries.YoungDiagram.General.BlockIndex
public import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Orders of block triangular groups

The group `MatrixAlgebra.parabolic (DiscreteSeries.blockNumber j)` consists of the invertible block upper triangular
matrices whose diagonal blocks are one copy of `N` and `j` copies of `T`. Its order is
`#GL N R * (#GL T R) ^ j` times a power of `#R` whose exponent does not depend on the commutative
ring `R`.
-/

/-!
## Relation to the literature

Source: undetermined. The counting formula uses a block decomposition of the invertible matrices.
-/

open DiscreteSeries MatrixAlgebra

@[expose] public section


namespace DiscreteSeries

open Matrix Fintype

variable {N T : Type}

/-- A matrix indexed by `BlockIndex N T (j + 1) = BlockIndex N T j ⊕ T`, the union of `N` and
`j + 1` copies of `T`, is block upper triangular for the numbering `blockNumber` of the blocks
exactly when its upper left corner is block upper triangular and its lower left corner vanishes. -/
lemma blockTriangular_fromBlocks_blockNumber_succ_iff {R : Type*} [Zero R] {j : ℕ}
    {A : Matrix (BlockIndex N T j) (BlockIndex N T j) R} {B : Matrix (BlockIndex N T j) T R}
    {C : Matrix T (BlockIndex N T j) R} {D : Matrix T T R} :
    (fromBlocks A B C D).BlockTriangular (blockNumber (R := N) (T := T) (j + 1)) ↔
      A.BlockTriangular (blockNumber (R := N) (T := T) j) ∧ C = 0 := by
  refine ⟨fun h ↦ ⟨fun a b hlt ↦ h (i := .inl a) (j := .inl b) (by simpa [blockNumber] using hlt),
    Matrix.ext fun a b ↦ h (i := .inr a) (j := .inl b) (by simp [blockNumber])⟩, ?_⟩
  rintro ⟨hA, rfl⟩ (a | a) (b | b) hlt
  · exact hA (by simpa [blockNumber] using hlt)
  · simp [blockNumber, ← Fin.top_eq_last] at hlt
  · simp
  · simp [blockNumber] at hlt

variable (N T) [Fintype N] [Fintype T] [DecidableEq T] [DecidableEq N]

/-- Decompose a block upper triangular unit into its upper left unit, its upper right block
and its last diagonal unit. The diagonal inverses are the corresponding blocks of the given
inverse. The inverse equivalence assembles the three blocks with lower left block zero. -/
def parabolicLastBlockEquiv (R : Type*) [CommRing R] (j : ℕ) :
    parabolic (R := R) (blockNumber (R := N) (T := T) (j + 1)) ≃
      parabolic (R := R) (blockNumber (R := N) (T := T) j) ×
        Matrix (BlockIndex N T j) T R × GL T R :=
  let P (k : ℕ) : Subgroup (GL (BlockIndex N T k) R) := parabolic (blockNumber k)
  let mat (u : P (j + 1)) : Matrix (BlockIndex N T j ⊕ T) (BlockIndex N T j ⊕ T) R :=
    (u : GL (BlockIndex N T (j + 1)) R).val
  have h_corners (u : P (j + 1)) :
      (mat u).toBlocks₁₁.BlockTriangular (blockNumber j) ∧ (mat u).toBlocks₂₁ = 0 := by
    rw [← blockTriangular_fromBlocks_blockNumber_succ_iff, fromBlocks_toBlocks]
    exact u.property
  have h_blocks (u : P (j + 1)) :
      fromBlocks (mat u).toBlocks₁₁ (mat u).toBlocks₁₂ 0 (mat u).toBlocks₂₂ = mat u := by
    rw [← (h_corners u).right, fromBlocks_toBlocks]
  have h_product (u : P (j + 1)) :
      (mat u).toBlocks₁₁ * (mat u⁻¹).toBlocks₁₁ = 1 ∧
        (mat u).toBlocks₂₂ * (mat u⁻¹).toBlocks₂₂ = 1 := by
    have h_mul : mat u * mat u⁻¹ = 1 := Units.mul_inv u.val
    rw [← h_blocks u, ← h_blocks u⁻¹] at h_mul
    simp only [fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add] at h_mul
    rw [← fromBlocks_one] at h_mul
    exact ⟨congrArg toBlocks₁₁ h_mul, congrArg toBlocks₂₂ h_mul⟩
  let upperLeftUnit (u : P (j + 1)) : GL (BlockIndex N T j) R :=
    ⟨(mat u).toBlocks₁₁, (mat u⁻¹).toBlocks₁₁, (h_product u).1,
      by simpa only [inv_inv] using (h_product u⁻¹).1⟩
  let lastUnit (u : P (j + 1)) : GL T R :=
    ⟨(mat u).toBlocks₂₂, (mat u⁻¹).toBlocks₂₂, (h_product u).2,
      by simpa only [inv_inv] using (h_product u⁻¹).2⟩
  { toFun u := (⟨upperLeftUnit u, (h_corners u).1⟩, (mat u).toBlocks₁₂, lastUnit u)
    invFun := fun (x, y, z) ↦
      letI := x.val.invertible
      letI := z.invertible
      letI := fromBlocksZero₂₁Invertible x.val y z.val
      ⟨unitOfInvertible (fromBlocks x.val.val y 0 z.val),
        blockTriangular_fromBlocks_blockNumber_succ_iff.mpr ⟨x.property, rfl⟩⟩
    left_inv u := Subtype.ext (Units.ext (h_blocks u))
    right_inv := fun (x, y, z) ↦
      Prod.ext (Subtype.ext (Units.ext rfl)) (Prod.ext rfl (Units.ext rfl)) }

/-- An invertible block upper triangular matrix with blocks `N` and `j + 1` copies of `T` is a
triple: such a matrix with `j` copies of `T`, an arbitrary upper right block and an invertible last
diagonal block. Hence the orders multiply. -/
lemma card_parabolic_blockNumber_succ (R : Type*) [CommRing R] (j : ℕ) :
    Nat.card (parabolic (R := R) (blockNumber (R := N) (T := T) (j + 1))) =
      Nat.card (parabolic (R := R) (blockNumber (R := N) (T := T) j)) *
        (Nat.card (Matrix (BlockIndex N T j) T R) * Nat.card (GL T R)) := by
  rw [Nat.card_congr (parabolicLastBlockEquiv N T R j), Nat.card_prod, Nat.card_prod]

/-- The number of entries strictly above the diagonal blocks starts at zero. Appending a block
indexed by `T` adds `card (BlockIndex N T j) * card T` free entries in its block column. -/
def parabolicEntryCount : ℕ → ℕ
  | 0 => 0
  | j + 1 => parabolicEntryCount j + card (BlockIndex N T j) * card T

/-- The group `parabolic (blockNumber j)` of invertible block upper triangular matrices with one
diagonal block indexed by `N` and `j` diagonal blocks indexed by `T` has order
`#GL N R * (#GL T R) ^ j * #R ^ k`, with `k` independent of the commutative ring `R`. -/
lemma card_parabolic_blockNumber.{u} (j : ℕ) :
    ∀ (R : Type u) [CommRing R],
      Nat.card (parabolic (R := R) (blockNumber (R := N) (T := T) j)) =
        Nat.card (GL N R) * Nat.card (GL T R) ^ j * Nat.card R ^ parabolicEntryCount N T j := by
  induction j with
  | zero =>
    intro R _
    simp only [parabolicEntryCount]
    have h_top : parabolic (R := R) (blockNumber (R := N) (T := T) 0) = (⊤ : Subgroup (GL N R)) :=
      eq_top_iff.mpr fun g _ a b hlt ↦ by simp [blockNumber] at hlt
    rw [h_top, pow_zero, pow_zero, mul_one, mul_one]
    exact Subgroup.card_top
  | succ j ih =>
    intro R _
    have h_matrix : Nat.card (Matrix (BlockIndex N T j) T R) =
        Nat.card R ^ (card (BlockIndex N T j) * card T) := by
      simp [Matrix, Nat.card_fun, ← pow_mul, mul_comm]
    rw [card_parabolic_blockNumber_succ, ih, h_matrix, parabolicEntryCount]
    ring

end DiscreteSeries
