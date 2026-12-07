module

public import AutomorphicTheory.AutomorphicForm.Adelic.AutomorphicForms.SmoothRestriction
public import AutomorphicTheory.AutomorphicForm.GLn.SchurModule.SchurNorm
public import AutomorphicTheory.AutomorphicForm.LocalGL.HeckeGL
public import Representations.SchurModule.GLn.Branching.IntegralMap
public import Representations.SchurModule.General.LinearAlgebra.SchurModule.DeterminantTwistedSchur

/-! # Branching maps and block restrictions of algebraic forms -/

open AutomorphicForm FormalSeries MatrixAlgebra NumberFields SchurModule UnitaryGroups

@[expose] public section


open Exchange

noncomputable section

namespace SchurModule

open Matrix Fintype

/-- The exponent of the scalar block at `τ`: the number of columns of heights below the rank
that lose a box at `τ`, plus the determinant exponent. -/
def branchingScalarExponent {Φ : Type} [Fintype Φ] (rank : Φ → ℕ) (γ : Φ → ℕ → ℕ)
    (e : Φ → ℤ) (τ : Φ) : ℤ :=
  diagramWeight rank γ (τ, 0) + e τ

/-- An integral matrix that intertwines the two Weyl modules with the scalar block action,
has squared norm bounded by `bound`, and spans the unitary intertwiners. -/
structure IsBranchingMap
    {Φ : Type} [Fintype Φ] [DecidableEq Φ]
    {n N : Φ → Type} [∀ τ, Fintype (n τ)] [∀ τ, DecidableEq (n τ)]
    [∀ τ, Fintype (N τ)] [∀ τ, DecidableEq (N τ)]
    (ι : ∀ τ, n τ ⊕ Unit ≃ N τ)
    (κ κ₀ γ : Φ → ℕ → ℕ) (e e₀ : Φ → ℤ)
    (br : Matrix (WeylIndexFamily n κ₀) (WeylIndexFamily N κ) ℤ) (bound : ℝ) : Prop where
  /-- The action of a block matrix on the larger module goes through the smaller module,
  multiplied by its scalar block raised to the branching exponent. -/
  mul_weylRep (R : Type) [Field R] [CharZero R]
      (g : (τ : Φ) → GL (n τ) R) (s : Φ → Rˣ) (x : (τ : Φ) → GL (N τ) R)
      (hx : ∀ τ, (x τ).val =
        GL.blockScalar ι (fun τ ↦ (g τ).val) (fun τ ↦ (s τ).val) τ) :
    br.map (Int.cast : ℤ → R) * weylRep κ e x =
      (∏ τ : Φ, s τ ^ branchingScalarExponent (rankAt N) γ e τ) •
        (weylRep κ₀ e₀ g * br.map (Int.cast : ℤ → R))
  /-- The bound on the squared operator norm of the branching matrix. -/
  weylNormSq_le (ξ : WeylIndexFamily N κ → ℂ) :
    weylNormSq (br.map (Int.cast : ℤ → ℂ) *ᵥ ξ) ≤ bound * weylNormSq ξ
  /-- The maps equivariant for the unitary block group are multiples of this matrix. -/
  spans : SpansBranchingMaps ι e₀ e (br.map (Int.cast : ℤ → ℂ))

/-- The uniform box bound `∑ τ, N * (N * C)` for rank at most `N` and
at most `C` columns per height at each `τ`. -/
abbrev tallColumnBoxBound (Φ : Type) [Fintype Φ] (N C : ℕ) : ℕ :=
  ∑ _ : Φ, N * (N * C)

/-- The squared branching norm has logarithmic bound `6 * L * log L` for a box bound `L`. -/
noncomputable abbrev branchingLogNormSqBound (L : ℕ) : ℝ :=
  6 * (L : ℝ) * Real.log L

open Finset in
/-- Bound the total number of boxes in tall columns using an upper bound on the heights
and an upper bound on the number of columns at each height. -/
lemma sum_tallColumn_boxes_le {Φ : Type} [Fintype Φ] {κ : Φ → ℕ → ℕ}
    {rank : Φ → ℕ} {q N C : ℕ} (h_rank : ∀ τ, rank τ ≤ N)
    (h_columns : ∀ τ h, q ≤ h → κ τ h ≤ C) :
    (∑ τ : Φ, ∑ h ∈ Ico q (rank τ), h * κ τ h) ≤ tallColumnBoxBound Φ N C := by
  refine sum_le_sum fun τ _ ↦ ?_
  refine (sum_le_card_nsmul _ _ (N * C) fun h hh ↦ ?_).trans ?_
  · obtain ⟨h_lo, h_hi⟩ := mem_Ico.1 hh
    exact Nat.mul_le_mul (h_hi.le.trans (h_rank τ)) (h_columns τ h h_lo)
  · have h_heights : #(Ico q (rank τ)) ≤ N := by
      rw [Nat.card_Ico]
      exact (Nat.sub_le _ _).trans (h_rank τ)
    exact Nat.mul_le_mul_right _ h_heights

open Finset in
/-- Interlacing column data give an integral branching map with squared operator norm at most
`exp (6 L log L)` when `L` bounds the boxes in the retained tall columns. -/
lemma isBranchingMap_branchingMatrix
    {Φ : Type} [Fintype Φ] [DecidableEq Φ]
    {n N : Φ → Type} [∀ τ, Fintype (n τ)] [∀ τ, DecidableEq (n τ)]
    [∀ τ, Fintype (N τ)] [∀ τ, DecidableEq (N τ)]
    (ι : ∀ τ, n τ ⊕ Unit ≃ N τ)
    {κ γ κ' : Φ → ℕ → ℕ} (κ₀ : Φ → ℕ → ℕ) (q : ℕ) (e e₀ : Φ → ℤ) (hκ : γ + κ' = κ)
    (hκ₀ : ∀ τ : Φ, ∀ h ∈ Ioo 0 (rankAt n τ), κ₀ τ h = κ' τ h + γ τ (h + 1))
    (hq : ∀ τ : Φ, ∀ i < q, κ' τ i = 0) (he₀ : ∀ τ : Φ, e₀ τ = e τ + κ' τ (rankAt n τ))
    (L : ℕ) (h_boxes : ∑ τ : Φ, ∑ h ∈ Ico q (rankAt n τ), h * κ₀ τ h ≤ L) :
    IsBranchingMap ι κ κ₀ γ e e₀ (branchingMatrix ι κ₀ q hκ)
      (Real.exp (branchingLogNormSqBound L)) := by
  obtain ⟨h_equivariant, h_norm, h_span⟩ := branchingMatrix_spec ι κ₀ q e e₀ hκ hκ₀ hq he₀
  refine ⟨h_equivariant, fun ξ ↦ (h_norm L h_boxes ξ).trans ?_, h_span⟩
  refine mul_le_mul_of_nonneg_right ?_ (weylNormSq_nonneg ξ)
  apply Real.le_exp_of_log_le
  simp only [Real.log_pow, Nat.cast_ofNat]
  exact le_of_eq (by ring)

end SchurModule

section ColumnDefs

open Matrix Finset Subgroup Ideal Fintype

/-- The unitary group homomorphism `g ↦ diag(g, 1)` with indices relabelled by `ε`. -/
def MatrixAlgebra.U.unitBlock {R n N : Type*} [CommRing R] [StarRing R]
    [Fintype n] [DecidableEq n] [Fintype N] [DecidableEq N] (ε : n ⊕ Unit ≃ N) :
    U (1 : Matrix n n R) →* U (1 : Matrix N N R) :=
  (U.block ε).comp (MonoidHom.inl (U 1) (U (1 : Matrix Unit Unit R)))

namespace AutomorphicForm

/-- Restrict a form to the relabelled block `diag(g, 1)` and apply the branching matrix
to its values. -/
def restrictAlgFormAlongUnitBlock
    {E n N : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n] [Fintype N] [DecidableEq N]
    {κ κ₀ : NumberField.InfinitePlace E → ℕ → ℕ} {e e₀ : NumberField.InfinitePlace E → ℤ}
    (ε : n ⊕ Unit ≃ N) (br : Matrix (WeylIndex n κ₀) (WeylIndex N κ) ℂ)
    (h_br : ∀ (g : NumberField.InfinitePlace E → GL n ℂ) (x : NumberField.InfinitePlace E → GL N ℂ),
      (∀ τ, (x τ).val = GL.blockScalar (fun _ ↦ ε) (fun τ ↦ (g τ).val) 1 τ) →
      br * weylRep κ e x = weylRep κ₀ e₀ g * br) :
    AlgForm N κ e →ₗ[ℂ] AlgForm n κ₀ e₀ :=
  let α : Gf E n →* Gf E N := U.unitBlock ε
  let β : U (stdSpace E n).J →* U (stdSpace E N).J := U.unitBlock ε
  SmoothForm.restrictAlong α β br.mulVecLin
    (by
      refine (U.isClosedEmbedding_coe isUnit_one).continuous_iff.2 (.matrix_reindex ?_ ..)
      simp [U.sum]
      fun_prop)
    (fun g ↦ block_embFin ε g)
    (by
      intro g v
      simp only [stdSpace_weightRep_apply, mulVecLin_apply, mulVec_mulVec]
      rw [h_br]
      · intro τ
        have h_block : (β g).val = (U.block ε (g, 1)).val := rfl
        rw [h_block]
        simp [GL.blockScalar, ← submatrix_map, fromBlocks_map])

end AutomorphicForm

end ColumnDefs

end
