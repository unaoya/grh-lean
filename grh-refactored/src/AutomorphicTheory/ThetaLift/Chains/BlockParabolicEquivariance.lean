module

public import AutomorphicTheory.AutomorphicForm.Adelic.AutomorphicForms.LevelForms
public import Foundations.LinearAlgebra.General.LinearAlgebra.BlockEmbeddings
public import Foundations.LinearAlgebra.General.LinearAlgebra.TensorChains
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.NumberTheory.MulChar.Basic
public import Representations.DiscreteSeries.YoungDiagram.General.BlockIndex

/-!
# Block-parabolic equivariance of a chain of lifts

The transformation of each step along the inclusion of an initial block gives an
equivariance law for the chain. The scalar is a product of tame characters of the later
diagonal blocks.

## Relation to the literature

Source: undetermined.
-/

open AutomorphicForm DiscreteSeries MatrixAlgebra NumberFields UnitaryGroups

@[expose] public section


open Exchange

noncomputable section

namespace DiscreteSeries.BlockIndex

open Matrix Fin

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

/-- The determinants of the diagonal blocks of the upper left corner of a matrix on `j + 2` blocks
are those of its first `j + 1` diagonal blocks. -/
lemma det_toSquareBlock_toBlocks₁₁ (j : ℕ) {R : Type*} [CommRing R]
    (M : Matrix (BlockIndex I J (j + 1)) (BlockIndex I J (j + 1)) R) (l : Fin (j + 1)) :
    (M.toBlocks₁₁.toSquareBlock (blockNumber j) l).det =
      (M.toSquareBlock (blockNumber (j + 1)) l.castSucc).det := by
  let σ : {a : BlockIndex I J j // blockNumber j a = l} ≃ {a // blockNumber (j + 1) a = l.castSucc} :=
    .trans (.ofInjective _ (Sum.inl_injective.comp Subtype.val_injective))
      (.subtypeEquivRight (by simp! [eq_comm]))
  exact det_submatrix_equiv_self σ (M.toSquareBlock (blockNumber (j + 1)) l.castSucc)

/-- The determinant of a block upper triangular matrix on `j + 2` blocks is that of its upper left
corner times that of its last diagonal block. -/
lemma det_eq_det_toBlocks₁₁_mul (j : ℕ) {R : Type*} [CommRing R]
    {M : Matrix (BlockIndex I J (j + 1)) (BlockIndex I J (j + 1)) R} (hM : M.BlockTriangular (blockNumber (j + 1))) :
    M.det = M.toBlocks₁₁.det * (M.toSquareBlock (blockNumber (j + 1)) (last (j + 1))).det := by
  have h_corner : M.toBlocks₁₁.BlockTriangular (blockNumber j) :=
    fun a b hab ↦ hM (castSucc_lt_castSucc_iff.2 hab)
  simp [hM.det_fintype, prod_univ_castSucc, h_corner.det_fintype, det_toSquareBlock_toBlocks₁₁]

end DiscreteSeries.BlockIndex

namespace ThetaLift

open Matrix Fin Units LevelPlaces

variable {E R T : Type} [Field E] [CMType E] [Fintype R] [Fintype T]
  [DecidableEq R] [DecidableEq T] (S : LevelPlaces E)

variable {V : Type*} [AddCommGroup V] [Module ℂ V]
  {W : ℕ → Type*} [∀ j, AddCommGroup (W j)] [∀ j, Module ℂ (W j)]
  (ρ : ∀ j : ℕ, Representation ℂ (Gf E (BlockIndex R T j)) (W j))
  (ρ₀ : Representation ℂ (∀ x : S.ChosenIndex, GL R (ResField (S.chosenPlace x))) V)
  (i₀ : V →ₗ[ℂ] W 0) (L : ∀ j, W j →ₗ[ℂ] W (j + 1))
  (ψ : ∀ (_ : ℕ) (x : S.ChosenIndex ⊕ S.TwistIndex), MulChar (ResField (S.placeAt x)) ℂ)

/-- The first `j` lifts intertwine block-parabolic translation with the action on the
first block, multiplied by the product of the tame determinant characters of the
following blocks. -/
theorem compUpTo_apply_of_blockParabolic (m : ℕ)
    (h₀ : ∀ (k : stdLevel E R) (y : V),
      ρ 0 k.val (i₀ y) = i₀ (ρ₀ (stdLevel.reduceFamily S.chosenPlace k) y))
    (h_succ : ∀ {j}, j < m →
      ∀ {k : stdLevel E (BlockIndex R T (j + 1))} {k' : stdLevel E (BlockIndex R T j)}
        {g : ∀ x : (S.ChosenIndex ⊕ S.TwistIndex), GL (BlockIndex R T (j + 1)) (ResField (S.placeAt x))} {g' : ∀ x : (S.ChosenIndex ⊕ S.TwistIndex), GL (BlockIndex R T j) (ResField (S.placeAt x))},
      stdLevel.reduceFamily S.placeAt k = g →
      stdLevel.reduceFamily S.placeAt k' = g' →
      (∀ x : (S.ChosenIndex ⊕ S.TwistIndex), (g x).val.submatrix id Sum.inl =
        inclMatrix (ResField (S.placeAt x)) Function.Embedding.inl * (g' x).val) →
      ∀ (z : W j), ρ (j + 1) k.val (L j z) =
        (∏ x : (S.ChosenIndex ⊕ S.TwistIndex), ψ j x (g x).val.det / ψ j x (g' x).val.det) • L j (ρ j k'.val z))
    {j : ℕ} (hj : j ≤ m)
    (s : ∀ x : S.ChosenIndex, GL R (ResField (S.chosenPlace x)))
    (y : V) (k : stdLevel E (BlockIndex R T j)) (g : ∀ x : (S.ChosenIndex ⊕ S.TwistIndex), GL (BlockIndex R T j) (ResField (S.placeAt x)))
    (hk : stdLevel.reduceFamily S.placeAt k = g)
    (h_tri : ∀ x : (S.ChosenIndex ⊕ S.TwistIndex), (g x).val.BlockTriangular (blockNumber j))
    (h_first : ∀ x : S.ChosenIndex,
      (g (Sum.inl x)).val.submatrix (BlockIndex.firstBlock j) (BlockIndex.firstBlock j) =
        (s x).val) :
    ρ j k.val (compUpTo L j (i₀ y)) =
      (∏ x : (S.ChosenIndex ⊕ S.TwistIndex), ∏ l : Fin j, ψ l x ((g x).val.toSquareBlock (blockNumber j) l.succ).det) •
        compUpTo L j (i₀ (ρ₀ s y)) := by
  induction j with
  | zero =>
    have h_red : stdLevel.reduceFamily S.chosenPlace k = s := by
      subst hk
      exact funext fun x ↦ Units.ext (h_first x)
    simpa only [compUpTo_zero_apply, prod_univ_zero, Finset.prod_const_one, one_smul] using
      (h₀ k y).trans (congrArg (fun t ↦ i₀ (ρ₀ t y)) h_red)
  | succ j ih =>
    let A (x : (S.ChosenIndex ⊕ S.TwistIndex)) : Matrix (BlockIndex R T j) (BlockIndex R T j) (ResField (S.placeAt x)) := (g x).val.toBlocks₁₁
    have hA_tri (x : (S.ChosenIndex ⊕ S.TwistIndex)) : (A x).BlockTriangular (blockNumber j) :=
      fun a b hab ↦ h_tri x (castSucc_lt_castSucc_iff.2 hab)
    have h_det (x : (S.ChosenIndex ⊕ S.TwistIndex)) : (g x).val.det =
        (A x).det * ((g x).val.toSquareBlock (blockNumber (j + 1)) (last (j + 1))).det :=
      BlockIndex.det_eq_det_toBlocks₁₁_mul j (h_tri x)
    have hA_det (x : (S.ChosenIndex ⊕ S.TwistIndex)) : (A x).det ≠ 0 :=
      left_ne_zero_of_mul ((h_det x).symm.trans_ne (g x).det_ne_zero)
    let g' : ∀ x : (S.ChosenIndex ⊕ S.TwistIndex), GL (BlockIndex R T j) (ResField (S.placeAt x)) := fun x ↦ GeneralLinearGroup.mkOfDetNeZero (A x) (hA_det x)
    have h_incl (x : (S.ChosenIndex ⊕ S.TwistIndex)) : (g x).val.submatrix id Sum.inl =
        inclMatrix (ResField (S.placeAt x)) Function.Embedding.inl * (g' x).val := by
      refine (eq_inclMatrix_mul_iff Function.Embedding.inl).2 ?_
      rintro (a | b) ha c
      · exact absurd ⟨a, rfl⟩ ha
      · exact h_tri x (castSucc_lt_last (blockNumber j c))
    let c_last : ℂ := ∏ x : (S.ChosenIndex ⊕ S.TwistIndex), ψ j x (g x).val.det / ψ j x (g' x).val.det
    let c_init : ℂ := ∏ x : (S.ChosenIndex ⊕ S.TwistIndex), ∏ l : Fin j, ψ l x ((g' x).val.toSquareBlock (blockNumber j) l.succ).det
    have h_scalar : c_last * c_init = ∏ x : (S.ChosenIndex ⊕ S.TwistIndex), ∏ l : Fin (j + 1),
        ψ l x ((g x).val.toSquareBlock (blockNumber (j + 1)) l.succ).det := by
      unfold c_last
      rw [mul_comm, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun x _ ↦ ?_
      simp [g', A, prod_univ_castSucc, BlockIndex.det_toSquareBlock_toBlocks₁₁, h_det, hA_det,
        MulChar.apply_eq_zero_iff]
    simp only [compUpTo_succ_apply]
    calc ρ (j + 1) k.val (L j (compUpTo L j (i₀ y)))
        = c_last • L j (ρ j (liftResidue g').val (compUpTo L j (i₀ y))) :=
          h_succ hj hk (reduceFamily_liftResidue g') h_incl _
      _ = c_last • L j (c_init • compUpTo L j (i₀ (ρ₀ s y))) := by
        rw [ih (Nat.le_of_succ_le hj) _ g' (reduceFamily_liftResidue g') hA_tri h_first]
      _ = _ := by rw [map_smul, smul_smul, h_scalar]

end ThetaLift

end
