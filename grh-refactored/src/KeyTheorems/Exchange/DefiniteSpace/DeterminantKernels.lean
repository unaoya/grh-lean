module

public import Foundations.LinearAlgebra.General.LinearAlgebra.BlockEmbeddings
public import Representations.SchurModule.YoungDiagram.General.DeterminantProducts.TwoSidedSubstitution
public import AutomorphicTheory.Weil.DualPair.WeilAction
public import AutomorphicTheory.Weil.DualPair.KernelLaws
public import Representations.DiscreteSeries.HighestWeightCoefficients.MaximalCompactMinors

/-!
# Signed determinant kernels

Block signs and embeddings specify the positive columns of the determinant polynomials.
The real Weil action on their Fock vectors gives the transformation of each determinant factor.
-/

open Analysis MatrixAlgebra NumberFields UnitaryGroups Weil DiscreteSeries SchurModule FormalSeries

@[expose] public section

noncomputable section

section RealMatching

namespace Exchange
open Analysis.Exchange MatrixAlgebra.Exchange NumberFields.Exchange UnitaryGroups.Exchange Weil.Exchange DiscreteSeries.Exchange

open NumberField Finset Matrix MvPolynomial Sum Fock Fintype Function Real ComplexOrder Rows

variable {E n m a b p l : Type} [Field E] [NumberField E] [Fintype n] [DecidableEq n] [Fintype m]
  [DecidableEq m] [Fintype a] [DecidableEq a] [Fintype b] [Fintype p] [DecidableEq p] [Fintype l]
  [DecidableEq l]

section Blocks

variable (f : p ⊕ l ≃ b) (σW : m ⊕ l ≃ n) (e : p ⊕ a ≃ m)
  {ι : InfinitePlace E → Type} [∀ τ : InfinitePlace E, Fintype (ι τ)]

/-- The sign at `i : b` is `+1` when `f.symm i` is in `p` and `-1` when it is in `l`.
The abbreviation makes the sign assignments on the two blocks available by reduction after
reindexing along `f`. -/
abbrev blockSigns : b → ℤˣ := (1 ⊕ᵥ -1) ∘ f.symm

/-- The embedding of the compact groups `U(m)`, one for each infinite place, as the positive block
of the unitary group of signs `blockSigns σW`. -/
@[simps! -isSimp]
def posBlockEmb : GInf E (1 : m → ℤˣ) →* GInf E (blockSigns σW) :=
  ((U.reindex σW (by simp [signMatrix])).toMonoidHom.comp (U.inl 1 (-1))).compLeft (InfinitePlace E)

attribute [simp] val_posBlockEmb_apply_coe

omit [NumberField E] in
/-- At each place, the inverse of the image of `k` has the matrix of the image of `k⁻¹`. -/
lemma coe_inv_posBlockEmb (τ : InfinitePlace E) (k : GInf E (1 : m → ℤˣ)) :
    (((posBlockEmb σW k τ)⁻¹ : U (signMatrix (blockSigns σW))) : Matrix n n ℂ) =
      (posBlockEmb σW k⁻¹ τ : Matrix n n ℂ) := by
  simp

omit [NumberField E] in
/-- At each place, the image of `k` lies in `blockDiagAlg (blockSigns σW)`, the algebra of matrices
that commute with the diagonal matrix of the signs, that is, are block diagonal for them. -/
lemma posBlockEmb_mem_blockDiagAlg (τ : InfinitePlace E) (k : GInf E (1 : m → ℤˣ)) :
    (posBlockEmb σW k τ : Matrix n n ℂ) ∈ blockDiagAlg (blockSigns σW) := by
  simp [mem_blockDiagAlg, reindex_equiv σW]

omit [NumberField E] in
/-- At each place `τ`, the principal minor of `posBlockEmb σW k τ` on the indices `i` with
`blockSigns σW i = 1` (the positive block) equals the determinant of `k τ`. -/
lemma principalMinor_posBlockEmb_eq_det (τ : InfinitePlace E) (k : GInf E (1 : m → ℤˣ)) :
    principalMinor (posBlockEmb σW k τ) (fun i : n ↦ blockSigns σW i = 1) =
      (k τ : Matrix m m ℂ).det := by
  simp [← principalMinor_submatrix σW, principalMinor_fromBlocks, principalMinor_of_forall,
    DiscreteSeries.principalMinor_of_forall_not]

omit [NumberField E] in
/-- At each place, the negative block of the image of `k` has determinant `1`. -/
lemma principalMinor_posBlockEmb_eq_one (τ : InfinitePlace E) (k : GInf E (1 : m → ℤˣ)) :
    principalMinor (posBlockEmb σW k τ) (fun i : n ↦ blockSigns σW i = -1) = 1 := by
  simp [← principalMinor_submatrix σW, principalMinor_fromBlocks, principalMinor_of_forall,
    DiscreteSeries.principalMinor_of_forall_not]

omit [DecidableEq p] [DecidableEq l] [Fintype p] in
/-- The right block enumerates the negative indices of `blockSigns f`. -/
@[simp↓]
lemma card_neg_blockSigns : card {i : b // blockSigns f i = -1} = card l := by
  let : Fintype p := Fintype.ofInjective (f ∘ Sum.inl) (f.injective.comp Sum.inl_injective)
  simp [Fintype.card_subtype, card_filter, reindex_equiv f, -sum_boole]

omit [NumberField E] in
/-- Embedding a matrix in the positive block at each infinite place is continuous. -/
lemma continuous_posBlockEmb : Continuous (posBlockEmb (E := E) σW) := by
  simp only [continuous_pi_iff, continuous_U_iff_matrix, val_posBlockEmb_apply_coe]
  fun_prop

/-- The polynomial `∏_τ det (y⁻_τ) ^ (card (ι τ) + card n - 2 * card l) ∏_{τ, k} det (η_{τ k} y_τ)`,
where `y⁻_τ` is the `l × l` block of variables with both signs negative and `y_τ` the `m × p` block
with both signs positive. The first determinant is `variableMinor` (a minor of the matrix of
variables at `τ`) and the last product is `pairedDetProd`. The subtraction in the exponent is
truncated because this definition is available for all block decompositions, including those
outside the range of the exchange theorem. In the class-sum exchange, `2 * card l + 2 ≤ card n`
or the equivalent positive-gap rank hypothesis guarantees ordinary subtraction at every place. -/
def signedBlockDeterminantPoly (η : (τ : InfinitePlace E) → ι τ → Matrix p m ℂ) :
    MvPolynomial (InfinitePlace E × n × b) ℂ :=
  (∏ τ : InfinitePlace E,
      variableMinor τ (σW ∘ inr) (f ∘ inr) ^ (card (ι τ) + card n - 2 * card l)) *
    pairedDetProd (fun τ i k ↦ X (τ, σW (inl i), f (inl k))) η

omit [DecidableEq n] [Fintype b] [DecidableEq m] in
/-- Scaling all matrices by `w` multiplies `signedBlockDeterminantPoly` by `(w ^ card p) ^ card (ι τ)` for each
place `τ`, as each factor that depends on the matrices is a `p × p` determinant. -/
lemma signedBlockDeterminantPoly_smul (η : (τ : InfinitePlace E) → ι τ → Matrix p m ℂ) (w : ℂ) :
    signedBlockDeterminantPoly f σW (fun (τ : InfinitePlace E) (i : ι τ) ↦ w • η τ i) =
      (∏ τ : InfinitePlace E, (w ^ Fintype.card p) ^ Fintype.card (ι τ)) • signedBlockDeterminantPoly f σW η := by
  simp [signedBlockDeterminantPoly, pairedDetProd, Matrix.map_smul, ↓C_mul', ↓prod_smul]

/-- The Fock vector of a polynomial in the variables `a × m`. The map `renameRowsCols` reads them as
variables `a × n` through the positive block of `σW`, and `polyVector` sends a polynomial to its
product with the Gaussian in the Fock space `fockSpace`. The signs of the variables are the products
`homSigns` of a row sign and a column sign, repeated at every infinite place by `realSigns`.
Formerly `posFockVector`, this embeds the polynomial in the positive columns. -/
abbrev fockVectorOnPositiveColumns :
    MvPolynomial (InfinitePlace E × a × m) ℂ →ₗ[ℂ]
      fockSpace (realSigns E (homSigns (blockSigns σW) (1 : a → ℤˣ))) :=
  polyVector (realSigns E (homSigns (n' := a) (blockSigns σW) 1)) ∘ₗ
    (renameRowsCols id (σW ∘ inl)).toLinearMap

/-- For a linear form `L` on polynomials and exponents `w`, the value of `L` at `P` with each
variable `x` multiplied by `s ^ w x` is differentiable in `s`. -/
lemma differentiable_apply_bind₁_pow_smul {σ : Type} (L : MvPolynomial σ ℂ →ₗ[ℂ] ℂ) (w : σ → ℕ)
    (P : MvPolynomial σ ℂ) :
    Differentiable ℂ fun s : ℂ ↦ L (P.bind₁ fun x : σ ↦ s ^ w x • X x) := by
  simp only [← aeval_eq_bind₁, aeval_def, eval₂_eq, algebraMap_eq, C_mul', smul_pow, prod_smul,
    map_sum, map_smul, smul_eq_mul]
  fun_prop

/-- Fix `σW : m ⊕ l ≃ n`, with signs `blockSigns σW` equal to `+1` on `m` and `-1` on `l`, and fix
`e : p ⊕ a ≃ m`. `ι τ` indexes `p × m` matrices `η τ i` at each infinite place `τ`. The polynomial
`stackedDetProd e η` is the product of the determinants of `η τ i` stacked over the `a × m` matrix
of variables, with columns ordered by `e`. `fockVectorOnPositiveColumns σW` turns it into a vector in the Fock
space of the pair U(`blockSigns σW`) × U(`a`).

Let `weilWeight τ = card l - card (ι τ)`, so that `realPairWeil weilWeight 0` is the real Weil representation in which
`(x, u)` is twisted by `∏_τ (det u_τ) ^ weilWeight τ` and not by `det x`. Let `k` be in the group `GInf E 1`,
one copy of U(`m`) for each infinite place, and let `posBlockEmb σW k` be its image in the block with
signs `+1`. Then `(posBlockEmb σW k, u)` carries this vector for the matrices `η * (kᵀ)⁻¹` to that
for `η`, times the factor `∏_τ (det k_τ) ^ (- card (ι τ))`, which does not depend on `u`. -/
lemma realPairWeil_stackedDetProd {weilWeight : InfinitePlace E → ℤ}
    (hγ : weilWeight = fun τ : InfinitePlace E ↦ (card l - card (ι τ) : ℤ))
    (η : (τ : InfinitePlace E) → ι τ → Matrix p m ℂ)
    (k : GInf E (1 : m → ℤˣ)) (u : GInf E (1 : a → ℤˣ)) :
    realPairWeil weilWeight 0 (posBlockEmb σW k, u)
        (fockVectorOnPositiveColumns σW (stackedDetProd e fun (τ : InfinitePlace E) (i : ι τ) ↦
          η τ i * (k τ : Matrix m m ℂ)⁻¹ᵀ)) =
      (∏ τ : InfinitePlace E, (k τ : Matrix m m ℂ).det ^ Fintype.card (ι τ))⁻¹ •
        fockVectorOnPositiveColumns σW (stackedDetProd e η) := by
  -- The pair acts by the substitution of `twoSidedSubst_stackedDetProd` and the vacuum character
  -- `det u ^ (weilWeight τ - card l) = det u ^ (-card (ι τ))`, which cancels the powers of `det u`.
  have h_act (P : MvPolynomial (InfinitePlace E × a × m) ℂ) :
      realPairWeil weilWeight 0 (posBlockEmb σW k, u) (fockVectorOnPositiveColumns σW P) =
        (∏ τ, (u τ : Matrix a a ℂ).det ^ card (ι τ))⁻¹ • fockVectorOnPositiveColumns σW
          (twoSidedSubst (fun τ ↦ (u τ : Matrix a a ℂ)) (fun τ ↦ (k⁻¹ τ : Matrix m m ℂ)) P) := by
    simp [hγ, rename_eq_aeval, reindex_equiv σW, principalMinor_of_forall,
      DiscreteSeries.principalMinor_of_forall_not, ↓bind₁_bind₁, ↓coe_inv_posBlockEmb,
      ↓posBlockEmb_mem_blockDiagAlg, ↓principalMinor_posBlockEmb_eq_det,
      ↓principalMinor_posBlockEmb_eq_one, ↓realPairWeil_polyVector, ↓prod_pair,
      ↓Nat.card_eq_fintype_card, ↓val_posBlockEmb_apply_coe]
  have h_inv (τ : InfinitePlace E) : (k τ : Matrix m m ℂ)⁻¹ = (k⁻¹ τ : Matrix m m ℂ) := by simp
  simp only [h_act, h_inv, twoSidedSubst_stackedDetProd, map_smul, smul_smul]
  simp [mul_pow, prod_mul_distrib, ↓prod_ne_zero_iff, GeneralLinearGroup.det_ne_zero]

/-- Let `weilWeight τ = card l - card (ι τ)` and take the real Weil representation `realPairWeil weilWeight 0` of the
pair of unitary groups with signs `blockSigns f`, `blockSigns σW`, in which `(x, y)` is twisted by
`∏_τ (det y_τ) ^ weilWeight τ` and not by `det x`. For `k` in U(`m`) at each place, the point
`posBlockEmb σW k`, its image in the positive block of the second group, carries the Fock vector
(`polyVector`) of `signedBlockDeterminantPoly` for `η` to that for `η * kᵀ`, times the factor
`∏_τ (det k_τ) ^ (- card (ι τ))`. -/
lemma realPairWeil_signedBlockDeterminantPoly [DecidableEq b] {weilWeight : InfinitePlace E → ℤ}
    (hγ : weilWeight = fun τ : InfinitePlace E ↦ (card l - card (ι τ) : ℤ))
    (η : (τ : InfinitePlace E) → ι τ → Matrix p m ℂ) (k : GInf E (1 : m → ℤˣ)) :
    realPairWeil (s := blockSigns f) weilWeight 0 (1, posBlockEmb σW k)
        (polyVector (realSigns E (homSigns (blockSigns f) (blockSigns σW))) (signedBlockDeterminantPoly f σW η)) =
      (∏ τ : InfinitePlace E, (k τ : Matrix m m ℂ).det ^ card (ι τ))⁻¹ •
        polyVector (realSigns E (homSigns (blockSigns f) (blockSigns σW)))
          (signedBlockDeterminantPoly f σW fun (τ : InfinitePlace E) (i : ι τ) ↦
            η τ i * (k τ : Matrix m m ℂ)ᵀ) := by
  -- The vacuum character gives `det k ^ (weilWeight τ - card l)`. The substitution fixes the block of
  -- variables with negative signs and multiplies the block `y` with positive signs by `kᵀ`.
  simp [hγ, Matrix.map, reindex_equiv σW, ↓posBlockEmb_mem_blockDiagAlg,
    ↓principalMinor_posBlockEmb_eq_det, ↓principalMinor_posBlockEmb_eq_one,
      ↓realPairWeil_polyVector,
    ↓prod_pair, ↓Nat.card_eq_fintype_card, ↓val_posBlockEmb_apply_coe, Matrix.one_apply,
    ↓signedBlockDeterminantPoly, ↓variableMinor, ↓pairedDetProd, ↓AlgHom.map_det, ↓prod_ne_zero_iff,
    GeneralLinearGroup.det_ne_zero]
  -- Entry by entry, `η * (kᵀ * y) = (η * kᵀ) * y`.
  congr! with τ _ i _
  refine Matrix.ext fun r s ↦ ?_
  trans ∑ x : m, ∑ x' : m, (η τ i r x * (k τ : Matrix m m ℂ) x' x) • X (τ, σW (inl x'), f (inl s))
  · simp [Matrix.mul_apply, ↓C_mul', smul_sum, smul_smul]
  · rw [sum_comm]
    simp only [Matrix.mul_apply, of_apply, transpose_apply, C_mul', sum_smul]

end Blocks

end Exchange

end RealMatching

end
