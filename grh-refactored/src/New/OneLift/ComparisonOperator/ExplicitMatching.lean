module

public import Lib.Adelic.Reduction.DefiniteClassSums
public import Lib.GLn.SchurModule.Polarisation
public import New.Determinant.Exchange.TheoremForPartners
public import New.OneLift.ComparisonOperator.DeterminantProducts
public import New.OneLift.ComparisonOperator.OneExchange

/-!
# Explicit real data: the exchange identity for a definite space with determinant data

`New.Exchange.exists_twistedClassSum_comparison` follows from the identity
`New.Exchange.exchange_identity` for the positive definite standard space `I_a` of rank `card a`,
with the real data made explicit as products of determinants.

Its archimedean step, `New.Exchange.standardFrameDeterminantPoly`, takes an identity between
functionals on two Fock spaces that holds for one polynomial and its translates, and moves it to
explicit products of determinants.

## Main definitions and results

* `New.Exchange.signedBlockDeterminantPoly`: the explicit polynomial for the pair of signs on `b` and on `n`.
* `New.Exchange.realPairWeil_stackedDetProd`, `New.Exchange.realPairWeil_signedBlockDeterminantPoly`: the laws of
  `New.Rows.stackedDetProd` and `New.Exchange.signedBlockDeterminantPoly` under the real Weil representation
  `New.realPairWeil`.
* `New.Exchange.standardFrameDeterminantPoly`: the matching of `New.Rows.stackedDetProd` with
  `New.Exchange.signedBlockDeterminantPoly`.
* `New.Exchange.exists_twistedClassSum_comparison`: a multiple, possibly zero, of the class
  sum equals a non-zero multiple of the integral over the group of the complementary space.
* `New.Exchange.exists_classSum_eq_thetaIntegral_up_to_scale`: the same identity divided by its non-zero
  constant, with the characters absorbed into the kernels and a free character for `I_a`.

Notions from other files:
* `New.GInf`: The archimedean unitary group G_∞ for signs s: one copy of the complex unitary group
  U(diag s) for each infinite place of E.
* `New.PairFock`, `New.Fock.polyVector`, `New.realPairWeil`: the Fock space of a pair of signs, the
  vector in it attached to a polynomial, and the real Weil representation of the pair on it.
* `New.Rows.stackedDetProd`: The product over τ and k of the determinants of M_{τk} stacked over the
  variable matrix x_τ (`New.Rows.stackedDet`), columns ordered by e.
* `New.AreMatched`: Φ lives on the rows `a` of k⁻¹ and Ψ on the columns `b` of k, for k in GL_n(O),
  and there the values differ by the factor χ(det k). Here the subring O is always `⊤`.
* `New.Exchange.lValueProd`: The number (∏_{w ∈ S} Nw)^(e²) · ∏_{z=1}^{e} |L^S(z, ν)|², for a
  natural number e.

## Relation to the literature

A multiple of a theta kernel summed over a definite unitary group equals a kernel integrated over a
unitary group of no larger rank, with explicit determinant polynomials on both sides. The size of
the multiple is given by Hecke L-values and the conductor up to one fixed factor, which may be zero.
The first term identity between theta integrals of complementary spaces and the harmonic polynomials
given by determinants are known in the literature. Related work: Gan–Qiu–Takeda, The regularized
Siegel–Weil formula, 2014 (after Kudla–Rallis, 1994; Ichino, 2004); Kashiwara–Vergne, On the
Segal–Shale–Weil representations and harmonic polynomials, 1978; Böcherer–Schulze-Pillot, Siegel
modular forms and theta series attached to quaternion algebras, 1991.
-/

@[expose] public section

noncomputable section

/-!
## Archimedean step for products of determinants in Fock space

Let the pair be U(signs on `n`) × U(`a`). As seen by functionals invariant under U(`a`), a mean over
a circle in the torus removes all variables but one square block, and averaging over U(`a`)
(`New.determinantAverageCoeff_spec`) leaves a multiple of the product of determinants for the
standard frame `(1 0)`. Polarisation passes from the unitary translates of that frame to all
matrices, since the products of determinants lie in a module that is irreducible under the unitary
group (`New.exists_pairedDetProd_eq_sum_unitary`).
-/

section RealMatching

namespace New.Exchange

open NumberField Finset Matrix MvPolynomial Sum Fock Fintype Function Real ComplexOrder Rows

variable {E n m a b p l : Type} [Field E] [NumberField E] [Fintype n] [DecidableEq n] [Fintype m]
  [DecidableEq m] [Fintype a] [DecidableEq a] [Fintype b] [Fintype p] [DecidableEq p] [Fintype l]
  [DecidableEq l]

section Blocks

variable (f : p ⊕ l ≃ b) (σW : m ⊕ l ≃ n) (e : p ⊕ a ≃ m)
  {ι : InfinitePlace E → Type} [∀ τ : InfinitePlace E, Fintype (ι τ)]

/-- The signs on `b ≃ p ⊕ l` that are `+1` on `p` and `-1` on `l`. -/
abbrev blockSigns : b → ℤˣ := (1 ⊕ᵥ -1) ∘ f.symm

/-- The embedding of the compact groups `U(m)`, one for each infinite place, as the positive block
of the unitary group of signs `blockSigns σW`. -/
@[simps!]
def posBlockEmb : GInf E (1 : m → ℤˣ) →* GInf E (blockSigns σW) :=
  ((U.reindex σW (by simp [signMatrix])).toMonoidHom.comp (U.inl 1 (-1))).compLeft (InfinitePlace E)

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

omit [DecidableEq p] [DecidableEq l] in
@[simp↓]
lemma card_neg_blockSigns : card {i : b // blockSigns f i = -1} = card l := by
  simp [Fintype.card_subtype, card_filter, reindex_equiv f, -sum_boole]

omit [NumberField E] in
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
`homSigns` of a row sign and a column sign, repeated at every infinite place by `realSigns`. -/
abbrev posFockVector :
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
of variables, with columns ordered by `e`. `posFockVector σW` turns it into a vector in the Fock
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
        (posFockVector σW (stackedDetProd e fun (τ : InfinitePlace E) (i : ι τ) ↦
          η τ i * (k τ : Matrix m m ℂ)⁻¹ᵀ)) =
      (∏ τ : InfinitePlace E, (k τ : Matrix m m ℂ).det ^ Fintype.card (ι τ))⁻¹ •
        posFockVector σW (stackedDetProd e η) := by
  -- The pair acts by the substitution of `twoSidedSubst_stackedDetProd` and the vacuum character
  -- `det u ^ (weilWeight τ - card l) = det u ^ (-card (ι τ))`, which cancels the powers of `det u`.
  have h_act (P : MvPolynomial (InfinitePlace E × a × m) ℂ) :
      realPairWeil weilWeight 0 (posBlockEmb σW k, u) (posFockVector σW P) =
        (∏ τ, (u τ : Matrix a a ℂ).det ^ card (ι τ))⁻¹ • posFockVector σW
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

/-- The standard frame `(1 0)` for `m ≃ p ⊕ a`: the `p × m` matrix whose row `k` is the standard
basis vector at `e (inl k)`. -/
def standardFrame : Matrix p m ℂ := (1 : Matrix m m ℂ).submatrix (e ∘ inl) id

variable (E) in
/-- For `|z| = 1`, the point of `U(m)` that is, at every infinite place, the diagonal matrix with
entries `z⁻¹ ^ 2` on the `p` coordinates of the standard frame and `z⁻¹` on its `a)-coordinate
complement. In the real Weil action with the compensating scalar of the circle average, the
variables in the selected determinant columns are fixed and the other variables acquire a factor
of `z`. Averaging keeps the part of degree zero in those other variables. -/
def frameTorus (z : Circle) : GInf E (1 : m → ℤˣ) :=
  fun _ : InfinitePlace E ↦ diagTorus 1 fun i : m ↦ z⁻¹ ^ (if (e.symm i).isLeft then 2 else 1)

omit [NumberField E] [DecidableEq a] [DecidableEq p] in
/-- At each place, `frameTorus E e z` has determinant `z⁻¹ ^ (2 * card p + card a)`. -/
lemma det_frameTorus (z : Circle) (τ : InfinitePlace E) :
    (frameTorus E e z τ : Matrix m m ℂ).det = ((z⁻¹ : Circle) : ℂ) ^ (2 * card p + card a) := by
  simp [frameTorus, diagTorus, reindex_equiv e, pow_add, pow_mul]

omit [NumberField E] [Fintype m] in
/-- For the standard frame `(1 0)`, the stacked determinant at `τ` is the minor of the variables in
the columns `e ∘ inr`. -/
lemma stackedDet_standardFrame (τ : InfinitePlace E) :
    stackedDet τ (standardFrame e) e = variableMinor τ id (e ∘ inr) := by
  trans det (fromBlocks 1 0 (of fun i k ↦ X (τ, i, e (inl k))) (of fun i k ↦ X (τ, i, e (inr k))))
  · refine congrArg det (Matrix.ext ?_)
    rintro (i | i) (k | k) <;> simp [standardFrame, Matrix.one_apply, apply_ite C]
  · simp [variableMinor]

end Blocks

-- Keeps definitional checks from unfolding the finite sums.
seal Finset.sum in
/-- Let `weilWeight τ = card l - card (ι τ)` and let `y` lie in `PairFock`, the Fock space of the pair
U(signs on `n`) × U(`a`), on which `(x, u)` acts by the real Weil representation `realPairWeil weilWeight 0`,
twisted by `∏_τ (det u_τ) ^ weilWeight τ` and not by `det x`.

For `|z| = 1`, `frameTorus E e z` is the diagonal point of U(`m`) with entries `z⁻²` on `p` and
`z⁻¹` on `a`, put by `posBlockEmb σW` in the positive block, and `diagTorus 1 t` is the diagonal
matrix with entries `t`. The vector `Ω z` is `y` moved by the pair of this point and the scalar
`z⁻¹` in U(`a`), times `z⁻¹ ^ (card a * ∑ τ, card (ι τ))`. There is a number `c'` such that, for
every functional `ℓ` invariant under U(`a`), the mean of `ℓ (Ω z)` over the circle is `c'` times `ℓ`
at the Fock vector (`posFockVector`) of `stackedDetProd e` for the standard frame. -/
lemma exists_mul_eq_circle_mean (σW : m ⊕ l ≃ n) (e : p ⊕ a ≃ m)
    {ι : InfinitePlace E → Type} [∀ τ : InfinitePlace E, Fintype (ι τ)] {weilWeight : InfinitePlace E → ℤ}
    (hγ : weilWeight = fun τ : InfinitePlace E ↦ (Fintype.card l - Fintype.card (ι τ) : ℤ))
    (y : PairFock E (blockSigns σW) (1 : a → ℤˣ))
    {Ω : Circle → PairFock E (blockSigns σW) (1 : a → ℤˣ)}
    (hΩ : ∀ z : Circle, Ω z = (z⁻¹ : ℂ) ^ (card a * ∑ τ : InfinitePlace E, card (ι τ)) •
      realPairWeil weilWeight 0 (posBlockEmb σW (frameTorus E e z),
        fun _ : InfinitePlace E ↦ diagTorus 1 (const a z⁻¹)) y) :
    ∃ c' : ℂ, ∀ ℓ : PairFock E (blockSigns σW) (1 : a → ℤˣ) →L[ℂ] ℂ,
      (∀ (u : GInf E (1 : a → ℤˣ)) (w : PairFock E (blockSigns σW) (1 : a → ℤˣ)),
        ℓ (realPairWeil weilWeight 0 (1, u) w) = ℓ w) →
      c' * ℓ (posFockVector σW
          (stackedDetProd e fun (τ : InfinitePlace E) (_ : ι τ) ↦ standardFrame e)) =
        (2 * π)⁻¹ • ∫ θ : ℝ in 0..2 * π, ℓ (Ω (Circle.exp θ)) := by
  -- `orbit y` is `Ω`, with the scalar written through determinants; `mean y ℓ` is the right side.
  let η (τ : InfinitePlace E) (_ : ι τ) : Matrix p m ℂ := standardFrame e
  let orbit (y : PairFock E (blockSigns σW) (1 : a → ℤˣ)) (z : Circle) :
      PairFock E (blockSigns σW) 1 :=
    (∏ τ : InfinitePlace E, (diagTorus 1 (const a z⁻¹) : Matrix a a ℂ).det ^ card (ι τ)) •
      realPairWeil weilWeight 0 (posBlockEmb σW (frameTorus E e z), fun _ ↦ diagTorus 1 (const a z⁻¹)) y
  obtain rfl : Ω = orbit y := by
    funext z
    simp [hΩ, orbit, diagTorus, pow_mul, prod_pow_eq_pow_sum]
  let cols : a → n := σW ∘ inl ∘ e ∘ inr
  let mean (y : PairFock E (blockSigns σW) 1)
      (ℓ : {ℓ : PairFock E (blockSigns σW) 1 →L[ℂ] ℂ //
        ∀ u w, ℓ (realPairWeil weilWeight 0 (1, u) w) = ℓ w}) : ℂ :=
    (2 * π)⁻¹ • ∫ θ : ℝ in 0..2 * π, ℓ.val (orbit y (Circle.exp θ))
  suffices h_mem : mean y ∈
      Set.range fun c' : ℂ ↦ c' • fun ℓ ↦ ℓ.val (posFockVector σW (stackedDetProd e η)) by
    exact h_mem.imp fun c' hκ ℓ hℓ ↦ congrFun hκ ⟨ℓ, hℓ⟩
  -- A line of functions of `ℓ` is closed and `mean` is continuous, so it is enough to treat Fock
  -- vectors of polynomials.
  have h_cont := continuous_posBlockEmb (E := E) σW
  have h_cont_torus : Continuous (frameTorus E e) := by fun_prop [frameTorus]
  refine isClosed_property denseRange_polyVector
    ((isClosedMap_smul_left _).isClosed_range.preimage_of_continuous (f := mean)) (fun P ↦ ?_) y
  -- `P₀` is `P` with variables outside the columns `cols` set to zero. Averaged over U(`a`) with
  -- the weight `∏ τ, det (u τ) ^ (-card (ι τ))`, it is `c'` times `∏ τ, det ^ card (ι τ)`.
  let P₀ : MvPolynomial (InfinitePlace E × a × a) ℂ :=
    P.bind₁ fun (τ, i, k) ↦ extend cols (fun k' ↦ X (τ, i, k')) 0 k
  let c' := determinantAverageCoeff (fun τ ↦ card (ι τ)) P₀
  have hκ := determinantAverageCoeff_spec (fun τ ↦ card (ι τ)) P₀
  refine ⟨c', funext fun ⟨ℓ, hℓ⟩ ↦ ?_⟩
  -- The torus scales the variables outside the columns `cols` by `z`; the result is polynomial in
  -- `z`, so its circle mean is the value `scaled 0`.
  let scaled (s : ℂ) : ℂ :=
    ℓ (polyVector _ (P.bind₁ fun (τ, i, k) ↦ s ^ extend cols 0 1 k • X (τ, i, k)))
  have h_torus (z : Circle) : ℓ (orbit (polyVector _ P) z) = scaled z := by
    simp [orbit, hγ, principalMinor_of_forall, DiscreteSeries.principalMinor_of_forall_not,
      ↓coe_inv_posBlockEmb, ↓posBlockEmb_mem_blockDiagAlg, ↓principalMinor_posBlockEmb_eq_det,
      ↓principalMinor_posBlockEmb_eq_one, ↓realPairWeil_polyVector, ↓prod_pair,
      ↓Nat.card_eq_fintype_card, ↓val_posBlockEmb_apply_coe, ↓prod_ne_zero_iff,
      GeneralLinearGroup.det_ne_zero]
    -- The scalars cancel; it remains to compare the substitutions variable by variable.
    congr
    simp [cols, frameTorus, extend, reindex_equiv σW, reindex_equiv e, inv_diagonal, Ring.inverse,
      Pi.isUnit_iff, sq, ↓_root_.funext_iff, ↓diagTorus, ↓diagonal_apply, Matrix.one_apply]
  have h_diff : Differentiable ℂ scaled :=
    differentiable_apply_bind₁_pow_smul (ℓ.toLinearMap ∘ₗ polyVector _) _ P
  have mean_eq : mean (polyVector _ P) ⟨ℓ, hℓ⟩ = scaled 0 := by
    simp [mean, h_torus, ← h_diff.diffContOnCl.circleAverage (c := 0) (R := 1), circleAverage,
      circleMap]
  -- `evalCols` reads a polynomial in square matrices in the columns `cols` and applies `ℓ`. As `ℓ`
  -- is invariant, its value at the translate of `P₀` by `u` is `scaled 0` times powers of `det u`.
  let evalCols : MvPolynomial (InfinitePlace E × a × a) ℂ →ₗ[ℂ] ℂ :=
    ℓ.toLinearMap ∘ₗ polyVector _ ∘ₗ (renameRowsCols id cols).toLinearMap
  have h_average : scaled 0 = c' * evalCols (∏ τ, variableMinor τ id id ^ card (ι τ)) := by
    refine hκ evalCols (scaled 0) fun u ↦ ?_
    unfold scaled
    rw [← hℓ u]
    have h_det : ∏ τ, (u τ : Matrix a a ℂ).det ^ card (ι τ) ≠ 0 :=
      prod_ne_zero_iff.2 fun τ _ ↦ pow_ne_zero _ (GeneralLinearGroup.det_ne_zero _)
    simp [hγ, field, rename_eq_aeval, evalCols, P₀, principalMinor_of_forall,
      DiscreteSeries.principalMinor_of_forall_not, ↓bind₁_bind₁, ↓realPairWeil_polyVector,
      ↓prod_pair, ↓Nat.card_eq_fintype_card, Matrix.one_apply]
    -- Both substitutions keep the columns `cols`, mixed by `u`, and kill the other variables.
    congr
    simp [reindex_equiv σW, reindex_equiv e, cols, extend, ↓_root_.funext_iff]
  -- For the standard frame, `det (η; x)` is the minor of `x` in the columns `e ∘ inr`.
  simpa [mean_eq, η, stackedDet_standardFrame, stackedDetProd, det_apply', evalCols, cols,
    ↓variableMinor] using h_average.symm

/-- The matrix obtained by eliminating the fixed rows of a stacked determinant.
Rewritten from `New.Rows.exists_eval_stackedDet_eq`. -/
def evalStackedDetMatrix (e : p ⊕ a ≃ m) (rows : List p) (cols : List a)
    (τ : InfinitePlace E) (x : InfinitePlace E × a × m → ℂ) : m → p → ℂ :=
  of.symm (detFromColsLeftFactor e.symm (fun i k ↦ x (τ, k, i)) rows cols)ᵀ

/-- The scalar obtained by eliminating the fixed rows of a stacked determinant.
Rewritten from `New.Rows.exists_eval_stackedDet_eq`. -/
def evalStackedDetScalar (e : p ⊕ a ≃ m) (rows : List p) (cols : List a)
    (τ : InfinitePlace E) (x : InfinitePlace E × a × m → ℂ) : ℂ :=
  detFromColsScalarFactor e.symm (fun i k ↦ x (τ, k, i)) rows cols

omit [NumberField E] in
/-- Evaluation of a stacked determinant in terms of the computed matrix and scalar.
Rewritten from `New.Rows.exists_eval_stackedDet_eq`. -/
lemma evalStackedDetFactors_spec (e : p ⊕ a ≃ m) (rows : List p) (cols : List a)
    (hr : ∀ i, i ∈ rows) (hc : ∀ i, i ∈ cols) (hn : cols.Nodup)
    (τ : InfinitePlace E) (x : InfinitePlace E × a × m → ℂ) (ξ : Matrix p m ℂ) :
    (stackedDet τ ξ e).eval x =
      evalStackedDetScalar e rows cols τ x * (ξ * of (evalStackedDetMatrix e rows cols τ x)).det := by
  let Z : Matrix m a ℂ := fun i k ↦ x (τ, k, i)
  let Y := detFromColsLeftFactor e.symm Z rows cols
  let d := detFromColsScalarFactor e.symm Z rows cols
  have hZ (X : Matrix m p ℂ) : ((fromCols X Z).submatrix id e.symm).det = d * (Y * X)ᵀ.det :=
    detFromColsFactors_spec e.symm Z rows cols hr hc hn X
  change (stackedDet τ ξ e).eval x = d * (ξ * Yᵀ).det
  have h_eval : (stackedDet τ ξ e).eval x =
      ((ξ.fromRows (of fun i k ↦ x (τ, i, k))).submatrix id e).det := by
    rw [stackedDet, RingHom.map_det]
    congr 1
    ext (i | i) k <;> simp
  rw [h_eval, ← transpose_transpose ξ, ← transpose_mul, ← hZ ξᵀ,
    ← det_transpose, ← det_submatrix_equiv_self e]
  simp [det_apply', fromCols, Z]

omit [DecidableEq n] [Fintype b] in
/-- Let `a` be non-empty and fix `f : p ⊕ l ≃ b`, `σW : m ⊕ l ≃ n`, `e : p ⊕ a ≃ m`. For `p × m`
matrices `ξ τ i`, indexed by `ι τ` at each infinite place `τ`, `stackedDetProd e ξ` is the product
of the determinants of `ξ τ i` stacked over an `a × m` matrix of variables, and `signedBlockDeterminantPoly f σW ξ`
the product of the `det (ξ τ i * y_τ)`, with `y_τ` an `m × p` block of variables, and a fixed
polynomial. Both are finite combinations, with the same coefficients, of the same polynomials for
the unitary translates `frame k τ i = standardFrame e * (k τ)ᵀ` of `standardFrame e`, the `p × m`
matrix `(1 0)`, with `k τ` in U(`m`). -/
lemma exists_stackedDetProd_eq_sum_unitary (f : p ⊕ l ≃ b) (σW : m ⊕ l ≃ n) (e : p ⊕ a ≃ m)
    {ι : InfinitePlace E → Type} [∀ τ : InfinitePlace E, Fintype (ι τ)] [Nonempty a]
    (ξ : (τ : InfinitePlace E) → ι τ → Matrix p m ℂ) :
    let frame (k : GInf E (1 : m → ℤˣ)) (τ : InfinitePlace E) (_ : ι τ) : Matrix p m ℂ :=
      standardFrame e * (k τ : Matrix m m ℂ)ᵀ
    ∃ c : GInf E (1 : m → ℤˣ) →₀ ℂ,
      (stackedDetProd e ξ =
        c.sum fun (k : GInf E (1 : m → ℤˣ)) (z : ℂ) ↦ z • stackedDetProd e (frame k)) ∧
      signedBlockDeterminantPoly f σW ξ =
        c.sum fun (k : GInf E (1 : m → ℤˣ)) (z : ℂ) ↦ z • signedBlockDeterminantPoly f σW (frame k) := by
  -- By irreducibility, `∏ det (ξ τ i * Y τ)` is such a combination, the same for all `Y`.
  intro frame
  have h_card : card p < card m := by simp [← card_congr e, Fintype.card_pos]
  obtain ⟨c, hc⟩ : ∃ c : GInf E (1 : m → ℤˣ) →₀ ℂ,
      ∀ (S : Type) [CommRing S] [Algebra ℂ S] (Y : InfinitePlace E → m → p → S),
        pairedDetProd Y ξ = c.sum fun k z ↦ z • pairedDetProd Y (frame k) :=
    exists_pairedDetProd_eq_sum_unitary h_card (e.injective.comp inl_injective) ξ
  refine ⟨c, MvPolynomial.funext fun x ↦ ?_, ?_⟩
  · -- At the point `x`, `stackedDetProd e` is a fixed multiple of the product for complex `Y τ`.
    obtain ⟨rows, -, hr⟩ := ValuationPairOps.exists_fullOrder p
    obtain ⟨cols, hn, hc_order⟩ := ValuationPairOps.exists_fullOrder a
    let Y (τ : InfinitePlace E) := evalStackedDetMatrix e rows cols τ x
    let d (τ : InfinitePlace E) := evalStackedDetScalar e rows cols τ x
    have hY (τ : InfinitePlace E) (ζ : Matrix p m ℂ) :
        (stackedDet τ ζ e).eval x = d τ * (ζ * of (Y τ)).det :=
      evalStackedDetFactors_spec e rows cols hr hc_order hn τ x ζ
    have h_eval (ζ : (τ : InfinitePlace E) → ι τ → Matrix p m ℂ) :
        (stackedDetProd e ζ).eval x =
          (∏ τ : InfinitePlace E, d τ ^ card (ι τ)) * pairedDetProd Y ζ := by
      simp [stackedDetProd, pairedDetProd, hY, prod_mul_distrib]
    simp [h_eval, hc ℂ Y, Finsupp.sum, mul_sum, mul_left_comm]
  · -- `signedBlockDeterminantPoly f σW` is a fixed polynomial times the product for the matrices of variables.
    simp only [signedBlockDeterminantPoly, hc, Finsupp.mul_sum, mul_smul_comm]

/-- The determinant polynomial `signedBlockDeterminantPoly` with every archimedean row matrix equal to the
coordinate frame `standardFrame e`. Each positive-block factor selects the rows of that frame;
the negative-block determinant retains the exponent of `signedBlockDeterminantPoly`.
Rewritten from `exists_mul_apply_eq_apply_matchedPoly`. -/
noncomputable def standardFrameDeterminantPoly (f : p ⊕ l ≃ b) (σW : m ⊕ l ≃ n) (e : p ⊕ a ≃ m)
    {ι : InfinitePlace E → Type} [∀ τ : InfinitePlace E, Fintype (ι τ)] :
    MvPolynomial (InfinitePlace E × n × b) ℂ :=
  signedBlockDeterminantPoly f σW (fun (τ : InfinitePlace E) (_ : ι τ) ↦ standardFrame e)

/-- The weighted real orbit whose circle mean compares the exchange datum with a determinant
polynomial. The comparison in the polynomial specification and in both class-sum statements uses
this same orbit. -/
noncomputable def standardDeterminantCircleOrbit (σW : m ⊕ l ≃ n) (e : p ⊕ a ≃ m)
    (ι : InfinitePlace E → Type) [∀ τ : InfinitePlace E, Fintype (ι τ)]
    (weilWeight : InfinitePlace E → ℤ) (v : PairFock E (blockSigns σW) (1 : a → ℤˣ)) (z : Circle) :
    PairFock E (blockSigns σW) (1 : a → ℤˣ) :=
  (z⁻¹ : ℂ) ^ (card a * ∑ τ, card (ι τ)) •
    realPairWeil weilWeight 0 (posBlockEmb σW (frameTorus E e z),
      fun _ : InfinitePlace E ↦ diagTorus 1 (const a z⁻¹)) v

/-- Specification of the expression from `exists_mul_apply_eq_apply_matchedPoly`. -/
lemma standardFrameDeterminantPoly_circleMean_and_eval (f : p ⊕ l ≃ b) (σW : m ⊕ l ≃ n) (e : p ⊕ a ≃ m)
    {ι : InfinitePlace E → Type} [∀ τ : InfinitePlace E, Fintype (ι τ)] {weilWeight : InfinitePlace E → ℤ}
    (hγ : weilWeight = fun τ : InfinitePlace E ↦ (Fintype.card l - Fintype.card (ι τ) : ℤ))
    [DecidableEq b] [Nonempty a] :
    let Q₀ := standardFrameDeterminantPoly f σW e (ι := ι)
    ∀ v : PairFock E (blockSigns σW) (1 : a → ℤˣ),
      ∃ c' : ℂ,
      (∀ ℓ : PairFock E (blockSigns σW) (1 : a → ℤˣ) →L[ℂ] ℂ,
        (∀ (u : GInf E (1 : a → ℤˣ)) (w : PairFock E (blockSigns σW) (1 : a → ℤˣ)),
          ℓ (realPairWeil weilWeight 0 (1, u) w) = ℓ w) →
        c' * ℓ (posFockVector σW
            (stackedDetProd e fun (τ : InfinitePlace E) (_ : ι τ) ↦ standardFrame e)) =
          (2 * Real.pi)⁻¹ • ∫ θ : ℝ in 0..2 * Real.pi,
            ℓ (standardDeterminantCircleOrbit σW e ι weilWeight v (Circle.exp θ))) ∧
      ∀ (ℓ : GInf E (blockSigns σW) → PairFock E (blockSigns σW) (1 : a → ℤˣ) →L[ℂ] ℂ)
        (ℓ' : MvPolynomial (InfinitePlace E × n × b) ℂ →ₗ[ℂ] ℂ),
      -- (a) `ℓ` is equivariant under the first group and invariant under the second
      (∀ (g : GInf E (blockSigns σW)) (x : GInf E (blockSigns σW) × GInf E (1 : a → ℤˣ))
          (w : PairFock E (blockSigns σW) 1),
        ℓ g (realPairWeil weilWeight 0 x w) = ℓ (g * x.1) w) →
      -- (b) `ℓ` at `v` matches `ℓ'` on the polynomial translates of `Q₀`
      (∀ (x : GInf E (blockSigns σW)) (Q : MvPolynomial (InfinitePlace E × n × b) ℂ),
        realPairWeil (s := blockSigns f) weilWeight 0 (1, x)
            (polyVector (realSigns E (homSigns (blockSigns f) (blockSigns σW))) Q₀) =
          polyVector (realSigns E (homSigns (blockSigns f) (blockSigns σW))) Q →
        ℓ x v = ℓ' Q) →
      ∀ η : (τ : InfinitePlace E) → ι τ → Matrix p m ℂ,
        c' * ℓ 1 (posFockVector σW (stackedDetProd e η)) = ℓ' (signedBlockDeterminantPoly (ι := ι) f σW η) := by
  -- Take `Q₀ = signedBlockDeterminantPoly η` for the standard frame `η`. On functionals invariant under the second
  -- group, the circle mean of `Ω v` is a multiple `c'` of the value at `stackedDetProd η`. This
  -- gives the identity for the unitary translates of `η`, and polarisation
  -- (`exists_stackedDetProd_eq_sum_unitary`) extends it to all matrices.
  let η (τ : InfinitePlace E) (_ : ι τ) : Matrix p m ℂ := standardFrame e
  let t : Circle → GInf E (1 : m → ℤˣ) := frameTorus E e
  let Ω := standardDeterminantCircleOrbit σW e ι weilWeight
  let c (τ : InfinitePlace E) : ℕ := card (ι τ)
  change
    ∀ v : PairFock E (blockSigns σW) (1 : a → ℤˣ),
      ∃ c' : ℂ,
      (∀ ℓ : PairFock E (blockSigns σW) (1 : a → ℤˣ) →L[ℂ] ℂ,
        (∀ (u : GInf E (1 : a → ℤˣ)) (w : PairFock E (blockSigns σW) (1 : a → ℤˣ)),
          ℓ (realPairWeil weilWeight 0 (1, u) w) = ℓ w) →
        c' * ℓ (posFockVector σW
            (stackedDetProd e fun (τ : InfinitePlace E) (_ : ι τ) ↦ standardFrame e)) =
          (2 * Real.pi)⁻¹ • ∫ θ : ℝ in 0..2 * Real.pi,
            ℓ (standardDeterminantCircleOrbit σW e ι weilWeight v (Circle.exp θ))) ∧
      ∀ (ℓ : GInf E (blockSigns σW) → PairFock E (blockSigns σW) (1 : a → ℤˣ) →L[ℂ] ℂ)
        (ℓ' : MvPolynomial (InfinitePlace E × n × b) ℂ →ₗ[ℂ] ℂ),
      -- (a) `ℓ` is equivariant under the first group and invariant under the second
      (∀ (g : GInf E (blockSigns σW)) (x : GInf E (blockSigns σW) × GInf E (1 : a → ℤˣ))
          (w : PairFock E (blockSigns σW) 1),
        ℓ g (realPairWeil weilWeight 0 x w) = ℓ (g * x.1) w) →
      -- (b) `ℓ` at `v` matches `ℓ'` on the polynomial translates of `Q₀`
      (∀ (x : GInf E (blockSigns σW)) (Q : MvPolynomial (InfinitePlace E × n × b) ℂ),
        realPairWeil (s := blockSigns f) weilWeight 0 (1, x)
            (polyVector (realSigns E (homSigns (blockSigns f) (blockSigns σW))) (signedBlockDeterminantPoly f σW η)) =
          polyVector (realSigns E (homSigns (blockSigns f) (blockSigns σW))) Q →
        ℓ x v = ℓ' Q) →
      ∀ η : (τ : InfinitePlace E) → ι τ → Matrix p m ℂ,
        c' * ℓ 1 (posFockVector σW (stackedDetProd e η)) = ℓ' (signedBlockDeterminantPoly (ι := ι) f σW η)
  refine fun v ↦
    (exists_mul_eq_circle_mean σW e hγ v (Ω := Ω v) fun _ ↦ rfl).imp
      fun c' hκ ↦ ⟨hκ, fun ℓ ℓ' hℓ h_match ↦ ?_⟩
  -- The identity for the translate of `η` by a unitary `k`.
  have h_unitary (k : GInf E (1 : m → ℤˣ)) :
      let ξ (τ : InfinitePlace E) (i : ι τ) : Matrix p m ℂ := η τ i * (k τ : Matrix m m ℂ)ᵀ
      c' * ℓ 1 (posFockVector σW (stackedDetProd e ξ)) = ℓ' (signedBlockDeterminantPoly f σW ξ) := by
    intro ξ
    -- By `realPairWeil_signedBlockDeterminantPoly`, `posBlockEmb σW (k * t z)` carries `signedBlockDeterminantPoly η` to a
    -- multiple of `signedBlockDeterminantPoly (z⁻¹ ^ 2 • ξ)`, so `h_match` applies.
    have h_frame (z : Circle) (τ : InfinitePlace E) (i : ι τ) :
        η τ i * ((k * t z) τ : Matrix m m ℂ)ᵀ = (z⁻¹ : Circle).val ^ 2 • ξ τ i := by
      simp [η, ξ, ← ext_iff, Matrix.mul_apply, t, standardFrame, frameTorus, mul_comm, ↓diagTorus,
        Matrix.one_apply, ↓diagonal_apply]
    have h_transl (z : Circle) : ℓ (posBlockEmb σW (k * t z)) v =
        ℓ' ((∏ τ, ((k * t z) τ : Matrix m m ℂ).det ^ c τ)⁻¹ •
          signedBlockDeterminantPoly f σW fun τ i ↦ (z⁻¹ : Circle).val ^ 2 • ξ τ i) := by
      exact h_match _ _ (by simp only [realPairWeil_signedBlockDeterminantPoly f σW hγ, h_frame, map_smul, c])
    calc
      _ = c' * ((∏ τ, (k τ : Matrix m m ℂ).det ^ c τ) • ℓ (posBlockEmb σW k))
            (posFockVector σW (stackedDetProd e η)) := by
        simpa [hℓ, c] using congrArg (fun w ↦ c' * ℓ (posBlockEmb σW k) w)
          (realPairWeil_stackedDetProd σW e hγ η k⁻¹ 1)
      _ = (2 * π)⁻¹ • ∫ θ in 0..2 * π,
            ((∏ τ, (k τ : Matrix m m ℂ).det ^ c τ) • ℓ (posBlockEmb σW k)) (Ω v (.exp θ)) :=
        hκ _ (by simp [hℓ])
      _ = ℓ' (signedBlockDeterminantPoly f σW ξ) := by
        -- The integrand is constant: the powers of `z` and of `det k` cancel.
        have h_integrand (z : Circle) :
            ((∏ τ, (k τ : Matrix m m ℂ).det ^ c τ) • ℓ (posBlockEmb σW k)) (Ω v z) =
              ℓ' (signedBlockDeterminantPoly f σW ξ) := by
          simp [Ω, standardDeterminantCircleOrbit, hℓ, h_transl, signedBlockDeterminantPoly_smul, t, det_frameTorus, c, pow_mul,
            ← prod_pow_eq_pow_sum, ← map_mul, mul_pow, prod_mul_distrib]
          -- What is left is an equation between powers of `z` and of `det k τ ≠ 0`.
          field_simp [↓prod_ne_zero_iff, GeneralLinearGroup.det_ne_zero]
          simp [pow_add, ← pow_mul, mul_pow, prod_mul_distrib, mul_comm, mul_left_comm, mul_assoc]
        simp [field, h_integrand]
  -- Both sides are linear in the polynomials, so the identity passes to combinations.
  intro ξ
  obtain ⟨w, h_stacked, h_matched⟩ := exists_stackedDetProd_eq_sum_unitary f σW e ξ
  simp only [h_stacked, h_matched, map_finsuppSum, map_smul, Finsupp.mul_sum, mul_smul_comm]
  exact Finsupp.sum_congr fun k _ ↦ congrArg (w k • ·) (h_unitary k)

end New.Exchange

end RealMatching

section ExplicitMatching

open MeasureTheory New WeilData Fock Fintype Space NumberField Rows

namespace New.Exchange

variable {E : Type} [Field E] [CMType E] [WeilData E] {n m a b p l : Type}
  [Fintype n] [DecidableEq n] [Fintype m] [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
  [Fintype p] [DecidableEq p] [Fintype l] [DecidableEq l]

/-- The theta functional for a modulus datum is the lift functional of the constant function
composed with tensoring against the finite datum.
Rewritten from `exists_clm_eq_thetaIntegral_modDatum`. -/
noncomputable def modDatumThetaFunctional {s : n → ℤˣ} (S : Space E n s) (α β : AutChar E)
    {𝔪 : Modulus E} (Φ : Matrix a n 𝔪.ResidueRing → ℂ) (g : G E s) :
    PairFock E s (1 : a → ℤˣ) →L[ℂ] ℂ :=
  let V := stdSpace E a
  let φ := schrodingerOp (S.hom V) 𝔪.places (𝔪.liftFn (Φ ∘ vecToMatrix)) (vacElem _)
  (pairThetaKer S V α β).swap.liftFunctional (fun _ ↦ 1) g ∘L (integrated (S.hom V)).flip φ

/-- Evaluating on the real datum gives the theta integral over the definite group.
Rewritten from `exists_clm_eq_thetaIntegral_modDatum`. -/
lemma modDatumThetaFunctional_apply {s : n → ℤˣ} (S : Space E n s) (α β : AutChar E)
    {𝔪 : Modulus E} (Φ : Matrix a n 𝔪.ResidueRing → ℂ) (g : G E s)
    (w : PairFock E s (1 : a → ℤˣ)) :
    modDatumThetaFunctional S α β Φ g w =
      thetaIntegral S (stdSpace E a) α β (modDatum S (stdSpace E a) 𝔪 Φ w) g := by
  have h_one : (fun _ : G E (1 : a → ℤˣ) ↦ (1 : ℂ)) ∈ (stdSpace E a).rapidFunctions :=
    (isAutomorphic_const _ 1).mem_rapidFunctions fun _ _ ↦ rfl
  simp [modDatumThetaFunctional, ← (pairThetaKer S (stdSpace E a) α β).swap.liftFunctional_apply h_one,
    lift, thetaIntegral, modDatum, pairTheta]

omit [Fintype a] [DecidableEq a] in
/-- Let `𝔪` not be the unit ideal, and let `Φ`, `Ψ` be matched functions for `χ` (`AreMatched`). Fix
`g` in `G E t`. Integrate over the quotient of `G E s` by the rational points of `S`
(`quotMeasure`). The integrand is the theta kernel `modKernel` of `(S, T)` at `(x, g)`, twisted by
`α`, `β`, with data `Ψ`, `Q`. The integral is a linear form `ℓ` in the polynomial `Q`.
Rewritten from `exists_linearMap_eq_integral_modKernel` to give the value explicitly. -/
noncomputable def modKernelIntegralForm {s : b → ℤˣ} {t : n → ℤˣ} (S : Space E b s)
    (T : Space E n t) (α β : AutChar E) {𝔪 : Modulus E} (h𝔪 : Nonempty 𝔪.places) {σ : b ⊕ a ≃ n}
    {χ : MulChar 𝔪.ResidueRing ℂ} {Φ : Matrix a n 𝔪.ResidueRing → ℂ}
    {Ψ : Matrix n b 𝔪.ResidueRing → ℂ} (h_matched : AreMatched ⊤ σ χ Φ Ψ) (g : G E t) :
    MvPolynomial (InfinitePlace E × n × b) ℂ →ₗ[ℂ] ℂ :=
  have hΨ (y : Matrix n b 𝔪.ResidueRing) (hy : Ψ y ≠ 0) : HasLeftInv y := by
    obtain ⟨k, -, rfl⟩ := h_matched.supp_right y hy -- `y` is the matrix of first columns of `k`
    exact ⟨invFirstRows σ k, invFirstRows_mul_firstCols σ k⟩
  have h_int (Q : MvPolynomial (InfinitePlace E × n × b) ℂ) :
      Integrable (fun x : G E s ↦ modKernelBilin S T α β 𝔪 x g Ψ Q) S.quotMeasure :=
    (isRapid_modKernel S T α β h𝔪 hΨ Q g).integrable (by fun_prop [modKernel])
  { toFun Q := ∫ x : G E s, modKernelBilin S T α β 𝔪 x g Ψ Q ∂S.quotMeasure
    map_add' Q Q' := by simp only [map_add, integral_add (h_int Q) (h_int Q')]
    map_smul' c Q := by simp [integral_const_mul] }

omit [Fintype a] [DecidableEq a] in
/-- Specification of the expression from `exists_linearMap_eq_integral_modKernel`. -/
lemma modKernelIntegralForm_spec {s : b → ℤˣ} {t : n → ℤˣ} (S : Space E b s)
    (T : Space E n t) (α β : AutChar E) {𝔪 : Modulus E} (h𝔪 : Nonempty 𝔪.places) {σ : b ⊕ a ≃ n}
    {χ : MulChar 𝔪.ResidueRing ℂ} {Φ : Matrix a n 𝔪.ResidueRing → ℂ}
    {Ψ : Matrix n b 𝔪.ResidueRing → ℂ} (h_matched : AreMatched ⊤ σ χ Φ Ψ) (g : G E t) :
    let ℓ := modKernelIntegralForm S T α β h𝔪 h_matched g
    ∀ Q : MvPolynomial (InfinitePlace E × n × b) ℂ,
        ℓ Q = ∫ x : G E s, modKernel S T α β 𝔪 Ψ Q x g ∂S.quotMeasure := by
  -- `Ψ` lives on left invertible matrices, so the kernels are rapidly decreasing, hence integrable.
  exact fun _ ↦ rfl

/-- Let `W` have `card l` negative signs and let `I_a` be the positive definite standard space
`stdSpace E a`. Let the character `α` be tame for `(𝔪, χ)` of weight `card l - card (ι τ)`. Let `Φ`
have a matched function `Ψ` for `χ⁻¹` (`AreMatched`): for invertible `k` modulo `𝔪` they vanish off
the rows `a` of `k⁻¹` and the columns `b` of `k` respectively, with `Φ = χ⁻¹ (det k) Ψ` there. Take
the theta kernel `modKernel` of `(W, I_a)` with the characters `α`, `1` and the data `Φ`,
`stackedDetProd e η`; `modKernelStdSpace` is its restriction to the finite points `h` of `U(I_a)`.
The integral of the kernel over `U(I_a)` is the class sum of this restriction: the sum of its values
over the double cosets of the rational points and of the integral finite points `stdLevel E a`, each
divided by the number of automorphisms of the class. -/
lemma integral_modKernel_stackedDetProd (σW : m ⊕ l ≃ n) (W : Space E n (blockSigns σW))
    (σ : b ⊕ a ≃ n) (e : p ⊕ a ≃ m)
    {ι : InfinitePlace E → Type} [∀ τ : InfinitePlace E, Fintype (ι τ)]
    {𝔪 : Modulus E} {α : AutChar E} {χ : MulChar 𝔪.ResidueRing ℂ}
    (h_tame : IsTameFor 𝔪 α (fun τ : InfinitePlace E ↦ card l - card (ι τ)) χ)
    (η : (τ : InfinitePlace E) → ι τ → Matrix p m ℂ)
    {Φ : Matrix a n 𝔪.ResidueRing → ℂ} {Ψ : Matrix n b 𝔪.ResidueRing → ℂ}
    (h_matched : AreMatched ⊤ σ χ⁻¹ Φ Ψ) (g : G E (blockSigns σW)) :
    ∫ h : G E (1 : a → ℤˣ), modKernel W (stdSpace E a) α 1 𝔪 Φ
        (renameRowsCols id (σW ∘ Sum.inl) (stackedDetProd e η)) g h ∂(stdSpace E a).quotMeasure =
      stdClassSum (stdLevel E a) fun h : Gf E a ↦
        modKernelStdSpace W α 1 𝔪 Φ (renameRowsCols id (σW ∘ Sum.inl) (stackedDetProd e η)) g h := by
  classical
  set Q : MvPolynomial (InfinitePlace E × a × n) ℂ :=
    renameRowsCols id (σW ∘ Sum.inl) (stackedDetProd e η)
  set K : G E (1 : a → ℤˣ) → ℂ := modKernel W (stdSpace E a) α 1 𝔪 Φ Q g with hK
  -- The kernel is invariant under right translation by the real points and by `stdLevel E a`, so
  -- its integral is a class sum. `h_weight` is the instance that `pairWeil_integrated_right` reads.
  obtain ⟨ψ, (h_weight : α.HasWeight _ ψ), -⟩ := h_tame.2
  -- The kernel does not depend on the real part of `h`, since `U(I_a)(ℝ)` fixes the vector of `Q`.
  have h_real (u : GInf E (1 : a → ℤˣ)) (h : Gf E a) : K (u, h) = K (1, h) := by
    have h_fixed : realPairWeil (s := blockSigns σW)
        (fun τ : InfinitePlace E ↦ (card l - card (ι τ) : ℤ)) 0 (1, u) (polyVector _ Q) =
        polyVector _ Q := by
      simpa using realPairWeil_stackedDetProd σW e rfl η 1 u
    simp only [hK, modKernel, modDatum]
    conv_rhs => rw [← h_fixed, ← pairWeil_integrated_right α, ← pairTheta_mul]
    simp
  -- Translation by `k` in `stdLevel E a` replaces `Φ` by `α (det k) Φ (k⁻¹ ·)`, which is `Φ` since
  -- `α (det k) = χ (det k)` and `Φ (k⁻¹ y) = χ (det k)⁻¹ Φ y`.
  have h_level : stdLevel E a ≤ rightStabilizer fun h : Gf E a ↦ K (1, h) := by
    intro k hk h
    have h_datum : ((α.val (detFin (1 : a → ℤˣ) k) : ℂ) •
        fun y : Matrix a n 𝔪.ResidueRing ↦ Φ ((𝔪.reductionGL ⟨k, hk⟩)⁻¹.val * y)) = Φ :=
          funext fun y ↦
      by simpa [h_tame.apply_det ⟨k, hk⟩, χ.inv_apply, Ring.inverse_inverse] using
        h_matched.left_mul (g := (𝔪.reductionGL ⟨k, hk⟩)⁻¹) (x := y) (by simp [mem_intGL])
    simp only [hK, modKernel_mul_stdLevel_right W (stdSpace E a) α 1 𝔪 ⟨k, hk⟩ Φ Q g 1 h, h_datum]
  have h_left : (stdSpace E a).Γ.FixesLeft K := (pairThetaKer W _ α 1).swap.theta_rat_mul
  rw [integral_quotMeasure_eq_classSum h_left (fun h ↦ integral_eq_const (.of_forall (h_real · h)))
    (stdLevel E a) h_level (by fun_prop [modKernel])]
  simp [hK]

open scoped Classical in
/-- Let `W` and `V'` both have `card l` negative signs (`σW` and `f` split their bases by sign), let
`I_a` be the positive definite standard space `stdSpace E a` with `a` non-empty, and let `σ` give
`n = b ⊕ a`; `e` orders the columns of the determinants, of which `ι τ` indexes those at the place
`τ`. There is a polynomial `Q₀` such that every real datum `v`, a vector in the Fock space
`PairFock` of `(W, I_a)`, has a number `c'` with the following property. Let the character `α` be
tame for `(𝔪, χ)` of weight `card l - card (ι τ)`, let `Φ`, `Ψ` be matched functions for `χ⁻¹`, and
suppose that at every point the theta integral over `U(I_a)` with datum `Φ`, `v` is `c` times the
integral over `U(V')` of the kernel with data `Ψ`, `Q₀`. Then `c'` times the class sum for `Φ`,
`stackedDetProd e η` is `c` times the integral for `Ψ`, `signedBlockDeterminantPoly f σW η`. Here
`stackedDetProd e η` is the product of the determinants of the `p × m` matrices `η τ i` stacked over
the variables `a × m`, and `signedBlockDeterminantPoly f σW η` the product of the `det (η τ i * y_τ)`, with `y_τ`
the block of `n × b` variables with both signs `+1`, and of powers of the determinants of the blocks
with both signs `-1`. The class sum `stdClassSum` runs over the double cosets of the finite points
of `U(I_a)` by the rational points and the integral points `stdLevel E a`, each weighted by the
inverse of its number of automorphisms.
Rewritten from `exists_stdClassSum_eq_of_exchange` for `standardFrameDeterminantPoly`. -/
lemma standardFrameDeterminantPoly_classSum (f : p ⊕ l ≃ b) (V' : Space E b (blockSigns f))
    (σ : b ⊕ a ≃ n) (e : p ⊕ a ≃ m) (σW : m ⊕ l ≃ n) (W : Space E n (blockSigns σW))
    (ι : InfinitePlace E → Type) [∀ τ : InfinitePlace E, Fintype (ι τ)] [Nonempty a] :
    let Q₀ := standardFrameDeterminantPoly f σW e (ι := ι)
    ∀ v : PairFock E (blockSigns σW) (1 : a → ℤˣ), ∃ c' : ℂ,
      (∀ ℓ : PairFock E (blockSigns σW) (1 : a → ℤˣ) →L[ℂ] ℂ,
        (∀ (u : GInf E (1 : a → ℤˣ)) (w : PairFock E (blockSigns σW) (1 : a → ℤˣ)),
          ℓ (realPairWeil (fun τ : InfinitePlace E ↦ (card l - card (ι τ) : ℤ)) 0 (1, u) w) = ℓ w) →
        c' * ℓ (posFockVector σW
            (stackedDetProd e fun (τ : InfinitePlace E) (_ : ι τ) ↦ standardFrame e)) =
          (2 * Real.pi)⁻¹ • ∫ θ : ℝ in 0..2 * Real.pi,
            ℓ (standardDeterminantCircleOrbit σW e ι (fun τ : InfinitePlace E ↦ (card l - card (ι τ) : ℤ)) v (Circle.exp θ))) ∧
      ∀ {𝔪 : Modulus E} {α : AutChar E} {χ : MulChar 𝔪.ResidueRing ℂ},
      IsTameFor 𝔪 α (fun τ : InfinitePlace E ↦ card l - card (ι τ)) χ →
      ∀ {Φ : Matrix a n 𝔪.ResidueRing → ℂ} {Ψ : Matrix n b 𝔪.ResidueRing → ℂ},
        AreMatched ⊤ σ χ⁻¹ Φ Ψ →
      ∀ c : ℂ,
        (∀ y : G E (blockSigns σW),
          thetaIntegral W (stdSpace E a) α 1 (modDatum W (stdSpace E a) 𝔪 Φ v) y =
            c * ∫ x : G E (blockSigns f), modKernel V' W α α 𝔪 Ψ Q₀ x y ∂V'.quotMeasure) →
        ∀ (η : (τ : InfinitePlace E) → ι τ → Matrix p m ℂ) (g : G E (blockSigns σW)),
          c' * stdClassSum (stdLevel E a) (fun h : Gf E a ↦
              modKernelStdSpace W α 1 𝔪 Φ (renameRowsCols id (σW ∘ Sum.inl) (stackedDetProd e η)) g
                h) =
            c * ∫ x : G E (blockSigns f),
              modKernel V' W α α 𝔪 Ψ (signedBlockDeterminantPoly f σW η) x g ∂V'.quotMeasure := by
  -- Both sides of the hypothesis are functionals of the real datum, so
  -- `standardFrameDeterminantPoly` moves it from `v`, `Q₀` to the products of
  -- determinants. The integral over `U(I_a)` is then a class sum.
  classical
  let Q₀ := standardFrameDeterminantPoly f σW e (ι := ι)
  have h_match_real := standardFrameDeterminantPoly_circleMean_and_eval f σW e (ι := ι) rfl
  refine fun v ↦ (h_match_real v).imp fun c' ⟨h_mean, hc'⟩ ↦ ⟨h_mean, ?_⟩
  intro 𝔪 α χ h_tame Φ Ψ h_matched c h_exchange η g
  -- The two functionals: `L (g * (y, 1))` of the real datum on the left and `ℓ'` of the polynomial
  -- on the right. `h_weight` is the instance that `pairWeil_integrated` reads.
  obtain ⟨ψ, (h_weight : α.HasWeight _ ψ), -⟩ := h_tame.2
  let L := modDatumThetaFunctional (a := a) W α 1 Φ
  have hL (x : G E (blockSigns σW)) (w : PairFock E (blockSigns σW) 1) :
      L x w = thetaIntegral W (stdSpace E a) α 1 (modDatum W (stdSpace E a) 𝔪 Φ w) x :=
    modDatumThetaFunctional_apply W α 1 Φ x w
  let ℓ' := modKernelIntegralForm V' W α α h_tame.1 h_matched g
  have hℓ' := modKernelIntegralForm_spec V' W α α h_tame.1 h_matched g
  have h_equivariant (y : GInf E (blockSigns σW))
      (z : GInf E (blockSigns σW) × GInf E (1 : a → ℤˣ)) (w : PairFock E (blockSigns σW) 1) :
      L (g * (y, 1)) (realPairWeil (fun τ ↦ card l - card (ι τ)) 0 z w) =
        L (g * (y * z.1, 1)) w := by
    simp [hL, modDatum, ← pairWeil_integrated W (stdSpace E a) α 1, thetaIntegral_pairWeil,
      mul_assoc]
  have h_match : c' * L (g * (1, 1)) (posFockVector σW (stackedDetProd e η)) =
      (c • ℓ') (signedBlockDeterminantPoly f σW η) := by
    refine hc' (fun y ↦ L (g * (y, 1))) (c • ℓ') h_equivariant (fun y Q hQ ↦ ?_) η
    -- If `y` carries `Q₀` to `Q`, this is the hypothesis at `g * (y, 1)`.
    have h_translate (x : G E (blockSigns f)) :
        modKernel V' W α α 𝔪 Ψ Q₀ x (g * (y, 1)) = modKernel V' W α α 𝔪 Ψ Q x g := by
      simp [Q₀, modKernel, modDatum, ← hQ, ← pairWeil_integrated_right α α, ← pairTheta_mul]
    show L (g * (y, 1)) v = c * ℓ' Q
    rw [hL, h_exchange, hℓ']
    congr 1
    exact integral_congr_ae (.of_forall h_translate)
  rw [← integral_modKernel_stackedDetProd σW W σ e h_tame η h_matched g, ← hℓ']
  rw [hL, Prod.mk_one_one, mul_one] at h_match
  exact h_match

open scoped Classical in
/-- Explicit exchange of theta kernels with the positive definite standard partner `I_a`.
Let `W` have rank `n` and let `V'` have rank `b`, with `l` negative signs in each. The rank
relations are
`n = m + l = a + b = 2*l + 2*s₀`,
`m = p + a`, `b = p + l`, `a = b + 2*gap`, and `1 ≤ s₀`.
The equivalences `σW` and `f` identify the positive and negative blocks of `W` and `V'`;
`σ` orders the two partners' indices in `W`, and `e` orders the columns of the determinants.
The index `ι τ` counts the determinants at the place `τ`. The standard characters are
`υ ^ l` on `W` and `V'`, and `1` on `I_a`, with `υ = upsilonU1`.

The normalization multiplier `K` is positive. The comparison `c'` may be zero. It scales the
determinant-polynomial Fock vector to the circle mean of the real exchange datum when tested against
the invariant functionals using the displayed circle average. Every character `α` of weight
`-card (ι τ)` that is tamely ramified exactly at the places of `𝔪 ≠ 1`, with character `χ` of the
residue ring, has a number `c` with (a) and (b). (a) `c ≠ 0` and `‖c‖² = K * lValueProd 𝔪.places ν⁻¹ gap` for
`ν = α / υ ^ s₀`. Here `lValueProd 𝔪.places ν d`, for a character `ν`, is the norm factor
`(∏_{w ∣ 𝔪} Nw) ^ (d ^ 2)` times `∏_{1 ≤ z ≤ d} |L^S(z, ν)| ^ 2`, where `L^S(z, ν)` is the Euler
product at `z` of the base change of `ν` outside the places `S` of `𝔪` and their conjugates.
(b) For all matrices `η`, all `g` and all matched functions `Φ`, `Ψ` for `χ⁻¹` (`AreMatched`: for
invertible `k` modulo `𝔪` they vanish off the rows `a` of `k⁻¹` and the columns `b` of `k`
respectively, with `Φ = χ⁻¹ (det k) Ψ` there), the number `c'` times the class sum at the level
`stdLevel E a` over finite points `h` of `U(I_a)` of `α (det h)` times the kernel of `(W, I_a)` with
data `Φ`, `stackedDetProd e η` (read in the variables `a × n` through `σW`) equals `c α (det g)`
times the integral over `x` in `U(V')` of `α (det x)⁻¹` times the kernel of `(V', W)` with data `Ψ`,
`signedBlockDeterminantPoly f σW η`. The first polynomial is the product of the determinants of `η τ k` stacked over
the `a × m` matrix of variables; the second is the product of the `det (η τ k * y_τ)`, for `y_τ` the
`m × p` block of variables with positive signs, and of powers of the determinants of the `l × l`
blocks with negative signs. -/
theorem exists_twistedClassSum_comparison (σW : m ⊕ l ≃ n) (W : Space E n (blockSigns σW))
    (f : p ⊕ l ≃ b) (V' : Space E b (blockSigns f)) (σ : b ⊕ a ≃ n) (e : p ⊕ a ≃ m)
    {gap s₀ : ℕ} (hd : card a = card b + 2 * gap)
    (hs₀ : card n = 2 * card l + 2 * s₀) (hs₀_pos : 1 ≤ s₀)
    (ι : InfinitePlace E → Type) [∀ τ : InfinitePlace E, Fintype (ι τ)] :
    ∃ K > (0 : ℝ),
      ∃ (v : PairFock E (blockSigns σW) (1 : a → ℤˣ)) (c' : ℂ), IsSchwartzVector v ∧
      (∀ ℓ : PairFock E (blockSigns σW) (1 : a → ℤˣ) →L[ℂ] ℂ,
        (∀ (u : GInf E (1 : a → ℤˣ)) (w : PairFock E (blockSigns σW) (1 : a → ℤˣ)),
          ℓ (realPairWeil (fun τ : InfinitePlace E ↦ (card l - card (ι τ) : ℤ)) 0 (1, u) w) = ℓ w) →
        c' * ℓ (posFockVector σW
            (stackedDetProd e fun (τ : InfinitePlace E) (_ : ι τ) ↦ standardFrame e)) =
          (2 * Real.pi)⁻¹ • ∫ θ : ℝ in 0..2 * Real.pi,
            ℓ (standardDeterminantCircleOrbit σW e ι (fun τ : InfinitePlace E ↦ (card l - card (ι τ) : ℤ)) v (Circle.exp θ))) ∧
      ∀ {𝔪 : Modulus E} {α : AutChar E} {χ : MulChar 𝔪.ResidueRing ℂ},
      IsTameFor 𝔪 α (fun τ : InfinitePlace E ↦ -card (ι τ)) χ →
      ∃ c : ℂ,
        -- (a) the size of `c`
        c ≠ 0 ∧ ‖c‖ ^ 2 = K *
          lValueProd 𝔪.places (α / upsilonU1 ^ s₀)⁻¹ gap ∧
        -- (b) the class sum for `I_a` against the integral over the group of `V'`
        ∀ (η : (τ : InfinitePlace E) → ι τ → Matrix p m ℂ) (g : G E (blockSigns σW))
          (Φ : Matrix a n 𝔪.ResidueRing → ℂ) (Ψ : Matrix n b 𝔪.ResidueRing → ℂ),
            AreMatched ⊤ σ χ⁻¹ Φ Ψ →
          c' * stdClassSum (stdLevel E a) (fun h : Gf E a ↦
              α.val (detFin (1 : a → ℤˣ) h) *
                modKernelStdSpace W (upsilonU1 ^ card l) 1 𝔪 Φ
                  (renameRowsCols id (σW ∘ Sum.inl) (stackedDetProd e η)) g h) =
            c * α.val g.det *
              ∫ x : G E (blockSigns f),
                (α.val x.det : ℂ)⁻¹ *
                  modKernel V' W (upsilonU1 ^ card l) (upsilonU1 ^ card l) 𝔪 Ψ
                    (signedBlockDeterminantPoly f σW η) x g ∂V'.quotMeasure := by
  -- The exchange identity for the polynomial `Q₀` gives the positive scale, the real datum
  -- `v` and coefficient `c`. The class-sum lemma moves it to the products of determinants,
  -- at the cost of the factor `c'`.
  classical
  have h_card : card n = card b + card a := by rw [← card_congr σ, card_sum]
  have h_neg : negCount (blockSigns σW) = card l := by simp [negCount]
  have h_nonempty : Nonempty a := card_pos_iff.1 (by omega)
  let Q₀ := standardFrameDeterminantPoly f σW e (ι := ι)
  have h_transfer := standardFrameDeterminantPoly_classSum f V' σ e σW W ι
  obtain ⟨K, hK, v, hv, h_exch⟩ :=
    exchange_identity W (stdSpace E a) V' σ (by simp [negCount]) hd
      (μ := fun τ : InfinitePlace E ↦ card (ι τ) + s₀) ⟨by omega, fun τ ↦ by omega⟩
      fun k : ℕ ↦ fockMoment_polyVector_ne_top k Q₀
  obtain ⟨c', h_mean, hc'⟩ := h_transfer v
  refine ⟨K, hK, v, c', hv, h_mean, fun {𝔪 α χ} hα ↦ ?_⟩
  set ν : AutChar E := α / upsilonU1 ^ s₀ with hν
  have h_tame_inv : IsTameFor 𝔪 ν⁻¹ (fun τ : InfinitePlace E ↦ card (ι τ) + s₀) χ⁻¹ := by
    rw [hν, inv_div, div_eq_inv_mul]
    simpa [Pi.add_def, Pi.neg_def] using hα.inv.mul (hasWeight_upsilonU1_pow s₀)
  obtain ⟨c, hc_ne, hc_norm, hc⟩ := h_exch 𝔪 ν⁻¹ χ⁻¹ h_tame_inv
  refine ⟨c, hc_ne, hc_norm, fun η g Φ Ψ h_matched ↦ ?_⟩
  -- In the exchange identity `W` and `V'` have the character `rankCharacter = υ ^ l α`, and `I_a` has `1`.
  set rankCharacter : AutChar E := upsilonU1 ^ card l * α with hγ
  have h_tame : IsTameFor 𝔪 rankCharacter (fun τ : InfinitePlace E ↦ card l - card (ι τ)) χ := by
    rw [hγ, mul_comm]
    simpa [Pi.add_def, neg_add_eq_sub] using hα.mul (hasWeight_upsilonU1_pow (card l))
  have h_rank : rankTwist ν⁻¹⁻¹ n = rankCharacter := by
    rw [inv_inv, rankTwist, show card n / 2 = s₀ + card l by omega, pow_add, ← mul_assoc, hν,
      div_mul_cancel, mul_comm]
  have h_split : (1 : AutChar E).spaceChar (card a) * rankCharacter.spaceChar (card b) = ν⁻¹.baseChange⁻¹ := by
    rw [← map_inv, ← spaceChar_rankTwist (n := n) ⟨card l + s₀, by omega⟩, h_rank, h_card]
    simp [AutChar.spaceChar, pow_add, mul_comm (υ ^ card a)⁻¹, mul_assoc]
  have h_exchange (y : G E (blockSigns σW)) :
      thetaIntegral W (stdSpace E a) rankCharacter 1 (modDatum W (stdSpace E a) 𝔪 Φ v) y =
        c * ∫ x : G E (blockSigns f), modKernel V' W rankCharacter rankCharacter 𝔪 Ψ Q₀ x y ∂V'.quotMeasure := by
    simpa only [h_rank, modKernel] using hc 1 rankCharacter h_split Φ Ψ h_matched y
  -- Twisting the standard characters by `α` multiplies the kernels by values of `α`.
  have h_left (Q : MvPolynomial (InfinitePlace E × a × n) ℂ) (h : Gf E a) :
      α.val (detFin (1 : a → ℤˣ) h) * modKernelStdSpace W (upsilonU1 ^ card l) 1 𝔪 Φ Q g h =
        modKernelStdSpace W rankCharacter 1 𝔪 Φ Q g h := by
    simpa using (modKernel_twist W (stdSpace E a) (upsilonU1 ^ card l) 1 𝔪 α 1 Φ Q g (1, h)).symm
  have h_right (Q : MvPolynomial (InfinitePlace E × n × b) ℂ) (x : G E (blockSigns f)) :
      α.val g.det * ((α.val x.det : ℂ)⁻¹ *
          modKernel V' W (upsilonU1 ^ card l) (upsilonU1 ^ card l) 𝔪 Ψ Q x g) =
        modKernel V' W rankCharacter rankCharacter 𝔪 Ψ Q x g := by
    rw [modKernel_twist, div_eq_mul_inv, mul_assoc]
  rw [mul_assoc c, ← integral_const_mul]
  simp only [h_left, h_right]
  exact hc' h_tame h_matched c h_exchange η g

/-- Exchange a multiple of the class sum for `I_a` with the integral over `[U(V')]`.
The ranks are `n = m + l = b + a`, `m = p + a`, `b = p + l`, `a = b + 2*gap`, and
`2*l + 2 ≤ n`. The spaces `W` and `V'` each have `l` negative signs, and `I_a` is positive
definite. The orderings `σW`, `f`, `σ`, and `e` have the same roles as in
`exists_twistedClassSum_comparison`. The finite sets `ι τ` index the determinants at the infinite
places, and `η` gives a `p × m` matrix for each of them.

There is a number `C`, which may be `0`, with the following property. Every character `α` of weight
`l - card (ι τ)` that is tame for `(𝔪, χ)` has a number `c` with (a) and (b). (a)
`‖c‖² = C / lValueProd 𝔪.places ν gap` for `ν = α⁻¹ υ ^ (b + gap)`, where `υ` is `upsilonU1`, the
character of the Weil data on `U(1)`, and the denominator, which is non-zero here, is `(∏_{w ∣ 𝔪}
Nw) ^ (gap ^ 2) * ∏_{1 ≤ z ≤ gap} |L^S(z, ν)| ^ 2`, with `L^S` the Euler product of the base change of
`ν` outside the places `S` of `𝔪` and their conjugates. (b) Let `η`, `β`, `g` be given and let `Φ`,
`Ψ` be matched functions for `χ⁻¹` (`AreMatched`: for invertible `k` modulo `𝔪` they vanish off the
rows `a` of `k⁻¹` and the columns `b` of `k` respectively, with `Φ = χ⁻¹ (det k) Ψ` there). Then `c`
times the class sum over `U(I_a)` of the kernel of `(W, I_a)` with characters `α`, `β` and data `Φ`,
`stackedDetProd e η` equals the integral over `U(V')` of the kernel of `(V', W)` with characters
`α / β`, `α` and data `Ψ`, `signedBlockDeterminantPoly f σW η`. -/
lemma exists_classSum_eq_thetaIntegral_up_to_scale {s : n → ℤˣ} (W : Space E n s) (f : p ⊕ l ≃ b)
    (V' : Space E b (blockSigns f)) (σ : b ⊕ a ≃ n) (e : p ⊕ a ≃ m) (σW : m ⊕ l ≃ n)
    (hj : s = blockSigns σW) {gap : ℕ} (hd : card a = card b + 2 * gap) (hn : 2 * card l + 2 ≤ card n)
    (ι : InfinitePlace E → Type) [∀ τ : InfinitePlace E, Fintype (ι τ)] :
    ∃ C : ℝ,
      ∀ {𝔪 : Modulus E} {α : AutChar E} {χ : MulChar 𝔪.ResidueRing ℂ},
      IsTameFor 𝔪 α (fun τ : InfinitePlace E ↦ card l - card (ι τ)) χ →
      ∃ c : ℂ,
        -- (a) the size of the constant
        ‖c‖ ^ 2 = C / lValueProd 𝔪.places (α⁻¹ * upsilonU1 ^ (card b + gap)) gap ∧
        -- (b) `c` times the class sum for `I_a` is the integral over the group of `V'`
        ∀ (η : (τ : InfinitePlace E) → ι τ → Matrix p m ℂ)
          {Φ : Matrix a n 𝔪.ResidueRing → ℂ} {Ψ : Matrix n b 𝔪.ResidueRing → ℂ},
            AreMatched ⊤ σ χ⁻¹ Φ Ψ →
          ∀ (β : AutChar E) (g : G E s),
          c * stdClassSum (stdLevel E a) (fun h : Gf E a ↦
              modKernelStdSpace W α β 𝔪 Φ (renameRowsCols id (σW ∘ Sum.inl) (stackedDetProd e η)) g
                h) =
            ∫ x : G E (blockSigns f),
              modKernel V' W (α / β) α 𝔪 Ψ (signedBlockDeterminantPoly f σW η) x g ∂V'.quotMeasure := by
  -- Apply `exists_twistedClassSum_comparison` to `α₀ = α / υ ^ l` and divide by `c₀`;
  -- both kernels differ from the standard ones by values of `α₀` and by `β (det g)⁻¹`.
  subst hj
  have h_card : card n = card b + card a := by rw [← card_congr σ, card_sum]
  obtain ⟨s₀, hs₀⟩ : ∃ s₀ : ℕ, card b + gap = s₀ + card l := ⟨card b + gap - card l, by omega⟩
  obtain ⟨K, -, -, c', -, -, h_data⟩ :=
    exists_twistedClassSum_comparison σW W f V' σ e hd (s₀ := s₀) (by omega) (by omega) ι
  refine ⟨‖c'‖ ^ 2 / K, fun {𝔪 α χ} hα ↦ ?_⟩
  obtain ⟨α₀, rfl⟩ : ∃ α₀, α = upsilonU1 ^ card l * α₀ := ⟨_, (mul_inv_cancel_left _ α).symm⟩
  have h_tame : IsTameFor 𝔪 α₀ (fun τ : InfinitePlace E ↦ -card (ι τ)) χ := by
    -- Multiplying `α` by `υ ^ (-l)` lowers its weight by `l` and leaves the tame part.
    simpa [Pi.add_def, sub_add_eq_add_sub, zpow_neg, mul_comm (upsilonU1 ^ card l) α₀] using
      hα.mul (hasWeight_upsilonU1_zpow (-card l))
  obtain ⟨c₀, hc₀_ne, hc₀_norm, hc₀⟩ := h_data h_tame
  have h_char : (upsilonU1 ^ card l * α₀)⁻¹ * upsilonU1 ^ (card b + gap) =
      (α₀ / upsilonU1 ^ s₀)⁻¹ := by
    rw [hs₀, pow_add, inv_div, mul_inv, mul_comm (upsilonU1 ^ s₀), mul_mul_mul_comm,
      inv_mul_cancel, one_mul, div_eq_inv_mul]
  refine ⟨c' / c₀, ?_, fun η Φ Ψ h_matched β g ↦ ?_⟩
  · rw [h_char, norm_div, div_pow, hc₀_norm]
    simp [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm]
  have h_left (Q : MvPolynomial (InfinitePlace E × a × n) ℂ) (h : Gf E a) :
      modKernelStdSpace W (upsilonU1 ^ card l * α₀) β 𝔪 Φ Q g h =
        (β.val g.det : ℂ)⁻¹ *
          (α₀.val (detFin (1 : a → ℤˣ) h) * modKernelStdSpace W (upsilonU1 ^ card l) 1 𝔪 Φ Q g
            h) := by
    simpa [div_eq_inv_mul, mul_assoc] using
      modKernel_twist W (stdSpace E a) (upsilonU1 ^ card l) 1 𝔪 α₀ β Φ Q g (1, h)
  have h_right (Q : MvPolynomial (InfinitePlace E × n × b) ℂ) (x : G E (blockSigns f)) :
      modKernel V' W (upsilonU1 ^ card l * α₀ / β) (upsilonU1 ^ card l * α₀) 𝔪 Ψ Q x g =
        (β.val g.det : ℂ)⁻¹ * α₀.val g.det * ((α₀.val x.det : ℂ)⁻¹ *
          modKernel V' W (upsilonU1 ^ card l) (upsilonU1 ^ card l) 𝔪 Ψ Q x g) := by
    rw [mul_div_assoc, modKernel_twist, div_eq_mul_inv]
    simp [div_eq_inv_mul, mul_assoc]
  simp only [h_left, h_right, ← mul_classSum, integral_const_mul]
  -- By `hc₀` the class sum, times `c'`, is `c₀ α₀ (det g)` times the integral, and `c₀` cancels.
  calc
    _ = (β.val g.det : ℂ)⁻¹ / c₀ * (c' * classSum (stdSpace E a).Γf (stdLevel E a) fun h : Gf E a ↦
          α₀.val (detFin (1 : a → ℤˣ) h) * modKernelStdSpace W (upsilonU1 ^ card l) 1 𝔪 Φ
            (renameRowsCols id (σW ∘ Sum.inl) (stackedDetProd e η)) g h) := by ring
    _ = (β.val g.det : ℂ)⁻¹ / c₀ * (c₀ * α₀.val g.det * ∫ x : G E (blockSigns f),
          (α₀.val x.det : ℂ)⁻¹ * modKernel V' W (upsilonU1 ^ card l) (upsilonU1 ^ card l) 𝔪 Ψ
            (signedBlockDeterminantPoly f σW η) x g ∂V'.quotMeasure) := by rw [hc₀ η g Φ Ψ h_matched]
    _ = _ := by field_simp

/-- Let `b` be empty, so that `σ` identifies `a` with `n`. The functions `χ ∘ det` on `a × n`
matrices and `1` on `n × b` matrices are matched functions for `χ⁻¹` (`AreMatched`): they live on
the rows of the inverses and on the columns of invertible matrices, with values differing by `χ⁻¹`
of the determinant. -/
lemma areMatched_det_one [IsEmpty b] (σ : b ⊕ a ≃ n) {R : Type} [CommRing R] (χ : MulChar R ℂ) :
    AreMatched ⊤ σ χ⁻¹ (fun x : Matrix a n R ↦ χ (x.submatrix id (σ ∘ Sum.inr)).det)
      (1 : Matrix n b R → ℂ) := by
  -- These are the matched functions of `areMatched_blockDeterminantFns` for the constant function `1`.
  have h_row : (fun x : Matrix a n R ↦ χ (x.submatrix id (σ ∘ Sum.inr)).det) =
      blockDeterminantRowFn σ χ⁻¹ 1 := by
    simp [funext_iff, blockDeterminantRowFn, Matrix.toCols₂, Matrix.submatrix]
  have h_col : (1 : Matrix n b R → ℂ) = blockDeterminantColFn σ χ⁻¹ 1 := by
    simp [funext_iff, blockDeterminantColFn, Matrix.det_isEmpty]
  simpa only [h_row, h_col] using areMatched_blockDeterminantFns σ χ⁻¹ 1

omit [WeilData E] in
omit [WeilData E] [DecidableEq n] [Fintype b] [DecidableEq b] in
/-- For `b` empty the polynomial `signedBlockDeterminantPoly` is `1`, being a product of empty determinants. -/
lemma signedBlockDeterminantPoly_of_isEmpty [IsEmpty b] (f : p ⊕ l ≃ b) (σW : m ⊕ l ≃ n)
    {ι : InfinitePlace E → Type} [∀ τ : InfinitePlace E, Fintype (ι τ)]
    (η : (τ : InfinitePlace E) → ι τ → Matrix p m ℂ) :
    signedBlockDeterminantPoly f σW η = 1 := by
  have hp : IsEmpty p := Function.isEmpty (f ∘ Sum.inl)
  have hl : IsEmpty l := Function.isEmpty (f ∘ Sum.inr)
  simp [signedBlockDeterminantPoly, pairedDetProd, variableMinor, Matrix.det_isEmpty]

/-- Let `V'`, `W` be hermitian spaces over the CM field `E` with signs `t`, `s` at the infinite
places, and let `V'` have rank zero. The theta kernel `modKernel` of `(V', W)` twisted by the
characters `α`, `β` of the norm-one ideles, for the constant function `1` modulo `𝔪` and the
constant polynomial `1`, takes the value `α (det g)` at `(x, g)`: the theta series is a sum over
the zero space. -/
lemma modKernel_one_of_isEmpty [IsEmpty b] {t : b → ℤˣ} {s : n → ℤˣ} (V' : Space E b t)
    (W : Space E n s) (α β : AutChar E) (𝔪 : Modulus E) (x : G E t) (g : G E s) :
    modKernel V' W α β 𝔪 1 1 x g = α.val g.det := by
  obtain rfl : x = 1 := Subsingleton.eq_one x
  have h_triv : G.onHom ((1 : G E t), g) = 1 := Subsingleton.eq_one _
  have h_coe (z : Circle) : Circle.coeHom z = (z : ℂ) := rfl
  have h_char : pairChar α β ((1 : G E t), g) = (α.val g.det : ℂ) := by
    simp [pairChar, h_coe]
  -- The datum is the vacuum, and the only lattice vector is `0`.
  have h_vac : (V'.hom W).vacElem 0 = 1 := by
    simp [vacElem_apply_eq_prod_lineTheta, funext_iff, Fintype.prod_empty]
  simp [modKernel, modDatum, pairTheta, pairWeil, h_triv, h_vac, Modulus.liftFn_one,
    schrodingerOp_boxIndicator, Modulus.isConjDisjoint_places]

/-- For a space `V'` of rank zero and a hermitian space `W` with signs `s`, the integral over the
quotient of `U(V')` by its rational points (`quotMeasure`) of `α (det x)⁻¹` times the theta kernel
`modKernel` of `(V', W)` at `(x, g)`, with both characters `υ ^ l` (`upsilonU1` is `υ`) and data the
constant function `1` modulo `𝔪` and `signedBlockDeterminantPoly f σW η` (here the constant polynomial `1`), is
`1`. -/
lemma integral_modKernel_signedBlockDeterminantPoly_of_isEmpty [IsEmpty b] {s : n → ℤˣ} (W : Space E n s)
    (f : p ⊕ l ≃ b) (V' : Space E b (blockSigns f)) (σW : m ⊕ l ≃ n) {𝔪 : Modulus E}
    (α : AutChar E) {ι : InfinitePlace E → Type} [∀ τ : InfinitePlace E, Fintype (ι τ)]
    (η : (τ : InfinitePlace E) → ι τ → Matrix p m ℂ) (g : G E s) :
    ∫ x : G E (blockSigns f),
        (α.val x.det : ℂ)⁻¹ *
          modKernel V' W (upsilonU1 ^ card l) (upsilonU1 ^ card l) 𝔪 1 (signedBlockDeterminantPoly f σW η) x g
        ∂V'.quotMeasure = 1 := by
  have hl : IsEmpty l := Function.isEmpty (f ∘ Sum.inr)
  have h_integrand (x : G E (blockSigns f)) : (α.val x.det : ℂ)⁻¹ *
      modKernel V' W (upsilonU1 ^ card l) (upsilonU1 ^ card l) 𝔪 1 (signedBlockDeterminantPoly f σW η) x g = 1 := by
    simp [signedBlockDeterminantPoly_of_isEmpty, modKernel_one_of_isEmpty, Subsingleton.eq_one x]
  simpa only [h_integrand] using V'.integral_one_quotMeasure_of_isEmpty

end New.Exchange

end ExplicitMatching

end
