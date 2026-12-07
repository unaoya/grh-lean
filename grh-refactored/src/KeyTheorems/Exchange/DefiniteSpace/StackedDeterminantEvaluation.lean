module

public import Representations.DiscreteSeries.UnitaryLieActions.Polarisation
public import Representations.SchurModule.YoungDiagram.General.DeterminantProducts.TwoSidedSubstitution
public import KeyTheorems.Exchange.DefiniteSpace.DeterminantKernels
public import KeyTheorems.Exchange.DefiniteSpace.DeterminantCircleMeans

/-!
# Evaluation of stacked determinants

Eliminating the fixed rows gives the matrix and scalar factors in the evaluation.
Unitary translates of the standard frame then give the matching of the two determinant polynomials.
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

/-- The matrix factor multiplying the remaining rows in evaluation of a stacked determinant.
The fixed rows at `τ` are read as `Z i k = x (τ, k, i)` in transposed coordinates. Elimination
uses `e.symm` to order the columns of the transposed matrix before the left factor is transposed
back. -/
def evalStackedDetMatrix (e : p ⊕ a ≃ m) (rows : List p) (cols : List a)
    (τ : InfinitePlace E) (x : InfinitePlace E × a × m → ℂ) : m → p → ℂ :=
  of.symm (detFromColsLeftFactor e.symm (fun i k ↦ x (τ, k, i)) rows cols)ᵀ

/-- The scalar factor from eliminating the fixed rows at the evaluation point of a stacked
determinant, with the same transposition and `e.symm` as `evalStackedDetMatrix`. -/
def evalStackedDetScalar (e : p ⊕ a ≃ m) (rows : List p) (cols : List a)
    (τ : InfinitePlace E) (x : InfinitePlace E × a × m → ℂ) : ℂ :=
  detFromColsScalarFactor e.symm (fun i k ↦ x (τ, k, i)) rows cols

omit [NumberField E] [Fintype m] [DecidableEq m] in
/-- Evaluating a stacked determinant stacks the fixed rows on the rows at the evaluation point. -/
private lemma eval_stackedDet_eq_det (e : p ⊕ a ≃ m) (τ : InfinitePlace E)
    (x : InfinitePlace E × a × m → ℂ) (ξ : Matrix p m ℂ) :
    (stackedDet τ ξ e).eval x =
      ((ξ.fromRows (of fun i k ↦ x (τ, i, k))).submatrix id e).det := by
  rw [stackedDet, RingHom.map_det]
  congr 1
  ext (i | i) k <;> simp

omit [NumberField E] in
/-- Evaluation of a stacked determinant in terms of the computed matrix and scalar. -/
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
  calc
    _ = d * (ξ * Yᵀ).det := by
      rw [eval_stackedDet_eq_det, ← transpose_transpose ξ, ← transpose_mul, ← hZ ξᵀ,
        ← det_transpose, ← det_submatrix_equiv_self e]
      simp [det_apply', fromCols, Z]
    _ = _ := rfl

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
the negative-block determinant retains the exponent of `signedBlockDeterminantPoly`. -/
noncomputable def standardFrameDeterminantPoly (f : p ⊕ l ≃ b) (σW : m ⊕ l ≃ n) (e : p ⊕ a ≃ m)
    {ι : InfinitePlace E → Type} [∀ τ : InfinitePlace E, Fintype (ι τ)] :
    MvPolynomial (InfinitePlace E × n × b) ℂ :=
  signedBlockDeterminantPoly f σW (fun (τ : InfinitePlace E) (_ : ι τ) ↦ standardFrame e)

/-- The circle mean is `c' * ℓ (fockVectorOnPositiveColumns ...)` on invariant functionals. With the same
`c'`, the equivariant functional on each translated determinant vector gives the evaluation of
the matching polynomial by `ℓ'`. -/
lemma standardFrameDeterminantPoly_circleMean_and_eval (f : p ⊕ l ≃ b) (σW : m ⊕ l ≃ n) (e : p ⊕ a ≃ m)
    {ι : InfinitePlace E → Type} [∀ τ : InfinitePlace E, Fintype (ι τ)] {weilWeight : InfinitePlace E → ℤ}
    (hγ : weilWeight = fun τ : InfinitePlace E ↦ (Fintype.card l - Fintype.card (ι τ) : ℤ))
    [DecidableEq b] [Nonempty a] :
    ∀ v : PairFock E (blockSigns σW) (1 : a → ℤˣ),
      let c' := determinantCircleCoefficient σW e ι weilWeight v
      (∀ ℓ : PairFock E (blockSigns σW) (1 : a → ℤˣ) →L[ℂ] ℂ,
        (∀ (u : GInf E (1 : a → ℤˣ)) (w : PairFock E (blockSigns σW) (1 : a → ℤˣ)),
          ℓ (realPairWeil weilWeight 0 (1, u) w) = ℓ w) →
        c' * ℓ (fockVectorOnPositiveColumns σW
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
            (polyVector (realSigns E (homSigns (blockSigns f) (blockSigns σW)))
              (standardFrameDeterminantPoly f σW e (ι := ι))) =
          polyVector (realSigns E (homSigns (blockSigns f) (blockSigns σW))) Q →
        ℓ x v = ℓ' Q) →
      ∀ η : (τ : InfinitePlace E) → ι τ → Matrix p m ℂ,
        c' * ℓ 1 (fockVectorOnPositiveColumns σW (stackedDetProd e η)) = ℓ' (signedBlockDeterminantPoly (ι := ι) f σW η) := by
  -- Take `Q₀ = signedBlockDeterminantPoly η` for the standard frame `η`. On functionals invariant under the second
  -- group, the circle mean of `Ω v` is a multiple `c'` of the value at `stackedDetProd η`. This
  -- gives the identity for the unitary translates of `η`, and polarisation
  -- (`exists_stackedDetProd_eq_sum_unitary`) extends it to all matrices.
  let η (τ : InfinitePlace E) (_ : ι τ) : Matrix p m ℂ := standardFrame e
  let t : Circle → GInf E (1 : m → ℤˣ) := twoBlockInversePowerTorus E e
  let Ω := standardDeterminantCircleOrbit σW e ι weilWeight
  let c (τ : InfinitePlace E) : ℕ := card (ι τ)
  intro v c'
  have hκ := determinantCircleCoefficient_spec σW e (ι := ι) hγ v
  refine ⟨hκ, fun ℓ ℓ' hℓ h_match ↦ ?_⟩
  -- The identity for the translate of `η` by a unitary `k`.
  have h_unitary (k : GInf E (1 : m → ℤˣ)) :
      let ξ (τ : InfinitePlace E) (i : ι τ) : Matrix p m ℂ := η τ i * (k τ : Matrix m m ℂ)ᵀ
      c' * ℓ 1 (fockVectorOnPositiveColumns σW (stackedDetProd e ξ)) = ℓ' (signedBlockDeterminantPoly f σW ξ) := by
    intro ξ
    -- By `realPairWeil_signedBlockDeterminantPoly`, `posBlockEmb σW (k * t z)` carries `signedBlockDeterminantPoly η` to a
    -- multiple of `signedBlockDeterminantPoly (z⁻¹ ^ 2 • ξ)`, so `h_match` applies.
    have h_frame (z : Circle) (τ : InfinitePlace E) (i : ι τ) :
        η τ i * ((k * t z) τ : Matrix m m ℂ)ᵀ = (z⁻¹ : Circle).val ^ 2 • ξ τ i := by
      simp [η, ξ, ← ext_iff, Matrix.mul_apply, t, standardFrame, twoBlockInversePowerTorus, mul_comm, ↓diagTorus,
        Matrix.one_apply, ↓diagonal_apply]
    have h_transl (z : Circle) : ℓ (posBlockEmb σW (k * t z)) v =
        ℓ' ((∏ τ, ((k * t z) τ : Matrix m m ℂ).det ^ c τ)⁻¹ •
          signedBlockDeterminantPoly f σW fun τ i ↦ (z⁻¹ : Circle).val ^ 2 • ξ τ i) := by
      have h_η : standardFrameDeterminantPoly f σW e (ι := ι) =
          signedBlockDeterminantPoly f σW η := rfl
      exact h_match _ _ (by
        simp only [h_η, realPairWeil_signedBlockDeterminantPoly f σW hγ, h_frame, map_smul, c])
    calc
      _ = c' * ((∏ τ, (k τ : Matrix m m ℂ).det ^ c τ) • ℓ (posBlockEmb σW k))
            (fockVectorOnPositiveColumns σW (stackedDetProd e η)) := by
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
          simp [Ω, standardDeterminantCircleOrbit, hℓ, h_transl, signedBlockDeterminantPoly_smul, t, det_twoBlockInversePowerTorus, c, pow_mul,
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

end Exchange

end RealMatching

end
