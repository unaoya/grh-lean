module

public import Representations.DiscreteSeries.UnitaryLieActions.Polarisation
public import Representations.SchurModule.YoungDiagram.General.DeterminantProducts.TwoSidedSubstitution
public import KeyTheorems.Exchange.DefiniteSpace.DeterminantKernels

/-!
# Circle means of determinant kernels

The two-block torus preserves the standard determinant variables. The circle mean
evaluates invariant functionals using the standard determinant vector and its coefficient.
-/

open Analysis MatrixAlgebra NumberFields UnitaryGroups Weil DiscreteSeries SchurModule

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

/-- The standard frame `(1 0)` for `m ≃ p ⊕ a`: the `p × m` matrix whose row `k` is the standard
basis vector at `e (inl k)`. -/
def standardFrame : Matrix p m ℂ := (1 : Matrix m m ℂ).submatrix (e ∘ inl) id

variable (E) in
/-- For `|z| = 1`, the point of `U(m)` that is, at every infinite place, the diagonal matrix with
entries `z⁻¹ ^ 2` on the `p` coordinates of the standard frame and `z⁻¹` on its `a`-coordinate
complement. In the real Weil action with the compensating scalar of the circle average, the
variables in the selected determinant columns are fixed and the other variables acquire a factor
of `z`. Averaging keeps the part of degree zero in those other variables. The former name
`frameTorus` refers to the use of the two powers on the frame and its complement. -/
def twoBlockInversePowerTorus (z : Circle) : GInf E (1 : m → ℤˣ) :=
  fun _ : InfinitePlace E ↦ diagTorus 1 fun i : m ↦ z⁻¹ ^ (if (e.symm i).isLeft then 2 else 1)

omit [NumberField E] [DecidableEq a] [DecidableEq p] in
/-- At each place, `twoBlockInversePowerTorus E e z` has determinant `z⁻¹ ^ (2 * card p + card a)`. -/
lemma det_twoBlockInversePowerTorus (z : Circle) (τ : InfinitePlace E) :
    (twoBlockInversePowerTorus E e z τ : Matrix m m ℂ).det = ((z⁻¹ : Circle) : ℂ) ^ (2 * card p + card a) := by
  simp [twoBlockInversePowerTorus, reindex_equiv e, pow_add, pow_mul]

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

/-- Apply the real Weil action of the frame torus and the scalar point `z⁻¹`, then multiply
by `(z⁻¹)^(card a * ∑ τ, card (ι τ))`. Its circle mean gives the determinant coefficient. -/
noncomputable def standardDeterminantCircleOrbit (σW : m ⊕ l ≃ n) (e : p ⊕ a ≃ m)
    (ι : InfinitePlace E → Type) [∀ τ : InfinitePlace E, Fintype (ι τ)]
    (weilWeight : InfinitePlace E → ℤ) (v : PairFock E (blockSigns σW) (1 : a → ℤˣ)) (z : Circle) :
    PairFock E (blockSigns σW) (1 : a → ℤˣ) :=
  (z⁻¹ : ℂ) ^ (card a * ∑ τ, card (ι τ)) •
    realPairWeil weilWeight 0 (posBlockEmb σW (twoBlockInversePowerTorus E e z),
      fun _ : InfinitePlace E ↦ diagTorus 1 (const a z⁻¹)) v

omit [Fintype p] [DecidableEq p] in
/-- The scalar factor of the circle orbit is the product of the powers of the
determinants of the scalar points, one at each infinite place. -/
private lemma standardDeterminantCircleOrbit_eq_det_smul (σW : m ⊕ l ≃ n) (e : p ⊕ a ≃ m)
    (ι : InfinitePlace E → Type) [∀ τ : InfinitePlace E, Fintype (ι τ)]
    (weilWeight : InfinitePlace E → ℤ) (v : PairFock E (blockSigns σW) (1 : a → ℤˣ))
    (z : Circle) :
    standardDeterminantCircleOrbit σW e ι weilWeight v z =
      (∏ τ : InfinitePlace E, (diagTorus 1 (const a z⁻¹) : Matrix a a ℂ).det ^ card (ι τ)) •
        realPairWeil weilWeight 0 (posBlockEmb σW (twoBlockInversePowerTorus E e z),
          fun _ : InfinitePlace E ↦ diagTorus 1 (const a z⁻¹)) v := by
  simp [standardDeterminantCircleOrbit, pow_mul, prod_pow_eq_pow_sum]

omit [DecidableEq p] [Fintype p] in
/-- The circle mean of a polynomial vector evaluates the polynomial with the variables
outside the columns `σW ∘ inl ∘ e ∘ inr` set to zero. -/
private lemma standardDeterminantCircleMean_polyVector (σW : m ⊕ l ≃ n) (e : p ⊕ a ≃ m)
    {ι : InfinitePlace E → Type} [∀ τ : InfinitePlace E, Fintype (ι τ)]
    {weilWeight : InfinitePlace E → ℤ}
    (hγ : weilWeight = fun τ : InfinitePlace E ↦ (card l - card (ι τ) : ℤ))
    (P : MvPolynomial (InfinitePlace E × a × n) ℂ)
    (ℓ : PairFock E (blockSigns σW) (1 : a → ℤˣ) →L[ℂ] ℂ) :
    (2 * π)⁻¹ • ∫ θ : ℝ in 0..2 * π,
      ℓ (standardDeterminantCircleOrbit σW e ι weilWeight (polyVector _ P) (Circle.exp θ)) =
        ℓ (polyVector _ (P.bind₁ fun (τ, i, k) ↦
          (0 : ℂ) ^ extend (σW ∘ inl ∘ e ∘ inr) 0 1 k • X (τ, i, k))) := by
  classical
  let : Fintype p := Fintype.ofInjective (e ∘ Sum.inl) (e.injective.comp Sum.inl_injective)
  let cols : a → n := σW ∘ inl ∘ e ∘ inr
  -- The torus scales the variables outside the columns `cols` by `z`; the result is polynomial in
  -- `z`, so its circle mean is the value `scaled 0`.
  let scaled (s : ℂ) : ℂ :=
    ℓ (polyVector _ (P.bind₁ fun (τ, i, k) ↦ s ^ extend cols 0 1 k • X (τ, i, k)))
  have h_torus (z : Circle) :
      ℓ (standardDeterminantCircleOrbit σW e ι weilWeight (polyVector _ P) z) = scaled z := by
    rw [standardDeterminantCircleOrbit_eq_det_smul]
    simp [hγ, principalMinor_of_forall, DiscreteSeries.principalMinor_of_forall_not,
      ↓coe_inv_posBlockEmb, ↓posBlockEmb_mem_blockDiagAlg, ↓principalMinor_posBlockEmb_eq_det,
      ↓principalMinor_posBlockEmb_eq_one, ↓realPairWeil_polyVector, ↓prod_pair,
      ↓Nat.card_eq_fintype_card, ↓val_posBlockEmb_apply_coe, ↓prod_ne_zero_iff,
      GeneralLinearGroup.det_ne_zero, -diagTorus_val]
    -- The scalars cancel; it remains to compare the substitutions variable by variable.
    congr
    simp [cols, twoBlockInversePowerTorus, extend, reindex_equiv σW, reindex_equiv e, inv_diagonal, Ring.inverse,
      Pi.isUnit_iff, sq, ↓_root_.funext_iff, ↓diagTorus, ↓diagonal_apply, Matrix.one_apply]
  have h_diff : Differentiable ℂ scaled :=
    differentiable_apply_bind₁_pow_smul (ℓ.toLinearMap ∘ₗ polyVector _) _ P
  calc
    _ = scaled 0 := by
      simp [h_torus, ← h_diff.diffContOnCl.circleAverage (c := 0) (R := 1), circleAverage, circleMap]
    _ = _ := rfl

/-- Let `weilWeight τ = card l - card (ι τ)` and let `y` lie in `PairFock`, the Fock space of the pair
U(signs on `n`) × U(`a`), on which `(x, u)` acts by the real Weil representation `realPairWeil weilWeight 0`,
twisted by `∏_τ (det u_τ) ^ weilWeight τ` and not by `det x`.

For `|z| = 1`, `twoBlockInversePowerTorus E e z` is the diagonal point of U(`m`) with entries `z⁻²` on `p` and
`z⁻¹` on `a`, put by `posBlockEmb σW` in the positive block, and `diagTorus 1 t` is the diagonal
matrix with entries `t`. The vector `Ω z` is `y` moved by the pair of this point and the scalar
`z⁻¹` in U(`a`), times `z⁻¹ ^ (card a * ∑ τ, card (ι τ))`. There is a number `c'` such that, for
every functional `ℓ` invariant under U(`a`), the mean of `ℓ (Ω z)` over the circle is `c'` times `ℓ`
at the Fock vector (`fockVectorOnPositiveColumns`) of `stackedDetProd e` for the standard frame. -/
private lemma exists_mul_eq_circle_mean (σW : m ⊕ l ≃ n) (e : p ⊕ a ≃ m)
    {ι : InfinitePlace E → Type} [∀ τ : InfinitePlace E, Fintype (ι τ)] {weilWeight : InfinitePlace E → ℤ}
    (hγ : weilWeight = fun τ : InfinitePlace E ↦ (Fintype.card l - Fintype.card (ι τ) : ℤ))
    (y : PairFock E (blockSigns σW) (1 : a → ℤˣ)) :
    ∃ c' : ℂ, ∀ ℓ : PairFock E (blockSigns σW) (1 : a → ℤˣ) →L[ℂ] ℂ,
      (∀ (u : GInf E (1 : a → ℤˣ)) (w : PairFock E (blockSigns σW) (1 : a → ℤˣ)),
        ℓ (realPairWeil weilWeight 0 (1, u) w) = ℓ w) →
      c' * ℓ (fockVectorOnPositiveColumns σW
          (stackedDetProd e fun (τ : InfinitePlace E) (_ : ι τ) ↦ standardFrame e)) =
        (2 * π)⁻¹ • ∫ θ : ℝ in 0..2 * π,
          ℓ (standardDeterminantCircleOrbit σW e ι weilWeight y (Circle.exp θ)) := by
  -- Write the scalar of the orbit through determinants to apply the polynomial average.
  let η (τ : InfinitePlace E) (_ : ι τ) : Matrix p m ℂ := standardFrame e
  let orbit (y : PairFock E (blockSigns σW) (1 : a → ℤˣ)) (z : Circle) :
      PairFock E (blockSigns σW) 1 :=
    (∏ τ : InfinitePlace E, (diagTorus 1 (const a z⁻¹) : Matrix a a ℂ).det ^ card (ι τ)) •
      realPairWeil weilWeight 0 (posBlockEmb σW (twoBlockInversePowerTorus E e z), fun _ ↦ diagTorus 1 (const a z⁻¹)) y
  have h_orbit (v : PairFock E (blockSigns σW) (1 : a → ℤˣ)) (z : Circle) :
      standardDeterminantCircleOrbit σW e ι weilWeight v z = orbit v z :=
    standardDeterminantCircleOrbit_eq_det_smul σW e ι weilWeight v z
  simp_rw [h_orbit]
  let cols : a → n := σW ∘ inl ∘ e ∘ inr
  let mean (y : PairFock E (blockSigns σW) 1)
      (ℓ : {ℓ : PairFock E (blockSigns σW) 1 →L[ℂ] ℂ //
        ∀ u w, ℓ (realPairWeil weilWeight 0 (1, u) w) = ℓ w}) : ℂ :=
    (2 * π)⁻¹ • ∫ θ : ℝ in 0..2 * π, ℓ.val (orbit y (Circle.exp θ))
  suffices h_mem : mean y ∈
      Set.range fun c' : ℂ ↦ c' • fun ℓ ↦ ℓ.val (fockVectorOnPositiveColumns σW (stackedDetProd e η)) by
    exact h_mem.imp fun c' hκ ℓ hℓ ↦ congrFun hκ ⟨ℓ, hℓ⟩
  -- A line of functions of `ℓ` is closed and `mean` is continuous, so it is enough to treat Fock
  -- vectors of polynomials.
  have h_cont := continuous_posBlockEmb (E := E) σW
  have h_cont_torus : Continuous (twoBlockInversePowerTorus E e) := by fun_prop [twoBlockInversePowerTorus]
  refine isClosed_property denseRange_polyVector
    ((isClosedMap_smul_left _).isClosed_range.preimage_of_continuous (f := mean)) (fun P ↦ ?_) y
  -- `P₀` is `P` with variables outside the columns `cols` set to zero. Averaged over U(`a`) with
  -- the weight `∏ τ, det (u τ) ^ (-card (ι τ))`, it is `c'` times `∏ τ, det ^ card (ι τ)`.
  let P₀ : MvPolynomial (InfinitePlace E × a × a) ℂ :=
    P.bind₁ fun (τ, i, k) ↦ extend cols (fun k' ↦ X (τ, i, k')) 0 k
  let c' := determinantAverageCoeff (fun τ ↦ card (ι τ)) P₀
  have hκ := determinantAverageCoeff_spec (fun τ ↦ card (ι τ)) P₀
  refine ⟨c', funext fun ⟨ℓ, hℓ⟩ ↦ ?_⟩
  let zeroedValue : ℂ :=
    ℓ (polyVector _ (P.bind₁ fun (τ, i, k) ↦ (0 : ℂ) ^ extend cols 0 1 k • X (τ, i, k)))
  have mean_eq : mean (polyVector _ P) ⟨ℓ, hℓ⟩ = zeroedValue := by
    simpa only [mean, ← h_orbit, zeroedValue, cols] using
      standardDeterminantCircleMean_polyVector σW e hγ P ℓ
  -- `evalCols` reads a polynomial in square matrices in the columns `cols` and applies `ℓ`. As `ℓ`
  -- is invariant, its value at the translate of `P₀` by `u` is `zeroedValue` times powers of `det u`.
  let evalCols : MvPolynomial (InfinitePlace E × a × a) ℂ →ₗ[ℂ] ℂ :=
    ℓ.toLinearMap ∘ₗ polyVector _ ∘ₗ (renameRowsCols id cols).toLinearMap
  have h_average : zeroedValue = c' * evalCols (∏ τ, variableMinor τ id id ^ card (ι τ)) := by
    refine hκ evalCols zeroedValue fun u ↦ ?_
    unfold zeroedValue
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

/-- The Fock vector of the determinant product with the standard frame in each factor. -/
noncomputable def standardDeterminantVector (σW : m ⊕ l ≃ n) (e : p ⊕ a ≃ m)
    (ι : InfinitePlace E → Type) [∀ τ : InfinitePlace E, Fintype (ι τ)] :
    PairFock E (blockSigns σW) (1 : a → ℤˣ) :=
  fockVectorOnPositiveColumns σW (stackedDetProd e fun (τ : InfinitePlace E) (_ : ι τ) ↦ standardFrame e)

/-- Take the Fock pairing of the circle average of `v` with the standard determinant vector
in the conjugate-linear slot, then divide by the vector's self-pairing. -/
noncomputable def determinantCircleCoefficient (σW : m ⊕ l ≃ n) (e : p ⊕ a ≃ m)
    (ι : InfinitePlace E → Type) [∀ τ : InfinitePlace E, Fintype (ι τ)]
    (weilWeight : InfinitePlace E → ℤ) (v : PairFock E (blockSigns σW) (1 : a → ℤˣ)) : ℂ :=
  let v₀ := standardDeterminantVector σW e ι
  ((2 * π)⁻¹ • ∫ θ : ℝ in 0..2 * π,
    fockInner v₀ (standardDeterminantCircleOrbit σW e ι weilWeight v (Circle.exp θ))) /
    fockInner v₀ v₀

/-- The circle mean on every invariant functional is the determinant circle coefficient
times the value of the functional at the standard determinant vector.
The coefficient is evaluated using the Fock pairing in the former `exists_mul_eq_circle_mean`. -/
lemma determinantCircleCoefficient_spec (σW : m ⊕ l ≃ n) (e : p ⊕ a ≃ m)
    {ι : InfinitePlace E → Type} [∀ τ : InfinitePlace E, Fintype (ι τ)] {weilWeight : InfinitePlace E → ℤ}
    (hγ : weilWeight = fun τ : InfinitePlace E ↦ (card l - card (ι τ) : ℤ))
    (v : PairFock E (blockSigns σW) (1 : a → ℤˣ))
    (ℓ : PairFock E (blockSigns σW) (1 : a → ℤˣ) →L[ℂ] ℂ)
    (hℓ : ∀ (u : GInf E (1 : a → ℤˣ)) (w : PairFock E (blockSigns σW) (1 : a → ℤˣ)),
      ℓ (realPairWeil weilWeight 0 (1, u) w) = ℓ w) :
    determinantCircleCoefficient σW e ι weilWeight v * ℓ (standardDeterminantVector σW e ι) =
      (2 * π)⁻¹ • ∫ θ : ℝ in 0..2 * π,
        ℓ (standardDeterminantCircleOrbit σW e ι weilWeight v (Circle.exp θ)) := by
  let v₀ := standardDeterminantVector σW e ι
  obtain ⟨c', hc'⟩ := exists_mul_eq_circle_mean σW e hγ v
  by_cases h₀ : fockInner v₀ v₀ = 0
  · have h_zero : standardDeterminantVector σW e ι = 0 :=
      Heisenberg.IsVacuum.eq_zero_of_modelInner_self h₀
    have h_mean := hc' ℓ hℓ
    have h_eval : ℓ (standardDeterminantVector σW e ι) = 0 := by rw [h_zero, map_zero]
    exact (mul_eq_zero_of_right _ h_eval).trans ((mul_eq_zero_of_right c' h_eval).symm.trans h_mean)
  have h_fixed (u : GInf E (1 : a → ℤˣ)) : realPairWeil weilWeight 0 (1, u) v₀ = v₀ := by
    simpa [v₀, standardDeterminantVector] using
      realPairWeil_stackedDetProd σW e hγ (fun (τ : InfinitePlace E) (_ : ι τ) ↦ standardFrame e) 1 u
  have h_invariant (u : GInf E (1 : a → ℤˣ)) (w : PairFock E (blockSigns σW) (1 : a → ℤˣ)) :
      fockInner v₀ (realPairWeil weilWeight 0 (1, u) w) = fockInner v₀ w := by
    let phase : ℂ := ∏ τ : InfinitePlace E, (u τ : Matrix a a ℂ).det ^ weilWeight τ
    have h_phase : starRingEnd ℂ phase * phase = 1 := by
      simp [phase, ← prod_mul_distrib, ← mul_zpow, Complex.conj_mul', U.norm_det]
    have h_apply (z : PairFock E (blockSigns σW) (1 : a → ℤˣ)) :
        realPairWeil weilWeight 0 (1, u) z = phase • realWeil (pairHomInf (1, u)) z := by
      simp [realPairWeil, phase]
    calc _ = fockInner (realPairWeil weilWeight 0 (1, u) v₀)
          (realPairWeil weilWeight 0 (1, u) w) := by rw [h_fixed]
      _ = _ := by simp [h_apply, ← mul_assoc, mul_comm phase (starRingEnd ℂ phase), h_phase]
  have h_pair_mean :
      c' * fockInner v₀ v₀ = (2 * π)⁻¹ • ∫ θ : ℝ in 0..2 * π,
        fockInner v₀ (standardDeterminantCircleOrbit σW e ι weilWeight v (Circle.exp θ)) :=
    hc' (fockInner v₀) h_invariant
  have h_coeff : determinantCircleCoefficient σW e ι weilWeight v = c' := by
    unfold determinantCircleCoefficient
    dsimp only
    rw [← h_pair_mean, mul_div_cancel_right₀ _ h₀]
  rw [h_coeff]
  exact hc' ℓ hℓ

end Exchange

end RealMatching

end
