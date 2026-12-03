module

public import New.LowerBound.ComparisonGeometry.LineCoordinates
public import AutomorphicTheory.ThetaLift.Kernels.StandardKernelTranslation

/-!
# The determinant expansion and equivariance of its theta kernel

Expanding the product of the stacked determinants gives its Weyl coordinates. Under a rational
change of the two definite points, the kernel of a coordinate transforms by the corresponding
action on the Weyl vector.
-/

open New Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section

noncomputable section

/-!
## The product of determinants as a sum of products, along W_j and W^add
-/

section LineLeftSide

open Matrix MvPolynomial New Rows Finset

/-- The determinant product `SchurModule.Rows.stackedDetProd` of the matrices `New.Data.constantRows` for the rational matrix `Y` has its columns renamed. `f` renames the
positive indices of W_j, the space of the `j`-th lift with indices `D.RowIndex`. `g` renames the
indices `AddedIndex j` of W^add. The result equals the sum over `l` of the products of two factors:
the letter polynomial (`AutomorphicForm.letterPoly`) of the `l`-th unit vector in the letters of sign `1`,
renamed by `f`, and the `l`-th coordinate `New.Data.stackedDetProdCoords`, renamed by `g`. -/
lemma New.Data.renameRowsCols_stackedDetProd_eq_sum {P : Parameters} {D : Data P}
    (j : D.LiftIndex) (i : D.RowChoice) (Y : Matrix D.FlatIndex D.FlatIndex D.E) {n : Type*} (f : D.RowIndex → n) (g : AddedIndex j → n) :
    renameRowsCols id (f ∘ D.rowIndexOfNumber ∘ Fin.val ⊕ᵥ g)
        (stackedDetProd (posEquiv j) (constantRows j i Y)) =
      ∑ l : WeylIndex (FirstFactorIndex j) (untwistedDescentPair j).colsPlus,
        renameRowsCols id f (letterPoly (D.signsW j) (untwistedDescentPair j).numbering 1
            (untwistedDescentPair j).colsPlus (Pi.single l 1)) *
          renameRowsCols id g (stackedDetProdCoords j i Y l) := by
  -- The renaming factors through `inFirstCols`: the first columns go to the letters of sign `1` on
  -- `D.RowIndex`, placed by `f`, and the coefficients to the variables on `AddedIndex j`, placed by
  -- `g`.
  have rename_eq : renameRowsCols (id : FirstFactorIndex j → FirstFactorIndex j)
        (f ∘ D.rowIndexOfNumber ∘ Fin.val ⊕ᵥ g) =
      (aevalTower (renameRowsCols id g) fun x : ((_ : D.Φ) × FirstFactorIndex j) × ℕ ↦
          renameRowsCols id f (fockLetters (D.signsW j) (untwistedDescentPair j).numbering 1
            (.X x))).comp
        (inFirstCols (Φ := D.Φ) (p := D.posRank j)) := by
    ext1 ⟨τ, a, s | s⟩
    · -- exactly one index has sign `1` and number `s`, namely `D.rowIndexOfNumber s`
      simp [inFirstCols, fockLetters, descentPair]
      rw [sum_eq_single] <;> grind [rowIndexOfNumber, D.basisNumber.eq_symm_apply, signsW]
    · simp [inFirstCols]
  -- `toPoly_stackedDetProdCoords` expands `inFirstCols (stackedDetProd …)` in the basis
  -- `nablaBasis` with coordinates `stackedDetProdCoords`; both sides become the same double sum, up
  -- to the order of summation.
  rw [rename_eq]
  simp [← toPoly_stackedDetProdCoords, toPoly, letterPoly, dotProduct, mulVec, nablaBasis,
    tableauPoly, minor, smul_eq_C_mul, AlgHom.map_det, Matrix.map, Fintype.linearCombination_apply,
    sum_mul, mul_right_comm _ (rename _ _)]
  exact sum_comm

end LineLeftSide

namespace New.Data

open Real Matrix Finset Rows MvPolynomial Ideal ComplexConjugate Sum Fintype NeZero RingHom

variable {P : Parameters} {D : Data P} {ϑ : D.TameChar}

/-- Replacing the matrix Y by Y·Bᵀ multiplies the matrices `constantRows` on the right by the
transpose of the block diagonal matrix (1, 1, τB, τA) at each τ, whatever A is. -/
lemma constantRows_mul_transpose_eq_mul_fromBlocks (j : D.LiftIndex) (i : D.RowChoice)
    (Y B : Matrix D.FlatIndex D.FlatIndex D.E) (A : Matrix D.CarrierIndex D.CarrierIndex D.E) :
    constantRows j i (Y * Bᵀ) = fun (τ : D.Φ) (k : DetIndex j τ) ↦
      constantRows j i Y τ k *
        (fromBlocks 1 0 0 ((fromBlocks 1 0 0 (fromBlocks B 0 0 A)).map (Φ τ)))ᵀ := by
  ext τ k x z
  -- Write the entry of the product on the right as a sum.
  refine .trans ?_ Matrix.mul_apply.symm
  obtain k | k := k
  · -- A row that is a standard basis vector, in a block where the matrix is the identity.
    obtain z | z | z | z := z
    all_goals simp [constantRows_inl_apply, constantRowUnitColumn, one_apply]
    all_goals split <;> simp [eq_comm]
  · -- A row of τ(Y), supported on the block of B.
    obtain z | z | z | z := z <;> simp [constantRows_inr, mul_apply]

/-- Equivariance under rational points. Let Γ and γ' be rational unitary points of the definite
spaces W^add and V″, and let the constant rows built from Y' be those built from Y multiplied by
diag(1, Γ)ᵀ at each place. Then γ'⁻¹, acting on vectors of weight μ⁺, carries the complex conjugate
of the vector l ↦ c 𝖪[H·ζ_l](Γ g, γ' h) for Y' to that of l ↦ c 𝖪[H·ζ_l](g, h) for Y. Here 𝖪 is the
theta kernel `modKernelBilin` of (W^add, V″) for the datum Ψ modulo 𝔪, with both characters
`firstFactorChar ϑ j`, and ζ = `stackedDetProdCoords`. -/
lemma modKernelBilin_stackedDetProdCoords_equivariant (j : D.LiftIndex) (i : D.RowChoice)
    {Y Y' : Matrix D.FlatIndex D.FlatIndex D.E} {𝔪 : Modulus D.E}
    (Ψ : Matrix (FirstFactorIndex j) (AddedIndex j) 𝔪.ResidueRing → ℂ)
    (Γ : U (stdSpace D.E (AddedIndex j)).J) (γ' : U (stdSpace D.E (FirstFactorIndex j)).J)
    (g : Gf D.E (AddedIndex j)) (h : Gf D.E (FirstFactorIndex j)) (c : ℂ) (H : ℤ)
    (h_rows : constantRows j i Y' = fun (τ : D.Φ) (k : DetIndex j τ) ↦
      constantRows j i Y τ k *
        (fromBlocks 1 0 0 ((Γ : Matrix (AddedIndex j) (AddedIndex j) D.E).map (Φ τ)))ᵀ) :
    (stdSpace D.E (FirstFactorIndex j)).weightRep (untwistedDescentPair j).colsPlus 0 γ'⁻¹
        (star (c • modKernelBilin (stdSpace D.E (AddedIndex j)) (stdSpace D.E (FirstFactorIndex j))
          (firstFactorChar ϑ j) (firstFactorChar ϑ j) 𝔪
            (1, (stdSpace D.E (AddedIndex j)).embFin Γ * g)
          (1, (stdSpace D.E (FirstFactorIndex j)).embFin γ' * h) Ψ ∘
            (H • stackedDetProdCoords j i Y'))) =
      star (c • modKernelBilin (stdSpace D.E (AddedIndex j)) (stdSpace D.E (FirstFactorIndex j))
        (firstFactorChar ϑ j) (firstFactorChar ϑ j) 𝔪 (1, g) (1, h) Ψ ∘
          (H • stackedDetProdCoords j i Y)) := by
  -- The substitution by `γ'⁻¹` and `Γ` carries the coordinates for `Y'`, mixed by the Schur matrix
  -- of `γ'⁻¹`, to those for `Y` up to determinants, and these cancel against the change of the
  -- characters.
  have h_char : (firstFactorChar ϑ j).HasWeight
    (fun τ : D.Φ ↦ firstFactorCharExp j + -D.liftWeight j τ)
      (D.liftTamePart ϑ j) := firstFactorChar_hasWeight ϑ j
  -- `A`, `B` and `B'` are the images of `γ'⁻¹`, `Γ` and diag(1, Γ) at the infinite places.
  let A (τ : D.Φ) : Matrix (FirstFactorIndex j) (FirstFactorIndex j) ℂ :=
    (↑γ'⁻¹ : Matrix (FirstFactorIndex j) (FirstFactorIndex j) D.E).map (Φ τ)
  let B (τ : D.Φ) : Matrix (AddedIndex j) (AddedIndex j) ℂ :=
    (Γ : Matrix (AddedIndex j) (AddedIndex j) D.E).map (Φ τ)
  let B' (τ : D.Φ) :
      Matrix (Fin (D.posRank j) ⊕ AddedIndex j) (Fin (D.posRank j) ⊕ AddedIndex j) ℂ :=
    fromBlocks 1 0 0 (B τ)
  have h_subst : twoSidedSubst A B' (stackedDetProd (posEquiv j) (constantRows j i Y')) =
      (∏ τ : D.Φ, ((A τ).det * (B' τ).det) ^ card (DetIndex j τ)) •
        stackedDetProd (posEquiv j) (constantRows j i Y) := by
    rw [h_rows]
    exact twoSidedSubst_stackedDetProd (posEquiv j) (constantRows j i Y) A B'
  -- The kernel of the mixed coordinates for `Y'` at the translated points is the kernel of the
  -- coordinates for `Y` at `(g, h)`.
  let θ' : MvPolynomial (D.Φ × FirstFactorIndex j × AddedIndex j) ℂ →ₗ[ℂ] ℂ :=
    modKernelBilin (stdSpace D.E (AddedIndex j)) (stdSpace D.E (FirstFactorIndex j))
      (firstFactorChar ϑ j)
      (firstFactorChar ϑ j) 𝔪 (1, (stdSpace D.E (AddedIndex j)).embFin Γ * g)
      (1, (stdSpace D.E (FirstFactorIndex j)).embFin γ' * h) Ψ
  let θ : MvPolynomial (D.Φ × FirstFactorIndex j × AddedIndex j) ℂ →ₗ[ℂ] ℂ :=
    modKernelBilin (stdSpace D.E (AddedIndex j)) (stdSpace D.E (FirstFactorIndex j))
      (firstFactorChar ϑ j)
      (firstFactorChar ϑ j) 𝔪 (1, g) (1, h) Ψ
  have h_kernel (l : WeylIndex (FirstFactorIndex j) (untwistedDescentPair j).colsPlus) :
      θ' (∑ k, schur (untwistedDescentPair j).colsPlus A l k • stackedDetProdCoords j i Y' k) =
        θ (stackedDetProdCoords j i Y l) := by
    refine (modKernelStdSpace_embFin_mul h_char h_char 𝔪 Ψ _ Γ γ' g h).trans ?_
    simp only [stackedDetProdCoords_apply]
    rw [twoSidedSubst_firstColsCoord A B h_subst]
    -- the powers of the determinants cancel
    simp [θ, A, B, B', ← modKernelBilin_apply, ← map_det, mul_pow,
      ← card_detIndex_add_firstFactorCharExp, -card_sum, ← mapMatrix_apply, prod_mul_distrib]
    field [prod_ne_zero_iff, GeneralLinearGroup.det_ne_zero]
  -- On complex conjugates `γ'⁻¹` acts by the Schur matrix of `A`.
  have h_rep (v : WeylIndex (FirstFactorIndex j) (untwistedDescentPair j).colsPlus → ℂ) :
      (stdSpace D.E (FirstFactorIndex j)).weightRep (untwistedDescentPair j).colsPlus 0 γ'⁻¹
        (star v) =
        star (schur (untwistedDescentPair j).colsPlus A *ᵥ v) := by
    have h_conj (τ : D.Φ) : ((starRingEnd ℂ).comp (Φ τ)).comp (starRingEnd D.E) = Φ τ :=
      RingHom.ext fun x ↦ by simp [starRingEnd_apply (R := D.E)]
    have hA : A = fun τ : D.Φ ↦
        (GeneralLinearGroup.map (Φ τ) (↑γ'⁻¹ : GL (FirstFactorIndex j) D.E)).val := rfl
    have h_star : conj ∘ star v = v := star_star v
    refine star_injective ((map_weightRep conj γ'⁻¹ (star v)).trans ?_)
    simp [weylRep, h_conj, hA, h_star]
  have h_coords : schur (untwistedDescentPair j).colsPlus A *ᵥ θ' ∘ stackedDetProdCoords j i Y' =
      θ ∘ stackedDetProdCoords j i Y := by
    ext l
    simpa [mulVec, dotProduct] using h_kernel l
  have h_smul (θ₀ : MvPolynomial (D.Φ × FirstFactorIndex j × AddedIndex j) ℂ →ₗ[ℂ] ℂ)
      (Y₀ : Matrix D.FlatIndex D.FlatIndex D.E) :
      θ₀ ∘ (H • stackedDetProdCoords j i Y₀) = H • θ₀ ∘ stackedDetProdCoords j i Y₀ := by
    ext l
    simp only [Function.comp_apply, Pi.smul_apply, map_zsmul]
  rw [h_rep, h_smul, h_smul, mulVec_smul, mulVec_smul, h_coords]

end New.Data

end
