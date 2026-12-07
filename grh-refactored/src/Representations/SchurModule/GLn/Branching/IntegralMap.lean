module

public import Representations.SchurModule.GLn.Branching.NormBound
public import Mathlib.Algebra.MonoidAlgebra.Division
public import NumberTheory.NumberFields.Adelic.AdelicMatrixSpaces.MatrixConstructions
public import Representations.SchurModule.General.LinearAlgebra.SchurModule.DeterminantTwistedSchur
public import Representations.SchurModule.General.LinearAlgebra.SchurModule.SchurMatrix
public import Representations.SchurModule.General.LinearAlgebra.SchurModule.SchurTableauBasis

/-!
# Branching from GL(n+1) to GL(n) × GL(1): integral equivariant branching maps

This file constructs the integral branching map from `GL(n + 1)` to `GL(n) × GL(1)` from its
value at one point, proves its norm bound, and shows that it spans the maps that are equivariant
for the unitary block group. Vectors are coordinates indexed by `SchurModule.WeylIndexFamily n κ`
(standard fillings), and `SchurModule.schur κ z` is the matrix of `z` in these coordinates. `SchurModule.weylRep κ
e` is its twist by `det ^ e` on invertible matrices, `SchurModule.weylNormSq` is the squared norm for the
Gram matrix, and `NumberFields.GL.blockScalar ι g s` is the matrix `diag(g, s)`.

## Main definitions and results

* `SchurModule.SpansBranchingMaps`: a matrix spans the maps that are equivariant for the unitary block
  group.
* `SchurModule.GL.integralBranchingMatrix`: an integral equivariant matrix from its value at one
  point.
* `SchurModule.branchingMatrix` and `SchurModule.branchingMatrix_spec`: the branching map, its norm bound and its
  uniqueness.

Notions from other files:
* `FormalSeries.rankAt`: The number of elements of the finite row type n_τ at the place τ;
  `SchurModule.GL.rowEquivFin n τ : n τ ≃ Fin (rankAt n τ)` is the fixed numbering of these rows, and a
  row's position is its number.
* `MatrixAlgebra.permArray`: For maps e_τ from rows to natural numbers, the array over R whose entry at row
  (τ,a), column i is 1 if e_τ(a)=i and 0 otherwise.
* `SchurModule.toPoly`: The linear map from coordinate vectors ξ to polynomials, ξ ↦ Σ_i (Gξ)_i b_i, with G
  the Gram matrix `SchurModule.weylGram` (`SchurModule.weylGramOver` is its image over another ring) and b_i the
  basis `SchurModule.nablaBasis` of products of minors; `SchurModule.GL.nablaCombination` is ξ ↦ Σ_i ξ_i b_i.
* `SchurModule.weylEval`: For an array y, the evaluation vector `ev_y` with entries b_i(y); its polynomial
  under `SchurModule.toPoly` is `SchurModule.weylKernel n κ y`.
* `SchurModule.GL.branchVector`: the product of the leading minors to the powers `γ` with the new row first
  and to the powers `κ'` with the new row last.

## Relation to the literature

Branching from GL(n+1) to GL(n) with multiplicity one. Here the branching map is given for one
interlacing pair as an integer matrix that is equivariant over every field of characteristic 0 and
satisfies an explicit norm bound, and every unitarily equivariant map is a multiple of it. That it
is non-zero is not part of the statement. Source: Goodman, Wallach 2009, Theorem 8.1.1;
Zhelobenko, Compact Lie Groups and their Representations, 1973, ch. X; Molev, Gelfand-Tsetlin bases
for classical Lie algebras, arXiv math/0211289.
-/

open Analysis FormalSeries MatrixAlgebra NumberFields SchurModule

@[expose] public section


noncomputable section

section Branching

open MvPolynomial Finset Fintype Matrix ComplexOrder Norms.L2Operator RingHom

namespace SchurModule.GL
open MatrixAlgebra.GL NumberFields.GL

variable {Φ : Type} [Fintype Φ] [DecidableEq Φ]
  {n N : Φ → Type} [∀ τ : Φ, Fintype (n τ)] [∀ τ : Φ, DecidableEq (n τ)] [∀ τ : Φ, Fintype (N τ)]
  [∀ τ : Φ, DecidableEq (N τ)] (ι : ∀ τ : Φ, n τ ⊕ Unit ≃ N τ) {κ κ₀ γ κ' : Φ → ℕ → ℕ}

/-- `SchurModule.SpansBranchingMaps ι e₀ e A` says that `A` spans the complex maps that are equivariant for
the unitary points of the block group: let `T` be a complex matrix such that, for every tuple `g`
of unitary matrices (`(g τ)ᴴ * g τ = 1`), some `x` with blocks `x τ = diag(g τ, 1)` along `ι`
satisfies `T * ρ_{κ,e}(x) = ρ_{κ₀,e₀}(g) * T`; then `T` is a multiple of `A`. Here `ρ_{κ,e}` is
`SchurModule.weylRep κ e`, the Schur matrix times the powers `e τ` of the determinants, and
`NumberFields.GL.blockScalar ι g 1` is the block matrix `diag(g τ, 1)`. -/
def _root_.SchurModule.SpansBranchingMaps (e₀ e : Φ → ℤ)
    (A : Matrix (WeylIndexFamily n κ₀) (WeylIndexFamily N κ) ℂ) : Prop :=
  ∀ T : Matrix (WeylIndexFamily n κ₀) (WeylIndexFamily N κ) ℂ,
    (∀ g : ∀ τ : Φ, GL (n τ) ℂ, (∀ τ : Φ, (g τ).valᴴ * (g τ).val = 1) →
      ∃ x : (τ : Φ) → GL (N τ) ℂ,
        (∀ τ : Φ, (x τ).val = blockScalar ι (fun τ : Φ ↦ (g τ).val) 1 τ) ∧
        T * weylRep κ e x = weylRep κ₀ e₀ g * T) →
    ∃ a : ℂ, T = a • A

omit [∀ τ : Φ, DecidableEq (n τ)] [∀ τ : Φ, DecidableEq (N τ)] in
/-- There is a complex vector `v` whose images `schur κ (diag(g, 1)) *ᵥ v`, for `g` ranging over
tuples of lower triangular matrices on the rows `n τ`, span the whole space: a row vector `r`
killing all of them is zero. Here `schur κ` is the Schur matrix, acting on the vectors indexed by
`WeylIndexFamily N κ`, `diag(g, 1)` is `blockScalar ι g 1`, and "lower triangular" is written
`(g τ)ᵀ.BlockTriangular (rowEquivFin n τ)` for the fixed numbering `rowEquivFin n τ` of the rows.

This cyclic vector gives multiplicity at most one in the branching rule from GL (n + 1) to GL n
(`SchurModule.GL.spansBranchingMaps_of_equivariant`). -/
lemma exists_cyclic_lower_triangular (κ : Φ → ℕ → ℕ) :
    ∃ v : WeylIndexFamily N κ → ℂ, ∀ r : WeylIndexFamily N κ → ℂ,
      (∀ g : (τ : Φ) → Matrix (n τ) (n τ) ℂ, (∀ τ : Φ, (g τ)ᵀ.BlockTriangular (rowEquivFin n τ)) →
        r ⬝ᵥ schur κ (blockScalar ι g 1) *ᵥ v = 0) →
      r = 0 := by
  classical
  -- Let `u` be the identity matrix with new row `(1, …, 1)` and `v` the evaluation vector at the
  -- permutation array `permArray E` of the row order `E` (new row last); the cyclic vector is
  -- `schur κ u *ᵥ v`.
  -- The map `M ↦ (u + M - u * U M) * (1 + U M)` is a submersion at `0`, and the polynomial
  -- function `z ↦ r ⬝ᵥ schur κ z *ᵥ v` vanishes on its image, hence everywhere.
  -- Below, `(1 - u • U) M` is `M - u * U M`.
  let E : ∀ τ : Φ, N τ ≃ Fin (rankAt N τ) := newRowOrder ι ⊤
  let u (τ : Φ) : Matrix (N τ) (N τ) ℂ := of fun a c ↦ if a = ι τ (.inr ()) ∨ a = c then 1 else 0
  let v : WeylIndexFamily N κ → ℂ := weylEval N κ (permArray fun (τ : Φ) (a : N τ) ↦ (E τ a : ℕ))
  -- `U M` is upper triangular for the order `E`, equals `M` above the diagonal, and its column
  -- sums are the new row of `M`.
  let U₀ (M : ∀ τ : Φ, Matrix (N τ) (N τ) ℂ) (τ : Φ) : Matrix (N τ) (N τ) ℂ := of fun a c ↦
    (if E τ a < E τ c then M τ a c else 0) +
      if a = c then M τ (ι τ (.inr ())) c - ∑ d with E τ d < E τ c, M τ d c else 0
  have hU₀_linear : IsLinearMap ℂ U₀ := by
    constructor
    · simp [U₀, funext_iff, sum_add_distrib]
      grind
    · simp [U₀, funext_iff, ← mul_sum]
      grind
  let U : (∀ τ : Φ, Matrix (N τ) (N τ) ℂ) →L[ℂ] ∀ τ : Φ, Matrix (N τ) (N τ) ℂ :=
    (hU₀_linear.mk' U₀).toContinuousLinearMap
  refine ⟨schur κ u *ᵥ v, fun r hr ↦ ?_⟩
  -- The new row of `u * U M` is that of `M` and its other rows are those of `U M`; so the first
  -- factor has new row `(1, …, 1)` and zeros above the diagonal in the other rows.
  have h_factor (M : ∀ τ : Φ, Matrix (N τ) (N τ) ℂ) :
      ∃ g : ∀ τ : Φ, Matrix (n τ) (n τ) ℂ, (∀ τ : Φ, (g τ)ᵀ.BlockTriangular (rowEquivFin n τ)) ∧
        u + (1 - u • U) M = blockScalar ι g 1 * u := by
    refine ⟨fun τ ↦ ((1 + M - U M) τ).submatrix (ι τ ∘ .inl) (ι τ ∘ .inl), ?_⟩
    simp [funext_iff, ← ext_iff, Matrix.mul_apply, reindex_equiv (ι _), u, U, U₀, E, newRowOrder,
      sum_filter, BlockTriangular, Fin.top_eq_last, Matrix.one_apply, sub_eq_zero,
      blockScalar.eq_unfold, sum_add_distrib]
    grind -order
  -- The upper triangular second factor only scales `v`.
  have h_eigen (M : ∀ τ : Φ, Matrix (N τ) (N τ) ℂ) : schur κ (fun τ : Φ ↦ 1 + U M τ) *ᵥ v =
      (∏ τ : Φ, ∏ a : N τ, (1 + U M) τ a a ^ diagramWeight (rankAt N) κ (τ, E τ a)) • v := by
    have h_upper (τ : Φ) : (1 + U M τ)ᵀᵀ.BlockTriangular (E τ) := by
      simp [U, U₀, BlockTriangular, Matrix.one_apply]
      grind
    -- Both sides are coordinates of the kernel at `permArray E`, substituted by `1 + U M`.
    exact toPoly_injective (by simpa [v] using rowSubst_weylKernel_permArray E _ h_upper)
  let P : MvPolynomial ((τ : Φ) × N τ × N τ) ℂ := C ∘ r ⬝ᵥ schur κ (genericMatrixAt ℂ N) *ᵥ C ∘ v
  have hP (z : ∀ τ : Φ, Matrix (N τ) (N τ) ℂ) : evalMatrix z P = r ⬝ᵥ schur κ z *ᵥ v := by
    simp [P, Function.comp_def, map_dotProduct, map_mulVec]
  have h_vanish (M : ∀ τ : Φ, Matrix (N τ) (N τ) ℂ) :
      evalMatrix ((u + (1 - u • U) M) * (1 + U M)) P = 0 := by
    obtain ⟨g, hg, hM⟩ := h_factor M
    rw [hM, hP]
    simp [Pi.mul_def, hr g hg, schur_mul_left, h_eigen, ← mulVec_mulVec, mulVec_smul]
  have h_zero (z : ∀ τ : Φ, Matrix (N τ) (N τ) ℂ) : r ⬝ᵥ schur κ z *ᵥ v = 0 := by
    rw [← hP]
    refine eq_zero_of_submersion analyticOnNhd_evalMatrix
      (((1 - u • U).hasStrictFDerivAt.const_add u).fun_mul' (U.hasStrictFDerivAt.const_add 1))
      (a := 0) ?_ (.of_forall h_vanish) z
    -- Product rule; as `U 0 = 0`, the derivative at `0` is `u * U M + (M - u * U M) = M`.
    simp [Module.End.one_eq_id]
  -- The vectors `schur κ g *ᵥ v` span (`ext_schur_weylEval`), and `r` is orthogonal to all of them.
  refine (dotProductEquiv ℂ (WeylIndexFamily N κ)).injective (ext_schur_weylEval E fun g ↦ ?_)
  simpa [v] using h_zero fun τ : Φ ↦ (g τ).val

/-- The kernel of the branching map: for arrays `x` (rows `n`) and `y` (rows `N`) over a commutative
ring `S`, the value of `branchVector S ι γ κ'` at `diag(xᵀ, 1) y`, where `xᵀ` is the transposed
square part of `x` in the row order `rowEquivFin`. -/
private def branchKernel (γ κ' : Φ → ℕ → ℕ) {S : Type} [CommRing S] (x : Sigma n × ℕ → S)
    (y : Sigma N × ℕ → S) : S :=
  eval y (rowSubst (blockScalar ι (fun τ : Φ ↦ (squarePart (rowEquivFin n) x τ)ᵀ) 1)
    (branchVector S ι γ κ'))

variable (n) in
/-- The linear map `θ ↦ toPoly n κ₀ θ * detPow S n d` with `d τ = κ' τ (rankAt n τ)`: the
polynomial of the coordinate vector `θ` times the powers `d τ` of the determinants. -/
private def detPowToPoly (κ₀ κ' : Φ → ℕ → ℕ) (S : Type) [CommRing S] :
    (WeylIndexFamily n κ₀ → S) →ₗ[S] MatrixPoly (Sigma n) S :=
  .mulRight S (detPow S n fun τ : Φ ↦ κ' τ (rankAt n τ)) ∘ₗ toPoly n κ₀

omit [DecidableEq Φ] [∀ τ : Φ, DecidableEq (N τ)] [∀ τ : Φ, DecidableEq (n τ)] in
/-- A ring homomorphism `φ` commutes with `branchKernel`: it sends the kernel at `x` and `y` to
the kernel at `φ ∘ x` and `φ ∘ y`. -/
private lemma map_branchKernel {S T : Type} [CommRing S] [CommRing T] (φ : S →+* T)
    (x : Sigma n × ℕ → S) (y : Sigma N × ℕ → S) :
    φ (branchKernel ι γ κ' x y) =
      branchKernel ι γ κ' (fun p : Sigma n × ℕ ↦ φ (x p)) fun p : Sigma N × ℕ ↦ φ (y p) := by
  simp [branchKernel, branchVector, weylKernel, eval_rowSubst, reindex_equiv (ι _), map_eval,
    apply_ite, blockScalar.eq_unfold, squarePart, permArray, Function.comp_def]

omit [DecidableEq Φ] [∀ τ : Φ, DecidableEq (N τ)] [∀ τ : Φ, DecidableEq (n τ)] in
/-- In `y`, `branchKernel` is a semi-invariant of the upper triangular group: replacing `y` by
`borelMul Sigma.fst b y` multiplies it by the diagonal entries of `b` to the powers given by the
weights of `γ` and `κ'`. -/
private lemma branchKernel_borelMul {S : Type} [CommRing S] (b : Φ × ℕ × ℕ → S)
    (x : Sigma n × ℕ → S) (y : Sigma N × ℕ → S) :
    branchKernel ι γ κ' x (borelMul Sigma.fst b y) =
      ((diagramWeight (rankAt N) γ + diagramWeight (rankAt N) κ').prod
        fun (p : Φ × ℕ) (k : ℕ) ↦ b (p.1, p.2, p.2) ^ k) * branchKernel ι γ κ' x y := by
  -- `branchVector` is a product of two kernels, each a semi-invariant; so is its substitution.
  have h_mem : branchVector S ι γ κ' ∈
      nabla S Sigma.fst (diagramWeight (rankAt N) γ + diagramWeight (rankAt N) κ') :=
    SetLike.mul_mem_graded (weylKernel_mem_nablaFamily _) (weylKernel_mem_nablaFamily _)
  simpa only [aeval_eq_eval, branchKernel] using mem_nabla.mp (rowSubst_mem_nabla _ h_mem) S b y

omit [DecidableEq Φ] [∀ τ : Φ, DecidableEq (N τ)] [∀ τ : Φ, DecidableEq (n τ)] in
/-- Let `y'` be the array `diag(g, s) y` and `x'` the array `gᵀ x`. The kernel at `x` and `y'` is
the kernel at `x'` and `y` times the product of the powers
`s τ ^ diagramWeight (rankAt N) γ (τ, 0)`. -/
private lemma branchKernel_blockScalar {S : Type} [CommRing S] (g : ∀ τ : Φ, Matrix (n τ) (n τ) S)
    (s : Φ → S) (x : Sigma n × ℕ → S) (y : Sigma N × ℕ → S) :
    branchKernel ι γ κ' x (fun p : Sigma N × ℕ ↦
        ∑ a : N p.1.fst, blockScalar ι g s p.1.fst p.1.snd a * y (⟨p.1.fst, a⟩, p.2)) =
      (∏ τ : Φ, s τ ^ diagramWeight (rankAt N) γ (τ, 0)) *
        branchKernel ι γ κ' (fun p : Sigma n × ℕ ↦
          ∑ a : n p.1.fst, (g p.1.fst)ᵀ p.1.snd a * x (⟨p.1.fst, a⟩, p.2)) y := by
  classical
  -- With `a` the transposed square part of `x`, that of `gᵀ x` is `a g`. Now
  -- `diag(a, 1) diag(g, s) = diag(1, s) diag(a g, 1)`, and `diag(1, s)` scales `branchVector`.
  let a (τ : Φ) : Matrix (n τ) (n τ) S := (squarePart (rowEquivFin n) x τ)ᵀ
  have h_square : (fun τ : Φ ↦ (squarePart (rowEquivFin n) (fun p : Sigma n × ℕ ↦
      ∑ b : n p.1.fst, (g p.1.fst)ᵀ p.1.snd b * x (⟨p.1.fst, b⟩, p.2)) τ)ᵀ) =
        fun τ : Φ ↦ a τ * g τ := by
    ext τ i j
    simp [a, squarePart, Matrix.mul_apply, mul_comm]
  have h_block : (fun τ : Φ ↦ blockScalar ι a 1 τ * blockScalar ι g s τ) =
      fun τ : Φ ↦ blockScalar ι 1 s τ * blockScalar ι (fun σ : Φ ↦ a σ * g σ) 1 τ := by
    funext τ
    simp [blockScalar, fromBlocks_multiply]
  rw [branchKernel, branchKernel, h_square, ← eval_rowSubst, rowSubst_rowSubst, h_block,
    ← rowSubst_rowSubst, rowSubst_branchVector, map_smul, smul_eval]

/-- Up to the factor `∏ τ, det (g τ) ^ κ' τ (rankAt n τ)`, the Schur matrix of `g` acts on
`detPowToPoly n κ₀ κ' S θ` as the substitution `x ↦ gᵀ x`. -/
private lemma detPowToPoly_smul_schur_mulVec {S : Type} [CommRing S] [IsDomain S] [CharZero S]
    (g : ∀ τ : Φ, Matrix (n τ) (n τ) S) (θ : WeylIndexFamily n κ₀ → S) :
    detPowToPoly n κ₀ κ' S ((∏ τ : Φ, (g τ).det ^ κ' τ (rankAt n τ)) • schur κ₀ g *ᵥ θ) =
      rowSubst (fun τ : Φ ↦ (g τ)ᵀ) (detPowToPoly n κ₀ κ' S θ) := by
  -- By `toPoly_schur` the Schur matrix becomes the substitution (with no power of `det`, as the
  -- ranks agree), and by `rowSubst_detPow` the substitution scales `detPow` by
  -- `∏ τ, det (g τ) ^ κ' τ (rankAt n τ)`.
  simp [detPowToPoly, toPoly_schur, rowSubst_detPow, det_transpose]

/-- The Weyl vector after the generic array has zeros beyond the first entry of its added row. -/
def clearedBranchKernelVector (γ κ' : Φ → ℕ → ℕ) (η : WeylIndexFamily n κ₀ → ℤ)
    (y : Sigma N × ℕ → MatrixPoly (Sigma N) ℤ) :
    WeylIndexFamily n κ₀ → MatrixPoly (Sigma N) ℤ :=
  let g (τ : Φ) : Matrix (n τ) (n τ) (MatrixPoly (Sigma N) ℤ) :=
    of fun a b ↦ y (⟨τ, ι τ (.inl a)⟩, rowEquivFin n τ b)
  (∏ τ, ∏ h ∈ range (rankAt n τ), y (⟨τ, ι τ (.inr ())⟩, 0) ^ γ τ (h + 1)) •
    (∏ τ, (g τ).det ^ κ' τ (rankAt n τ)) • schur κ₀ g *ᵥ C ∘ η

/-- The upper triangular column operations clearing the added row of the generic array. -/
def branchColumnClearer : Φ × ℕ × ℕ → MatrixPoly (Sigma N) ℤ :=
  fun (τ, i, j) ↦ (if i = j then 1 else if i = 0 then -1 else 0) * X (⟨τ, ι τ (.inr ())⟩, j - i)

/-- The monomial exponent introduced by the column operations. -/
def branchClearExponent (γ κ' : Φ → ℕ → ℕ) : Sigma N × ℕ →₀ ℕ :=
  (diagramWeight (rankAt N) γ + diagramWeight (rankAt N) κ').sum fun p k ↦
    Finsupp.single (⟨p.1, ι p.1 (.inr ())⟩, 0) k

omit [∀ τ : Φ, DecidableEq (N τ)] in
/-- Let `c` times the product of the two kernels in `hη` be `toPoly n κ₀ η`, and let `y` have new
row `(t, 0, 0, …)` and block `g` on the rows `n τ`. Expanding the minors along the new row,
`branchKernel ι γ κ' x y` is a power of `t` times the product of those two kernels and of
`det ^ d`, with `d τ = κ' τ (rankAt n τ)`, all at `gᵀ x`. So `c` times it is `detPowToPoly` of
a coordinate vector: `η` moved by `g` and scaled. -/
private lemma eval_detPowToPoly_eq_mul_branchKernel {c : ℤ} {η : WeylIndexFamily n κ₀ → ℤ}
    (hη : c • (weylKernel n (fun (τ : Φ) (h : ℕ) ↦ γ τ (h + 1)) (permArray fun (τ : Φ) (a : n τ) ↦
          ((finRotate (Fintype.card (n τ))).symm (rowEquivFin n τ a) : ℕ)) *
        weylKernel n κ' (permArray fun (τ : Φ) (i : n τ) ↦ (rowEquivFin n τ i : ℕ))) =
      toPoly n κ₀ η)
    (y : Sigma N × ℕ → MatrixPoly (Sigma N) ℤ)
    (hy : ∀ (τ : Φ) (j : ℕ), y (⟨τ, ι τ (.inr ())⟩, j + 1) = 0) :
    ∀ x : Sigma n × ℕ → MatrixPoly (Sigma N) ℤ,
      eval x (detPowToPoly n κ₀ κ' (MatrixPoly (Sigma N) ℤ) (clearedBranchKernelVector ι γ κ' η y)) =
        c * branchKernel ι γ κ' x y := by
  intro x
  let g (τ : Φ) : Matrix (n τ) (n τ) (MatrixPoly (Sigma N) ℤ) :=
    of fun a b ↦ y (⟨τ, ι τ (.inl a)⟩, rowEquivFin n τ b)
  change eval x (detPowToPoly n κ₀ κ' (MatrixPoly (Sigma N) ℤ)
    ((∏ τ, ∏ h ∈ range (rankAt n τ), y (⟨τ, ι τ (.inr ())⟩, 0) ^ γ τ (h + 1)) •
      (∏ τ, (g τ).det ^ κ' τ (rankAt n τ)) • schur κ₀ g *ᵥ C ∘ η)) = _
  rw [map_smul, detPowToPoly_smul_schur_mulVec, detPowToPoly, LinearMap.comp_apply]
  -- Expand both sides into minors. Rewriting `map_toPoly` backwards before descending exposes
  -- `← hη`, with `finRotate.symm` in the same form as in `hη`.
  simp only [detPow, minor, ↓← map_toPoly, ← hη, weylKernel, rowSubst_highestPoly, zsmul_eq_mul,
    map_mul, map_intCast, map_prod, map_pow, map_det, mapMatrix_apply, Matrix.map, of_apply,
    map_sum, map_X, LinearMap.mulRight_apply, mul_assoc, smul_eval, eval_rowSubst, transpose_apply,
    mul_comm _ (x _), eval_X, Equiv.apply_symm_apply, branchKernel, blockScalar.eq_unfold,
    reindex_apply, squarePart, Pi.one_apply, diagonal_one, branchVector, rankAt_eq_succ ι,
    prod_range_succ' (_ ^ γ _ ·), det_fin_zero, one_pow, mul_one, prod_range_succ,
    prod_mul_distrib, submatrix_apply, g]
  simp [det_succ_row_zero, Fin.sum_univ_succ, reindex_equiv (ι _), newRowOrder, mul_pow,
    submatrix, hy, -finRotate_symm_apply, permArray, mul_assoc, prod_mul_distrib, Fin.top_eq_last]
  rw [mul_left_comm]
  -- The minors on both sides agree up to transposition and the numbering of the rows: `congr!`
  -- pairs the factors, and each pair is closed by the same call. The hypotheses are cleared because
  -- `grind` below would also read them.
  clear g hη hy
  conv_rhs => simp +singlePass [← det_transpose, -finRotate_symm_apply]
  congr! <;> simp +instances (disch := grind) [ite_eq_right, ← Fin.eq_mk_iff_val_eq,
    Nat.mod_eq_of_lt, Fin.add_def, -finRotate_symm_apply, ← Equiv.eq_symm_apply] <;> rfl

/-- Recover the integral coefficients of a polynomial in the basis of products of minors. -/
noncomputable def branchingRowCoordinates (κ : Φ → ℕ → ℕ) (f : MatrixPoly (Sigma N) ℤ) :
    WeylIndexFamily N κ → ℤ :=
  fun j ↦ (weylGramOver *ᵥ hookScaledPolyCoords (κ := κ) f) j / hookNumber κ (rankAt N)

omit [∀ τ : Φ, DecidableEq (N τ)] in
private lemma branchingRowCoordinates_nablaCombination (κ : Φ → ℕ → ℕ)
    (v : WeylIndexFamily N κ → ℤ) :
    branchingRowCoordinates κ (nablaCombination κ v) = v := by
  have hf : nablaCombination κ v ∈ nablaFamily ℤ N κ :=
    range_nablaCombination.le ⟨v, rfl⟩
  have h_coordinates : weylGramOver *ᵥ hookScaledPolyCoords (nablaCombination κ v) =
      hookNumber κ (rankAt N) • v := by
    apply nablaCombination_injective
    rw [nablaCombination_weylGramOver_mulVec, hookScaledPolyCoords_spec hf, map_smul]
  funext j
  change (weylGramOver *ᵥ hookScaledPolyCoords (nablaCombination κ v)) j /
    hookNumber κ (rankAt N) = v j
  rw [h_coordinates]
  exact Int.mul_ediv_cancel_left _ hookNumber_ne_zero

/-- The integral branching matrix obtained by clearing the added row, dividing out the resulting
monomial and reading off the coefficients of the products of minors. -/
noncomputable def integralBranchingMatrix (γ κ' : Φ → ℕ → ℕ) (η : WeylIndexFamily n κ₀ → ℤ) :
    Matrix (WeylIndexFamily n κ₀) (WeylIndexFamily N (γ + κ')) ℤ :=
  let y := borelMul Sigma.fst (branchColumnClearer ι) X
  let θ := clearedBranchKernelVector ι γ κ' η y
  let μ := branchClearExponent ι γ κ'
  of fun i ↦ branchingRowCoordinates (γ + κ') (AddMonoidAlgebra.divOf (θ i) μ)

omit [∀ τ : Φ, DecidableEq (N τ)] in
/-- Let `c • (weylKernel n γ₁ P₁ * weylKernel n κ' P) = toPoly n κ₀ η` for an integer `c` and an
integer vector `η`, where `γ₁ τ h = γ τ (h + 1)`, `P` is the permutation array of the row order
`rowEquivFin` and `P₁` that of `rowEquivFin` shifted cyclically by one. (`SchurModule.weylKernel` is the
product of the leading minors to the powers given by the weight; `SchurModule.toPoly n κ₀` sends a
coordinate vector to its polynomial.) Then `B = integralBranchingMatrix ι γ κ' η` satisfies (a) and (b). (a)
Applied on the right to `weylGramOver *ᵥ weylEval n κ₀ P`, the coordinates of `weylKernel n κ₀ P`,
it gives a vector ξ whose polynomial `nablaCombination (γ + κ')` ξ = Σ ξ_i b_i (b_i the basis minor
products) is `c • branchVector ℂ ι γ κ'`; the latter is the product of leading h×h minors to the
powers γ τ h with the added row first and κ' τ h with it last. (b) Over every field of
characteristic zero, `B * schur (γ + κ') (diag(g, s)) = χ • (schur κ₀ g * B)` with `χ = ∏ τ, s τ ^
diagramWeight (rankAt N) γ (τ, 0) * det (g τ) ^ κ' τ (rankAt n τ)`. Here `schur` is the Schur matrix
on the Weyl module and `diag(g, s)` is `blockScalar ι g s`. -/
lemma integralBranchingMatrix_spec {c : ℤ} {η : WeylIndexFamily n κ₀ → ℤ}
    (hη : c • (weylKernel n (fun (τ : Φ) (h : ℕ) ↦ γ τ (h + 1)) (permArray fun (τ : Φ) (a : n τ) ↦
          ((finRotate (Fintype.card (n τ))).symm (rowEquivFin n τ a) : ℕ)) *
        weylKernel n κ' (permArray fun (τ : Φ) (i : n τ) ↦ (rowEquivFin n τ i : ℕ))) =
      toPoly n κ₀ η) :
    let B := integralBranchingMatrix ι γ κ' η
    -- (a)
    nablaCombination (γ + κ') ((weylGramOver *ᵥ weylEval n κ₀
        (permArray fun (τ : Φ) (i : n τ) ↦ (rowEquivFin n τ i : ℕ))) ᵥ*
          B.map (Int.cast : ℤ → ℂ)) =
      (c : ℂ) • branchVector ℂ ι γ κ' ∧
    -- (b)
    ∀ (R : Type) [Field R] [CharZero R] (g : (τ : Φ) → Matrix (n τ) (n τ) R) (s : Φ → R),
      B.map (Int.cast : ℤ → R) * schur (γ + κ') (blockScalar ι g s) =
        (∏ τ : Φ, s τ ^ diagramWeight (rankAt N) γ (τ, 0) * (g τ).det ^ κ' τ (rankAt n τ)) •
          (schur κ₀ g * B.map (Int.cast : ℤ → R)) := by
  classical
  -- Say that `θ` represents `m` times the kernel at `y` if `detPowToPoly n κ₀ κ' S θ` has the
  -- values `m * branchKernel ι γ κ' x y`. We move `η` to the generic point, read off `B` from the
  -- coefficients of the kernel, and get both claims from one fact: `B ev_y` represents `c` times
  -- the kernel at `y`.
  -- Column operations on the generic point `X`, with `X₀ τ` and `X_j τ` its entries in the new row
  -- and columns `0` and `j`: column `0` is multiplied by `X₀ τ`, and column `j > 0` becomes
  -- `X₀ τ * column j - X_j τ * column 0`. They clear the new row beyond its first entry and
  -- multiply the kernel by a monomial `y ^ μ`.
  let β := branchColumnClearer ι
  let y := borelMul Sigma.fst β X
  let θ := clearedBranchKernelVector ι γ κ' η y
  let μ := branchClearExponent ι γ κ'
  have h_new_row (τ : Φ) (j : ℕ) : y (⟨τ, ι τ (.inr ())⟩, j + 1) = 0 := by
    simp [y, β, branchColumnClearer, borelMul, sum_range_succ', mul_comm]
  have hθ (x : Sigma n × ℕ → MatrixPoly (Sigma N) ℤ) :
      eval x (detPowToPoly n κ₀ κ' (MatrixPoly (Sigma N) ℤ) θ) =
        monomial μ 1 * (branchKernel ι γ κ' x X * (c : MatrixPoly (Sigma N) ℤ)) := by
    simpa [θ, y, β, branchColumnClearer, μ, branchClearExponent, branchKernel_borelMul,
      Int.cast_comm, X_pow_eq_monomial, Finsupp.prod, Finsupp.sum, ← monomial_sum_one,
      sum_add_distrib, mul_assoc] using eval_detPowToPoly_eq_mul_branchKernel ι hη y h_new_row x
  -- `c` times the kernel at generic `x` and `y` is a polynomial in `y` over `ℤ[x]`. As a
  -- semi-invariant it is a combination of the basis `nablaBasis`, with coordinates `f`. The weight
  -- is written with the zero sum that `nabla_le_span_nablaBasis_mul_detPow 0` expects.
  have h_semi : c • branchKernel ι γ κ' (C ∘ (X : Sigma n × ℕ → MatrixPoly (Sigma n) ℤ)) X ∈
      nabla (MatrixPoly (Sigma n) ℤ) Sigma.fst (diagramWeight (rankAt N) (γ + κ') +
        ∑ τ : Φ, (0 : Φ → ℕ) τ • ∑ i ∈ range (rankAt N τ), Finsupp.single (τ, i) 1) := by
    simp [mem_nabla, map_branchKernel, branchKernel_borelMul, mul_left_comm, diagramWeight_add,
      aeval_def, ← coe_eval₂Hom]
  obtain ⟨f, hf⟩ := LinearMap.mem_range.mp (nabla_le_span_nablaBasis_mul_detPow 0 h_semi)
  -- Compare the coefficients of `y ^ (μ + δ)` in `hθ`: the coefficient of `y ^ δ` in that
  -- polynomial lies in the range of `detPowToPoly n κ₀ κ' ℤ`. By `coord_mem_of_coeff_mem` so do the
  -- coordinates `f j`; their preimages `B j` are the columns of the matrix.
  have h_coeff_eq (δ : Sigma N × ℕ →₀ ℕ) :
      detPowToPoly n κ₀ κ' ℤ (fun i ↦ (θ i).coeff (μ + δ)) =
        (c • branchKernel ι γ κ' (C ∘ (X : Sigma n × ℕ → MatrixPoly (Sigma n) ℤ)) X).coeff δ := by
    refine MvPolynomial.funext fun x ↦ ?_
    have h_shift : (eval (C ∘ x) (detPowToPoly n κ₀ κ' (MatrixPoly (Sigma N) ℤ) θ)).coeff (μ + δ) =
        (branchKernel ι γ κ' (fun p : Sigma n × ℕ ↦ (x p : MatrixPoly (Sigma N) ℤ)) X *
          (c : MatrixPoly (Sigma N) ℤ)).coeff δ := by
      rw [hθ, coeff_monomial_mul, one_mul]
      -- On `ℤ` the map `C` is the cast by definition.
      rfl
    simpa [← map_nablaBasis C, ← map_detPow C, detPowToPoly, weylEval, dotProduct, mulVec,
      -map_nablaBasis, -map_detPow, map_branchKernel, coeff_sum, mul_comm (eval x _), eval_toPoly,
      ← Int.cast_comm, ← zsmul_eq_mul, ← coeff_map, ← eval₂_comp] using h_shift
  have h_coeff (δ : Sigma N × ℕ →₀ ℕ) :
      (c • branchKernel ι γ κ' (C ∘ (X : Sigma n × ℕ → MatrixPoly (Sigma n) ℤ)) X).coeff δ ∈
        (detPowToPoly n κ₀ κ' ℤ).range.toAddSubgroup :=
    ⟨_, h_coeff_eq δ⟩
  have h_coord : ∀ j : WeylIndexFamily N (γ + κ'), ∃ b : WeylIndexFamily n κ₀ → ℤ,
      detPowToPoly n κ₀ κ' ℤ b = f j :=
    coord_mem_of_coeff_mem _ _ hf h_coeff
  choose B hB using h_coord
  have h_coeff_vector (δ : Sigma N × ℕ →₀ ℕ) :
      (fun i ↦ (θ i).coeff (μ + δ)) =
        ∑ j : WeylIndexFamily N (γ + κ'), (nablaBasis ℤ N (γ + κ') j).coeff δ • B j := by
    apply toPoly_injective
    apply (isRegular_detPow (R := ℤ) (n := n) (e := fun τ : Φ ↦ κ' τ (rankAt n τ))).right
    change detPowToPoly n κ₀ κ' ℤ _ = detPowToPoly n κ₀ κ' ℤ _
    have h_basisCoeff (j : WeylIndexFamily N (γ + κ')) :
        (nablaBasis (MatrixPoly (Sigma n) ℤ) N (γ + κ') j).coeff δ =
          C ((nablaBasis ℤ N (γ + κ') j).coeff δ) := by
      rw [← map_nablaBasis C, coeff_map]
    have h := congrArg (fun p : MatrixPoly (Sigma N) (MatrixPoly (Sigma n) ℤ) ↦ p.coeff δ) hf
    simp only [Fintype.linearCombination_apply, detPow_zero, mul_one, coeff_sum, smul_eq_C_mul,
      coeff_C_mul, h_basisCoeff] at h
    rw [h_coeff_eq, ← h, map_sum]
    refine sum_congr rfl fun j _ ↦ ?_
    have h_cast (a : ℤ) : (C a : MatrixPoly (Sigma n) ℤ) = a := map_intCast C a
    rw [map_smul, hB, zsmul_eq_mul, h_cast, mul_comm]
  have h_rows (i : WeylIndexFamily n κ₀) :
      AddMonoidAlgebra.divOf (θ i) μ = nablaCombination (γ + κ') (fun j ↦ B j i) := by
    ext δ
    change (θ i).coeff (μ + δ) = (nablaCombination (γ + κ') fun j ↦ B j i).coeff δ
    have h_app := congrFun (h_coeff_vector δ) i
    rw [Finset.sum_apply] at h_app
    rw [Fintype.linearCombination_apply, coeff_sum]
    refine h_app.trans (sum_congr rfl fun j _ ↦ ?_)
    rw [Pi.smul_apply, zsmul_eq_mul, smul_eq_C_mul, coeff_C_mul, mul_comm]
    simp
  have h_matrix : integralBranchingMatrix ι γ κ' η = (of B)ᵀ := by
    ext i j
    change branchingRowCoordinates (γ + κ') (AddMonoidAlgebra.divOf (θ i) μ) j = B j i
    rw [h_rows, branchingRowCoordinates_nablaCombination]
  -- Specialise `hf` at points `x` and `y` over any ring.
  have hB_kernel {T : Type} [CommRing T] (y : Sigma N × ℕ → T) (x : Sigma n × ℕ → T) :
      eval x (detPowToPoly n κ₀ κ' T ((of B)ᵀ.map (↑) *ᵥ weylEval N (γ + κ') y)) =
        c * branchKernel ι γ κ' x y := by
    simpa [← eval_map, dotProduct, detPowToPoly, ← hB, map_branchKernel, weylEval, mulVec_eq_sum,
      smul_eq_C_mul, mul_comm (eval y _), linearCombination_apply, eval_toPoly, aeval_def] using
      congrArg (eval₂ (aeval x).toRingHom y) hf
  change _ ∧ _
  rw [h_matrix]
  refine ⟨MvPolynomial.funext fun y ↦ ?_, ?_⟩
  · -- For `x` the identity matrix, `det x = 1` and the kernel is `branchVector` evaluated at `y`.
    simpa [linearCombination_apply, branchKernel, detPowToPoly, detPow, ← dotProduct.eq_1,
      dotProduct_mulVec, Fin.val_inj, map.eq_1 (of _), vecMul_mulVec, ← transpose_map,
      weylGram_isSymm.eq, ← weylEval.eq_1, minor, eval_toPoly, map_det, permArray, ← diagonal.eq_1,
      blockScalar.eq_unfold, squarePart] using
      hB_kernel y (permArray fun (τ : Φ) (i : n τ) ↦ (rowEquivFin n τ i : ℕ))
  intro S _ _ g s
  -- It suffices to compare the two sides on the vectors `ev_y`, and there after applying
  -- `detPowToPoly n κ₀ κ' S`, which is injective because the product of the powers
  -- `det ^ κ' τ (rankAt n τ)` is not a zero divisor.
  refine toLin'.injective (ext_weylEval 0 (fun y _ _ ↦ ?_) Set.infinite_univ)
  refine toPoly_injective
    ((isRegular_detPow (R := S) (n := n) (e := fun τ : Φ ↦ κ' τ (rankAt n τ))).right ?_)
  change detPowToPoly n κ₀ κ' S _ = detPowToPoly n κ₀ κ' S _
  refine MvPolynomial.funext fun x ↦ ?_
  -- By `hB_kernel` the left side is `c` times the kernel at `x` and `diag(g, s) y`, and the right
  -- side is a power of `s` times `c` times the kernel at `gᵀ x` and `y`.
  simp [schur_mulVec_weylEval_of_schurDetExp_eq_zero, hB_kernel, branchKernel_blockScalar ι g s x y,
    detPowToPoly_smul_schur_mulVec g, mul_smul, eval_rowSubst, mul_left_comm, prod_mul_distrib,
    -mulVec_mulVec]

/-- Let `v` be the Gram matrix `weylGramOver` times the evaluation vector at the permutation array
of `rowEquivFin`. Let `B` be an integral matrix such that `nablaCombination` (ξ ↦ Σ ξ_i b_i over the
basis products of minors) sends the row vector `v ᵥ* B` to `c • branchVector ℂ ι γ κ'` with `c ≠ 0`.
Here `branchVector` is the product of the leading minors to the powers `γ`, with the added row
first, and of those to the powers `κ'`, with the added row last. Let `B` also be equivariant over
`ℂ`: `B * schur (γ + κ') (diag(g, 1)) = (∏ τ, det (g τ) ^ κ' τ (rankAt n τ)) • (schur κ₀ g * B)`
for all `g`, where `diag(g, 1)` is `blockScalar ι g 1`. If `e₀ τ = e τ + κ' τ (rankAt n τ)`, then
every complex matrix intertwining weights `(γ + κ', e)` and `(κ₀, e₀)` on the unitary points of the
block group is a multiple of `B` (`SchurModule.SpansBranchingMaps`). -/
lemma spansBranchingMaps_of_equivariant {c : ℤ} (hc : c ≠ 0) {e e₀ : Φ → ℤ}
    (he₀ : ∀ τ : Φ, e₀ τ = e τ + κ' τ (rankAt n τ))
    {B : Matrix (WeylIndexFamily n κ₀) (WeylIndexFamily N (γ + κ')) ℤ}
    (B_top : nablaCombination (γ + κ') ((weylGramOver *ᵥ weylEval n κ₀
        (permArray fun (τ : Φ) (i : n τ) ↦ (rowEquivFin n τ i : ℕ))) ᵥ*
          B.map (Int.cast : ℤ → ℂ)) =
      (c : ℂ) • branchVector ℂ ι γ κ')
    (B_block : ∀ g : ∀ τ : Φ, Matrix (n τ) (n τ) ℂ,
      B.map (Int.cast : ℤ → ℂ) * schur (γ + κ') (blockScalar ι g 1) =
        (∏ τ : Φ, (g τ).det ^ κ' τ (rankAt n τ)) • (schur κ₀ g * B.map (Int.cast : ℤ → ℂ))) :
    SpansBranchingMaps ι e₀ e (B.map (Int.cast : ℤ → ℂ)) := by
  -- `D g T` is the defect of equivariance of `T` at `g`. An equivariant `T` is determined by the
  -- number `x ᵥ* T ⬝ᵥ v`, with `x` the coordinates of `weylKernel n κ₀ (permArray (rowEquivFin n))`
  -- in the basis `nablaBasis` and `v` the cyclic vector.
  intro T hT
  set G₀ : Matrix (WeylIndexFamily n κ₀) (WeylIndexFamily n κ₀) ℂ := weylGramOver
  set x : WeylIndexFamily n κ₀ → ℂ :=
    G₀ *ᵥ weylEval n κ₀ (permArray fun (τ : Φ) (i : n τ) ↦ (rowEquivFin n τ i : ℕ))
  let d (g : ∀ τ : Φ, Matrix (n τ) (n τ) ℂ) : ℂ := ∏ τ, (g τ).det ^ κ' τ (rankAt n τ)
  obtain ⟨v, v_cyclic⟩ : ∃ v : WeylIndexFamily N (γ + κ') → ℂ, ∀ r : WeylIndexFamily N (γ + κ') → ℂ,
      (∀ g : (τ : Φ) → Matrix (n τ) (n τ) ℂ, (∀ τ : Φ, (g τ)ᵀ.BlockTriangular (rowEquivFin n τ)) →
        r ⬝ᵥ schur (γ + κ') (blockScalar ι g 1) *ᵥ v = 0) →
      r = 0 :=
    exists_cyclic_lower_triangular ι (γ + κ')
  let D {R : Type} [CommRing R] (g : (τ : Φ) → Matrix (n τ) (n τ) R) :
      Module.End R (Matrix (WeylIndexFamily n κ₀) (WeylIndexFamily N (γ + κ')) R) :=
    mulRightLinearMap _ R (schur (γ + κ') (blockScalar (R := R) ι g 1)) -
      (∏ τ, (g τ).det ^ κ' τ (rankAt n τ)) • mulLeftLinearMap _ R (schur κ₀ g)
  have eq_zero (T' : Matrix (WeylIndexFamily n κ₀) (WeylIndexFamily N (γ + κ')) ℂ)
      (hT' : ∀ g : (τ : Φ) → Matrix (n τ) (n τ) ℂ, D g T' = 0) (h_value_zero : x ᵥ* T' ⬝ᵥ v = 0) :
      T' = 0 := by
    have h_row (g : (τ : Φ) → Matrix (n τ) (n τ) ℂ) :
        x ᵥ* T' ᵥ* schur (γ + κ') (blockScalar ι g 1) = d g • x ᵥ* schur κ₀ g ᵥ* T' := by
      simpa [D, d, sub_eq_zero, vecMul_sub, vecMul_smul] using congrArg (x ᵥ* ·) (hT' g)
    -- `x` is an eigenvector of the lower triangular group, under which `v` is cyclic.
    have x_mul_T : x ᵥ* T' = 0 := by
      refine v_cyclic _ fun g hg ↦ ?_
      -- The eigenvalue is the scalar of `rowSubst_weylKernel_permArray`; it is found by
      -- unification, so it is left as a hole.
      obtain ⟨a, ha⟩ : ∃ a : ℂ, x ᵥ* schur κ₀ g = a • x :=
        ⟨_, by simpa [vecMul_schur_eq_iff, x, G₀, nablaCombination_weylGramOver_mulVec] using
          rowSubst_weylKernel_permArray _ _ hg⟩
      simp [h_row, h_value_zero, dotProduct_mulVec, ha, smul_vecMul]
    -- By `h_row`, `T'` kills all `x ᵥ* schur κ₀ g` with `g` invertible, and these span.
    have T_mul_gram : T'ᵀ * G₀ = 0 := by
      refine toLin'.injective (ext_schur_weylEval (rowEquivFin n) fun g ↦ ?_)
      simpa [mulVec_mulVec _ weylGramOver, x_mul_T, d, G₀, mulVec_transpose, weylGramOver_mul_schur,
        ← mulVec_mulVec, prod_eq_zero_iff, GeneralLinearGroup.det_ne_zero] using
        (h_row fun τ ↦ (g τ).valᵀ).symm
    have G₀_invertible : Invertible G₀ := weylGramOver_posDef.isUnit.invertible (a := G₀)
    simpa using congrArg (fun M ↦ M * ⅟G₀) T_mul_gram
  -- `T` is equivariant for unitary `g`, hence for all `g` by Zariski density: an entry of the
  -- defect is a polynomial in `g`, and at a unitary `g` the factor `det ^ e` cancels from `hT`.
  have T_equiv (g : (τ : Φ) → Matrix (n τ) (n τ) ℂ) : D g T = 0 := by
    ext i j
    have h_eval (z : ∀ τ : Φ, Matrix (n τ) (n τ) ℂ) :
        evalMatrix z (D (genericMatrixAt ℂ n) (T.map C) i j) = D z T i j := by
      simp [D, blockScalar.eq_unfold, map_matrix_mul, Function.comp_def, ← submatrix_map,
        fromBlocks_map, map_det]
    have h_unitary (z : ∀ τ : Φ, Matrix (n τ) (n τ) ℂ) (hz : ∀ τ : Φ, (z τ)ᴴ * z τ = 1) :
        D z T i j = 0 := by
      obtain ⟨y, hy, h_equiv⟩ := hT (fun τ ↦ ⟨z τ, (z τ)ᴴ, mul_eq_one_symm (hz τ), hz τ⟩) hz
      simpa [D, he₀, hy, det_ne_zero_of_left_inverse (hz _), blockScalar.eq_unfold, sub_eq_zero,
        weylRep, Units.smul_def, _root_.zpow_add, prod_mul_distrib, mul_assoc, prod_eq_zero_iff,
        zpow_ne_zero] using congrFun₂ h_equiv i j
    rw [← h_eval]
    exact zariski_dense_unitary g _ fun z hz ↦ (h_eval z).trans (h_unitary z hz)
  have B_defect (g : (τ : Φ) → Matrix (n τ) (n τ) ℂ) : D g (B.map (Int.cast : ℤ → ℂ)) = 0 :=
    sub_eq_zero.mpr (B_block g)
  -- `B ≠ 0` because `c • branchVector ℂ ι γ κ' ≠ 0`, so `x ᵥ* B ⬝ᵥ v ≠ 0`.
  have h_kernel_ne (κ : Φ → ℕ → ℕ) (e : ∀ τ : Φ, N τ ≃ Fin (rankAt N τ)) :
      weylKernel (R := ℂ) N κ (permArray fun (τ : Φ) (a : N τ) ↦ (e τ a : ℕ)) ≠ 0 :=
    ne_zero_of_map (ne_zero_of_eq_one (eval_weylKernel_permArray e))
  have value_ne : x ᵥ* B.map (↑) ⬝ᵥ v ≠ 0 := by
    intro h
    simpa [eq_zero _ B_defect h, branchVector, hc, h_kernel_ne] using B_top.symm
  -- `T - a • B` is equivariant and `x ᵥ* (T - a • B) ⬝ᵥ v = 0`, so it is zero.
  set a : ℂ := x ᵥ* T ⬝ᵥ v / x ᵥ* B.map (↑) ⬝ᵥ v with ha
  refine ⟨a, sub_eq_zero.mp (eq_zero _ (fun g ↦ ?_) ?_)⟩
  · show D g (T - a • B.map Int.cast) = 0
    simp [T_equiv, B_defect]
  · show x ᵥ* (T - a • B.map Int.cast) ⬝ᵥ v = 0
    simp [ha, value_ne, vecMul_sub, vecMul_smul]

/-- The integral matrix for the interlacing pair. -/
noncomputable def _root_.SchurModule.branchingMatrix (κ₀ : Φ → ℕ → ℕ) (q : ℕ)
    (hκ : γ + κ' = κ) : Matrix (WeylIndexFamily n κ₀) (WeylIndexFamily N κ) ℤ :=
  hκ ▸ integralBranchingMatrix ι γ κ' (branchingKernelVector n κ₀ κ' q)

/-- Branching from `GL (n + 1)` to `GL n`. Write `κ = γ + κ'`: of the `κ τ h` columns of height `h`,
`γ τ h` lose a box and `κ' τ h` keep theirs, and `κ₀ τ h = κ' τ h + γ τ (h + 1)` for
`0 < h < rankAt n τ`. Columns of height `rankAt n τ` that keep their box become powers of `det`:
`e₀ τ = e τ + κ' τ (rankAt n τ)`. Let all columns of height below `q` lose a box. Write
`ρ = weylRep κ e` and `ρ₀ = weylRep κ₀ e₀`. The integral matrix `br` has three properties. (a)
Over every field of characteristic zero, `br ρ(diag(g, s)) = (∏ τ, s τ ^ (diagramWeight (rankAt N) γ
(τ, 0) + e τ)) ρ₀(g) br`. (b) Its operator norm for the Gram norms is at most `L ^ (3 L)` if `L`
bounds the number of boxes of `κ₀` in columns of height `h` with `q ≤ h < rankAt n τ`; the bound is
stated for squared norms. (c) It spans the maps over `ℂ` that are equivariant for the unitary block
group.

Part of the multiplicity-one branching rule from GL (n + 1) to GL n: for a given interlacing pair,
the integral matrix is equivariant and the multiplicity is at most one. -/
lemma _root_.SchurModule.branchingMatrix_spec (κ₀ : Φ → ℕ → ℕ) (q : ℕ) (e e₀ : Φ → ℤ) (hκ : γ + κ' = κ)
    (hκ₀ : ∀ τ : Φ, ∀ h ∈ Ioo 0 (rankAt n τ), κ₀ τ h = κ' τ h + γ τ (h + 1))
    (hq : ∀ τ : Φ, ∀ i < q, κ' τ i = 0) (he₀ : ∀ τ : Φ, e₀ τ = e τ + κ' τ (rankAt n τ)) :
    let br := SchurModule.branchingMatrix ι κ₀ q hκ
    -- (a)
    (∀ (R : Type) [Field R] [CharZero R] (g : (τ : Φ) → GL (n τ) R) (s : Φ → Rˣ)
      (x : (τ : Φ) → GL (N τ) R),
      (∀ τ : Φ, (x τ).val = blockScalar ι (fun τ : Φ ↦ (g τ).val) (fun τ : Φ ↦ (s τ).val) τ) →
      br.map (Int.cast : ℤ → R) * weylRep κ e x =
        (∏ τ : Φ, s τ ^ (diagramWeight (rankAt N) γ (τ, 0) + e τ)) •
          (weylRep κ₀ e₀ g * br.map (Int.cast : ℤ → R))) ∧
    -- (b)
    (∀ L : ℕ, ∑ τ : Φ, ∑ h ∈ Ico q (rankAt n τ), h * κ₀ τ h ≤ L →
      ∀ ξ : WeylIndexFamily N κ → ℂ,
        weylNormSq (br.map (Int.cast : ℤ → ℂ) *ᵥ ξ) ≤ ((L ^ L) ^ 3) ^ 2 * weylNormSq ξ) ∧
    -- (c)
    SpansBranchingMaps ι e₀ e (br.map (Int.cast : ℤ → ℂ)) := by
  -- Use the hook-scaled branching kernel vector to read off the integral matrix.
  subst hκ
  dsimp only [SchurModule.branchingMatrix]
  let c := branchingKernelScale n κ₀ q
  obtain ⟨c_pos : 0 < c, c_le, hη⟩ :=
    branchingKernelVector_spec (n := n) (γ := fun (τ : Φ) (h : ℕ) ↦ γ τ (h + 1)) hq hκ₀
  set B := integralBranchingMatrix ι γ κ' (branchingKernelVector n κ₀ κ' q)
  obtain ⟨B_top, B_equiv⟩ := integralBranchingMatrix_spec ι hη
  -- Equivariance over `ℂ` for `diag(g, 1)`.
  have B_block (g : ∀ τ : Φ, Matrix (n τ) (n τ) ℂ) :
      B.map (Int.cast : ℤ → ℂ) * schur (γ + κ') (blockScalar ι g 1) =
        (∏ τ : Φ, (g τ).det ^ κ' τ (rankAt n τ)) • (schur κ₀ g * B.map (Int.cast : ℤ → ℂ)) := by
    simpa using B_equiv ℂ g 1
  refine ⟨fun R _ _ g s x hx ↦ ?_, fun L hL ξ ↦ ?_,
    spansBranchingMaps_of_equivariant ι c_pos.ne' he₀ B_top B_block⟩
  · -- Multiply `B_equiv` by the powers of the determinants, with `det (x τ) = det (g τ) * s τ`.
    have h_schur : B.map (Int.cast : ℤ → R) * schur (γ + κ') (fun τ : Φ ↦ (x τ).val) =
        (∏ τ : Φ, (s τ).val ^ diagramWeight (rankAt N) γ (τ, 0) *
            (g τ).val.det ^ κ' τ (rankAt n τ)) •
          (schur κ₀ (fun τ : Φ ↦ (g τ).val) * B.map (Int.cast : ℤ → R)) := by
      rw [funext hx]
      exact B_equiv R (fun τ : Φ ↦ (g τ).val) fun τ : Φ ↦ (s τ).val
    have h_det (τ : Φ) : (x τ).val.det = (g τ).val.det * (s τ).val := by
      simp [hx τ, blockScalar]
    simp [weylRep, h_schur, h_det, he₀, Units.smul_def, mul_zpow, _root_.zpow_add, smul_smul,
      prod_mul_distrib, mul_assoc, mul_left_comm]
  · have hc_le : (c : ℝ) ≤ ((L : ℝ) ^ L) ^ 3 := by exact_mod_cast c_le L hL
    have hc_nonneg : (0 : ℝ) ≤ c := by exact_mod_cast c_pos.le
    calc weylNormSq (B.map (Int.cast : ℤ → ℂ) *ᵥ ξ)
      _ ≤ (c : ℝ) ^ 2 * weylNormSq ξ := weylNormSq_mulVec_le_of_equivariant ι hκ₀ B_top B_block ξ
      _ ≤ (((L : ℝ) ^ L) ^ 3) ^ 2 * weylNormSq ξ := by
        gcongr
        exact weylNormSq_nonneg ξ

end SchurModule.GL

end Branching

end
