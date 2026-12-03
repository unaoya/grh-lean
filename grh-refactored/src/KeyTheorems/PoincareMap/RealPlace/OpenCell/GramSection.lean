module

public import KeyTheorems.PoincareMap.RealPlace.OpenCell.OpenCellSectionMatrix

/-!
# The Gram section γ_Z of the frame Gram matrix map on the unitary group G₁

For `γ` in the unitary group `MatrixAlgebra.Shape.G₁`, let `Z(γ) = PoincareMap.realFrameGram γ = Fᴴ J₁ γ F` be the
matrix of products of the frame `F = (e₁, …, e_ϱ, z)` with its translate by `γ`. Let
`Ω = MatrixAlgebra.Shape.openCell` be the open set of invertible `Z` for which `ξ(Z) = inverseLastDiagonalEntry Z`, the last
diagonal entry of `Z⁻¹`, has absolute value less than `1`. The file writes down an explicit matrix
`γ_Z` for `Z ∈ Ω` and proves that it is real differentiable with polynomial bounds.

## Main definitions and results

* `PoincareMap.RealPlace.gramSectionMatrixOfPair`: a matrix in two variables `Z`, `W`, equal to `γ_Z` at `W = Zᴴ`.
* `PoincareMap.RealPlace.differentiableAt_gramSectionMatrixOfPair`,
  `PoincareMap.RealPlace.norm_gramSectionMatrixOfPair_le_and_norm_fderiv_le`: the matrix is real differentiable in
  `Z`, with polynomial bounds for it and its derivative.
  `PoincareMap.RealPlace.IsBoundedInCell.norm_gramSectionMatrixOfPair_le` asks for bounds at the point `Z` only.
* `PoincareMap.RealPlace.gramSection`: on `Ω` the matrix is an isometry of `J₁`
  (`PoincareMap.RealPlace.gramSectionMatrixOfPair_isometry`), so it is the matrix of an
  element `γ_Z` of `G₁` (`PoincareMap.RealPlace.coe_gramSection`).
* `PoincareMap.RealPlace.measurable_gramSection`: the section is measurable.
* `PoincareMap.RealPlace.realFrameGram_gramSection`: `Z(γ_Z) = Z` for `Z ∈ Ω`.
* `PoincareMap.RealPlace.gramSectionTransport` carries the pair of frames of `γ` to those of
  the section when `Z(γ) = Z ∈ Ω`.

Notions from other files:
* `MatrixAlgebra.Shape.BesselIndex`: the index set of the basis `e₁, …, e_ϱ`, `x_k` (`k ∈ κ`), `z`,
  `e*₁, …, e*_ϱ`; `k₀ = MatrixAlgebra.Shape.k₀` is a distinguished index in `κ`.
* `MatrixAlgebra.Shape.J₁`: the Gram matrix of the hermitian form defining `G₁`, with `ϱ` hyperbolic pairs
  `e_a, e*_a`, the identity on the span `X₀` of the `x_k` (`k ∈ κ`), and `h(z, z) = -1`.
* `MatrixAlgebra.Shape.frameCols`, `MatrixAlgebra.Shape.dualFrameCols`: the matrices `F` and `F'` whose columns are the
  basis vectors `(e₁, …, e_ϱ, z)` and `(e*₁, …, e*_ϱ, x_{k₀})`.
* `MatrixAlgebra.Shape.FrameMatrix`: the complex `(ϱ+1) × (ϱ+1)` matrices; `MatrixAlgebra.Shape.top` is the last index.
## Relation to the literature

Source: undetermined.
-/

open Analysis ClassField DiscreteSeries Existence MatrixAlgebra NumberFields UnitaryGroups

@[expose] public section

open PoincareMap

noncomputable section

namespace PoincareMap.RealPlace

open Matrix Function Fin Metric Real Complex Norms.L2Operator Shape

variable {𝔰 : Shape}

/-! ## The Gram section and double cosets over the open cell -/

open IsHermitianInvolution

/-- The matrix `gramSectionMatrixOfPair Z Zᴴ` sends the frame `F = (e₁, …, e_ϱ, z)` to the columns of
`gramSectionFrameImage Z Zᴴ = (F Y + F' diag(1, …, 1, s)) Z`. Here `F' = (e*₁, …, e*_ϱ, x_{k₀})`,
`Y = dualFrameCoefficientsInFrame Z Zᴴ` and `s = (1 - ξ(Z) ξ(Zᴴ)) ^ (1 / 2)` with `ξ = inverseLastDiagonalEntry`. -/
theorem gramSectionMatrixOfPair_mul_frameCols {Z : 𝔰.FrameMatrix} :
    gramSectionMatrixOfPair Z Zᴴ * 𝔰.frameCols = gramSectionFrameImage Z Zᴴ := by
  simp [gramSectionMatrixOfPair, Matrix.sub_mul, diagLast, Matrix.mul_assoc, Matrix.add_mul,
    ← ext_iff, Matrix.one_apply, Matrix.mul_apply, sum_univ_castSucc, diagonal_apply, Fin.ne_of_gt,
    forall_fin_succ']

/-- For index maps `u`, `v`, multiplying `M` by the matrices of basis vectors `(inclMatrix ℂ u)ᴴ`
on the left and `inclMatrix ℂ v` on the right selects the rows `u` and the columns `v` of `M`. -/
lemma conjTranspose_inclMatrix_mul_mul_inclMatrix {l m n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℂ) (u : l → n) (v : m → n) :
    (inclMatrix ℂ u)ᴴ * M * inclMatrix ℂ v = M.submatrix u v := by
  rw [Matrix.mul_assoc, mul_inclMatrix]
  ext i j
  simp [Matrix.mul_apply, Matrix.one_apply]

/-- The Gram matrix of the frame `F = (e₁, …, e_ϱ, z)` for the form `𝔰.J₁` is
`diagLast 0 - 1 = diag(0, …, 0, -1)`. -/
lemma frameCols_gram_frameCols : 𝔰.frameColsᴴ * 𝔰.J₁ * 𝔰.frameCols = diagLast 0 - 1 := by
  rw [frameCols_J₁_gram]
  ext a b
  cases a using lastCases <;> cases b using lastCases <;>
    simp [diagLast, Matrix.one_apply, diagonal_apply,
      (castSucc_lt_last _).ne']

/-- The products for the form `𝔰.J₁` of the columns of `𝔰.frameCols` = (e₁, …, e_ϱ, z) with those of
`𝔰.dualFrameCols` = (e*₁, …, e*_ϱ, x_{k₀}) form the matrix `diagLast 0 = diag(1, …, 1, 0)`, that is,
`𝔰.frameColsᴴ * 𝔰.J₁ * 𝔰.dualFrameCols = diagLast 0`. -/
lemma frameCols_gram_dualFrameCols : 𝔰.frameColsᴴ * 𝔰.J₁ * 𝔰.dualFrameCols = diagLast 0 := by
  rw [conjTranspose_inclMatrix_mul_mul_inclMatrix]
  simp [splitGram, middleGram, diagLast, ← ext_iff, Matrix.one_apply, diagonal_apply,
    forall_fin_succ', Fin.ne_of_gt]

/-- Let `Z` be any complex `(ϱ+1) × (ϱ+1)` matrix, not necessarily in the set Ω, and let
`M = gramSectionMatrixOfPair Z Zᴴ`. Then `Fᴴ J₁ M F = Z`. -/
theorem frameCols_gram_gramSectionMatrixOfPair {Z : 𝔰.FrameMatrix} :
    𝔰.frameColsᴴ * 𝔰.J₁ * (gramSectionMatrixOfPair Z Zᴴ * 𝔰.frameCols) = Z := by
  -- The factor `diagLast 0 - 1` keeps only the last row `(0, …, 0, -1)` of `dualFrameCoefficientsInFrame Z Zᴴ` and
  -- negates it; the factor `diagLast 0` keeps the other rows of `diag(1, …, 1, s)`.
  have h_one (s : ℂ) : (diagLast 0 - 1) * dualFrameCoefficientsInFrame Z Zᴴ + diagLast 0 * diagLast s = 1 := by
    simp [dualFrameCoefficientsInFrame, diagLast, ← ext_iff, Matrix.mul_apply, Matrix.one_apply, diagonal_apply,
      sum_univ_castSucc, forall_fin_succ', Fin.ne_of_gt]
  set s : ℂ := (1 - inverseLastDiagonalEntry Z * inverseLastDiagonalEntry Zᴴ).sqrt
  calc _ = (𝔰.frameColsᴴ * 𝔰.J₁ * 𝔰.frameCols * dualFrameCoefficientsInFrame Z Zᴴ +
          𝔰.frameColsᴴ * 𝔰.J₁ * 𝔰.dualFrameCols * diagLast s) * Z := by
        simp only [gramSectionMatrixOfPair_mul_frameCols, gramSectionFrameImage, Matrix.mul_assoc, Matrix.mul_add,
          Matrix.add_mul, s]
    _ = Z := by rw [frameCols_gram_frameCols, frameCols_gram_dualFrameCols, h_one, Matrix.one_mul]

/-- Let `C` be a matrix with orthonormal columns, its rows indexed by the basis `e_a`, `x_i`, `z`,
`e*_a` (`BesselIndex`). Then `actOnCols C A = 1 - C Cᴴ + C A Cᴴ`, which acts by `A` on the span of
the columns and fixes its orthogonal complement, is compatible with congruence:
`(actOnCols C A)ᴴ * actOnCols C J * actOnCols C A = actOnCols C (Aᴴ J A)`. -/
theorem conjTranspose_actOnCols_mul_mul {m : Type} [Fintype m] [DecidableEq m]
    {C : Matrix 𝔰.BesselIndex m ℂ} (hC : Cᴴ * C = 1) (A J : Matrix m m ℂ) :
    (actOnCols C A)ᴴ * actOnCols C J * actOnCols C A = actOnCols C (Aᴴ * J * A) := by
  simp [actOnCols, mul_mul_eq_of_mul_eq hC, Matrix.mul_assoc, Matrix.mul_add, Matrix.mul_sub,
    Matrix.add_mul, Matrix.sub_mul]

/-- For `Z ∈ 𝔰.openCell`, the matrix `gramSectionMatrixOfPair Z Zᴴ`, which is the matrix of γ_Z, preserves the
hermitian form with Gram matrix `𝔰.J₁`: `Mᴴ * 𝔰.J₁ * M = 𝔰.J₁`. -/
theorem gramSectionMatrixOfPair_isometry {Z : 𝔰.FrameMatrix} (hZ : Z ∈ 𝔰.openCell) :
    (gramSectionMatrixOfPair Z Zᴴ)ᴴ * 𝔰.J₁ * gramSectionMatrixOfPair Z Zᴴ = 𝔰.J₁ := by
  -- All happens in the span of the orthonormal columns `C = (F | F')`, where the form has the
  -- matrix `J`. There `gramSectionMatrixOfPair Z Zᴴ` acts by `y * x⁻¹`. The columns of `x` are `F Z⁻¹` and
  -- the family dual to `F` for `Zᴴ`; those of `y` are the family dual to `F` for `Z` and `F Zᴴ⁻¹`
  -- (the second halves times `Δ`). The two have the same Gram matrix.
  let ι : Type := Fin (𝔰.ϱ + 1) ⊕ Fin (𝔰.ϱ + 1)
  let C : Matrix 𝔰.BesselIndex ι ℂ := fromCols 𝔰.frameCols 𝔰.dualFrameCols
  let J : Matrix ι ι ℂ := Cᴴ * 𝔰.J₁ * C
  let Δ : 𝔰.FrameMatrix := diagLast (√(oneSubSqNormInvLastDiagonal Z))⁻¹
  let x : Matrix ι ι ℂ := fromBlocks Z⁻¹ (dualFrameCoefficientsInFrame Zᴴ Z * Δ) 0 (1 : 𝔰.FrameMatrix)
  let y : Matrix ι ι ℂ :=
    fromBlocks (dualFrameCoefficientsInFrame Z Zᴴ) (Zᴴ⁻¹ * Δ) (diagLast √(oneSubSqNormInvLastDiagonal Z))
      (0 : 𝔰.FrameMatrix)
  have hdet : det Z ≠ 0 := (mem_openCell.1 hZ).1
  have hν_pos : 0 < oneSubSqNormInvLastDiagonal Z := oneSubSqNormInvLastDiagonal_pos hZ
  have hC : Cᴴ * C = 1 := by
    have h_symm (i j : Fin 𝔰.ϱ) : (if j = i then (1 : ℂ) else 0) = if i = j then 1 else 0 := by lia
    simpa [ι, C, ← ext_iff, Matrix.one_apply, Matrix.mul_apply, forall_fin_succ',
      Fin.ne_of_gt] using h_symm
  have hJ : 𝔰.J₁ = actOnCols C J := by
    simp [ι, C, J, ← ext_iff, splitGram, middleGram, actOnCols, Matrix.one_apply,
      Matrix.mul_apply, sum_univ_castSucc]
  have h_sec : gramSectionMatrixOfPair Z Zᴴ = actOnCols C (y * x⁻¹) := by
    simp [ι, x, y, C, Δ, inv_fromBlocks_zero₂₁_of_isUnit_iff, hZ, hdet, gramSectionMatrixOfPair, gramSectionFrameImage,
      conjTranspose_fromCols_eq_fromRows_conjTranspose, fromCols_mul_fromBlocks,
      diagLast, Matrix.add_mul, Matrix.mul_assoc, Matrix.sub_mul, actOnCols,
      fromCols_mul_fromRows, isUnit_iff_isUnit_det, fromBlocks_multiply, Matrix.mul_add]
    abel
  have hν_sq : (oneSubSqNormInvLastDiagonal Z : ℂ) =
      1 - starRingEnd ℂ (Z⁻¹ (last 𝔰.ϱ) (last 𝔰.ϱ)) * Z⁻¹ (last 𝔰.ϱ) (last 𝔰.ϱ) := by
    simp [oneSubSqNormInvLastDiagonal, inverseLastDiagonalEntry, conj_mul']
  have h_gram : yᴴ * J * y = xᴴ * J * x := by
    -- Entry by entry these are polynomial identities in the entries of `Z⁻¹`, given `hν_sq`.
    simp [ι, x, y, J, C, Δ, ← ext_iff, dualFrameCoefficientsInFrame, map_ofNat, ← ofReal_pow, hν_pos.le,
      hν_pos.ne', ← conjTranspose_nonsing_inv, field, diagLast,
      Matrix.mul_sub, Matrix.mul_assoc, Matrix.sub_mul, fromBlocks_conjTranspose,
      splitGram, middleGram, Matrix.mul_apply, Matrix.one_apply, sum_univ_castSucc,
      diagonal_apply, forall_fin_succ', Fin.ne_of_gt]
    grind
  have h_iso : (y * x⁻¹)ᴴ * J * (y * x⁻¹) = J :=
    calc _ = x⁻¹ᴴ * (yᴴ * J * y) * x⁻¹ := by simp only [conjTranspose_mul, Matrix.mul_assoc]
      _ = (x * x⁻¹)ᴴ * J * (x * x⁻¹) := by simp only [h_gram, conjTranspose_mul x, Matrix.mul_assoc]
      _ = J := by simp [mul_nonsing_inv x (by simp [ι, x, hdet])]
  rw [h_sec, hJ, conjTranspose_actOnCols_mul_mul hC, h_iso]

open scoped Classical in
/-- The section `γ_Z`. For `Z ∈ Ω` it is the element of `G₁` whose matrix is `gramSectionMatrixOfPair Z Zᴴ`
(see `PoincareMap.RealPlace.coe_gramSection`). Off `Ω` it is the identity. -/
noncomputable def gramSection (Z : 𝔰.FrameMatrix) : 𝔰.G₁ :=
  U.of isUnit (if Z ∈ 𝔰.openCell then gramSectionMatrixOfPair Z Zᴴ else 1) <| by
    split_ifs with hZ
    · exact gramSectionMatrixOfPair_isometry hZ
    · simp

/-- The section `Z ↦ γ_Z` (`gramSection`), from the complex `(ϱ+1) × (ϱ+1)` matrices to the unitary
group `G₁` of the form `𝔰.J₁`, is measurable. Here `γ_Z` has the matrix `gramSectionMatrixOfPair Z Zᴴ` for `Z`
in the open set Ω (`openCell`) and is the identity off Ω. -/
@[fun_prop]
theorem measurable_gramSection : Measurable (gramSection : 𝔰.FrameMatrix → 𝔰.G₁) := by
  classical
  -- `gramSectionMatrixOfPair` is continuous on the open set `𝔰.openCell`; off it `gramSection` is constant.
  have h_cont : ContinuousOn (fun Z : 𝔰.FrameMatrix ↦ gramSectionMatrixOfPair Z Zᴴ) 𝔰.openCell := fun _ hZ ↦
    (differentiableAt_gramSectionMatrixOfPair hZ).continuousAt.continuousWithinAt
  have h_meas : Measurable fun Z : 𝔰.FrameMatrix ↦
    if Z ∈ 𝔰.openCell then gramSectionMatrixOfPair Z Zᴴ else 1 :=
    h_cont.measurable_piecewise continuousOn_const isOpen_openCell.measurableSet
  -- The σ-algebra of `𝔰.G₁` is the pullback of that of the matrices.
  exact .subtype_mk (measurable_comap_iff.2 h_meas)

/-- For `Z` in the open cell Ω (`𝔰.openCell`), the matrix of the section γ_Z = `gramSection Z` ∈ G₁
is the explicit matrix `gramSectionMatrixOfPair Z Zᴴ`. -/
theorem coe_gramSection {Z : 𝔰.FrameMatrix} (hZ : Z ∈ 𝔰.openCell) :
    ((gramSection Z : GL 𝔰.BesselIndex ℂ) : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ) =
      gramSectionMatrixOfPair Z Zᴴ :=
  ite_eq_left hZ

/-- Near each `Z` in Ω, the matrix of `γ_Y` agrees with `PoincareMap.RealPlace.gramSectionMatrixOfPair Y Yᴴ`. -/
lemma gramSection_eventuallyEq {Z : 𝔰.FrameMatrix} (hZ : Z ∈ 𝔰.openCell) :
    (fun Y : 𝔰.FrameMatrix ↦ ((gramSection Y : GL 𝔰.BesselIndex ℂ) :
      Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ)) =ᶠ[nhds Z] fun Y : 𝔰.FrameMatrix ↦
        gramSectionMatrixOfPair Y Yᴴ :=
  .mono (isOpen_openCell.mem_nhds hZ) fun _ ↦ coe_gramSection

/-- For `γ ∈ G₁`, the matrix `Z(γ) = realFrameGram γ` equals `Fᴴ J₁ γ F`, with `F = 𝔰.frameCols` the
frame (e₁, …, e_ϱ, z) and `J₁ = 𝔰.J₁`. -/
lemma realFrameGram_eq_conjTranspose_mul (γ : 𝔰.G₁) :
    realFrameGram γ = 𝔰.frameColsᴴ * 𝔰.J₁ *
      (((γ : GL 𝔰.BesselIndex ℂ) : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ) * 𝔰.frameCols) :=
  realFrameGram_eq γ

/-- On Ω the map `Z ↦ γ_Z` is a section of `γ ↦ Z(γ) = Fᴴ J₁ γ F` (`realFrameGram`, with `F` the
frame): `Z(γ_Z) = Z`. -/
theorem realFrameGram_gramSection {Z : 𝔰.FrameMatrix} (hZ : Z ∈ 𝔰.openCell) :
    realFrameGram (gramSection Z) = Z := by
  rw [realFrameGram_eq_conjTranspose_mul, coe_gramSection hZ, frameCols_gram_gramSectionMatrixOfPair]

/-- For `γ ∈ G₁` the family `framePair γ = (F | γ F)` of the frame `F` and its image has, for the
form `𝔰.J₁`, the Gram matrix with diagonal blocks `diagLast 0 - 1 = diag(0, …, 0, -1)` and
off-diagonal blocks `Z(γ) = realFrameGram γ` and `Z(γ)ᴴ`. -/
lemma conjTranspose_framePair_mul_mul (γ : 𝔰.G₁) :
    (framePair γ)ᴴ * 𝔰.J₁ * framePair γ =
      fromBlocks (diagLast 0 - 1) (realFrameGram γ) (realFrameGram γ)ᴴ (diagLast 0 - 1) := by
  have h_diag : diagLast (𝔰 := 𝔰) 0 - 1 = single 𝔰.top 𝔰.top (-1 : ℂ) :=
    frameCols_gram_frameCols.symm.trans (frameCols_J₁_gram.trans (diagonal_single _ _))
  rw [h_diag]
  exact gram_framePair (1 : ℂ) (star_one ℂ) γ

/-- For the two-frame matrix `Q = framePair γ`, the left inverse `(Qᴴ J₁ Q)⁻¹ Qᴴ J₁`. -/
def framePairLeftInverse (γ : 𝔰.G₁) :
    Matrix (Fin (𝔰.ϱ + 1) ⊕ Fin (𝔰.ϱ + 1)) 𝔰.BesselIndex ℂ :=
  ((framePair γ)ᴴ * 𝔰.J₁ * framePair γ)⁻¹ * ((framePair γ)ᴴ * 𝔰.J₁)

lemma framePairLeftInverse_mul {γ : 𝔰.G₁} (hγ : realFrameGram γ ∈ 𝔰.openCell) :
    framePairLeftInverse γ * framePair γ = 1 := by
  have h_disc : frameDisc 1 (realFrameGram γ) ≠ 0 := fun h_zero ↦
    (mem_openCell_iff.1 hγ).ne' (by rw [gramDiscReal, h_zero, zero_re])
  have h_det : IsUnit (((framePair γ)ᴴ * 𝔰.J₁ * framePair γ).det) := by
    rw [det_gram_framePair 1 (star_one ℂ)]
    exact isUnit_iff_ne_zero.2 (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) h_disc)
  exact (Matrix.mul_assoc ..).trans (nonsing_inv_mul _ h_det)

lemma framePair_gram_eq_gramSection {Z : 𝔰.FrameMatrix} (hZ : Z ∈ 𝔰.openCell) {γ : 𝔰.G₁}
    (hγ : realFrameGram γ = Z) :
    (framePair γ)ᴴ * 𝔰.J₁ * framePair γ =
      (framePair (gramSection Z))ᴴ * 𝔰.J₁ * framePair (gramSection Z) := by
  rw [conjTranspose_framePair_mul_mul, conjTranspose_framePair_mul_mul, hγ,
    realFrameGram_gramSection hZ]

/-- The Witt transport from the frames of `γ` to the frames of the section at `Z`. -/
def gramSectionTransport {Z : 𝔰.FrameMatrix} (hZ : Z ∈ 𝔰.openCell) (γ : 𝔰.G₁)
    (hγ : realFrameGram γ = Z) : 𝔰.G₁ :=
  wittTransportOrdered isHermitian isUnit I (by simp) (framePairLeftInverse γ)
    (framePairLeftInverse (gramSection Z)) (List.ofFn finSumFinEquiv.symm)
    (framePair_gram_eq_gramSection hZ hγ)

/-- The transport fixes `frameCols` and sends `γ * frameCols` to `gramSection Z * frameCols`. -/
lemma gramSectionTransport_spec {Z : 𝔰.FrameMatrix} (hZ : Z ∈ 𝔰.openCell) (γ : 𝔰.G₁)
    (hγ : realFrameGram γ = Z) :
    (gramSectionTransport hZ γ hγ).val.val * 𝔰.frameCols = 𝔰.frameCols ∧
      (gramSectionTransport hZ γ hγ).val.val * (γ.val.val * 𝔰.frameCols) =
        (gramSection Z).val.val * 𝔰.frameCols := by
  have h_source : realFrameGram γ ∈ 𝔰.openCell := hγ.symm ▸ hZ
  have h_target : realFrameGram (gramSection Z) ∈ 𝔰.openCell :=
    (realFrameGram_gramSection hZ).symm ▸ hZ
  let e := finSumFinEquiv (m := 𝔰.ϱ + 1) (n := 𝔰.ϱ + 1)
  have h_pair := wittTransportOrdered_mul isHermitian isUnit I (by simp)
    (framePairLeftInverse_mul h_source) (framePairLeftInverse_mul h_target) (List.ofFn e.symm)
    (List.nodup_ofFn.2 e.symm.injective) (fun i ↦ List.mem_ofFn.2 ⟨e i, e.symm_apply_apply i⟩)
    (framePair_gram_eq_gramSection hZ hγ)
  have h_transport : (gramSectionTransport hZ γ hγ).val.val * framePair γ =
      framePair (gramSection Z) := h_pair
  simpa [fromCols_ext_iff, ← mul_inclMatrix] using h_transport

end PoincareMap.RealPlace

end
