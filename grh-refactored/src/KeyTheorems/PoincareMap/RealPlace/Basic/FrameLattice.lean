module

public import Foundations.LinearAlgebra.General.Groups.BesselGroups
public import Foundations.LinearAlgebra.General.LinearAlgebra.IntegralLattices

/-!
# Lattice basis, frame discriminant and link

The middle Gram matrix describes the lattice basis. The frame products give
the discriminant, and the action on the middle quotient gives the link.

## Relation to the literature

Source: new. Lattice basis, frame discriminant and link for the Bessel series, defined for this
proof.
-/

open MatrixAlgebra

@[expose] public section


noncomputable section

namespace PoincareMap

/-!
## Lattice basis, Gram matrix, link and the discriminant 𝗀

The space has the basis `e_a`; `x_i`, `z`; `e*_a` (indices `𝔰.BesselIndex`) and the Gram matrix
`T.splitGram`, which pairs `e_a` with `e*_a` and is `T` on the middle block.

* `PoincareMap.link`: the relation on `X^⊥/X` defined by an isometry, built from the matrix
  `PoincareMap.linkMatrix`.
-/

open Matrix Fin in
/-- The last adjugate column maps to the determinant times the last basis vector. Its corner
entry is the preceding leading principal minor. -/
lemma adjugate_col_last_spec {A : Type*} [CommRing A] {m : ℕ}
    (Z : Matrix (Fin (m + 1)) (Fin (m + 1)) A) :
    Z *ᵥ Z.adjugate.col (Fin.last m) = Pi.single (Fin.last m) Z.det ∧
      Z.adjugate.col (Fin.last m) (Fin.last m) = leadingMinor Z (Fin.last m).castSucc := by
  constructor
  · ext i
    simpa [mulVec, dotProduct, col, Matrix.mul_apply, Matrix.one_apply, Pi.single_apply, eq_comm] using
      congrArg (fun M : Matrix (Fin (m + 1)) (Fin (m + 1)) A ↦ M i (Fin.last m)) (mul_adjugate Z)
  · have h_cast : castLE (Nat.le_succ m) = castSucc := rfl
    simp [col, leadingMinor, adjugate_fin_succ_eq_det_submatrix, h_cast]

section LinkDefs

open Matrix Fin Filling

variable {R : Type*} [CommRing R] (𝔰 : Shape) [StarRing R] (p : Rˣ) (N : R)

/-- For a scalar N, the matrix with diagonal 1 at the x_i (i ≠ k₀), 0 at v and −N at z, and entries
−1 at (v, z) and (z, v). If N = p p̄, it is the Gram matrix of X₀ ⊕ Ez in the basis x_i (i ≠ k₀), v,
z, where v = x_{k₀}/p̄ + z/N (`PoincareMap.gram_besselLatticeBasis`). -/
def latticeMiddleGram : 𝔰.Form R :=
  let c : Matrix 𝔰.κ Unit R := of fun i _ ↦ if i = 𝔰.k₀ then -1 else 0
  (scaleAt 0 𝔰.k₀).fromBlocks c cᵀ (of fun _ _ ↦ -N)

/-- The matrix whose columns are the orthonormal basis vectors x_i of X₀ in the lattice basis (x_i
for i ≠ k₀, v, z), where v = x_{k₀}/p̄ + z/(p p̄). -/
def middleInclusionMatrix : Matrix (𝔰.κ ⊕ Unit) 𝔰.κ R :=
  fromRows (scaleAt (star p.1) 𝔰.k₀) (of fun () j ↦ if j = 𝔰.k₀ then -p⁻¹ else 0)

/-- With the column of z appended, the inclusion matrix `middleInclusionMatrix` from the x_i to the
lattice basis is block lower triangular: `scaleAt p̄ k₀` (diagonal, p̄ at k₀ and 1 elsewhere), `1`,
and the single entry `-p⁻¹` below the diagonal. -/
lemma fromCols_middleInclusionMatrix (p : Rˣ) :
    fromCols (middleInclusionMatrix 𝔰 p) (fromRows 0 (1 : Matrix Unit Unit R)) =
      fromBlocks (scaleAt (star (p : R)) 𝔰.k₀) 0
        (of fun (_ : Unit) (j : 𝔰.κ) ↦ if j = 𝔰.k₀ then -(↑p⁻¹ : R) else 0)
        (1 : Matrix Unit Unit R) := by
  ext (i | i) (j | j) <;> simp [middleInclusionMatrix]

omit [StarRing R] in
/-- Two block lower triangular matrices that scale the distinguished coordinate `k₀` of κ by `a`,
`a'` and carry it to the last coordinate by `c`, `c'` multiply to `1` if `a * a' = 1` and
`c * a' + c' = 0`. -/
lemma fromBlocks_scaleAt_mul_eq_one {a a' c c' : R} (ha : a * a' = 1) (hc : c * a' + c' = 0) :
    fromBlocks (scaleAt a 𝔰.k₀) 0 (of fun (_ : Unit) (j : 𝔰.κ) ↦ if j = 𝔰.k₀ then c else 0)
        (1 : Matrix Unit Unit R) *
      fromBlocks (scaleAt a' 𝔰.k₀) 0 (of fun (_ : Unit) (j : 𝔰.κ) ↦ if j = 𝔰.k₀ then c' else 0)
        (1 : Matrix Unit Unit R) = 1 := by
  rw [fromBlocks_multiply, ← fromBlocks_one]
  congr 1 <;> ext i j <;> simp [Matrix.mul_apply, diagonal, Matrix.one_apply] <;> grind

omit [StarRing R] in
/-- Two matrices that are the identity outside the middle block, where they are inverse to each
other, multiply to `1`. -/
lemma fromBlocks_one_mul_eq_one {X Y : Matrix (𝔰.κ ⊕ Unit) (𝔰.κ ⊕ Unit) R} (hXY : X * Y = 1) :
    fromBlocks 1 0 0 (fromBlocks X 0 0 1) * fromBlocks 1 0 0 (fromBlocks Y 0 0 1) =
      (1 : Matrix 𝔰.BesselIndex 𝔰.BesselIndex R) := by
  simp [fromBlocks_multiply, hXY]

/-- The invertible matrix whose columns are the lattice basis (e_a; x_i for i ≠ k₀, v, z; e*_a),
v = x_{k₀}/p̄ + z/(p p̄), in the standard basis. -/
def besselLatticeBasis : GL 𝔰.BesselIndex R where
  -- Both matrices are the identity on the `e_a` and `e*_a`; only the middle block is not trivial.
  val :=
    fromBlocks 1 0 0
      (fromBlocks
        (fromBlocks (scaleAt (star p⁻¹.1) 𝔰.k₀) 0
          (of fun _ j ↦ if j = 𝔰.k₀ then ↑(p * star p)⁻¹ else 0) 1)
        0 0 1)
  inv := fromBlocks 1 0 0 (fromBlocks (fromCols (middleInclusionMatrix 𝔰 p) (fromRows 0 1)) 0 0 1)
  val_inv := by
    rw [fromCols_middleInclusionMatrix]
    refine fromBlocks_one_mul_eq_one 𝔰 (fromBlocks_scaleAt_mul_eq_one 𝔰 ?_ ?_)
    · simp [← star_mul]
    · simp [mul_right_comm _ (↑p⁻¹ : R), ← star_mul]
  inv_val := by
    rw [fromCols_middleInclusionMatrix]
    refine fromBlocks_one_mul_eq_one 𝔰 (fromBlocks_scaleAt_mul_eq_one 𝔰 ?_ ?_)
    · simp [← star_mul]
    · simp [mul_comm (star (↑p⁻¹ : R))]

variable {𝔰} {T : 𝔰.Form R} (γ : T.G)

/-- For Z of size ϱ+1 with leading minors D_l, the quantity |D_{ϱ+1}|² − N²|D_ϱ|², where |x|²
means x x̄. -/
def frameDisc (N : R) (Z : Matrix (Fin (𝔰.ϱ + 1)) (Fin (𝔰.ϱ + 1)) R) : R :=
  let d : R := leadingMinor Z 𝔰.top.castSucc
  Z.det * star Z.det - N ^ 2 * (d * star d)

/-- For a matrix T on the middle indices (x_i; z), `T.splitGram` is the Gram matrix in the basis
(e_a; x_i, z; e*_a) of the form that is T on the middle block and pairs e_a with e*_a as hyperbolic
planes. Let p be a unit and N = p p̄, and take T = `𝔰.middleGram N` = diag(1, …, 1, −N). The columns
of `besselLatticeBasis 𝔰 p` are the basis in which x_{k₀} is replaced by v = x_{k₀}/p̄ + z/N. Its
Gram matrix has the same shape, with middle block `latticeMiddleGram 𝔰 N`: diagonal 1 at the x_i
(i ≠ k₀), 0 at v and −N at z, entries −1 at (v, z) and (z, v), and zero elsewhere. -/
lemma gram_besselLatticeBasis (p : Rˣ) (N : R) (hN : p * star ↑p = N) :
    (besselLatticeBasis 𝔰 p).valᴴ * (𝔰.middleGram N).splitGram * besselLatticeBasis 𝔰 p =
      (latticeMiddleGram 𝔰 N).splitGram := by
  subst hN
  have h_norm : (p : R) * star ↑p * (star (↑p⁻¹ : R) * ↑p⁻¹) = 1 := by
    grind [p.mul_inv, star_mul, star_one]
  let A : Matrix 𝔰.MiddleIndex 𝔰.MiddleIndex R :=
    fromBlocks (scaleAt (star (↑p⁻¹ : R)) 𝔰.k₀) 0
      (of fun _ j ↦ if j = 𝔰.k₀ then ↑(p * star p)⁻¹ else 0) 1
  -- Outside the middle block the basis is standard. In it, the entries away from `k₀` agree at
  -- once and those at `k₀` follow from `h_norm`.
  have h_mid : Aᴴ * 𝔰.middleGram ((p : R) * star ↑p) * A =
      latticeMiddleGram 𝔰 ((p : R) * star ↑p) := by
    ext (i | i) (j | j) <;>
      simp [A, Shape.middleGram, latticeMiddleGram, diagonal, fromBlocks_conjTranspose,
        fromBlocks_multiply, Matrix.mul_apply] <;>
      grind [star_star, star_mul, star_one, star_zero] -- uses `h_norm` at the entries of `k₀`
  have h_basis : (besselLatticeBasis 𝔰 p).val = fromBlocks 1 0 0 (fromBlocks A 0 0 1) := rfl
  simp [h_basis, Shape.Form.splitGram, Floors.hyperbolicGram, fromBlocks_conjTranspose,
    fromBlocks_multiply, fromBlocks_mul_fromRows, fromCols_mul_fromBlocks, ← h_mid]

/-- For γ in the unitary group, the matrix (f | γf) of the frame f and its image under γ, side by
side. -/
abbrev framePair : Matrix 𝔰.BesselIndex (Fin (𝔰.ϱ + 1) ⊕ Fin (𝔰.ϱ + 1)) R :=
  (frameImage 1).fromCols (frameImage γ.val.val)

/-- The matrix with columns e₁, …, e_ϱ, γe₁, …, γe_ϱ. -/
abbrev isotropicFramePair : Matrix 𝔰.BesselIndex (Fin 𝔰.ϱ ⊕ Fin 𝔰.ϱ) R :=
  (framePair γ).submatrix id (Sum.map castSucc castSucc)

/-! ### The Gram determinant of two frames -/

/-- The determinant of a square matrix whose row `i` is the sum of the rows `i` of two matrices
that agree with it in all other rows is the sum of their determinants. -/
lemma det_eq_add_of_row_eq_add {R m : Type*} [CommRing R] [Fintype m] [DecidableEq m]
    {A B C : Matrix m m R} (i : m) (h_row : A i = B i + C i) (hB : ∀ j ≠ i, B j = A j)
    (hC : ∀ j ≠ i, C j = A j) : A.det = B.det + C.det := by
  have h_update (X : Matrix m m R) (hX : ∀ j ≠ i, X j = A j) : A.updateRow i (X i) = X := by
    ext j k
    by_cases hj : j = i <;> simp [updateRow_apply, hj, hX]
  conv_lhs => rw [← updateRow_eq_self A i, h_row, det_updateRow_add, h_update B hB, h_update C hC]

omit [StarRing R] in
/-- For square matrices `Z`, `W` and a scalar `c`, the block matrix
`fromBlocks Z (single i i c) (single i i c) W` (off-diagonal blocks have the single entry `c` at
`(i, i)`) has determinant `Z.det * W.det - c ^ 2 * (Z.adjugate i i * W.adjugate i i)`. -/
lemma det_fromBlocks_single {n : Type*} [Fintype n] [DecidableEq n] (Z W : Matrix n n R) (i : n)
    (c : R) :
    (fromBlocks Z (single i i c) (single i i c) W).det =
      Z.det * W.det - c ^ 2 * (Z.adjugate i i * W.adjugate i i) := by
  let C : Matrix n n R := single i i c
  have h_zero (X : Matrix n n R) : (X.updateRow i 0).det = 0 :=
    det_eq_zero_of_row_eq_zero i (by simp)
  have h_minor (X : Matrix n n R) : (X.updateRow i (Pi.single i c)).det = c * X.adjugate i i := by
    simp [adjugate_apply, ← det_updateRow_smul, ← Pi.single_smul']
  -- split the row `inl i`, and then the row `inr i`
  have h_split_inl : (fromBlocks Z C C W).det =
      (fromBlocks Z 0 C W).det + (fromBlocks (Z.updateRow i 0) C C W).det := by
    refine det_eq_add_of_row_eq_add (.inl i) (by ext (b | b) <;> simp [C, updateRow_apply]) ?_ ?_
    all_goals rintro (a | a) ha <;> ext (b | b) <;>
      simp_all [C, updateRow_apply, single_apply, eq_comm]
  have h_split_inr : (fromBlocks (Z.updateRow i 0) C C W).det =
      (fromBlocks (Z.updateRow i 0) C 0 W).det +
        (fromBlocks (Z.updateRow i 0) C C (W.updateRow i 0)).det := by
    refine det_eq_add_of_row_eq_add (.inr i) (by ext (b | b) <;> simp [C, updateRow_apply]) ?_ ?_
    all_goals rintro (a | a) ha <;> ext (b | b) <;>
      simp_all [C, updateRow_apply, single_apply, eq_comm]
  -- in the last term exchange the two rows
  have h_swap : fromBlocks (Z.updateRow i 0) C C (W.updateRow i 0) =
      (fromBlocks (Z.updateRow i (Pi.single i c)) 0 0 (W.updateRow i (Pi.single i c))).submatrix
        (Equiv.swap (.inl i) (.inr i)) id := by
    ext (a | a) (b | b) <;> by_cases ha : a = i <;>
      simp [C, updateRow_apply, single_apply, Pi.single_apply, ha, eq_comm (a := i),
        Equiv.swap_apply_of_ne_of_ne]
  rw [h_split_inl, h_split_inr, h_swap, det_permute, Equiv.Perm.sign_swap Sum.inl_ne_inr,
    det_fromBlocks_zero₁₂, det_fromBlocks_zero₂₁, det_fromBlocks_zero₂₁, h_zero, h_minor, h_minor]
  push_cast
  ring

/-- Let `N` be self-adjoint in the commutative star ring `R`, let h be the form of ϱ hyperbolic
planes and the middle block diag(1, …, 1, −N), and let `γ` be an isometry of h. The Gram matrix of
the frame f = (e₁, …, e_ϱ, z) and its image γf, side by side in `framePair γ`, has both diagonal
blocks zero except for the entry −N at `𝔰.top`, the position of z. The other two blocks are the
matrix `frameGram γ` of the products h(f_a, γ f_b) and its adjoint. -/
lemma gram_framePair (N : R) (hN : star N = N) (γ : (𝔰.middleGram N).G) :
    (framePair γ)ᴴ * (𝔰.middleGram N).splitGram * framePair γ =
      fromBlocks (single 𝔰.top 𝔰.top (-N)) ((𝔰.middleGram N).frameGram γ)
        ((𝔰.middleGram N).frameGram γ)ᴴ (single 𝔰.top 𝔰.top (-N)) := by
  have h_frame : (𝔰.middleGram N).splitGram.submatrix 𝔰.besselFrame 𝔰.besselFrame =
      single 𝔰.top 𝔰.top (-N) := by
    ext a b
    cases a using lastCases <;> cases b using lastCases <;>
      simp [Shape.besselFrame, Shape.Form.splitGram, Shape.middleGram,
        (castSucc_ne_last _).symm]
  have h_herm : (𝔰.middleGram N).splitGramᴴ = (𝔰.middleGram N).splitGram := by
    simp [Shape.Form.splitGram, Shape.middleGram, ← Matrix.ext_iff, hN, one_apply, apply_ite star,
      eq_comm]
  have h_block (x y : Matrix 𝔰.BesselIndex 𝔰.BesselIndex R) :
      (frameImage x)ᴴ * (𝔰.middleGram N).splitGram * frameImage y =
        (xᴴ * (𝔰.middleGram N).splitGram * y).submatrix 𝔰.besselFrame 𝔰.besselFrame := rfl
  rw [conjTranspose_fromCols_eq_fromRows_conjTranspose, fromRows_mul, fromRows_mul_fromCols,
    h_block, h_block, h_block, h_block, mem_U.1 γ.property]
  simp [h_frame, h_herm, Shape.Form.frameGram]

/-- Let `N` be self-adjoint in the commutative star ring `R`, let h be the form of ϱ hyperbolic
planes and the middle block diag(1, …, 1, −N), and let `γ` be an isometry of h. The columns of
`framePair γ` are the frame f = (e₁, …, e_ϱ, z), which has `𝔰.n` = ϱ + 1 vectors, and its image γf.
Let Z be the matrix `frameGram γ` of the products h(f_a, γ f_b), and D_ϱ its leading minor of order
ϱ. The Gram determinant of `framePair γ` is `(-1) ^ 𝔰.n` times `frameDisc N Z` = |det
Z|² − N²|D_ϱ|². -/
theorem det_gram_framePair (N : R) (hN : star N = N) (γ : (𝔰.middleGram N).G) :
    ((framePair γ)ᴴ * (𝔰.middleGram N).splitGram * framePair γ).det =
      (-1) ^ 𝔰.n * frameDisc N ((𝔰.middleGram N).frameGram γ) := by
  -- The Gram matrix is a block matrix with off-diagonal blocks `single top top (-N)`, times the
  -- exchange of the two frames: apply `det_fromBlocks_single`.
  set Z : Matrix (Fin (𝔰.ϱ + 1)) (Fin (𝔰.ϱ + 1)) R := (𝔰.middleGram N).frameGram γ
  let C : Matrix (Fin (𝔰.ϱ + 1)) (Fin (𝔰.ϱ + 1)) R := single 𝔰.top 𝔰.top (-N)
  have h_gram : (framePair γ)ᴴ * (𝔰.middleGram N).splitGram * framePair γ =
      fromBlocks Z C C Zᴴ * fromBlocks 0 1 1 0 := by
    simp [gram_framePair N hN, fromBlocks_multiply, Z, C]
  have h_sign : (fromBlocks 0 1 1 0 : Matrix (Fin 𝔰.n ⊕ Fin 𝔰.n) (Fin 𝔰.n ⊕ Fin 𝔰.n) R).det =
      (-1) ^ 𝔰.n := by
    rw [show (fromBlocks 0 1 1 0 : Matrix (Fin 𝔰.n ⊕ Fin 𝔰.n) _ R) =
      fromBlocks 1 (-1) 0 1 * fromBlocks 1 1 1 0 by simp [fromBlocks_multiply]]
    simp [det_mul, det_fromBlocks_one₁₁, det_neg]
  have h_corner : Z.adjugate 𝔰.top 𝔰.top = leadingMinor Z 𝔰.top.castSucc :=
    (adjugate_col_last_spec Z).2
  rw [h_gram, det_mul, h_sign, det_fromBlocks_single, ← adjugate_conjTranspose, conjTranspose_apply,
    h_corner, det_conjTranspose, frameDisc, neg_sq, mul_comm]

/-! ### The map to pairs of middle coordinates, and the link -/

/-- The matrix of the map t ↦ ([t], [γ⁻¹t]) from the space to two copies of X₀⊕Ez, where [·] takes
the middle coordinates. -/
def linkMatrix : Matrix (𝔰.MiddleIndex ⊕ 𝔰.MiddleIndex) 𝔰.BesselIndex R :=
  let m (x : T.G) : Matrix 𝔰.MiddleIndex 𝔰.BesselIndex R := x.val.val.toRows₂.toRows₁
  (m 1).fromRows (m γ⁻¹)

/-- The link of `γ`. Let `X` be the span of `e₁, …, e_ϱ`. A vector is orthogonal to `X` if its last
block of coordinates vanishes, and then its middle block is its class in `X^⊥/X`. The link is the
module of the pairs (class of `t`, class of `γ⁻¹ t`) for `t` orthogonal to `X` and to `γ X`. A pair
is written as one function on `𝔰.MiddleIndex ⊕ 𝔰.MiddleIndex`. -/
def link : Submodule R (𝔰.MiddleIndex ⊕ 𝔰.MiddleIndex → R) :=
  ((isotropicFramePair γ)ᴴ * T.splitGram).mulVecLin.ker.map (linkMatrix γ).mulVecLin

end LinkDefs

section Unimodularity

open Matrix Fin Sum Floors Finset

variable {A : Type _} [CommRing A] {R : Subring A}

/-- In the distinguished two coordinates, the block
`[[0, -1], [-1, -N]]` has inverse `[[N, -1], [-1, 0]]`; all other coordinates are fixed. -/
lemma latticeMiddleGram_mul_add_diagonal_eq_one (𝔰 : Shape) (N : A) :
    latticeMiddleGram 𝔰 N *
      (latticeMiddleGram 𝔰 0 + diagonal (Pi.single (inl 𝔰.k₀) N)) = 1 := by
  aesop (add simp [latticeMiddleGram, mul_apply, diagonal, Matrix.one_apply])

/-- Let `R` be a subring of `A` and let `N ∈ R` be fixed by the involution. Then
`latticeMiddleGram 𝔰 N`, the Gram matrix of the middle space `X₀ ⊕ A z` in the lattice basis, is
hermitian and lies in `GL(R)`. -/
lemma isUnimodular_latticeMiddleGram [StarRing A] (𝔰 : Shape) {N : A} (hN : N ∈ R ∧ star N = N) :
    IsUnimodular R (latticeMiddleGram 𝔰 N) := by
  -- the inverse is the same matrix for `N = 0` with `N` put at the diagonal place `(k₀, k₀)`
  let inv : Matrix 𝔰.MiddleIndex 𝔰.MiddleIndex A :=
    latticeMiddleGram 𝔰 0 + diagonal (Pi.single (inl 𝔰.k₀) N)
  have h_inv : latticeMiddleGram 𝔰 N * inv = 1 := latticeMiddleGram_mul_add_diagonal_eq_one 𝔰 N
  -- hermitian, as `N` is fixed by `star`; the entries of both matrices are `0`, `±1`, `±N`
  have h_herm : (latticeMiddleGram 𝔰 N)ᴴ = latticeMiddleGram 𝔰 N := by
    aesop (add simp [latticeMiddleGram, diagonal])
  have h_mem (a b : 𝔰.MiddleIndex) : latticeMiddleGram 𝔰 N a b ∈ R ∧ inv a b ∈ R := by
    aesop (add simp [inv, latticeMiddleGram, diagonal])
  let u : GL 𝔰.MiddleIndex A := ⟨latticeMiddleGram 𝔰 N, inv, h_inv, mul_eq_one_comm.1 h_inv⟩
  exact ⟨h_herm, u, mem_intGL.2 ⟨fun a b ↦ (h_mem a b).1, fun a b ↦ (h_mem a b).2⟩, rfl⟩

end Unimodularity

end PoincareMap

end
