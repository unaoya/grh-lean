module

public import Foundations.LinearAlgebra.General.LinearAlgebra.Eigenvalues
public import Representations.UnitaryGroups.Adelic.HermitianIsometries.RationalCoordinates
public import Representations.UnitaryGroups.Adelic.UnitaryArithmetic.RationalPoints
public import Representations.UnitaryGroups.Adelic.Unitary.Defs
public import Representations.UnitaryGroups.Adelic.Unitary.OrthoIntegral
public import Representations.UnitaryGroups.Adelic.HermitianIsometries.IntegralHyperbolicFrames
public import Representations.UnitaryGroups.Adelic.HermitianIsometries.IsotropicSplitting

/-!
# Levi subgroups and unipotent radicals of isotropic splittings

The Levi and radical maps give coordinates for the frame stabilizer. These coordinates
also describe adapted points and rational elements of the radical.
-/

open Analysis ClassField MatrixAlgebra NumberFields UnitaryGroups Weil

@[expose] public section

open Exchange

noncomputable section

section Splitting

namespace UnitaryGroups

open NumberField Matrix WeilData Exchange Fintype G Function

variable {E : Type*} [Field E] [CMType E] {n n₁ : Type*} [Fintype n] [DecidableEq n] {s : n → ℤˣ}
  [Fintype n₁] [DecidableEq n₁] {s₁ : n₁ → ℤˣ} {g : G E s} {V₁ : Space E n₁ s₁} {V : Space E n s}
  [WeilData E] {n₀ p q : Type*} [Fintype n₀] [DecidableEq n₀] [Fintype p] [DecidableEq p]
  {s₀ : n₀ → ℤˣ} {V₀ : Space E n₀ s₀} (D : V.Splitting V₀ p) {a : Matrix p p (𝔸 E)}
  (c : Matrix n₀ p (𝔸 E)) (b : Matrix p p (𝔸 E))

namespace Space.Splitting

attribute [local simp] conjTranspose_coord

/-! ### The Levi subgroup, and composition of splittings -/

/-- The Levi homomorphism `GL_p(𝔸) × G(V₀) → G(V)` of a splitting. The pair `(m, g₀)` goes to the
element that sends the frame `k` to `k m`, the embedded copy `ι` of `V₀` to `ι g₀` and the frame `l`
to `l (m⁻¹)ᴴ`; its matrix is `k m kCoord + ι g₀ iCoord + l (m⁻¹)ᴴ lCoord`. -/
@[local simp]
def levi : GL p (𝔸 E) × G E s₀ →* G E s :=
  MonoidHom.mk'
    (fun x ↦ ofMatrix
      (D.kAdelic * x.fst.val * D.kCoord + D.iAdelic * x.snd.adeleMatrix * D.iCoord +
        D.lAdelic * (x.fst⁻¹).valᴴ * D.lCoord) <| by
      -- The matrix preserves the form: after the cross terms vanish, `sum_frame_mul_coord_eq_one`
      -- is left.
      simp [← Matrix.mul_assoc, conjTranspose_nonsing_inv, Matrix.add_mul, Matrix.mul_add]
      simp [↓conjTranspose_adeleMatrix_mul_stdForm_mul_adeleMatrix, Matrix.mul_assoc,
        eq_sub_of_add_eq' D.sum_frame_mul_coord_eq_one, Matrix.mul_sub, Matrix.mul_add])
    fun x y ↦ ext_adeleMatrix <| by
      simp [Matrix.mul_assoc, conjTranspose_nonsing_inv, Matrix.mul_add, Matrix.add_mul]

section

omit [WeilData E]

/-- The Levi element of `(a, g)` sends the adelic frame `l` to `l (a⁻¹)ᴴ`. -/
lemma levi_mul_lAdelic (a : GL p (𝔸 E)) (g : G E s₀) :
    (D.levi (a, g)).adeleMatrix * D.lAdelic = D.lAdelic * a⁻¹.valᴴ := by
  simp [Matrix.mul_assoc, Matrix.add_mul]

/-- The Levi element of `(a, g)` sends the embedded copy `ι` of `V₀` to `ι g`. -/
lemma levi_mul_iAdelic (a : GL p (𝔸 E)) (g : G E s₀) :
    (D.levi (a, g)).adeleMatrix * D.iAdelic = D.iAdelic * g.adeleMatrix := by
  simp [Matrix.mul_assoc, Matrix.add_mul]

/-- The Levi element of `(a, g)` acts on the adelic frame `k` by `a`. -/
lemma actsOnFrame_levi (a : GL p (𝔸 E)) (g : G E s₀) : D.ActsOnFrame (D.levi (a, g)) a.val := by
  simp [Matrix.mul_assoc, Matrix.add_mul]

end

/-- Composition of splittings. From a splitting `D` of `V` over `V₀` with frames of `p` columns and
a splitting `D'` of `V₀` over `V₁` with frames of `q` columns, the splitting of `V` over `V₁` with
frames `(k, i k')` and `(l, i l')` and embedding `i i'`. -/
def comp [Fintype q] [DecidableEq q] (D' : V₀.Splitting V₁ q) : V.Splitting V₁ (p ⊕ q) := by
  -- The frames are `k := (k, i k')`, `l := (l, i l')` and `i := i i'`. Each Gram matrix splits
  -- into blocks, which reduce to the relations of `D` and of `D'`; they become visible by
  -- bracketing the products to the left, then to the right.
  use D.k.fromCols (D.i * D'.k), D.l.fromCols (D.i * D'.l), D.i * D'.i <;>
    simp +arith [D.card_eq, D'.card_eq, ← Matrix.mul_assoc,
      conjTranspose_fromCols_eq_fromRows_conjTranspose] <;>
    simp [Matrix.mul_assoc]

/-- The three frames `l`, `k`, `i` of a splitting, side by side in one matrix `M`, have the Gram
matrix of the orthogonal sum of hyperbolic space of rank `2 p` and `V₀`. -/
lemma gram_eq_hyperbolicSum :
    let M : Matrix n ((p ⊕ p) ⊕ n₀) E := (D.l.fromCols D.k).fromCols D.i
    Mᴴ * V.J * M = (hyperbolicSum p V₀).J := by
  -- Block by block, this is one of the relations `gram_ll`, `gram_lk`, ... of the splitting.
  aesop (add simp [conjTranspose_fromCols_eq_fromRows_conjTranspose, Matrix.mul_assoc])

/-! ### The unipotent radical and the Levi decomposition -/

/-- The unipotent element of `G` with parameters an adelic `n₀ × p` matrix `c` and an adelic `p × p`
matrix `b`. It fixes the frame `k`, sends the embedded copy `ι` of `V₀` to `ι + k cᴴ ε₀` and
the frame `l` to `l − ι c − k (½ j⁻¹ (b + bᴴ) + ½ cᴴ ε₀ c)`, where `ε₀` is the standard form of `V₀`
and `j` the purely imaginary element of the Weil data. Only the hermitian part `z = ½ (b + bᴴ)` of
`b` enters: in the basis `(k, ι, l)` the matrix has the rows `(1, c*, −j⁻¹ z − ½ c* c)`,
`(0, 1, −c)`, `(0, 0, 1)`, with `c* = cᴴ ε₀` the adjoint of `c` for the form of `V₀`. -/
@[local simp]
def radicalElement : G E s :=
  ofMatrix
      (1 - D.iAdelic * c * D.lCoord + D.kAdelic * (cᴴ * stdForm E s₀) * D.iCoord -
        D.kAdelic * (toAdele (2⁻¹ : E) • (toAdele (j⁻¹ : E) • (b + bᴴ) + cᴴ * stdForm E s₀ * c)) *
          D.lCoord) <| by
    -- The matrix preserves the form: the terms in `b + bᴴ` cancel as `star j = -j`, those in
    -- `cᴴ * c` as `2⁻¹ + 2⁻¹ = 1`.
    simp [↓coord_mul_frame_mul, iCoord, lCoord, Matrix.mul_assoc, Matrix.mul_add, Matrix.add_mul,
      Matrix.sub_mul, Matrix.mul_sub]
    match_scalars <;> grind

/-- The unipotent element `radicalElement c b` depends continuously on the pair `(c, b)`. -/
@[fun_prop]
lemma continuous_radicalElement :
    Continuous fun q : Matrix n₀ p (𝔸 E) × Matrix p p (𝔸 E) ↦ D.radicalElement q.fst q.snd := by
  -- The matrix of `radicalElement c b` is a polynomial expression in the entries of `c` and `b` and
  -- their conjugates.
  simp only [G.continuous_iff, radicalElement, adeleMatrix_ofMatrix]
  fun_prop

/-- The unipotent element `radicalElement c b` fixes the adelic frame `k`. -/
lemma actsOnFrame_radicalElement : D.ActsOnFrame (D.radicalElement c b) 1 := by
  simp [Matrix.mul_assoc, Matrix.mul_add, Matrix.add_mul, Matrix.sub_mul]

/-- The unipotent element `radicalElement c b` sends the embedded copy `ι` of `V₀` to `ι + k cᴴ ε₀`,
where `ε₀` is the standard form of `V₀`. -/
lemma radicalElement_mul_iAdelic :
    (D.radicalElement c b).adeleMatrix * D.iAdelic =
      D.iAdelic + D.kAdelic * (cᴴ * stdForm E s₀) := by
  simp [Matrix.mul_assoc, Matrix.mul_add, Matrix.add_mul, Matrix.sub_mul]

/-- The Heisenberg group law of the unipotent elements: the parameters `c` add, and the parameters
`b` add with the extra term `j cᴴ ε₀ c'`, where `ε₀` is the standard form of `V₀` and `j` the purely
imaginary element of the Weil data. -/
@[local simp↓]
lemma radicalElement_mul (c' : Matrix n₀ p (𝔸 E)) (b' : Matrix p p (𝔸 E)) :
    D.radicalElement c b * D.radicalElement c' b' =
      D.radicalElement (c + c') (b + toAdele (j : E) • cᴴ * stdForm E s₀ * c' + b') := by
  refine ext_adeleMatrix ?_
  -- Expand both sides in the frames and coordinates, then compare the scalar coefficients of each
  -- term.
  simp [Matrix.mul_assoc, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul]
  match_scalars <;> grind

lemma radicalElement_inv : (D.radicalElement c b)⁻¹ = D.radicalElement (-c) (-b) :=
  inv_eq_of_mul_eq_one_right (ext_adeleMatrix (by simp [Matrix.mul_assoc]))

/-- Conjugation by the Levi element of `(a, g)` sends `radicalElement c b` to
`radicalElement (g c aᴴ) (a b aᴴ)`. -/
lemma levi_conj_radicalElement (a : GL p (𝔸 E)) (g : G E s₀) :
    D.levi (a, g) * D.radicalElement c b =
      D.radicalElement (g.adeleMatrix * c * a.valᴴ) (a.val * b * a.valᴴ) * D.levi (a, g) := by
  refine ext_adeleMatrix ?_
  -- Both sides expand to the same sum of products of frames and coordinates.
  simp [adeleMatrix, ofMatrix, ← U.form_mul_inv_eq, Matrix.mul_assoc, Matrix.mul_add,
    Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, conjTranspose_nonsing_inv]
  abel

/-- Every `radicalElement c b` is a commutator of a Levi element `m = levi (a, 1)` with a unipotent
element `u = radicalElement c b'`: `m * u = u * radicalElement c b * m`. -/
lemma exists_levi_mul_radicalElement_eq :
    ∃ (a : GL p (𝔸 E)) (b' : Matrix p p (𝔸 E)),
      D.levi (a, 1) * D.radicalElement c b' =
        D.radicalElement c b' * D.radicalElement c b * D.levi (a, 1) := by
  -- Conjugation by the scalar `2` sends `(c, b')` to `(2 c, 4 b')`, and
  -- `radicalElement c b' * radicalElement c b` is `radicalElement (2 c) (b' + b)` (the correction
  -- term of `radicalElement_mul` has hermitian part zero, as `star j = -j`); so take `b' = b / 3`.
  let two : GL p (𝔸 E) := .mkOfMulEqOne (1 + 1) (toAdele (2⁻¹ : E) • 1) <| by
    simp [← add_smul, ← map_add, ← two_mul (2⁻¹ : E)]
  refine ⟨two, toAdele (3⁻¹ : E) • b, ?_⟩
  rw [levi_conj_radicalElement, radicalElement_mul]
  -- Both sides are a unipotent element times `levi (two, 1)`; compare the unipotent factors.
  congr 1
  refine ext_adeleMatrix ?_
  -- Expand both matrices and compare the scalar coefficients of each term.
  simp [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc, two]
  match_scalars <;> norm_num [mul_two, ← map_add, ← map_mul] <;> ring_nf

/-- For two unipotent elements, the first with `c = 0`, the product adds the parameters `b`. -/
lemma radicalElement_zero_mul (b' : Matrix p p (𝔸 E)) :
    D.radicalElement 0 b * D.radicalElement c b' = D.radicalElement c (b + b') := by
  simp [Matrix.mul_assoc, Matrix.mul_add, Matrix.add_mul]

omit [WeilData E] in
/-- Two adelic `n × n` matrices are equal when they agree on each of the three adelic frames `k`,
`i` and `l` of a splitting. -/
private lemma eq_of_mul_kAdelic_of_mul_iAdelic_of_mul_lAdelic {M N : Matrix n n (𝔸 E)}
    (h_k : M * D.kAdelic = N * D.kAdelic) (h_i : M * D.iAdelic = N * D.iAdelic)
    (h_l : M * D.lAdelic = N * D.lAdelic) : M = N := by
  -- Multiply both by `1`, written as `k kCoord + i iCoord + l lCoord`.
  rw [← M.mul_one, ← N.mul_one, ← D.sum_frame_mul_coord_eq_one]
  simp only [Matrix.mul_add, ← Matrix.mul_assoc, h_k, h_i, h_l]

/-- The middle diagonal block of a frame stabilizer in the splitting coordinates. -/
def frameLeviBlock (g : G E s) : Matrix n₀ n₀ (𝔸 E) :=
  D.iCoord * g.adeleMatrix * D.iAdelic

/-- The column of the unipotent factor of a frame stabilizer. -/
def frameRadicalColumn (g : G E s) (a : Matrix p p (𝔸 E)) : Matrix n₀ p (𝔸 E) :=
  -(D.iCoord * g.adeleMatrix) * D.lAdelic * aᴴ

/-- The central block of the unipotent factor of a frame stabilizer. -/
def frameRadicalCenter (g : G E s) (a : Matrix p p (𝔸 E)) : Matrix p p (𝔸 E) :=
  -toAdele (j : E) • (D.kCoord * g.adeleMatrix) * D.lAdelic * aᴴ

omit [WeilData E] in
private lemma frameStabilizerExpansion {t : GL p (𝔸 E)} (hk : D.ActsOnFrame g t.val) :
    g.adeleMatrix = D.kAdelic * (D.kCoord * g.adeleMatrix) + D.iAdelic * (D.iCoord * g.adeleMatrix) +
      D.lAdelic * (t.valᴴ⁻¹ * D.lCoord) := by
  conv_lhs => rw [← g.adeleMatrix.one_mul, ← D.sum_frame_mul_coord_eq_one]
  simp [D.lCoord_mul_adeleMatrix hk, Matrix.add_mul, Matrix.mul_assoc, conjTranspose_nonsing_inv]

omit [WeilData E] in
private lemma frameStabilizerMiddleGram {t : GL p (𝔸 E)} (hk : D.ActsOnFrame g t.val) :
    let X := D.kCoord * g.adeleMatrix
    let Y := D.iCoord * g.adeleMatrix
    Yᴴ * (stdForm E s₀ * (Y * D.iAdelic)) =
      stdForm E s * D.iAdelic - stdForm E s * (D.kAdelic * (t.val⁻¹ * (X * D.iAdelic))) := by
  intro X Y
  have hg : g.adeleMatrix = D.kAdelic * X + D.iAdelic * Y + D.lAdelic * (t.valᴴ⁻¹ * D.lCoord) :=
    D.frameStabilizerExpansion hk
  have h_pres := g.conjTranspose_adeleMatrix_mul_stdForm_mul_adeleMatrix
  simpa [hg, ← eq_sub_iff_add_eq', Matrix.mul_assoc, Matrix.add_mul, Matrix.mul_add,
    conjTranspose_nonsing_inv] using congrArg (· * D.iAdelic) h_pres

omit [WeilData E] in
/-- The middle block of a frame stabilizer preserves the form of the smaller space. -/
lemma frameLeviBlock_gram (hk : D.ActsOnFrame g a) :
    (D.frameLeviBlock g)ᴴ * stdForm E s₀ * D.frameLeviBlock g = stdForm E s₀ := by
  have h_frame : D.ActsOnFrame g (D.frameActionGL hk).val := hk
  let Y := D.iCoord * g.adeleMatrix
  have h_form_i := D.frameStabilizerMiddleGram h_frame
  change (Y * D.iAdelic)ᴴ * stdForm E s₀ * (Y * D.iAdelic) = stdForm E s₀
  calc (Y * D.iAdelic)ᴴ * stdForm E s₀ * (Y * D.iAdelic)
      = D.iAdelicᴴ * (Yᴴ * (stdForm E s₀ * (Y * D.iAdelic))) := by
        rw [conjTranspose_mul]
        simp only [Matrix.mul_assoc]
    _ = stdForm E s₀ := by
      rw [h_form_i]
      simp [Matrix.mul_assoc, Matrix.mul_sub]

/-- The Levi action on the smaller space, given by its adelic matrix block. -/
def frameLeviElement (hk : D.ActsOnFrame g a) : G E s₀ :=
  ofMatrix (D.frameLeviBlock g) (D.frameLeviBlock_gram hk)

omit [WeilData E] in
/-- The matrix of the smaller Levi action is the middle block. -/
lemma adeleMatrix_frameLeviElement (hk : D.ActsOnFrame g a) :
    (D.frameLeviElement hk).adeleMatrix = D.iCoord * (g.adeleMatrix * D.iAdelic) := by
  rw [frameLeviElement, G.adeleMatrix_ofMatrix, frameLeviBlock, Matrix.mul_assoc]

-- Keeps definitional checks from unfolding the finite sums.
seal Finset.sum in
/-- The stabilizer decomposes as the product of the explicit unipotent and Levi factors. -/
lemma eq_frameRadical_mul_levi {a : GL p (𝔸 E)} (hk : D.ActsOnFrame g a.val) :
    g = D.radicalElement (D.frameRadicalColumn g a.val) (D.frameRadicalCenter g a.val) *
      D.levi (a, D.frameLeviElement hk) := by
  let X := D.kCoord * g.adeleMatrix
  let Y := D.iCoord * g.adeleMatrix
  have hg : g.adeleMatrix = D.kAdelic * X + D.iAdelic * Y + D.lAdelic * (a.valᴴ⁻¹ * D.lCoord) :=
    D.frameStabilizerExpansion hk
  have h_pres := g.conjTranspose_adeleMatrix_mul_stdForm_mul_adeleMatrix
  have h_form_i : Yᴴ * (stdForm E s₀ * (Y * D.iAdelic)) =
      stdForm E s * D.iAdelic - stdForm E s * (D.kAdelic * (a.val⁻¹ * (X * D.iAdelic))) :=
    D.frameStabilizerMiddleGram hk
  have h_form_l : Xᴴ * a.valᴴ⁻¹ = stdForm E s * D.lAdelic -
      (stdForm E s * (D.kAdelic * (a.val⁻¹ * (X * D.lAdelic))) +
        Yᴴ * (stdForm E s₀ * (Y * D.lAdelic))) := by
    simpa [hg, ← eq_sub_iff_add_eq', Matrix.mul_assoc, Matrix.add_mul, Matrix.mul_add,
      conjTranspose_nonsing_inv] using congrArg (· * D.lAdelic) h_pres
  have hg₀ : (D.frameLeviElement hk).adeleMatrix = Y * D.iAdelic := by
    rw [adeleMatrix_frameLeviElement, Matrix.mul_assoc]
  change g = D.radicalElement (-Y * D.lAdelic * a.valᴴ)
    (-toAdele (j : E) • X * D.lAdelic * a.valᴴ) * D.levi (a, D.frameLeviElement hk)
  apply ext_adeleMatrix
  refine D.eq_of_mul_kAdelic_of_mul_iAdelic_of_mul_lAdelic ?_ ?_ ?_
  · -- On `k` both act by `a`.
    simp [hk, Matrix.mul_assoc, Matrix.mul_add, Matrix.add_mul, Matrix.sub_mul]
  · -- On `i`: by `h_form_i`, the `k`-part of the right side is `X i`, as on the left.
    simp [hg₀, hg, h_form_i, Matrix.mul_assoc, Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul,
      Matrix.mul_sub]
    abel
  · -- On `l`: `h_form_l` removes `Xᴴ`, which enters the right side through `bᴴ`.
    simp [hg₀, hg, h_form_l, Matrix.mul_assoc, Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul,
      Matrix.mul_sub, conjTranspose_nonsing_inv]
    -- The coefficients of `k X l` and `k a lᴴ Yᴴ ε₀ Y l` agree as `j⁻¹ j = 1` and
    -- `2⁻¹ + 2⁻¹ = 1`.
    have h_j : toAdele (j⁻¹ : E) * toAdele (j : E) = 1 := by
      rw [← map_mul, inv_mul_cancel₀ j_ne_zero, map_one]
    have h_half : toAdele (2⁻¹ : E) + toAdele (2⁻¹ : E) = 1 := by
      rw [← map_add, show (2⁻¹ : E) + 2⁻¹ = 1 by norm_num, map_one]
    match_scalars <;>
      simp only [h_j, mul_one, ← neg_add_rev, neg_neg, h_half, neg_add_cancel, neg_zero]

/-- The unipotent radical of the stabiliser of `A = range k` consists of the `radicalElement c b`:
an element `g` of the adelic unitary group of `V` is of this form exactly when it fixes the frame
`k` and acts as the identity on `A^⊥ / A`, that is, its `V₀`-block `iCoord * g * iAdelic` is `1`. -/
lemma exists_eq_radicalElement_iff :
    (∃ (c : Matrix n₀ p (𝔸 E)) (b : Matrix p p (𝔸 E)), g = D.radicalElement c b) ↔
      D.ActsOnFrame g 1 ∧ D.iCoord * (g.adeleMatrix * D.iAdelic) = 1 := by
  constructor
  · rintro ⟨c, b, rfl⟩
    exact ⟨D.actsOnFrame_radicalElement c b, by
      simp [↓radicalElement_mul_iAdelic, Matrix.mul_add]⟩
  · -- In the Levi decomposition of `g` both components of the Levi factor are `1`.
    rintro ⟨hk, hi⟩
    have hk' : D.ActsOnFrame g (1 : GL p (𝔸 E)).val := hk
    let g₀ := D.frameLeviElement hk'
    have hg := D.eq_frameRadical_mul_levi hk'
    have hg₀ : g₀ = 1 := ext_adeleMatrix
      ((D.adeleMatrix_frameLeviElement hk').trans (hi.trans G.adeleMatrix_one.symm))
    change g = D.radicalElement (D.frameRadicalColumn g 1) (D.frameRadicalCenter g 1) *
      D.levi (1, g₀) at hg
    rw [hg₀, Prod.mk_one_one, map_one, mul_one] at hg
    exact ⟨_, _, hg⟩

/-! ### Adapted points -/

variable (g : G E s) (t : GL p (𝔸 E))

/-- For `g` in `G` and `t` in `GL_p(𝔸)`, the adelic matrix `g⁻¹ (l (t⁻¹)ᴴ, k t, ι)`, where `l`, `k`,
`ι` are `D.lAdelic`, `D.kAdelic`, `D.iAdelic`, with three column blocks. -/
def frameAt : Matrix n ((p ⊕ p) ⊕ n₀) (𝔸 E) :=
  g⁻¹.adeleMatrix * ((D.lAdelic * t⁻¹.valᴴ).fromCols (D.kAdelic * t.val)).fromCols D.iAdelic

omit [WeilData E] in
/-- The Gram matrix of `frameAt g t` for the standard form: the hyperbolic block `(0, 1; 1, 0)` for
`l` and `k`, and the standard form of `V₀`. -/
lemma gram_frameAt :
    (D.frameAt g t)ᴴ * stdForm E s * D.frameAt g t =
      fromBlocks (fromBlocks 0 1 1 0) 0 0 (stdForm E s₀) := by
  -- `g⁻¹` preserves the form, so only the relations between `k`, `l` and `i` are left.
  refine (U.gram_invariant ..).trans ?_
  aesop (add simp [conjTranspose_nonsing_inv, conjTranspose_fromCols_eq_fromRows_conjTranspose,
    Matrix.mul_assoc])

/-- An element `g` of `G` is adapted to `t` in `GL_p(𝔸)` when the matrix `g⁻¹ (l (t⁻¹)ᴴ, k t, ι)`
has orthonormal columns at every infinite place and integral finite entries. -/
def IsAdapted : Prop := IsOrthoIntegral (D.frameAt g t)

/-- The columns of an adapted point before matching their signs to the target indices. -/
def adaptedFrameMatrix : Matrix n ((p ⊕ p) ⊕ n₀) (𝔸 E) :=
  D.frameAt 1 t * fromBlocks (hyperbolicSpace E p).x.val 0 0 (1 : Matrix n₀ n₀ (𝔸 E))

/-- The unreordered columns have the hyperbolic and residual signs. -/
lemma adaptedFrameMatrix_gram :
    (D.adaptedFrameMatrix t)ᴴ * stdForm E s * D.adaptedFrameMatrix t =
      stdForm E (hyperbolicSigns p ⊕ᵥ s₀) := by
  rw [adaptedFrameMatrix, gram_mul, gram_frameAt]
  simp [← stdForm_sum, ← (hyperbolicSpace E p).gram_point, fromBlocks_conjTranspose,
    fromBlocks_multiply, fromBlocks_map]

include D in
/-- Sylvester inertia gives a matching of equal signs, independent of the Levi parameter. -/
lemma exists_adaptedIndexEquiv :
    ∃ e : (p ⊕ p) ⊕ n₀ ≃ n, s ∘ e = hyperbolicSigns p ⊕ᵥ s₀ := by
  let m := D.adaptedFrameMatrix 1
  have h_gram := D.adaptedFrameMatrix_gram 1
  have σ : n ≃ (p ⊕ p) ⊕ n₀ := equivOfCardEq (by simp +arith [D.card_eq])
  let w : InfinitePlace E := Classical.ofNonempty
  have h_gram_w : (m.map (evalInf w))ᴴ * signMatrix s * m.map (evalInf w) =
      signMatrix (hyperbolicSigns p ⊕ᵥ s₀) := by
    simpa [Matrix.map_mul, stdForm, signMatrix, ← conjTranspose_map (evalInf w) (fun _ ↦ rfl)]
      using congrArg (·.map (evalInf w)) h_gram
  let t₀ := (hyperbolicSigns p ⊕ᵥ s₀) ∘ σ
  have h_form : ((m.map (evalInf w)).submatrix id σ)ᴴ * signMatrix s *
      (m.map (evalInf w)).submatrix id σ = signMatrix t₀ := by
    simpa [t₀, signMatrix, comp_def, submatrix_mul _ _ σ id _ bijective_id]
      using congrArg (·.submatrix σ σ) h_gram_w
  refine (Fintype.truncEquivFin n).induction_on fun order ↦ ?_
  let τ := signMatchingPerm order.symm s t₀ (card_sign_fibres_eq_of_conjTranspose_mul h_form)
  have hτ (j : n) : s (τ j) = t₀ j :=
    signMatchingPerm_spec order.symm s t₀ (card_sign_fibres_eq_of_conjTranspose_mul h_form) j
  let e : (p ⊕ p) ⊕ n₀ ≃ n := σ.symm.trans τ
  exact ⟨e, funext fun i ↦ by simpa [e, t₀] using hτ (σ.symm i)⟩

/-- Reindexing the columns by a matching of signs gives a unitary matrix. -/
lemma adaptedFrameMatrix_reindex_gram (e : (p ⊕ p) ⊕ n₀ ≃ n)
    (he : s ∘ e = hyperbolicSigns p ⊕ᵥ s₀) :
    ((D.adaptedFrameMatrix t).reindex 1 e)ᴴ * stdForm E s * (D.adaptedFrameMatrix t).reindex 1 e =
      stdForm E s := by
  refine (congrArg (Matrix.reindex e e) (D.adaptedFrameMatrix_gram t)).trans ?_
  simp [← he, stdForm, submatrix_diagonal_equiv, Function.comp_def]

/-- The adapted group element is the reordered frame matrix. -/
def adaptedPoint (e : (p ⊕ p) ⊕ n₀ ≃ n) (he : s ∘ e = hyperbolicSigns p ⊕ᵥ s₀) : G E s :=
  ofMatrix ((D.adaptedFrameMatrix t).reindex 1 e) (D.adaptedFrameMatrix_reindex_gram t e he)

/-- The reordered frame is adapted and its columns recover the original frame. -/
lemma adaptedPoint_spec (e : (p ⊕ p) ⊕ n₀ ≃ n) (he : s ∘ e = hyperbolicSigns p ⊕ᵥ s₀) :
    D.IsAdapted (D.adaptedPoint t e he) t ∧ D.adaptedFrameMatrix t =
      (D.adaptedPoint t e he).adeleMatrix.submatrix id e := by
  let m := D.adaptedFrameMatrix t
  let γ := D.adaptedPoint t e he
  have hγ : m = γ.adeleMatrix.submatrix id e := by simp [γ, m, adaptedPoint, Equiv.Perm.one_def]
  -- `frameAt γ t` is `x⁻¹ ⊕ 1` with its rows reordered by `e`.
  have h_frame : D.frameAt γ t = (1 : Matrix n n (𝔸 E)).submatrix id e *
      fromBlocks (hyperbolicSpace E p).x⁻¹.val 0 0 (1 : Matrix n₀ n₀ (𝔸 E)) := by
    have h_cancel : γ⁻¹.adeleMatrix * m = (1 : Matrix n n (𝔸 E)).submatrix id e := by
      rw [hγ, ← G.adeleMatrix_one (s := s), ← inv_mul_cancel γ, G.adeleMatrix_mul,
        submatrix_mul _ _ id id e bijective_id, submatrix_id_id]
    rw [← h_cancel]
    simp [frameAt, m, adaptedFrameMatrix, fromCols_mul_fromBlocks, Matrix.mul_assoc]
  refine ⟨?_, hγ⟩
  exact .of_eq_submatrix_mul_of_injective .one e e.injective
    (isOrthoIntegral_hyperbolicSpace_x_inv.block_diag .one) h_frame

/-! ### Rational elements -/

-- Keeps definitional checks from unfolding the finite sums.
seal Finset.sum in
omit [WeilData E] in
/-- The Levi element of a rational matrix `a` in `GL_p(E)` and a rational point `g₀` of `V₀` is a
rational point of `V`. -/
lemma levi_mem_Gamma (a : GL p E) {g₀ : G E s₀} (hg₀ : g₀ ∈ V₀.Γ) :
    D.levi (GeneralLinearGroup.map toAdele a, g₀) ∈ V.Γ := by
  obtain ⟨γ, rfl⟩ := hg₀
  -- In the rational coordinates of V the Levi element is a matrix over E (the frames cancel).
  have h_rat : V.x.val * (D.levi (.map toAdele a, V₀.ratEmbed γ)).adeleMatrix * V.x⁻¹.val =
      (D.k * a.val * D.lᴴ * V.J + D.i * γ.val.val * V₀.J⁻¹ * D.iᴴ * V.J +
        D.l * a⁻¹.valᴴ * D.kᴴ * V.J).map toAdele := by
    have h_cancel (M : Matrix n₀ n (𝔸 E)) : V₀.x.val * (V₀.x⁻¹.val * M) = M := by simp
    -- `-coe_units_inv` keeps `x₀⁻¹` a unit, so that `h_cancel` cancels it against `x₀`.
    simp [adeleMatrix_ratEmbed, ← map_inv, map_J, map_J_inv, Matrix.map_add, -coe_units_inv,
      kAdelic, lAdelic, iAdelic, kCoord, lCoord, iCoord, ratMap, Matrix.mul_assoc, Matrix.mul_add,
      Matrix.add_mul, h_cancel]
  exact V.mem_Gamma_iff_range.mpr fun i j ↦ ⟨_, (congrFun₂ h_rat i j).symm⟩

/-- The unipotent element `radicalElement (x₀⁻¹ c) b`, for a matrix `c` over `E`, `x₀` the adelic
frame of `V₀` and `b` an adelic matrix with entries in `E` (hypothesis `hb`), lies in the rational
group `Γ` of `V`. -/
lemma radicalElement_mem_Gamma (c : Matrix n₀ p E) {b : Matrix p p (𝔸 E)}
    (hb : b ∈ ratMatrices E p p) : D.radicalElement (V₀.x⁻¹.val * c.map toAdele) b ∈ V.Γ := by
  obtain ⟨b₀, rfl⟩ : ∃ b₀ : Matrix p p E, b₀.map toAdele = b := hb
  -- In the rational coordinates of V the unipotent element is a matrix over E: the adelic frames
  -- cancel or combine with the standard forms into J and J₀.
  have h_rat : V.x.val *
      (D.radicalElement (V₀.x⁻¹.val * c.map toAdele) (b₀.map toAdele)).adeleMatrix * V.x⁻¹.val =
      (1 - D.i * c * D.kᴴ * V.J + D.k * cᴴ * D.iᴴ * V.J - D.k *
        ((2⁻¹ : E) • ((j : E)⁻¹ • (b₀ + b₀ᴴ) + cᴴ * V₀.J * c)) * D.kᴴ * V.J).map toAdele := by
    simp [map_J, Matrix.map_add, Matrix.map_sub, Matrix.map_smul', iAdelic, ratMap,
      Matrix.mul_assoc, lCoord, kAdelic, conjTranspose_nonsing_inv, iCoord, Matrix.mul_add,
      Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul]
  exact V.mem_Gamma_iff_range.mpr fun i j ↦ ⟨_, (congrFun₂ h_rat i j).symm⟩

/-- The rational points of the unipotent radical are cocompact. For a splitting `D` of `V` over
`V₀` along an isotropic subspace of any rank, there is a compact set `K` such that every element
`D.radicalElement c b` of the radical is moved into `K` by left multiplication with some
`D.radicalElement y z` that lies in the group `V.Γ` of rational points. -/
lemma exists_isCompact_rat_mul_radicalElement_mem (D : V.Splitting V₀ p) :
    ∃ K : Set (G E s), IsCompact K ∧
      ∀ (c : Matrix n₀ p (𝔸 E)) (b : Matrix p p (𝔸 E)),
        ∃ (y : Matrix n₀ p (𝔸 E)) (z : Matrix p p (𝔸 E)),
          D.radicalElement y z ∈ V.Γ ∧ D.radicalElement y z * D.radicalElement c b ∈ K := by
  -- Move first `c`, then `b`, into a compact set by rational matrices; `D.radicalElement y z` lies
  -- in `V.Γ` when `V₀.x * y` and `z` are rational.
  obtain ⟨C, hC, h_coverC⟩ : ∃ C : Set (Matrix n₀ p (𝔸 E)), IsCompact C ∧
      ∀ x : Matrix n₀ p (𝔸 E), ∃ γ ∈ ratMatrices E n₀ p, γ + x ∈ C :=
    IsCovolOneLattice.exists_compact_cover (ratMatrices E n₀ p)
  obtain ⟨B, hB, h_coverB⟩ : ∃ B : Set (Matrix p p (𝔸 E)), IsCompact B ∧
      ∀ x : Matrix p p (𝔸 E), ∃ γ ∈ ratMatrices E p p, γ + x ∈ B :=
    IsCovolOneLattice.exists_compact_cover (ratMatrices E p p)
  let φ (x : Matrix n₀ p (𝔸 E) × Matrix p p (𝔸 E)) : G E s :=
    D.radicalElement (V₀.x⁻¹.val * x.fst) x.snd
  refine ⟨φ '' C ×ˢ B, (hC.prod hB).image (by fun_prop), fun c b ↦ ?_⟩
  obtain ⟨γ, ⟨y₀, hy₀⟩, h_memC⟩ : ∃ γ ∈ ratMatrices E n₀ p, γ + V₀.x.val * c ∈ C := h_coverC _
  obtain rfl : y₀.map toAdele = γ := hy₀
  let y : Matrix n₀ p (𝔸 E) := V₀.x⁻¹.val * y₀.map toAdele
  obtain ⟨z, hz, h_memB⟩ : ∃ z ∈ ratMatrices E p p,
      z + (toAdele (j : E) • yᴴ * stdForm E s₀ * c + b) ∈ B := h_coverB _
  refine ⟨y, z, D.radicalElement_mem_Gamma y₀ hz, (_, _), ⟨h_memC, h_memB⟩, ?_⟩
  -- The parameters of the product are those that were moved into `C` and `B`.
  have h_first : V₀.x⁻¹.val * (y₀.map toAdele + V₀.x.val * c) = y + c := by
    simp [y, Matrix.mul_add]
  simp only [φ, h_first, radicalElement_mul, add_assoc]

omit [WeilData E] in
/-- The adelic frame `k` sends vectors with entries in `E` to rational vectors of `V`. -/
lemma kAdelic_mulVec_mem_ratVectors {b : p → 𝔸 E} :
    b ∈ NumberFields.ratVectors E p → D.kAdelic *ᵥ b ∈ V.ratVectors := by
  rintro ⟨a, rfl⟩
  refine ⟨D.k *ᵥ a, ?_⟩
  aesop (add simp [kAdelic, vecAtPoint, comp_def, RingHom.map_mulVec])

end Space.Splitting

end UnitaryGroups

end Splitting

end
