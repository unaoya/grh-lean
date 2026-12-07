module

public import Representations.UnitaryGroups.Adelic.HermitianIsometries.RationalCoordinates
public import Representations.UnitaryGroups.Adelic.Unitary.Defs
public import Representations.UnitaryGroups.Adelic.Unitary.GramAtPoint
public import Representations.UnitaryGroups.Adelic.HermitianIsometries.IntegralHyperbolicFrames

/-!
# Isotropic splittings and their adelic frame coordinates

A splitting over an isotropic subspace consists of two dual isotropic frames and an
orthogonal summand. The associated adelic coordinates describe the action on the frames.
-/

open Analysis ClassField MatrixAlgebra NumberFields UnitaryGroups Weil

@[expose] public section

open Exchange

noncomputable section

/-! ## Splitting along isotropic subspaces -/

section Splitting

namespace UnitaryGroups

open NumberField Matrix WeilData Exchange Fintype G Function

section

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {n n₁ : Type*} [Fintype n]
  [DecidableEq n] {s : n → ℤˣ} (g : G E s)

omit [IsCMField E] in
/-- The standard form `S = stdForm E s` is its own inverse: `S (S a) = a`. -/
@[simp]
lemma stdForm_mul_stdForm_mul (a : Matrix n n₁ (𝔸 E)) : stdForm E s * (stdForm E s * a) = a := by
  simp [← Matrix.mul_assoc]

/-- The inverse of `g` has the matrix `S gᴴ S`, with `S = stdForm E s`. -/
lemma G.adeleMatrix_inv : g⁻¹.adeleMatrix = stdForm E s * g.adeleMatrixᴴ * stdForm E s :=
  U.coe_inv (by simp) g.toUnitary

end

variable {E : Type*} [Field E] [CMType E] {n n₁ : Type*} [Fintype n] [DecidableEq n] {s : n → ℤˣ}
  [Fintype n₁] [DecidableEq n₁] {s₁ : n₁ → ℤˣ} (g : G E s) {V₁ : Space E n₁ s₁} (V : Space E n s)

/-- For a matrix `i` over `E`, its adelic form `V.ratMap V₁ i = x⁻¹ i x₁`, with `x`, `x₁` the adelic
frames of `V`, `V₁`, sends the adelic vector `x₁⁻¹ y` of a rational vector `y` to the adelic
vector `x⁻¹ (i y)`. -/
lemma Space.ratMap_mulVec_vecAtPoint (i : Matrix n n₁ E) (y : n₁ → E) :
    V.ratMap V₁ i *ᵥ V₁.vecAtPoint y = V.vecAtPoint (i *ᵥ y) := by
  simp [ratMap, vecAtPoint, comp_def, RingHom.map_mulVec]

/-- A Gram matrix `Aᴴ J B` of `V`, mapped to the adeles, in the right-bracketed form of a product
of the mapped factors. -/
private lemma Space.map_conjTranspose_mul_map_J_mul_map {a b : Type*} (A : Matrix n a E)
    (B : Matrix n b E) :
    Aᴴ.map toAdele * (V.J.map toAdele * B.map toAdele) = (Aᴴ * V.J * B).map toAdele := by
  simp [Matrix.mul_assoc]

/-- `Space.map_conjTranspose_mul_map_J_mul_map` followed by a further factor `X`. -/
private lemma Space.map_conjTranspose_mul_map_J_mul_map_mul {a b c : Type*} [Fintype b]
    (A : Matrix n a E) (B : Matrix n b E) (X : Matrix b c (𝔸 E)) :
    Aᴴ.map toAdele * (V.J.map toAdele * (B.map toAdele * X)) = (Aᴴ * V.J * B).map toAdele * X := by
  simp [Matrix.mul_assoc]

variable [WeilData E] {n₀ p q : Type*} [Fintype n₀] [DecidableEq n₀] [Fintype p] [DecidableEq p]
  {s₀ : n₀ → ℤˣ} (V₀ : Space E n₀ s₀)

/-! ### Splittings -/

/-- A Witt decomposition `V = (l E^p ⊕ k E^p) ⊥ i V₀` over `E`: isotropic frames `l`, `k` with
`lᴴ J k = 1`, an isometry `i` from `V₀` orthogonal to both, and `rk V = rk V₀ + 2 p`. -/
structure Space.Splitting (p : Type*) [Fintype p] [DecidableEq p] where
  /-- The frame k, whose columns span one isotropic subspace. -/
  k : Matrix n p E
  /-- The frame l, whose columns span the dual isotropic subspace. -/
  l : Matrix n p E
  /-- The matrix i of the embedding of V₀ into V. -/
  i : Matrix n n₀ E
  /-- `k` is isotropic: `kᴴ J k = 0`. -/
  gram_kk : kᴴ * V.J * k = 0
  /-- `l` is isotropic: `lᴴ J l = 0`. -/
  gram_ll : lᴴ * V.J * l = 0
  /-- `l` and `k` are dual: `lᴴ J k = 1`. -/
  gram_lk : lᴴ * V.J * k = 1
  /-- `i` is an isometry: `iᴴ J i` is the Gram matrix `V₀.J` of `V₀`. -/
  gram_ii : iᴴ * V.J * i = V₀.J
  /-- The image of i is orthogonal to k. -/
  gram_ik : iᴴ * V.J * k = 0
  /-- The image of i is orthogonal to l. -/
  gram_il : iᴴ * V.J * l = 0
  /-- The rank of V is the rank of V₀ plus twice the number of columns of k. -/
  protected card_eq : card n = card n₀ + 2 * card p

variable (p) in
/-- The orthogonal sum of hyperbolic space of rank 2p and V₀. -/
def Exchange.hyperbolicSum : Space E ((p ⊕ p) ⊕ n₀) (hyperbolicSigns p ⊕ᵥ s₀) :=
  (hyperbolicSpace E p).sum V₀

variable {V V₀}

/-- The splitting of `V` over `V₀` whose frames `l`, `k` and embedding `i` are the three column
blocks of a matrix `M` over `E`, given that `Mᴴ J M` is the Gram matrix of hyperbolic space plus
`V₀` (the hypothesis `h_gram`) and that the ranks agree (the hypothesis `h_card`). -/
def Exchange.splittingOfGram (M : Matrix n ((p ⊕ p) ⊕ n₀) E)
    (h_gram : Mᴴ * V.J * M = (hyperbolicSum p V₀).J) (h_card : card n = card n₀ + 2 * card p) :
    V.Splitting V₀ p where
  k := M.toCols₁.toCols₂
  l := M.toCols₁.toCols₁
  i := M.toCols₂
  -- Each relation is a block of the Gram matrix `h_gram`.
  gram_kk := Matrix.ext fun _ _ ↦ congrFun₂ h_gram _ _
  gram_ll := Matrix.ext fun _ _ ↦ congrFun₂ h_gram _ _
  gram_lk := Matrix.ext fun _ _ ↦ congrFun₂ h_gram _ _
  gram_ii := Matrix.ext fun _ _ ↦ congrFun₂ h_gram _ _
  gram_ik := Matrix.ext fun _ _ ↦ congrFun₂ h_gram _ _
  gram_il := Matrix.ext fun _ _ ↦ congrFun₂ h_gram _ _
  card_eq := h_card

end UnitaryGroups

namespace UnitaryGroups

open NumberField Matrix WeilData Exchange Fintype G Function

variable {E : Type*} [Field E] [CMType E] {n n₁ : Type*} [Fintype n] [DecidableEq n] {s : n → ℤˣ}
  [Fintype n₁] [DecidableEq n₁] {s₁ : n₁ → ℤˣ} {g : G E s} {V₁ : Space E n₁ s₁} {V : Space E n s}
  [WeilData E] {n₀ p q : Type*} [Fintype n₀] [DecidableEq n₀] [Fintype p] [DecidableEq p]
  {s₀ : n₀ → ℤˣ} {V₀ : Space E n₀ s₀} (D : V.Splitting V₀ p) {a : Matrix p p (𝔸 E)}
  (c : Matrix n₀ p (𝔸 E)) (b : Matrix p p (𝔸 E))

namespace Space.Splitting

/-! ### Adelic frames and dual coordinates -/

/-- For a splitting of V, the adelic n×p matrix x⁻¹k, x the adelic frame of V: the isotropic
frame k in standard coordinates. -/
def kAdelic : Matrix n p (𝔸 E) := V.x⁻¹.val * D.k.map toAdele

/-- For a splitting of V, the adelic n×p matrix x⁻¹l, x the adelic frame of V: the isotropic
frame l in standard coordinates. -/
def lAdelic : Matrix n p (𝔸 E) := V.x⁻¹.val * D.l.map toAdele

/-- For a splitting of V over V₀, the adelic matrix ι = x⁻¹ i x₀, with x, x₀ the adelic frames:
the embedding i in standard coordinates. -/
def iAdelic : Matrix n n₀ (𝔸 E) := V.ratMap V₀ D.i

section

omit [WeilData E]

lemma gram_kl : D.kᴴ * V.J * D.l = 1 := by
  rw [V.conjTranspose_mul_J_mul_swap, D.gram_lk, conjTranspose_one]

lemma gram_ki : D.kᴴ * V.J * D.i = 0 := by
  rw [V.conjTranspose_mul_J_mul_swap, D.gram_ik, conjTranspose_zero]

/-- The splitting of V obtained from a given one by exchanging the two isotropic frames k and l
and keeping the embedding i. -/
def symm : V.Splitting V₀ p where
  k := D.l
  l := D.k
  i := D.i
  gram_kk := D.gram_ll
  gram_ll := D.gram_kk
  gram_lk := D.gram_kl
  gram_ii := D.gram_ii
  gram_ik := D.gram_il
  gram_il := D.gram_ik
  card_eq := D.card_eq

lemma gram_li : D.lᴴ * V.J * D.i = 0 := by
  rw [V.conjTranspose_mul_J_mul_swap, D.gram_il, conjTranspose_zero]

end

attribute [simp high] gram_kk gram_ll gram_lk gram_kl gram_ii gram_ik gram_il gram_ki gram_li

/-- For a splitting, the adelic `p × n` matrix `lAdelicᴴ ε`, with `ε = stdForm E s`; it sends
`lAdelic a + iAdelic w + kAdelic b` to `b`. -/
def kCoord : Matrix p n (𝔸 E) := D.lAdelicᴴ * stdForm E s

/-- For a splitting, the adelic `n₀ × n` matrix `ε₀ iAdelicᴴ ε`, the adjoint of the adelic embedding
`iAdelic` for the standard forms `ε`, `ε₀` of `V`, `V₀`; it sends
`lAdelic a + iAdelic w + kAdelic b` to `w`. -/
def iCoord : Matrix n₀ n (𝔸 E) := stdForm E s₀ * D.iAdelicᴴ * stdForm E s

/-- For a splitting, the adelic `p × n` matrix `kAdelicᴴ ε`, with `ε = stdForm E s`; it sends
`lAdelic a + iAdelic w + kAdelic b` to `a`. -/
def lCoord : Matrix p n (𝔸 E) := D.kAdelicᴴ * stdForm E s

-- The coordinates are dual to the frames: each product is the adelic image of a Gram matrix
-- `Aᴴ J B` of two of `k`, `l`, `i` (`Space.gram_at_point_eq_map`), which a relation of `D` gives.
-- For `iCoord`, the frame `x₀` of `V₀` and the standard form `ε₀` of `V₀` stand on the left;
-- then `x₀ᴴ J₀ x₀ = ε₀` and `ε₀ ε₀ = 1`.

section

omit [WeilData E]

lemma kCoord_mul_kAdelic : D.kCoord * D.kAdelic = 1 := by
  simpa [kCoord, lAdelic, kAdelic, D.gram_lk] using V.gram_at_point_eq_map D.l D.k

lemma kCoord_mul_lAdelic : D.kCoord * D.lAdelic = 0 := by
  simpa [kCoord, lAdelic, D.gram_ll] using V.gram_at_point_eq_map D.l D.l

lemma kCoord_mul_iAdelic : D.kCoord * D.iAdelic = 0 := by
  rw [kCoord, lAdelic, iAdelic, ratMap, ← Matrix.mul_assoc, V.gram_at_point_eq_map, D.gram_li]
  simp

lemma lCoord_mul_kAdelic : D.lCoord * D.kAdelic = 0 := by
  simpa [lCoord, kAdelic, D.gram_kk] using V.gram_at_point_eq_map D.k D.k

lemma lCoord_mul_lAdelic : D.lCoord * D.lAdelic = 1 := by
  simpa [lCoord, kAdelic, lAdelic, D.gram_kl] using V.gram_at_point_eq_map D.k D.l

lemma lCoord_mul_iAdelic : D.lCoord * D.iAdelic = 0 := by
  rw [lCoord, kAdelic, iAdelic, ratMap, ← Matrix.mul_assoc, V.gram_at_point_eq_map, D.gram_ki]
  simp

lemma iCoord_mul_kAdelic : D.iCoord * D.kAdelic = 0 := by
  simp [iCoord, kAdelic, iAdelic, ratMap, ← V.gram_point, conjTranspose_nonsing_inv,
    Matrix.mul_assoc, V.map_conjTranspose_mul_map_J_mul_map]

lemma iCoord_mul_lAdelic : D.iCoord * D.lAdelic = 0 := by
  simp [iCoord, lAdelic, iAdelic, ratMap, ← V.gram_point, conjTranspose_nonsing_inv,
    Matrix.mul_assoc, V.map_conjTranspose_mul_map_J_mul_map]

lemma iCoord_mul_iAdelic : D.iCoord * D.iAdelic = 1 := by
  have h_point₀ : V₀.x.valᴴ * (V₀.J.map toAdele * V₀.x.val) = stdForm E s₀ := by
    rw [← Matrix.mul_assoc, V₀.gram_point]
  simp [iCoord, iAdelic, ratMap, ← V.gram_point, conjTranspose_nonsing_inv, Matrix.mul_assoc,
    V.map_conjTranspose_mul_map_J_mul_map_mul, h_point₀]

/-- For a splitting, the three coordinate matrices along k, l and V₀ are dual to the adelic frames
k, l, ι: each times its own frame is the identity, and times either other frame is zero. -/
@[simp]
lemma coord_mul_frame :
    (D.kCoord * D.kAdelic = 1 ∧ D.kCoord * D.lAdelic = 0 ∧ D.kCoord * D.iAdelic = 0) ∧
    (D.lCoord * D.kAdelic = 0 ∧ D.lCoord * D.lAdelic = 1 ∧ D.lCoord * D.iAdelic = 0) ∧
    D.iCoord * D.kAdelic = 0 ∧ D.iCoord * D.lAdelic = 0 ∧ D.iCoord * D.iAdelic = 1 :=
  ⟨⟨D.kCoord_mul_kAdelic, D.kCoord_mul_lAdelic, D.kCoord_mul_iAdelic⟩,
    ⟨D.lCoord_mul_kAdelic, D.lCoord_mul_lAdelic, D.lCoord_mul_iAdelic⟩,
    D.iCoord_mul_kAdelic, D.iCoord_mul_lAdelic, D.iCoord_mul_iAdelic⟩

lemma conjTranspose_kCoord : D.kCoordᴴ = stdForm E s * D.lAdelic := by simp [kCoord]

lemma conjTranspose_lCoord : D.lCoordᴴ = stdForm E s * D.kAdelic := by simp [lCoord]

lemma conjTranspose_iCoord : D.iCoordᴴ = stdForm E s * D.iAdelic * stdForm E s₀ := by
  simp [iCoord, Matrix.mul_assoc]

end

omit [WeilData E] in
/-- The adjoints of the three coordinate matrices, written through the adelic frames and the
standard forms. -/
@[local simp]
lemma conjTranspose_coord :
    D.kCoordᴴ = stdForm E s * D.lAdelic ∧
    D.lCoordᴴ = stdForm E s * D.kAdelic ∧
    D.iCoordᴴ = stdForm E s * D.iAdelic * stdForm E s₀ :=
  ⟨D.conjTranspose_kCoord, D.conjTranspose_lCoord, D.conjTranspose_iCoord⟩

-- The relations above followed by a further factor `X`, in the right-bracketed form that `simp`
-- meets: a coordinate matrix applied to a combination of the columns of one frame gives its
-- coefficients.

section

omit [WeilData E]

lemma kCoord_mul_kAdelic_mul {m : Type*} (X : Matrix p m (𝔸 E)) :
    D.kCoord * (D.kAdelic * X) = X := by simp [← Matrix.mul_assoc, D.kCoord_mul_kAdelic]

lemma iCoord_mul_kAdelic_mul {m : Type*} (X : Matrix p m (𝔸 E)) :
    D.iCoord * (D.kAdelic * X) = 0 := by simp [← Matrix.mul_assoc, D.iCoord_mul_kAdelic]

lemma lCoord_mul_kAdelic_mul {m : Type*} (X : Matrix p m (𝔸 E)) :
    D.lCoord * (D.kAdelic * X) = 0 := by simp [← Matrix.mul_assoc, D.lCoord_mul_kAdelic]

lemma kCoord_mul_lAdelic_mul {m : Type*} (X : Matrix p m (𝔸 E)) :
    D.kCoord * (D.lAdelic * X) = 0 := by simp [← Matrix.mul_assoc, D.kCoord_mul_lAdelic]

lemma iCoord_mul_lAdelic_mul {m : Type*} (X : Matrix p m (𝔸 E)) :
    D.iCoord * (D.lAdelic * X) = 0 := by simp [← Matrix.mul_assoc, D.iCoord_mul_lAdelic]

lemma lCoord_mul_lAdelic_mul {m : Type*} (X : Matrix p m (𝔸 E)) :
    D.lCoord * (D.lAdelic * X) = X := by simp [← Matrix.mul_assoc, D.lCoord_mul_lAdelic]

lemma kCoord_mul_iAdelic_mul {m : Type*} (X : Matrix n₀ m (𝔸 E)) :
    D.kCoord * (D.iAdelic * X) = 0 := by simp [← Matrix.mul_assoc, D.kCoord_mul_iAdelic]

lemma iCoord_mul_iAdelic_mul {m : Type*} (X : Matrix n₀ m (𝔸 E)) :
    D.iCoord * (D.iAdelic * X) = X := by simp [← Matrix.mul_assoc, D.iCoord_mul_iAdelic]

lemma lCoord_mul_iAdelic_mul {m : Type*} (X : Matrix n₀ m (𝔸 E)) :
    D.lCoord * (D.iAdelic * X) = 0 := by simp [← Matrix.mul_assoc, D.lCoord_mul_iAdelic]

-- The pairings of the frames with the standard form are coordinate matrices.

/-- Pairing with `kAdelic` under the standard form is the `l`-coordinate matrix. -/
lemma conjTranspose_kAdelic_mul_stdForm_mul {m : Type*} (X : Matrix n m (𝔸 E)) :
    D.kAdelicᴴ * (stdForm E s * X) = D.lCoord * X := by rw [lCoord, Matrix.mul_assoc]

/-- Pairing with `lAdelic` under the standard form is the `k`-coordinate matrix. -/
lemma conjTranspose_lAdelic_mul_stdForm_mul {m : Type*} (X : Matrix n m (𝔸 E)) :
    D.lAdelicᴴ * (stdForm E s * X) = D.kCoord * X := by rw [kCoord, Matrix.mul_assoc]

/-- Pairing with `iAdelic` under the standard form is the `V₀`-coordinate matrix followed by the
standard form of `V₀`. -/
lemma conjTranspose_iAdelic_mul_stdForm_mul {m : Type*} (X : Matrix n m (𝔸 E)) :
    D.iAdelicᴴ * (stdForm E s * X) = stdForm E s₀ * (D.iCoord * X) := by
  simp [iCoord, ← Matrix.mul_assoc, stdForm_mul_self]

/-- The relations of `UnitaryGroups.Space.Splitting.coord_mul_frame` followed by a further factor `X`, in the
right-bracketed form that `simp` meets. The first two groups say that a coordinate matrix applied to
a combination of the columns of one frame gives its coefficients. The last group says that the
pairing with `kAdelic` or `lAdelic` under the standard form is a coordinate matrix, and the pairing
with `iAdelic` is the `V₀` coordinate matrix followed by the standard form of `V₀`. -/
@[simp]
lemma coord_mul_frame_mul {m : Type*} :
    (∀ X : Matrix p m (𝔸 E),
      D.kCoord * (D.kAdelic * X) = X ∧
      D.iCoord * (D.kAdelic * X) = 0 ∧
      D.lCoord * (D.kAdelic * X) = 0 ∧
      D.kCoord * (D.lAdelic * X) = 0 ∧
      D.iCoord * (D.lAdelic * X) = 0 ∧
      D.lCoord * (D.lAdelic * X) = X) ∧
    (∀ X : Matrix n₀ m (𝔸 E),
      D.kCoord * (D.iAdelic * X) = 0 ∧
      D.iCoord * (D.iAdelic * X) = X ∧
      D.lCoord * (D.iAdelic * X) = 0) ∧
    ∀ X : Matrix n m (𝔸 E),
      D.kAdelicᴴ * (stdForm E s * X) = D.lCoord * X ∧
      D.lAdelicᴴ * (stdForm E s * X) = D.kCoord * X ∧
      D.iAdelicᴴ * (stdForm E s * X) = stdForm E s₀ * (D.iCoord * X) :=
  ⟨fun X ↦ ⟨D.kCoord_mul_kAdelic_mul X, D.iCoord_mul_kAdelic_mul X, D.lCoord_mul_kAdelic_mul X,
      D.kCoord_mul_lAdelic_mul X, D.iCoord_mul_lAdelic_mul X, D.lCoord_mul_lAdelic_mul X⟩,
    fun X ↦ ⟨D.kCoord_mul_iAdelic_mul X, D.iCoord_mul_iAdelic_mul X, D.lCoord_mul_iAdelic_mul X⟩,
    fun X ↦ ⟨D.conjTranspose_kAdelic_mul_stdForm_mul X, D.conjTranspose_lAdelic_mul_stdForm_mul X,
      D.conjTranspose_iAdelic_mul_stdForm_mul X⟩⟩

/-- The frames and coordinate matrices of a splitting resolve the identity, so every adelic vector
is the sum of its components along `kAdelic`, `iAdelic` and `lAdelic`. -/
lemma sum_frame_mul_coord_eq_one :
    D.kAdelic * D.kCoord + D.iAdelic * D.iCoord + D.lAdelic * D.lCoord = 1 := by
  -- The block matrices `(kAdelic iAdelic lAdelic)` and `(kCoord; iCoord; lCoord)` have product `1`
  -- in the order coordinates times frames, by `coord_mul_frame`. They are square by `D.card_eq`,
  -- so their product in the other order is `1` too, and that product is the sum in the claim.
  have h_card : card ((p ⊕ n₀) ⊕ p) = card n := by simp +arith [D.card_eq]
  have h_coord_frame : (D.kCoord.fromRows D.iCoord).fromRows D.lCoord *
      (D.kAdelic.fromCols D.iAdelic).fromCols D.lAdelic = 1 := by
    rw [fromRows_mul_fromCols, fromRows_mul_fromCols, fromRows_mul, mul_fromCols]
    simp [coord_mul_frame]
  rwa [mul_eq_one_comm_of_card_eq _ _ _ h_card, fromCols_mul_fromRows,
    fromCols_mul_fromRows] at h_coord_frame

/-- `g` acts on the isotropic frame `k` of the splitting by the matrix `c`: `g k = k c` in adelic
coordinates. -/
@[simp]
abbrev ActsOnFrame (g : G E s) (c : Matrix p p (𝔸 E)) : Prop :=
  g.adeleMatrix * D.kAdelic = D.kAdelic * c

/-- If an element `g` of `G E s` acts on the adelic frame `kAdelic` by an invertible `a`
(`g k = k a`), then `g` multiplies the `l`-coordinate by `a⁻ᴴ`: `lCoord g = a⁻ᴴ lCoord`. -/
lemma lCoord_mul_adeleMatrix {a : GL p (𝔸 E)} (hk : D.ActsOnFrame g a.val) :
    D.lCoord * g.adeleMatrix = a⁻¹.valᴴ * D.lCoord := by
  -- As `g k = k a`, the frame `k` is `g k a⁻¹`; take the adjoint and use that `g` preserves the
  -- standard form.
  have h_k : D.kAdelic = g.adeleMatrix * D.kAdelic * a⁻¹.val := by simp [hk]
  calc D.lCoord * g.adeleMatrix
    _ = (g.adeleMatrix * D.kAdelic * a⁻¹.val)ᴴ * stdForm E s * g.adeleMatrix := by
      rw [← h_k, lCoord]
    _ = a⁻¹.valᴴ * D.kAdelicᴴ * (g.adeleMatrixᴴ * stdForm E s * g.adeleMatrix) := by
      simp only [conjTranspose_mul, Matrix.mul_assoc]
    _ = a⁻¹.valᴴ * D.lCoord := by
      rw [g.conjTranspose_adeleMatrix_mul_stdForm_mul_adeleMatrix, lCoord, Matrix.mul_assoc]

/-- The matrix of the inverse action on the isotropic frame. -/
noncomputable def frameActionInverse (g : G E s) : Matrix p p (𝔸 E) :=
  D.kCoord * g.adeleMatrix⁻¹ * D.kAdelic

/-- The block extracted from the inverse adelic matrix is a left inverse on the frame. -/
lemma frameActionInverse_mul (hk : D.ActsOnFrame g a) : D.frameActionInverse g * a = 1 := by
  rw [frameActionInverse, Matrix.mul_assoc, ← hk, Matrix.mul_assoc]
  simp [adeleMatrix, coord_mul_frame]

/-- The action on the frame as a general linear element, with its inverse block displayed. -/
noncomputable def frameActionGL (hk : D.ActsOnFrame g a) : GL p (𝔸 E) :=
  ⟨a, D.frameActionInverse g, _root_.mul_eq_one_comm.1 (D.frameActionInverse_mul hk),
    D.frameActionInverse_mul hk⟩

/-- If an element `g` of `G E s` acts on the adelic frame `kAdelic` by a matrix `a`
(`g k = k a`), then `a` is invertible. -/
lemma ActsOnFrame.isUnit (hk : D.ActsOnFrame g a) : IsUnit a :=
  ⟨D.frameActionGL hk, rfl⟩

end

end Space.Splitting

end UnitaryGroups

end Splitting

end
