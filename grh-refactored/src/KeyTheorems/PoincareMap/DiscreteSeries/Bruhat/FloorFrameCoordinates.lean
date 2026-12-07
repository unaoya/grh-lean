module

public import KeyTheorems.PoincareMap.DiscreteSeries.Bruhat.FloorGroups
public import KeyTheorems.PoincareMap.DiscreteSeries.Bruhat.FloorGroupConjugation
public import Representations.UnitaryGroups.Adelic.HermitianIsometries.AdelicWittExtension

/-!
# Frame minors and coordinate actions of the floor groups

The partial unitriangular subgroups preserve leading frame minors and act on specified
coordinates by triangular transformations.

## Relation to the literature

Known; see `Lib.DiscreteSeries.Bruhat.ComplexPlace` for sources.
-/

open MatrixAlgebra UnitaryGroups

@[expose] public section

noncomputable section

namespace PoincareMap
namespace Floors
namespace FloorGroups
open MatrixAlgebra.Floors

open Matrix BesselIndex Sum Subgroup Ring Fintype

variable {A : Type} [CommRing A] [StarRing A] {𝔰 : Shape} {T : 𝔰.Form A} (l : ℕ) {a : Fin 𝔰.ϱ}

variable {l} {g s σ τ : T.G} {b : Fin 𝔰.n} {e v : 𝔰.BesselIndex → A} {P : ℕ → Prop} {p : ℕ → Aˣ}
  {j : ℕ}

/-! ### Leading minors of the products of the frame vectors -/

/-- An element `s` of `Q_l` changes each frame vector of index below `l` by a combination of the
earlier ones. So a right factor `s` keeps the leading minors of order `j ≤ l` of the block of a
matrix `M` on the frame. -/
lemma leadingMinor_submatrix_mul_of_mem_partialUnitriangularGroup {l : ℕ} {s : T.G}
    (hs : s ∈ partialUnitriangularGroup l) {j : Fin (𝔰.n + 1)} (hj : j.val ≤ l)
    (M : Matrix 𝔰.BesselIndex 𝔰.BesselIndex A) :
    leadingMinor ((M * s.val.val).submatrix 𝔰.besselFrame 𝔰.besselFrame) j =
      leadingMinor (M.submatrix 𝔰.besselFrame 𝔰.besselFrame) j := by
  let f (a : Fin j) : 𝔰.BesselIndex := 𝔰.besselFrame (a.castLE j.is_le)
  have f_injective : Function.Injective f := besselFrame_injective.comp (Fin.castLE_injective _)
  have f_level (a : Fin j) : level (f a) = a := level_besselFrame _
  have f_floor (a : Fin j) : floorOf (f a) = a := floorOf_besselFrame
  have h_column (i : 𝔰.BesselIndex) (b : Fin j) (hi : b ≤ level i) :
      s.val.val i (f b) = (1 : Matrix 𝔰.BesselIndex 𝔰.BesselIndex A) i (f b) :=
    have hb : b.val < l := b.is_lt.trans_le hj
    mem_partialUnitriangularGroup.1 hs i (f b) ((f_level b).trans_le hi)
      (.inl ⟨(f_floor b).trans_lt hb, (f_level b).trans_lt hb⟩)
  -- An index of level below `b` is that of an earlier frame vector.
  have h_level (i : 𝔰.BesselIndex) (hi : i ∉ Set.range f) (b : Fin j) : b ≤ level i := by
    by_contra! h_lt
    have h_floor : floorOf i = level i := by grind [floorOf_level_cases i]
    exact hi ⟨⟨level i, h_lt.trans b.is_lt⟩, (eq_besselFrame_of_floorOf_eq h_floor le_rfl).symm⟩
  have h_block : (M * s.val.val).submatrix f f = M.submatrix f f * s.val.val.submatrix f f := by
    ext a b
    rw [submatrix_apply, mul_apply, mul_apply]
    refine (sum_of_injective f f_injective _ _ (fun i hi ↦ ?_) fun _ ↦ rfl).symm
    rw [h_column i b (h_level i hi b), one_apply_ne fun h_eq ↦ hi ⟨b, h_eq.symm⟩, mul_zero]
  have h_det : (s.val.val.submatrix f f).det = 1 := by
    refine det_eq_one_of_unitriangular (lev := Fin.val) fun a b hba ↦ ?_
    rw [← submatrix_one f f_injective]
    exact h_column (f a) b (hba.trans_eq (f_level a).symm)
  exact det_eq_of_eq_mul_det_one _ h_det h_block

/-- The leading minors of order `j ≤ l` of the matrix `T.frameGram γ` of the products
`h(f_a, γ f_b)` of the frame vectors, h being the form `splitGram T`, do not change when `γ` is
multiplied on either side by elements of `Q_l`. Here `Q_l` = `partialUnitriangularGroup l`, whose
elements agree with the identity at each entry (i, j) with level j ≤ level i whose column j has
floor and level below l. -/
lemma leadingMinor_frameGram_partialUnitriangularGroup_mul {l : ℕ} {s s' : T.G}
    (hs : s ∈ partialUnitriangularGroup l) (hs' : s' ∈ partialUnitriangularGroup l) (γ : T.G)
    {j : Fin (𝔰.n + 1)} (hj : j.val ≤ l) :
    leadingMinor (T.frameGram (s⁻¹ * γ * s').val.val) j =
      leadingMinor (T.frameGram γ.val.val) j := by
  -- With `J = T.splitGram` we have `J s⁻¹ = sᴴ J`, so the conjugate transpose turns the factor on
  -- the left into a factor on the right.
  have h_form : T.splitGram * (s⁻¹ * γ * s').val.val =
      ((T.splitGram * γ.val.val)ᴴ * s.val.val)ᴴ * s'.val.val := by
    simp [← Matrix.mul_assoc, ← U.form_mul_inv_eq]
  have h_conj (M : Matrix 𝔰.BesselIndex 𝔰.BesselIndex A) :
      leadingMinor (Mᴴ.submatrix 𝔰.besselFrame 𝔰.besselFrame) j =
        star (leadingMinor (M.submatrix 𝔰.besselFrame 𝔰.besselFrame) j) :=
    det_conjTranspose ((M.submatrix _ _).submatrix _ _)
  rw [frameGram, h_form, leadingMinor_submatrix_mul_of_mem_partialUnitriangularGroup hs' hj, h_conj,
    leadingMinor_submatrix_mul_of_mem_partialUnitriangularGroup hs hj, h_conj, star_star, frameGram]

/-- The leading minors of the matrix `T.frameGram γ` of the products `h(f_a, γ f_b)` of the frame
vectors do not change when `γ` is multiplied on either side by elements of the unipotent group
`MatrixAlgebra.Shape.Form.besselU`. -/
lemma _root_.PoincareMap.Filling.leadingMinor_frameGram_besselU_mul {γ u u' : T.G} (hu : u ∈ T.besselU)
    (hu' : u' ∈ T.besselU) (j : Fin (𝔰.ϱ + 1 + 1)) :
    leadingMinor (T.frameGram (u⁻¹ * γ * u').val) j = leadingMinor (T.frameGram γ) j :=
  leadingMinor_frameGram_partialUnitriangularGroup_mul
    (mem_partialUnitriangularGroup_of_mem_besselU hu)
    (mem_partialUnitriangularGroup_of_mem_besselU hu') γ le_rfl

/-- Let `l ≤ ϱ`, and let `w_p = weylElem l p` be the isometry with `e_a ↦ p a • e*_a` and
`e*_a ↦ e_a / conj (p a)` for `a < l`, fixing the other basis vectors. For `j ≤ l`, the leading
principal minor of order `j` of `frameGram w_p` equals `p 0 * ⋯ * p (j - 1)`. Here `frameGram w_p`
is the matrix of the products `h(f_a, w_p f_b)`, and `f = (e_0, …, e_{ϱ-1}, z)` is the frame. -/
lemma leadingMinor_frameGram_weylElem {l : ℕ} (hl : l ≤ 𝔰.ϱ) (p : ℕ → Aˣ) {j : Fin (𝔰.n + 1)}
    (hj : j.val ≤ l) :
    leadingMinor (T.frameGram (weylElem l p : T.G).val.val) j =
      (∏ a ∈ Finset.range j, p a).val := by
  -- `w_p` sends `e_b` to `p b` times `e*_b`, so the block is diagonal.
  have h_frame (a : Fin j) : 𝔰.besselFrame (a.castLE j.is_le) = inl ⟨a, by lia⟩ :=
    besselFrame_castSucc ⟨a, by lia⟩
  have h_block : (T.frameGram (weylElem l p : T.G).val.val).submatrix (Fin.castLE j.is_le)
      (Fin.castLE j.is_le) = diagonal fun a : Fin j ↦ (p a).val := by
    ext a b
    have hb : b.val < l := by lia
    simp +contextual [frameGram, h_frame, weylElem, weylOn, level, Matrix.mul_apply, diagonal_apply,
      hb, hb.trans_le hl, Fin.ext_iff]
  rw [leadingMinor, h_block, det_diagonal, Units.coe_prod, Finset.prod_range]

/-! ### Action on coordinates of vectors -/

/-- An index has level at most `ϱ` or is some `e*_b`, of floor `b`. -/
lemma level_le_or_exists_eq_eStar (k : 𝔰.BesselIndex) :
    level k ≤ 𝔰.ϱ ∨ ∃ b : Fin 𝔰.ϱ, k = eStar b ∧ floorOf k = b := by
  obtain a | m | a := k <;> simp [level]

/-- If the coordinates `e*_b` of `v : 𝔰.BesselIndex → A` with `b < j` vanish (`j : ℕ`), an element
of the unitriangular group `𝒩_{<j}` of the floors below `j` keeps the coordinates of `v` of floor at
least `j` and those of level above `ϱ`. -/
lemma unipotentBelow_mulVec_apply (hg : g ∈ unipotentBelow j)
    (hv : ∀ b : Fin 𝔰.ϱ, b < j → v (eStar b) = 0) (i : 𝔰.BesselIndex)
    (hi : j ≤ floorOf i ∨ 𝔰.ϱ < level i) :
    (g *ᵥ v) i = v i := by
  -- Compare with `1 *ᵥ v` term by term: where row `i` of `g` may differ from `1`, `v` vanishes.
  conv_rhs => rw [← one_mulVec v]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  change g.val i k * v k = (1 : Matrix 𝔰.BesselIndex 𝔰.BesselIndex A) i k * v k
  grind [level_le_or_exists_eq_eStar k]

/-- Let `s` lie in `Q_j`, the group of isometries that are unitriangular in the columns of floor
and level below `j`. For `a < j`, the row `e*_a` of `s` is that of `1` outside the columns `e*_b`
with `b < a`. -/
lemma partialUnitriangularGroup_apply_eStar (hs : s ∈ partialUnitriangularGroup j) (ha : a < j)
    (k : 𝔰.BesselIndex) (hk : ∀ b : Fin 𝔰.ϱ, b < a → k ≠ eStar b) :
    s.val (eStar a) k = (1 : Matrix 𝔰.BesselIndex 𝔰.BesselIndex A) (eStar a) k := by
  -- The row `inl a` of `J s = (s⁻¹)ᴴ J` is the row `eStar a` of `s`; the column `inl a` of
  -- `s⁻¹ ∈ partialUnitriangularGroup j` is that of `1` at the levels `≥ a`.
  have h_col (x : 𝔰.BesselIndex) (hx : a ≤ level x) :
      s⁻¹.val x (inl a) = (1 : Matrix 𝔰.BesselIndex 𝔰.BesselIndex A) x (inl a) :=
    mem_partialUnitriangularGroup.1 (inv_mem hs) x (inl a) hx (.inl ⟨ha, ha⟩)
  have h_form : T.splitGram * s.val.val = s⁻¹.val.valᴴ * T.splitGram := by
    simpa using U.form_mul_inv_eq s⁻¹
  have h_row :
      s.val (eStar a) k = ∑ x : 𝔰.BesselIndex, star (s⁻¹.val x (inl a)) * T.splitGram x k := by
    simpa [Matrix.mul_apply] using congrFun₂ h_form (inl a) k
  rw [h_row]
  obtain b | m | b := k
  · have h_level : a ≤ level (eStar b : 𝔰.BesselIndex) := show (a : ℕ) ≤ 2 * 𝔰.ϱ - b by lia
    rw [sum_eq_single (eStar b) (by simp +contextual [eq_comm]), h_col _ h_level]
    simp
  · -- Only middle indices `x` pair with a middle index, and there the column `inl a` vanishes.
    have h_middle (m' : 𝔰.MiddleIndex) : s⁻¹.val (inr (inl m')) (inl a) = 0 :=
      (h_col (inr (inl m')) a.is_lt.le).trans (one_apply_ne inr_ne_inl)
    simp only [sum_sum_type, h_middle]
    simp
  · have hab : a ≤ b := not_lt.1 fun hb ↦ hk b hb rfl
    rw [sum_eq_single (inl b) (by simp +contextual [eq_comm]), h_col (inl b) hab]
    simp [Matrix.one_apply, apply_ite star, eq_comm]

/-- For `a < j`, an element `s` of `Q_j` (`partialUnitriangularGroup j`, `j : ℕ`) keeps, under `*ᵥ`,
the coordinate `e*_a` of a `v : 𝔰.BesselIndex → A` that is a vector whose coordinates `e*_b` with
`b < a` vanish. -/
lemma partialUnitriangularGroup_mulVec_eStar (hs : s ∈ partialUnitriangularGroup j) (ha : a < j)
    (hv : ∀ b : Fin 𝔰.ϱ, b < a → v (eStar b) = 0) : (s.val.val *ᵥ v) (eStar a) = v (eStar a) := by
  -- Compare with `1 *ᵥ v` term by term: the rows differ only where `v` vanishes.
  conv_rhs => rw [← one_mulVec v]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  change s.val (eStar a) k * v k = (1 : Matrix 𝔰.BesselIndex 𝔰.BesselIndex A) (eStar a) k * v k
  grind [partialUnitriangularGroup_apply_eStar hs ha k]

end FloorGroups
end Floors
end PoincareMap

end
