module

public import KeyTheorems.PoincareMap.DiscreteSeries.Bruhat.FloorHeisenbergMeasures
public import KeyTheorems.PoincareMap.DiscreteSeries.Bruhat.FloorFrameCoordinates
public import KeyTheorems.PoincareMap.DiscreteSeries.Bruhat.FloorGroupConjugation
public import KeyTheorems.PoincareMap.DiscreteSeries.Bruhat.FloorGroups
public import Representations.UnitaryGroups.Adelic.HermitianIsometries.AdelicWittExtension

/-!
# The big cell: Bruhat decomposition of terms with non-zero leading minors, and its freeness

The big cell of the Bruhat decomposition for the unipotent group `𝖴` = `MatrixAlgebra.Shape.Form.besselU`
(isometries that are block upper unitriangular in the basis below), over a ring with involution. The
existence of the decomposition is proved assuming an element `τ` with `τ + star τ = 1` (`TraceOne`).

* `PoincareMap.Filling.bigCellFactors` and `PoincareMap.Filling.bigCellFactors_spec`: over a field with such a `τ`,
  if the leading minors `δ_1, …, δ_{n-1}` of `Z(γ)` are nonzero, then `γ ∈ 𝖴 w_p σ 𝖴` with `σ` fixing the hyperbolic
  pairs. Here `n = ϱ + 1`.
* `PoincareMap.Filling.big_cell_factors_unique`: the element `u⁻¹ w_p σ u'` determines `p a` for `a < ϱ`,
  `σ`, `u` and `u'`. `PoincareMap.Filling.big_cell_unique` is the case of one fixed `σ`.
* `PoincareMap.Filling.bigCellFactors_integral_spec`, `PoincareMap.Filling.big_cell_factors_mem_intGL`: for a
  form that is unimodular over a subring `R` closed under `star` (`IsStarStable R`), the factors of
  an element of `GL(R)` whose leading minors are units of `R` lie in `GL(R)`.

`Z(γ)` = `MatrixAlgebra.Shape.Form.frameGram T γ` is the matrix of products of the frame
`(e_0, …, e_{ϱ-1}, z)` with its image, indexed by `Fin n`; its last index `𝔰.top` is the one of `z`.
`PoincareMap.Floors.FloorGroups.weylElem j p` (`w_p`) sends `e_a` to `p a • e*_a` and `e*_a` to
`(star (p a))⁻¹ • e_a` on the first `j` hyperbolic pairs, and `MatrixAlgebra.Shape.Form.floorGroup j` is the
group of isometries that fix these pairs. The floor `j` is the `j`-th hyperbolic pair `(e_j, e*_j)`.

Notions from other files:
* `MatrixAlgebra.Shape.BesselIndex`: The index set of the basis: `inl a` for e_a, `inr (inl _)` for the middle
  vectors, among them z, and `inr (inr a)` for e*_a.
* `MatrixAlgebra.Shape.Form.splitGram`: The Gram matrix of ϱ hyperbolic planes and a middle space with Gram
  matrix T: identity blocks pair the first and last ϱ indices, T is the middle block, all else is
  zero.

## Relation to the literature

Source: variant of known. A case of the Bruhat decomposition of a unitary group on its big cell; the
sources are listed in Lib.DiscreteSeries.Bruhat.ComplexPlace.

This is a case of the known Bruhat decomposition of a unitary group on its big cell. See
`Lib.DiscreteSeries.Bruhat.ComplexPlace`.
-/

open Analysis MatrixAlgebra NumberFields UnitaryGroups

@[expose] public section

open PoincareMap

open Matrix PoincareMap.Floors MatrixAlgebra.Floors FloorGroups Sum Function Fin

namespace PoincareMap.Filling
open MatrixAlgebra.Filling UnitaryGroups.Filling

variable {A : Type} [CommRing A] [StarRing A] {𝔰 : Shape} {T : 𝔰.Form A} {γ σ : T.G} {p q : ℕ → Aˣ}

/-- Let `σ` fix all hyperbolic pairs (`σ ∈ floorGroup ϱ`), and let `w_p` send `e_a` to `p a • e*_a`
and `e*_a` to `(star (p a))⁻¹ • e_a`. In the blocks `(e, (middle, e*))` the matrix of `w_p σ`
consists of the diagonal matrices of `w_p` in the places `(e, e*)` and `(e*, e)` and of the middle
block of `σ`. -/
theorem coe_weylElem_mul (hσ : σ ∈ floorGroup 𝔰.ϱ) :
    ((weylElem 𝔰.ϱ p * σ : T.G) : Matrix 𝔰.BesselIndex 𝔰.BesselIndex A) =
      fromBlocks 0 (fromCols 0 (diagonal fun a : Fin 𝔰.ϱ ↦ star ((p a)⁻¹ : Aˣ).val))
        (fromRows 0 (diagonal fun a : Fin 𝔰.ϱ ↦ (p a).val))
        (fromBlocks (σ : Matrix 𝔰.BesselIndex 𝔰.BesselIndex A).toBlocks₂₂.toBlocks₁₁ 0 0 0) := by
  -- no `e*_a` has level below `ϱ`
  have h_level (a : Fin 𝔰.ϱ) : ¬2 * 𝔰.ϱ - a < 𝔰.ϱ := by lia
  simp [weylElem, weylOn, apply_eq_one_apply_of_mem_floorGroup hσ, BesselIndex.level, diagonal,
    toBlocks₂₂, toBlocks₁₁,
    ← ext_iff, Matrix.mul_apply, Matrix.one_apply, h_level]

/-- Let `w_p` be the Weyl element sending `e_a ↦ p a · e*_a` and `e*_a ↦ e_a / star (p a)` for
`a < ϱ` and fixing the other basis vectors, and let `σ` fix all hyperbolic pairs. Then `Z(w_p σ)`,
the matrix of products of the frame `(e_0, …, e_{ϱ-1}, z)` with its image under `w_p σ`, is
diagonal. Its diagonal entries are `p 0, …, p (ϱ - 1)` followed by the entry of `Z(σ)` at
`(z, z)`. -/
theorem frameGram_weylElem_mul (hσ : σ ∈ floorGroup 𝔰.ϱ) :
    T.frameGram (weylElem 𝔰.ϱ p * σ).val = diagonal (n := Fin (𝔰.ϱ + 1))
      (snoc (fun a : Fin 𝔰.ϱ ↦ (p a).val) (T.frameGram σ 𝔰.top 𝔰.top)) := by
  rw [frameGram, coe_weylElem_mul hσ]
  ext i k
  cases i using Fin.lastCases <;> cases k using Fin.lastCases <;>
    simp [frameGram, diagonal, toBlocks₂₂, toBlocks₁₁, Matrix.mul_apply, eq_comm]

/-- Let `w_p` (`weylElem ϱ p`) be the Weyl element sending e_a ↦ p_a e*_a and e*_a ↦ e_a/p̄_a for
a < ϱ and fixing the other basis vectors. If `σ ∈ floorGroup ϱ` (it fixes all hyperbolic pairs) and
`l < ϱ`, then the leading minor `δ_{l+1}` of `Z(w_p σ)` is the product `p 0 ⋯ p l`. Here `Z(w_p σ)`
is the matrix of products of the frame with its image, and `δ_{l+1}` is the determinant of its upper
left block of order l + 1. -/
theorem leadingMinor_weylElem_mul (hσ : σ ∈ floorGroup 𝔰.ϱ) (l : Fin 𝔰.ϱ) :
    leadingMinor (T.frameGram (weylElem 𝔰.ϱ p * σ).val) l.succ.castSucc =
      ∏ a : Fin (l + 1), (p a).val := by
  rw [frameGram_weylElem_mul hσ, leadingMinor, submatrix_diagonal _ _ (castLE_injective _),
    det_diagonal]
  exact Finset.prod_congr rfl fun a _ ↦ snoc_castSucc (α := fun _ ↦ A) _ _ (a.castLE l.is_lt)

/-- Let `Z(γ)` (`frameGram`) be the (ϱ+1)×(ϱ+1) matrix of the products h(f_j, γ f_l) of the frame
f = (e_0, …, e_{ϱ-1}, z) with its image under γ. Let `w_p` (`weylElem ϱ p`) be the Weyl element
sending e_a ↦ p_a e*_a and e*_a ↦ e_a/p̄_a for a < ϱ and fixing the other basis vectors. If
`σ ∈ floorGroup ϱ` (it fixes all hyperbolic pairs) and the entry of `Z(σ)` at `(z, z)` is `p ϱ`,
then for every `l : Fin (n + 1)`, i.e. 0 ≤ l ≤ ϱ + 1, the leading minor of order `l` of `Z(w_p σ)`
is `p 0 ⋯ p (l - 1)`. -/
theorem leadingMinor_weylElem_mul_of_last_entry (hσ : σ ∈ floorGroup 𝔰.ϱ)
    (h_last : T.frameGram σ 𝔰.top 𝔰.top = p 𝔰.ϱ) (l : Fin (𝔰.n + 1)) :
    leadingMinor (T.frameGram (weylElem 𝔰.ϱ p * σ).val) l = ∏ a ∈ Finset.range l, (p a).val := by
  rw [frameGram_weylElem_mul hσ, h_last, Finset.prod_range]
  have h_diag : snoc (fun a : Fin 𝔰.ϱ ↦ (p a).val) (p 𝔰.ϱ).val = fun a : Fin 𝔰.n ↦ (p a).val :=
    funext (lastCases (by simp) (by simp))
  simp [h_diag, leadingMinor, submatrix_diagonal _ _ (castLE_injective l.is_le)]

/-- The Weyl element `w_p` on all `ϱ` hyperbolic pairs depends only on the scalars `p a` for
`a < ϱ`. -/
lemma weylElem_congr (h_agree : ∀ a : ℕ, a < 𝔰.ϱ → p a = q a) :
    (weylElem 𝔰.ϱ p : T.G) = weylElem 𝔰.ϱ q := by
  ext
  simp +contextual [weylElem, weylOn, h_agree]

/-- If the Gram matrix of the form is unimodular over the subring `R` (hermitian and in `GL(R)`),
then an isometry whose matrix has its entries in `R` lies in `GL(R)`. -/
lemma mem_intGL_of_isIntMatrix {R : Subring A} [IsStarStable R] (hT : IsUnimodular R T.splitGram)
    (hγ : IsIntMatrix R (γ : Matrix 𝔰.BesselIndex 𝔰.BesselIndex A)) :
    γ.val ∈ intGL 𝔰.BesselIndex R :=
  -- `γ - 1` is integral, so `γ` lies in the group of level `u = 1`, which is inside `GL(R)`
  (hT.mem_unitaryLevel (u := 1) R.one_mem (by simpa using hγ.sub .one)).1

/-- Let the form `h` be unimodular over `R`, let `τ + star τ = 1` and let `j < ϱ`. The pair
`v = (v₁, β)` of a vector of floors above `j` (the basis vectors outside the first `j + 1`
hyperbolic pairs) and a skew scalar gives the Heisenberg element `ν(v)` of floor `j`, the isometry
with `e*_j ↦ e*_j + v₁ + (β - τ h(v₁, v₁)) e_j`. If this maps `e*_j` to a vector with entries in
`R`, then it lies in `GL(R)`. -/
lemma heisenbergElem_mem_intGL [IsHermitianUnit T.splitGram]
    [TraceOne A] {R : Subring A} [IsStarStable R] (hT : IsUnimodular R T.splitGram) {j : Fin 𝔰.ϱ}
    {v : ({i : 𝔰.BesselIndex // j + 1 ≤ floorOf i} → A) × skewAdjoint A}
    (hv : (TraceOne.heisenbergElem (T := T) j v : Matrix 𝔰.BesselIndex 𝔰.BesselIndex A) *ᵥ
      Pi.single (eStar j) 1 ∈ intVectors R 𝔰.BesselIndex) :
    (TraceOne.heisenbergElem (T := T) j v).val ∈ intGL 𝔰.BesselIndex R := by
  -- The image of `e*_j` is `e*_j + w + μ e_j`, so the coordinates `w` and `μ` are integral.
  let w : 𝔰.BesselIndex → A := inclMatrix A (↑) *ᵥ v.1
  let μ : A := v.2 - TraceOne.element * star w ⬝ᵥ T.splitGram *ᵥ w
  have hw_zero : w (inl j) = 0 := by simp [w, inclMatrix_val_mulVec]
  have h_perp : star w ⬝ᵥ T.splitGram *ᵥ Pi.single (eStar j) 1 = 0 := by
    simp [dotProduct, splitGram_eq_ite_oppositeIndex, hw_zero, floorOf, oppositeIndex]
  rw [heisenbergElem_mulVec, h_perp] at hv
  replace hv : Pi.single (eStar j) 1 + w + μ • Pi.single (inl j) 1 ∈
      intVectors R 𝔰.BesselIndex := by simpa [w, μ] using hv
  have hμ : μ ∈ R := by simpa [hw_zero] using hv (inl j)
  have hw : w ∈ intVectors R 𝔰.BesselIndex := fun i ↦
    (add_mem_cancel_left (single_mem_intVectors (eStar j) i)).1
      ((add_mem_cancel_right (mul_mem hμ (single_mem_intVectors (inl j) i))).1 (hv i))
  -- A basis vector `e` goes to `e + e(e*_j) w + (μ e(e*_j) - h(w, e)) e_j`, which is integral.
  refine mem_intGL_of_isIntMatrix hT fun a b ↦ ?_
  have he : Pi.single b 1 ∈ intVectors R 𝔰.BesselIndex := single_mem_intVectors b
  have h_form : star w ⬝ᵥ T.splitGram *ᵥ Pi.single b 1 ∈ R :=
    sum_mem fun i _ ↦ mul_mem (IsStarStable.star_mem (hw i)) (hT.isIntMatrix.mulVec he i)
  rw [← col_apply ((TraceOne.heisenbergElem (T := T) j v).val.val) b, ← mulVec_single_one,
    heisenbergElem_mulVec]
  exact add_mem (add_mem (he a) (mul_mem (he _) (hw a)))
    (mul_mem (sub_mem (mul_mem hμ (he _)) h_form) (single_mem_intVectors (inl j) a))

/-- Let the form be unimodular over `R`. If `x a` and its inverse lie in `R` for every `a` with
`P a` (`Ring.inverse` is `0` at non-units), then `weylOn P x` lies in `GL(R)`: this is the isometry
that sends `e_a` to `x a • e*_a` and `e*_a` to `(star (x a))⁻¹ • e_a` on those floors `a` where
`P a` holds and `x a` is a unit and fixes all other basis vectors. -/
lemma weylOn_mem_intGL {R : Subring A} [IsStarStable R] (hT : IsUnimodular R T.splitGram)
    {P : ℕ → Prop} {x : ℕ → A} (hx : ∀ a : ℕ, P a → x a ∈ R ∧ Ring.inverse (x a) ∈ R) :
    (weylOn P x : T.G).val ∈ intGL 𝔰.BesselIndex R := by
  refine mem_intGL_of_isIntMatrix hT fun a b ↦ ?_
  simp only [weylOn, of_apply]
  split_ifs with h_swap
  exacts [(hx _ h_swap.1).1,
    by simpa [Ring.inverse_star] using IsStarStable.star_mem (hx _ h_swap.1).2,
    zero_mem R, one_mem R, zero_mem R]

/-- Compute a pivot inverse from the inverse of the next leading minor. -/
noncomputable def bigCellPivotInverse (j : Fin 𝔰.ϱ) (p : ℕ → Aˣ) (σ : T.G) (d : A) : A :=
  leadingMinor (T.frameGram (weylElem j p * σ).val) j.castSucc.castSucc * d

/-- For integral frame data and an integral inverse of the next minor, the resulting inverse of the
pivot is integral. -/
lemma bigCellPivotInverse_spec {R : Subring A} (hT : IsIntMatrix R T.splitGram) {j : Fin 𝔰.ϱ}
    (hσ : σ ∈ floorGroup j)
    (h_int : IsIntMatrix R ((weylElem j p * σ : T.G) : Matrix 𝔰.BesselIndex 𝔰.BesselIndex A))
    {d : A} (hd : d ∈ R)
    (h_minor : leadingMinor (T.frameGram (weylElem j p * σ).val) j.succ.castSucc * d = 1) :
    bigCellPivotInverse j p σ d ∈ R ∧
      σ.val (eStar j) (inl j) * bigCellPivotInverse j p σ d = 1 := by
  -- The last column of the leading block `M` is zero above the pivot, so the pivot divides `det M`.
  let Z : Matrix (Fin 𝔰.n) (Fin 𝔰.n) A := T.frameGram (weylElem j p * σ).val
  let M : Matrix (Fin (j + 1)) (Fin (j + 1)) A := Z.submatrix (castLE (by lia)) (castLE (by lia))
  let D : A := (M.submatrix castSucc castSucc).det
  let x : A := σ.val (eStar j) (inl j)
  have hD : D ∈ R := IsIntMatrix.det_mem fun a b ↦ hT.mul h_int _ _
  have h_col (c : Fin 𝔰.ϱ) (hc : c ≤ j) : Z c.castSucc j.castSucc = if c = j then x else 0 := by
    simp only [Z, x, (commute_weylElem hσ).eq]
    split_ifs with h_eq <;> simp [weylElem, weylOn, frameGram, mul_apply, BesselIndex.level,
      apply_eq_one_apply_of_mem_floorGroup hσ, hc.lt_iff_ne, h_eq]
  have h_entry (b : Fin (j + 1)) : M b (last j) = if b = last j then x else 0 := by
    change Z (b.castLE j.is_lt).castSucc j.castSucc = _
    simpa [Fin.ext_iff] using h_col (b.castLE j.is_lt) b.is_le
  have h_det : M.det = x * D := by simp [det_succ_column M (last j), h_entry, D, ← two_mul]
  change D * d ∈ R ∧ x * (D * d) = 1
  exact ⟨mul_mem hD hd, by rwa [← mul_assoc, ← h_det]⟩

/-- Compute the two Heisenberg corrections and the remaining factor for one big-cell step. -/
noncomputable def integralBigCellStep [IsHermitianUnit T.splitGram] [TraceOne A]
    (j : Fin 𝔰.ϱ) (σ : T.G) (x : Aˣ) : T.G × T.G × T.G :=
  let a : T.G := TraceOne.heisenbergElem j (heisenbergParamsOfColumn j σ (inl j) ↑x⁻¹)
  let g := σ⁻¹ * (a * floorWeyl j x.val)
  let b : T.G := TraceOne.heisenbergElem j (heisenbergParamsOfColumn j g (eStar j) 1)
  (a, b, g⁻¹ * b)

/-- The big-cell step takes an integral isometry with an integral unit pivot to integral factors,
and its remaining factor fixes one more hyperbolic pair. -/
lemma integralBigCellStep_spec [IsHermitianUnit T.splitGram]
    [TraceOne A] {R : Subring A} [IsStarStable R]
    (hT : IsUnimodular R T.splitGram) {j : Fin 𝔰.ϱ} (hσ : σ ∈ floorGroup j)
    (σ_int : σ.val ∈ intGL 𝔰.BesselIndex R) (x : Aˣ) (hx : σ.val (eStar j) (inl j) = x.val)
    (x_int : x.val ∈ R ∧ (x⁻¹ : Aˣ).val ∈ R) :
    let q := integralBigCellStep j σ x
    let a := q.1
    let b := q.2.1
    let σ' := q.2.2
    a ∈ T.besselU ∧ a ∈ T.floorGroup j ∧ b ∈ T.besselU ∧ σ' ∈ T.floorGroup (j + 1) ∧
      σ = a * floorWeyl j x.val * σ' * b⁻¹ ∧
      a.val ∈ intGL 𝔰.BesselIndex R ∧ b.val ∈ intGL 𝔰.BesselIndex R ∧
      σ'.val ∈ intGL 𝔰.BesselIndex R := by
  -- Heisenberg elements `ν(v)`, `ν(v')` correct the images of `e_j` and `e*_j`.
  let ν (v : ({i : 𝔰.BesselIndex // j + 1 ≤ floorOf i} → A) × skewAdjoint A) : T.G :=
    TraceOne.heisenbergElem j v
  have hν (v : ({i : 𝔰.BesselIndex // j + 1 ≤ floorOf i} → A) × skewAdjoint A) :
      ν v ∈ T.besselU :=
    unipotentBelow_le_besselU (heisenbergElem_mem_floorUnipotent j v).2
  let v := heisenbergParamsOfColumn j σ (inl j) ↑x⁻¹
  have hv : (σ : Matrix 𝔰.BesselIndex 𝔰.BesselIndex A) *ᵥ Pi.single (inl j) ↑x⁻¹ =
      (ν v : Matrix 𝔰.BesselIndex 𝔰.BesselIndex A) *ᵥ Pi.single (eStar j) 1 :=
    heisenbergParamsOfColumn_spec (inl j) _ hσ rfl (by rw [hx]; exact x.mul_inv)
  have v_int : (ν v).val ∈ intGL 𝔰.BesselIndex R :=
    heisenbergElem_mem_intGL hT <| Set.mem_of_eq_of_mem hv.symm <|
      σ_int.isIntMatrix.mulVec fun i ↦ by simp [Pi.single_apply, apply_ite (· ∈ R), x_int.2]
  have h_cols (i : 𝔰.BesselIndex) : σ.val i (inl j) = (ν v).val i (eStar j) * x := by
    simpa [Units.mul_inv_eq_iff_eq_mul] using congrFun hv i
  -- so `σ` and `ν(v) w_j(x)` send `e_j` to the same vector, and `g` fixes `e_j`
  let g : T.G := σ⁻¹ * (ν v * floorWeyl j x.val)
  have h_fix : g ∈ T.partialUnitriangularGroup (j + 1) ⊓ T.floorGroup j := by
    refine inv_mul_mem_of_orbitPoint_eq (b := j.castSucc) hσ
      (mul_mem (heisenbergElem_mem_floorUnipotent j v).1 floorWeyl_mem_floorGroup) ?_
    simp [ν, orbitPoint, floorWeyl, weylOn, mul_apply, BesselIndex.level, funext_iff, h_cols]
  have g_int : g.val ∈ intGL 𝔰.BesselIndex R :=
    mul_mem (inv_mem σ_int) (mul_mem v_int (weylOn_mem_intGL hT (by simpa using x_int)))
  let v' := heisenbergParamsOfColumn j g (eStar j) 1
  have hv' : g⁻¹ * ν v' ∈ T.floorGroup (j + 1) :=
    heisenbergParamsOfColumn_floorGroup h_fix
  -- `g⁻¹ ν(v')` fixes `e*_j`, so `ν(v') e*_j = g e*_j` is integral
  have v'_int : (ν v').val ∈ intGL 𝔰.BesselIndex R := by
    refine heisenbergElem_mem_intGL hT ((mulVec_mem_intVectors_iff (inv_mem g_int)).1 fun i ↦ ?_)
    rw [mulVec_mulVec, mulVec_single_one, col_apply]
    exact Set.mem_of_eq_of_mem
      (apply_eq_one_apply_of_mem_floorGroup hv' i (eStar j) (by simp [floorOf]))
      (IsIntMatrix.one i (eStar j))
  exact ⟨hν v, (heisenbergElem_mem_floorUnipotent j v).1, hν v', hv',
    by simp [integralBigCellStep, mul_assoc], v_int, v'_int, mul_mem (inv_mem g_int) v'_int⟩

/-- The pivot at floor `a` is the ratio of consecutive leading minors. The units `δ` are
indexed starting with the order-zero minor, and pivots beyond the hyperbolic pairs are set to 1. -/
def bigCellPivot (δ : Fin 𝔰.n → Aˣ) (a : ℕ) : Aˣ :=
  if ha : a < 𝔰.ϱ then δ (Fin.succ ⟨a, ha⟩) * (δ (Fin.castSucc ⟨a, ha⟩))⁻¹ else 1

/-- The two unipotent factors and the isometry remaining after the first `j` floors are cleared. -/
noncomputable def bigCellFactors [IsHermitianUnit T.splitGram] [TraceOne A]
    (γ : T.G) (δ : Fin 𝔰.n → Aˣ) (j : Fin 𝔰.n) : T.G × T.G × T.G :=
  Fin.induction (1, 1, γ) (fun l f ↦
    let q := integralBigCellStep l f.2.2 (bigCellPivot δ l)
    (q.1⁻¹ * f.1, q.2.1⁻¹ * f.2.1, q.2.2)) j

/-- If the leading minors of `γ` have inverses in the subring `R`, then the factors of an
integral isometry on the big cell are integral. At stage `j`, the remaining isometry fixes the
first `j` hyperbolic pairs and the first `j` pivots are units of `R`. -/
theorem bigCellFactors_integral_spec [IsHermitianUnit T.splitGram]
    [TraceOne A] {R : Subring A} [IsStarStable R]
    (hT : IsUnimodular R T.splitGram) (hγ : γ.val ∈ intGL 𝔰.BesselIndex R)
    (δ : Fin 𝔰.n → Aˣ) (hδ : ∀ l, leadingMinor (T.frameGram γ) l.castSucc = (δ l).val)
    (hδ_inv : ∀ l : Fin 𝔰.ϱ, ((δ l.succ)⁻¹ : Aˣ).val ∈ R) (j : Fin 𝔰.n) :
    let f := bigCellFactors γ δ j
    let p := bigCellPivot δ
    f.1 ∈ T.besselU ∧ f.2.1 ∈ T.besselU ∧ f.2.2 ∈ T.floorGroup j ∧
      γ = f.1⁻¹ * (weylElem j p * f.2.2) * f.2.1 ∧
      f.1.val ∈ intGL 𝔰.BesselIndex R ∧ f.2.1.val ∈ intGL 𝔰.BesselIndex R ∧
      f.2.2.val ∈ intGL 𝔰.BesselIndex R ∧
      ∀ a : ℕ, a < j → (p a).val ∈ R ∧ ((p a)⁻¹ : Aˣ).val ∈ R := by
  induction j using Fin.induction with
  | zero =>
    exact ⟨one_mem _, one_mem _, by simp [bigCellFactors], by simp [bigCellFactors],
      one_mem _, one_mem _, hγ, by simp⟩
  | succ j ih =>
    let p := bigCellPivot δ
    let f := bigCellFactors γ δ j.castSucc
    obtain ⟨hu, hu', hσ, h_eq, u_int, u'_int, σ_int, p_int⟩ := ih
    change γ = f.1⁻¹ * (weylElem j p * f.2.2) * f.2.1 at h_eq
    have h_prev := hδ j.castSucc
    have h_next := hδ j.succ
    rw [h_eq, leadingMinor_frameGram_besselU_mul hu hu'] at h_prev h_next
    have h_one : leadingMinor (T.frameGram (weylElem j p * f.2.2).val) j.succ.castSucc *
        ((δ j.succ)⁻¹ : Aˣ).val = 1 := by
      rw [h_next, Units.mul_inv]
    have w_int : (weylElem j p : T.G).val ∈ intGL 𝔰.BesselIndex R :=
      weylOn_mem_intGL hT (by simpa using p_int)
    let y := bigCellPivotInverse j p f.2.2 ((δ j.succ)⁻¹ : Aˣ).val
    obtain ⟨hy, h_pivot⟩ : y ∈ R ∧ f.2.2.val (eStar j) (inl j) * y = 1 :=
      bigCellPivotInverse_spec hT.isIntMatrix hσ (mul_mem w_int σ_int).isIntMatrix (hδ_inv j) h_one
    have hx : f.2.2.val (eStar j) (inl j) = (p j).val := by
      have h_mul := h_pivot
      dsimp only [y, bigCellPivotInverse] at h_mul
      rw [h_prev, ← mul_assoc] at h_mul
      rw [Units.mul_inv_eq_one] at h_mul
      change _ = (bigCellPivot δ j).val
      rw [bigCellPivot, dite_eq_left j.is_lt, Units.val_mul, Units.eq_mul_inv_iff_mul_eq]
      exact h_mul
    have x_int : (p j).val ∈ R ∧ ((p j)⁻¹ : Aˣ).val ∈ R := by
      refine ⟨hx ▸ σ_int.isIntMatrix _ _, ?_⟩
      rw [hx] at h_pivot
      rwa [Units.mul_eq_one_iff_inv_eq.mp h_pivot]
    let q := integralBigCellStep j f.2.2 (p j)
    obtain ⟨ha, ha_floor, hb, hτ, h_split, a_int, b_int, τ_int⟩ :=
      integralBigCellStep_spec hT hσ σ_int (p j) hx x_int
    change q.1⁻¹ * f.1 ∈ T.besselU ∧ q.2.1⁻¹ * f.2.1 ∈ T.besselU ∧
      q.2.2 ∈ T.floorGroup (j + 1) ∧
      γ = (q.1⁻¹ * f.1)⁻¹ * (weylElem (j + 1) p * q.2.2) * (q.2.1⁻¹ * f.2.1) ∧
      (q.1⁻¹ * f.1).val ∈ intGL 𝔰.BesselIndex R ∧
      (q.2.1⁻¹ * f.2.1).val ∈ intGL 𝔰.BesselIndex R ∧
      q.2.2.val ∈ intGL 𝔰.BesselIndex R ∧
      ∀ a : ℕ, a < j.succ → (p a).val ∈ R ∧ ((p a)⁻¹ : Aˣ).val ∈ R
    refine ⟨mul_mem (inv_mem ha) hu, mul_mem (inv_mem hb) hu', hτ, ?_,
      mul_mem (inv_mem a_int) u_int, mul_mem (inv_mem b_int) u'_int, τ_int, fun a hlt ↦ ?_⟩
    · change f.2.2 = q.1 * floorWeyl j (p j).val * q.2.2 * q.2.1⁻¹ at h_split
      have h_a : q.1 ∈ T.floorGroup j := ha_floor
      have h_w : (floorWeyl j (p j).val : T.G) ∈ T.floorGroup j := floorWeyl_mem_floorGroup
      simp only [h_eq, h_split, _root_.mul_inv_rev, inv_inv, mul_assoc, weylElem_succ]
      rw [weylElem_left_comm h_a, weylElem_left_comm h_w]
    · obtain rfl | h_ne := eq_or_ne a (j : ℕ)
      · exact x_int
      · exact p_int a (lt_of_le_of_ne (Nat.le_of_lt_succ hlt) h_ne)

/-- Package the nonzero leading minors over a field as units for the big-cell construction. -/
def bigCellMinorUnits {A : Type} [Field A] [StarRing A] {T : 𝔰.Form A} (γ : T.G)
    (h_minor : ∀ l : Fin 𝔰.n, leadingMinor (T.frameGram γ) l.castSucc ≠ 0) :
    Fin 𝔰.n → Aˣ :=
  fun l ↦ Units.mk0 _ (h_minor l)

/-- The big-cell factorization over a field when the leading minors are nonzero. -/
theorem bigCellFactors_spec {A : Type} [Field A] [StarRing A] [TraceOne A] {T : 𝔰.Form A}
    [hT : IsHermitianUnit T.splitGram] {γ : T.G}
    (h_minor : ∀ l : Fin 𝔰.n, leadingMinor (T.frameGram γ) l.castSucc ≠ 0) :
    let δ := bigCellMinorUnits γ h_minor
    let f := bigCellFactors γ δ (last 𝔰.ϱ)
    f.1 ∈ T.besselU ∧ f.2.1 ∈ T.besselU ∧ f.2.2 ∈ T.floorGroup 𝔰.ϱ ∧
      γ = f.1⁻¹ * (weylElem 𝔰.ϱ (bigCellPivot δ) * f.2.2) * f.2.1 := by
  have : IsStarStable (⊤ : Subring A) := ⟨fun _ ↦ trivial⟩
  have h_all (x : GL 𝔰.BesselIndex A) : x ∈ intGL 𝔰.BesselIndex (⊤ : Subring A) :=
    mem_intGL.2 ⟨fun _ _ ↦ trivial, fun _ _ ↦ trivial⟩
  have h_unimodular : IsUnimodular (⊤ : Subring A) T.splitGram :=
    ⟨hT.conjTranspose_eq, hT.isUnit.unit, h_all _, hT.isUnit.unit_spec⟩
  obtain ⟨hu, hu', hσ, h_eq, -⟩ :=
    bigCellFactors_integral_spec h_unimodular (h_all γ.val) (bigCellMinorUnits γ h_minor)
      (fun _ ↦ rfl) (fun _ ↦ trivial) (last 𝔰.ϱ)
  exact ⟨hu, hu', hσ, h_eq⟩

/-- Let `y`, `y'` be in the unipotent group `𝖴`, let `σ`, `τ` fix all hyperbolic pairs, and let
`w_p σ y' = y w_q τ`, where `w_p` sends `e_a` to `p a • e*_a`. Comparing the columns at `e_b` of
both sides gives that `y` fixes `e*_b` and that `p b = q b`, for `b < ϱ`. -/
lemma big_cell_column_eq {τ y y' : T.G} (hσ : σ ∈ floorGroup 𝔰.ϱ) (hτ : τ ∈ floorGroup 𝔰.ϱ)
    (hy : y ∈ T.besselU) (hy' : y' ∈ T.besselU)
    (h_eq : weylElem 𝔰.ϱ p * (σ * y') = y * (weylElem 𝔰.ϱ q * τ)) (b : Fin 𝔰.ϱ) :
    (∀ i : 𝔰.BesselIndex, y.val i (eStar b) = if i = eStar b then 1 else 0) ∧ p b = q b := by
  -- Apply both sides to `e_b`. The left side lies in the span of the `e*_a` with `a ≤ b` and has
  -- `p b` at `e*_b`; the right side `q b • y e*_b` has `0` at `e*_a` for `a < b`, `q b` at `e*_b`.
  let z : 𝔰.BesselIndex → A :=
    Sum.elim 0 (Sum.elim 0 fun a : Fin 𝔰.ϱ ↦ p a * y'.val (inl a) (inl b))
  have h_entry (i : 𝔰.BesselIndex) : y.val i (eStar b) * q b = z i := by
    trans (weylElem 𝔰.ϱ p * σ * y').val i (inl b)
    · rw [mul_assoc (weylElem 𝔰.ϱ p), h_eq, Subgroup.coe_mul, Units.val_mul, coe_weylElem_mul hτ]
      simp [mul_apply, diagonal]
    · rw [Subgroup.coe_mul, Units.val_mul, coe_weylElem_mul hσ]
      rcases i with a | m | a <;> simp [z, mul_apply, diagonal, apply_inr_of_mem_besselU hy']
  have h_pq : p b = q b := by
    simpa [z, mem_besselU.1 hy _ _ le_rfl, mem_besselU.1 hy' (inl b) (inl b) le_rfl,
      Units.ext_iff, eq_comm] using h_entry (eStar b)
  refine ⟨fun i ↦ ?_, h_pq⟩
  obtain a | m | a := i
  · simpa [z] using h_entry (inl a)
  · simpa [z] using h_entry (inr (inl m))
  obtain h_le | h_lt := le_or_gt a b
  · simp [mem_besselU.1 hy (eStar a) (eStar b) (Nat.sub_le_sub_left h_le _), one_apply]
  · simpa [z, mem_besselU.1 hy' (inl a) (inl b) h_lt.le, one_apply, h_lt.ne']
      using h_entry (eStar a)

/-- The factors of the normal form on the big cell are unique: if `u⁻¹ w_p σ u' = v⁻¹ w_q τ v'` with
`u`, `u'`, `v`, `v'` in the unipotent group `𝖴` and `σ`, `τ` fixing all hyperbolic pairs (`w_p`
exchanges `e_a` and `e*_a` up to the scalars `p a`), then `p` and `q` agree below `ϱ`, `σ = τ`,
`u = v` and `u' = v'`. -/
theorem big_cell_factors_unique {τ : T.G} (hσ : σ ∈ floorGroup 𝔰.ϱ) (hτ : τ ∈ floorGroup 𝔰.ϱ)
    {u u' v v' : T.G} (hu : u ∈ T.besselU) (hu' : u' ∈ T.besselU) (hv : v ∈ T.besselU)
    (hv' : v' ∈ T.besselU)
    (h_eq : u⁻¹ * (weylElem 𝔰.ϱ p * σ) * u' = v⁻¹ * (weylElem 𝔰.ϱ q * τ) * v') :
    (∀ a : Fin 𝔰.ϱ, p a = q a) ∧ σ = τ ∧ u = v ∧ u' = v' := by
  -- Put `y = u v⁻¹` and `y' = u' v'⁻¹`; then `w_p σ y' = y w_q τ`.
  obtain ⟨y, rfl⟩ : ∃ y : T.G, y * v = u := mul_right_surjective v u
  obtain ⟨y', rfl⟩ : ∃ y' : T.G, y' * v' = u' := mul_right_surjective v' u'
  simp only [mul_mem_cancel_right hv, mul_mem_cancel_right hv'] at hu hu'
  replace h_eq : weylElem 𝔰.ϱ p * (σ * y') = y * (weylElem 𝔰.ϱ q * τ) :=
    mul_right_cancel (b := v') (by simpa [inv_mul_eq_iff_eq_mul, mul_assoc] using h_eq)
  -- the columns at the `e_b` give `y e*_b = e*_b` and `p b = q b`
  have h_col (b : Fin 𝔰.ϱ) :
      (∀ i : 𝔰.BesselIndex, y.val i (eStar b) = if i = eStar b then 1 else 0) ∧ p b = q b :=
    big_cell_column_eq hσ hτ hu hu' h_eq b
  -- `y` fixes every `e*_b`, the columns of `B`, so `y = 1`
  let B : Matrix 𝔰.BesselIndex (Fin 𝔰.ϱ) A := fromRows 0 (fromRows 0 1)
  have h_fix : (y : Matrix 𝔰.BesselIndex 𝔰.BesselIndex A) * B = B := by
    ext i b
    rcases i with a | m | a <;> simp [B, mul_apply, one_apply, h_col]
  obtain rfl : y = 1 := eq_one_of_mem_besselU_of_fix hu h_fix rfl
  -- then `w_p = w_q`, and `y' = σ⁻¹ τ` is unipotent and fixes the hyperbolic planes, so `y' = 1`
  have h_weyl : (weylElem 𝔰.ϱ p : T.G) = weylElem 𝔰.ϱ q :=
    weylElem_congr fun a ha ↦ (h_col ⟨a, ha⟩).2
  have h_rest : y' = σ⁻¹ * τ := by simpa [h_weyl, eq_inv_mul_iff_mul_eq] using h_eq
  have h_floor : y' ∈ T.floorGroup 𝔰.ϱ := Set.mem_of_eq_of_mem h_rest (mul_mem (inv_mem hσ) hτ)
  obtain rfl : y' = 1 := eq_one_of_mem_floorGroup_inf (l := 𝔰.ϱ)
    (Subgroup.mem_inf.2 ⟨h_floor, (unipotentBelow_eq_besselU le_rfl).ge hu'⟩) (.inl le_rfl)
  exact ⟨fun a ↦ (h_col a).2, inv_mul_eq_one.1 h_rest.symm, one_mul v, one_mul v'⟩

/-- If `σ` fixes all hyperbolic pairs and `v₁ w_p σ v₂⁻¹ = w₁ w_q σ w₂⁻¹` with `v = (v₁, v₂)`,
`w = (w₁, w₂)` in `𝖴 × 𝖴`, then `v = w` and `p`, `q` agree below `ϱ`. So `(v, w_p)` can be
recovered from the element `v₁ w_p σ v₂⁻¹`. Here `𝖴` = `besselU` is the unipotent group and
`w_p` exchanges `e_a` and `e*_a` up to the scalars `p a`. -/
theorem big_cell_unique (hσ : σ ∈ floorGroup 𝔰.ϱ) {v w : T.besselU × T.besselU}
    (h_eq : (v.1 : T.G) * (weylElem 𝔰.ϱ p * σ) * (v.2 : T.G)⁻¹ =
      (w.1 : T.G) * (weylElem 𝔰.ϱ q * σ) * (w.2 : T.G)⁻¹) :
    (∀ a : Fin 𝔰.ϱ, p a = q a) ∧ v = w := by
  obtain ⟨h_pq, -, h_left, h_right⟩ := big_cell_factors_unique hσ hσ (inv_mem v.1.prop)
    (inv_mem v.2.prop) (inv_mem w.1.prop) (inv_mem w.2.prop) (by simpa only [inv_inv] using h_eq)
  exact ⟨h_pq, Prod.ext (by simpa using h_left) (by simpa using h_right)⟩

/-- Let `T.splitGram` be unimodular over `R`, and let `w_p = weylElem ϱ p` send e_a ↦ p_a e*_a and
e*_a ↦ e_a/p̄_a for a < ϱ, fixing the other basis vectors. If `u⁻¹ w_p σ u'` lies in `GL(R)`, where
`u`, `u'` are in the unipotent group `𝖴` and `σ` fixes all hyperbolic pairs, and the inverses of
`p a`, `a < ϱ`, lie in `R`, then `u`, `σ` and `u'` lie in `GL(R)`. -/
theorem big_cell_factors_mem_intGL [IsHermitianUnit T.splitGram]
    [TraceOne A] {R : Subring A} [IsStarStable R]
    (hT : IsUnimodular R T.splitGram) {u u' : T.G} (hu : u ∈ T.besselU) (hu' : u' ∈ T.besselU)
    (hσ : σ ∈ floorGroup 𝔰.ϱ) (hp : ∀ a : Fin 𝔰.ϱ, ((p a)⁻¹ : Aˣ).val ∈ R)
    (h_int : (u⁻¹ * (weylElem 𝔰.ϱ p * σ) * u').val ∈ intGL 𝔰.BesselIndex R) :
    u.val ∈ intGL 𝔰.BesselIndex R ∧ σ.val ∈ intGL 𝔰.BesselIndex R ∧
      u'.val ∈ intGL 𝔰.BesselIndex R := by
  -- The minors are the products of the first entries of `p`; so there is an integral normal form,
  -- and it is the given one.
  let γ := u⁻¹ * (weylElem 𝔰.ϱ p * σ) * u'
  let δ : Fin 𝔰.n → Aˣ := Fin.cases 1 fun l ↦ ∏ a : Fin (l + 1), p a
  have hδ (l : Fin 𝔰.n) : leadingMinor (T.frameGram γ.val) l.castSucc = (δ l).val := by
    refine Fin.cases (motive := fun l ↦ leadingMinor (T.frameGram γ.val) l.castSucc = (δ l).val)
      ?_ (fun a ↦ ?_) l
    · change leadingMinor (T.frameGram γ.val) 0 = 1
      simp [leadingMinor]
    · dsimp only [γ]
      rw [leadingMinor_frameGram_besselU_mul hu hu', leadingMinor_weylElem_mul hσ]
      simp [δ]
  have hδ_inv (l : Fin 𝔰.ϱ) : ((δ l.succ)⁻¹ : Aˣ).val ∈ R := by
    change (((∏ a : Fin (l + 1), p a)⁻¹ : Aˣ).val) ∈ R
    rw [← Finset.prod_inv_distrib, Units.coe_prod]
    exact prod_mem fun a _ ↦ hp (a.castLE l.is_lt)
  obtain ⟨hv, hv', hτ, h_eq, v_int, v'_int, τ_int, -⟩ :=
    bigCellFactors_integral_spec hT h_int δ hδ hδ_inv (last 𝔰.ϱ)
  obtain ⟨-, hσ_eq, hu_eq, hu'_eq⟩ := big_cell_factors_unique hσ hτ hu hu' hv hv' h_eq
  exact ⟨hu_eq.symm ▸ v_int, hσ_eq.symm ▸ τ_int, hu'_eq.symm ▸ v'_int⟩

end PoincareMap.Filling
