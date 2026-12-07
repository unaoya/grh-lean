module

public import NumberTheory.NumberFields.Adelic.SemilocalAnalysis.SemilocalProducts
public import AutomorphicTheory.AutomorphicForm.Adelic.AutomorphicForms.UnipotentRadical
public import AutomorphicTheory.Weil.Construction.AdelicRepresentation
public import NumberTheory.NumberFields.Adelic.AdelicMatrixSpaces.MatrixConstructions
public import Representations.UnitaryGroups.Adelic.Reduction.FirstMinimumBounds
public import Representations.UnitaryGroups.Adelic.Reduction.LatticeTransference

/-!
# Cusp frames from short vectors

A cusp frame consists of isotropic columns and orthogonal columns with bounded lengths. A short
first minimum supplies such a frame from a sorted Minkowski basis.

## Relation to the literature

Source: undetermined.
-/

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields SchurModule ThetaFunction UnitaryGroups Weil

namespace UnitaryGroups.Space
end UnitaryGroups.Space
namespace UnitaryGroups.Space.CuspFrame
end UnitaryGroups.Space.CuspFrame
namespace UnitaryGroups.Space.IsForm
end UnitaryGroups.Space.IsForm
namespace UnitaryGroups.Space.IsCuspidal
end UnitaryGroups.Space.IsCuspidal

@[expose] public section


namespace AutomorphicForm

open NumberField MeasureTheory Matrix Norms.L2Operator Finset Fintype Submodule G

open AutomorphicForm.Reduction (IsIntBounded radicalElem exists_radicalElem_mul_eq)

/-- The constant `κ = 8 f n · rd + 48 n⁶ f² N + 1` in the bound
`UnitaryGroups.Space.IsForm.norm_le_of_firstMinimum_lt`, where `f` is the number of infinite places, `rd` the
root discriminant of `E`, and `N` a natural number (in the bound, a nonzero natural number in the
different of `E`). -/
noncomputable def cuspConst (E n : Type) [Field E] [CMType E] [Fintype n] (N : ℕ) : ℝ :=
  8 * (Core.numInfPlaces E * Fintype.card n) * rootDiscr E +
    (48 * Fintype.card n ^ 6 * Core.numInfPlaces E ^ 2 * N + 1)

lemma one_le_cuspConst (E n : Type) [Field E] [CMType E] [Fintype n] (N : ℕ) :
    1 ≤ cuspConst E n N := by
  rw [cuspConst, rootDiscr_def, ← add_assoc]
  bound

variable {E n : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n] {s : n → ℤˣ}
  {V : Space E n s} {F : G E s → ℂ} {B : ℕ} {e : GInf E s → ℂ}

lemma Reduction.IsIntBounded.mono {r t : ℝ} {a : Matrix n n (𝔸 E)} (ha : IsIntBounded r a)
    (h_le : r ≤ t) : IsIntBounded t a :=
  ⟨ha.1, fun w ↦ (ha.2 w).trans h_le⟩

end AutomorphicForm
namespace UnitaryGroups.Space
open AutomorphicForm
open NumberField MeasureTheory Matrix Norms.L2Operator Finset Fintype Submodule G
open AutomorphicForm.Reduction (IsIntBounded radicalElem exists_radicalElem_mul_eq)
variable {E n : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n] {s : n → ℤˣ}
  {V : Space E n s} {F : G E s → ℂ} {B : ℕ} {e : GInf E s → ℂ}

/-- The rational matrix `X` in the adelic coordinates `x⁻¹ X` given by the point `x` of `W`, in
which the form of `W` is `stdForm E s`. -/
noncomputable def adelicCoords (W : Space E n s) (X : Matrix n n E) : Matrix n n (𝔸 E) :=
  W.x⁻¹.val * X.map toAdele

/-- The adelic unipotent radical `N_A` of the span `A` of the columns of the rational matrix `X`,
used for isotropic `A`. For `W = V.move g` it is `g⁻¹ N_A g`. -/
noncomputable abbrev radical (W : Space E n s) (X : Matrix n n E) : Subgroup (G E s) :=
  unipotentRadical s (W.adelicCoords X)

/-- The radical `N_A` of the span `A` of the columns of `X` lies in `(Γ ∩ N_A) Z_δ J`, where `Γ` is
the group of rational points of `W` and `Z_δ` is the real ball of radius `δ` about `1`.
For `W = V.move g` it reads `N_A g ⊆ (Γ ∩ N_A) g Z_δ J`, with `Γ` and `N_A` those of `V`. -/
def RadicalCovered (W : Space E n s) (X : Matrix n n E) (δ : ℝ) (J : Subgroup (Gf E n)) : Prop :=
  ∀ u ∈ W.radical X, ∃ γ ∈ W.Γ ⊓ W.radical X, dist (γ * u).1 1 ≤ δ ∧ (γ * u).2 ∈ J

/-- A cusp of size `δ`: a non-zero rational isotropic subspace `A` such that `A` and `A^⊥` are
spanned by the columns of `X = isotropicCols` and of `Y = perpCols`, lattice vectors of lengths at
most `lengthX`, `lengthY` (`W.latticeBall l`: vectors of `W.baseLattice` whose `W.archCoords` have
norm at most `l`) with `lengthX * lengthY ≤ δ`. -/
structure CuspFrame (W : Space E n s) (δ : ℝ) where
  /-- A matrix whose columns span `A`. -/
  isotropicCols : Matrix n n E
  /-- A matrix whose columns span `A^⊥`. -/
  perpCols : Matrix n n E
  /-- The bound for the lengths of the columns of `isotropicCols`. -/
  lengthX : ℝ
  /-- The bound for the lengths of the columns of `perpCols`. -/
  lengthY : ℝ
  /-- `A` is not zero. -/
  ne_zero : isotropicCols ≠ 0
  /-- `A` is isotropic. -/
  isotropic : isotropicColsᴴ * (W.J * isotropicCols) = 0
  /-- The columns of `perpCols` lie in `A^⊥`. -/
  orthogonal : isotropicColsᴴ * (W.J * perpCols) = 0
  /-- The columns of `perpCols` span `A^⊥`: a vector `v` orthogonal to `A` equals
  `perpCols *ᵥ e *ᵥ v`. -/
  spans : ∃ e b : Matrix n n E, perpCols * e + b * (isotropicColsᴴ * W.J) = 1
  /-- The columns of `isotropicCols` are lattice vectors of length at most `lengthX`. -/
  col_isotropicCols_mem (j : n) : isotropicCols.col j ∈ W.latticeBall lengthX
  /-- The columns of `perpCols` are lattice vectors of length at most `lengthY`. -/
  col_perpCols_mem (j : n) : perpCols.col j ∈ W.latticeBall lengthY
  /-- The vectors that span `A` have the smaller bound. -/
  lengthX_le : lengthX ≤ lengthY
  /-- The product of the two bounds is at most `δ`. -/
  length_mul_le : lengthX * lengthY ≤ δ

variable {W : Space E n s} {X Y : Matrix n n E}

/-- The standard pairing of the adelic coordinates of `X` and `Y` is their pairing `Xᴴ J Y` for the
form `J` of `W`. -/
private lemma adelicCoords_gram (W : Space E n s) (X Y : Matrix n n E) :
    (W.adelicCoords X)ᴴ * (stdForm E s * W.adelicCoords Y) = (Xᴴ * (W.J * Y)).map toAdele := by
  simp [adelicCoords, W.map_J, mul_assoc]

lemma adelicCoords_gram_eq_zero (h_gram : Xᴴ * (W.J * Y) = 0) :
    (W.adelicCoords X)ᴴ * (stdForm E s * W.adelicCoords Y) = 0 := by
  rw [adelicCoords_gram, h_gram, Matrix.map_zero _ (map_zero _)]

private lemma adelicCoords_injective (W : Space E n s) : Function.Injective W.adelicCoords :=
  fun _ _ h_eq ↦ map_injective (toAdele (E := E)).injective (W.x⁻¹.isUnit.mul_left_cancel h_eq)

lemma adelicCoords_evalInf_ne_zero (hX : X ≠ 0) (w : InfinitePlace E) :
    (W.adelicCoords X).map (evalInf w) ≠ 0 := fun h_zero ↦
  hX (ext_col fun j ↦ W.eq_zero_of_vecAtPoint_fst_eq_zero (w := w)
    (funext fun i ↦ congrFun₂ h_zero i j))

/-- If the columns of `X` are lattice vectors of length at most `l`, the adelic coordinates of `X`
are integral at the finite places and of operator norm at most `n² l` at the infinite ones. -/
lemma isIntBounded_adelicCoords {l : ℝ} (hX : ∀ j : n, X.col j ∈ W.latticeBall l) :
    IsIntBounded (Fintype.card n * Fintype.card n * l) (W.adelicCoords X) :=
  ⟨fun i j ↦ (hX j).1 i, fun w ↦ l2_opNorm_le_of_apply fun i j ↦
    (PiLp.norm_apply_le (W.archCoords (X.col j)) (w, i)).trans (hX j).2⟩

/-- Moving the point of `V` by `g` conjugates the embedding of the rational points by `g`. -/
lemma ratEmbed_move (V : Space E n s) (g : G E s) (γ : U V.J) :
    (V.move g).ratEmbed γ = g⁻¹ * V.ratEmbed γ * g := by
  apply ext_adeleMatrix
  rw [adeleMatrix_mul, adeleMatrix_mul, V.adeleMatrix_ratEmbed γ, (V.move g).adeleMatrix_ratEmbed γ]
  simp [move, mul_assoc, adeleMatrix]

/-- If a rational point `ν` of `U(J)` embeds into the adelic radical of the span `A` of the columns
of `X`, it fixes `A` and `A^⊥ / A` pointwise over `E`. -/
lemma mem_dilationGroup_of_ratEmbed_mem_radical {ν : U W.J} (hν : W.ratEmbed ν ∈ W.radical X) :
    (ν, 1) ∈ dilationGroup (m := n) X := by
  obtain ⟨h_fixes, h_trivial⟩ := mem_unipotentRadical_iff.1 hν
  have h_act (v : Matrix n n E) :
      (W.ratEmbed ν).adeleMatrix * W.adelicCoords v = W.adelicCoords ((ν : Matrix n n E) * v) := by
    simp [adelicCoords, adeleMatrix_ratEmbed, mul_assoc]
  refine mk_one_mem_dilationGroup_iff.2 ⟨W.adelicCoords_injective ?_, fun v w hv hw ↦ ?_⟩
  · rw [← h_act, h_fixes]
  · refine map_injective (toAdele (E := E)).injective ?_
    change (wᴴ * (W.J * (ν * v))).map toAdele = (wᴴ * (W.J * v)).map toAdele
    rw [← adelicCoords_gram, ← adelicCoords_gram, ← h_act]
    exact h_trivial _ _ (adelicCoords_gram_eq_zero hv) (adelicCoords_gram_eq_zero hw)

end UnitaryGroups.Space
namespace AutomorphicForm
open NumberField MeasureTheory Matrix Norms.L2Operator Finset Fintype Submodule G
open AutomorphicForm.Reduction (IsIntBounded radicalElem exists_radicalElem_mul_eq)
variable {E n : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n] {s : n → ℤˣ}
  {V : Space E n s} {F : G E s → ℂ} {B : ℕ} {e : GInf E s → ℂ}

/-- Pairing from both ends: if the square of a product of `k` real numbers is below `c ^ k` with
`0 ≤ c`, then at some pair of opposite indices `i`, `i.rev` with `m i ≤ m i.rev`, the two
numbers have a product below `c`. -/
private lemma exists_le_rev_and_mul_rev_lt {k : ℕ} {m : Fin k → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (h_prod : (∏ i : Fin k, m i) ^ 2 < c ^ k) :
    ∃ i : Fin k, m i ≤ m i.rev ∧ m i * m i.rev < c := by
  obtain ⟨i, hi⟩ : ∃ i : Fin k, m i * m i.rev < c := by
    by_contra! h_ge
    refine h_prod.not_ge ?_
    calc c ^ k = ∏ _ : Fin k, c := (Fin.prod_const _ c).symm
      _ ≤ ∏ i : Fin k, m i * m i.rev := by
          gcongr with i
          exact h_ge i
      _ = (∏ i : Fin k, m i) ^ 2 := by rw [prod_mul_distrib, Fin.rev_bijective.prod_comp, sq]
  rcases le_total (m i) (m i.rev) with h_le | h_le
  · exact ⟨i, h_le, hi⟩
  · exact ⟨i.rev, by rwa [Fin.rev_rev], by rwa [Fin.rev_rev, mul_comm]⟩

/-- The square matrix whose rows, numbered by `e`, are the independent vectors `y 0, …, y j`, the
last one repeated, has rank `j + 1`. -/
private lemma rank_of_apply_min {K ι : Type*} [Field K] [Fintype ι] {k : ℕ} (e : ι ≃ Fin k)
    {y : Fin k → ι → K} (hy : LinearIndependent K y) (j : Fin k) :
    (of fun a : ι ↦ y (min (e a) j)).rank = j + 1 := by
  have h_rows : Set.range (of fun a : ι ↦ y (min (e a) j)).row = y '' Set.Iic j := by
    refine Set.Subset.antisymm (Set.range_subset_iff.2 fun a ↦ ?_) (Set.image_subset_iff.2 ?_)
    · exact ⟨min (e a) j, min_le_right (e a) j, rfl⟩
    · exact fun l hl ↦ ⟨e.symm l, funext fun i ↦ by simp [min_eq_left (Set.mem_Iic.1 hl)]⟩
  rw [rank_eq_finrank_span_row, h_rows, Set.image_eq_range,
    finrank_span_eq_card (b := fun l : Set.Iic j ↦ y l) (hy.comp _ Subtype.val_injective)]
  simp

open UnitaryGroups.Space in
/-- Minkowski's basis of a space of rank `k`. Let `1 ≤ κ` and `8 f k · rd ≤ κ`, where `f` is the
number of infinite places and `rd` is the root discriminant of `E`. The lattice of `W` contains a
basis, ordered by length, whose lengths have product at most `κ ^ k`. -/
private lemma _root_.UnitaryGroups.Space.exists_basis_prod_norm_le (W : Space E n s) {k : ℕ} (hk : Fintype.card n = k) {κ : ℝ}
    (hκ : 1 ≤ κ) (h_discr : 8 * (Core.numInfPlaces E * Fintype.card n) * rootDiscr E ≤ κ) :
    ∃ y : Fin k → n → E,
      LinearIndependent E y ∧
      (∀ j : Fin k, y j ∈ W.baseLattice) ∧
      (Monotone fun j : Fin k ↦ ‖W.archCoords (y j)‖) ∧
      ∏ j : Fin k, ‖W.archCoords (y j)‖ ≤ κ ^ k := by
  subst hk
  -- The lattice and the lengths of `W` are by definition those of the frame `W.x`.
  obtain ⟨y, hy_indep, hy_mem, hy_mono, h_prod⟩ := Core.minkowski_second_theorem W.x
  refine ⟨y, hy_indep, hy_mem, hy_mono,
    le_of_pow_le_pow_left₀ (n := 2 * Core.numInfPlaces E) (by positivity) (by positivity) ?_⟩
  have discr_pos : 0 < rootDiscr E := rootDiscr_pos E
  -- The frame of a space has adelic determinant of absolute value `1`.
  calc (∏ j : Fin (card n), ‖W.archCoords (y j)‖) ^ (2 * Core.numInfPlaces E)
      ≤ (2 * (Core.numInfPlaces E * card n) * rootDiscr E) ^ (Core.numInfPlaces E * card n) := by
        rwa [ideleAbs_det_x, one_mul, prod_pow] at h_prod
    _ ≤ κ ^ (Core.numInfPlaces E * card n) := pow_le_pow_left₀ (by positivity) (by linarith) _
    _ ≤ κ ^ (card n * (2 * Core.numInfPlaces E)) := pow_le_pow_right₀ hκ (by nlinarith)
    _ = (κ ^ card n) ^ (2 * Core.numInfPlaces E) := pow_mul ..

open UnitaryGroups.Space in
/-- If lattice vectors `y j` of length at most `r` span `E ^ n`, the length of every nonzero lattice
vector times `r` is at least `1`. -/
private lemma _root_.UnitaryGroups.Space.one_le_norm_mul_of_span_eq_top (W : Space E n s) {ξ : n → E} (hξ : ξ ∈ W.baseLattice)
    (hξ_ne : ξ ≠ 0) {ι : Type*} {y : ι → n → E} (h_span : span E (Set.range y) = ⊤)
    (hy_mem : ∀ j : ι, y j ∈ W.baseLattice) {r : ℝ} (hy_le : ∀ j : ι, ‖W.archCoords (y j)‖ ≤ r) :
    1 ≤ ‖W.archCoords ξ‖ * r := by
  -- Otherwise `ξ` is orthogonal to every `y j`, and the form is nondegenerate.
  by_contra! h_lt
  have h_orth : dotProductBilin E E (star ξ) ∘ₗ W.J.mulVecLin = 0 :=
    LinearMap.ext_on_range h_span fun j ↦ form_eq_zero_of_norm_mul_lt_one hξ (hy_mem j)
      (h_lt.trans_le' (mul_le_mul_of_nonneg_left (hy_le j) (norm_nonneg _)))
  refine hξ_ne (star_eq_zero.1 (dotProduct_eq_zero _ fun v ↦ ?_))
  obtain ⟨u, rfl⟩ : ∃ u : n → E, W.J *ᵥ u = v := mulVec_surjective_iff_isUnit.2 W.isUnit_J v
  exact LinearMap.congr_fun h_orth u

open UnitaryGroups.Space in
/-- A short lattice vector gives a cusp. Let `W` be a space over the CM field `E` in dimension `n`.
Let `1 ≤ κ`, `0 ≤ θ * κ ≤ 1` and `8 f n · rd ≤ κ`, where `f` is the number of infinite places and
`rd` is the root discriminant of `E`. If the first minimum of `W` (cut off at `1`) is below `θ ^ n`,
there is a cusp of size `θ * κ` (`UnitaryGroups.Space.CuspFrame`): a nonzero rational isotropic subspace `A`,
with `A` spanned by lattice vectors of length at most `x` and `A^⊥` spanned by lattice vectors of
length at most `y`, where `x * y ≤ θ * κ`. -/
lemma _root_.UnitaryGroups.Space.nonempty_cuspFrame (W : Space E n s) {θ κ : ℝ}
    (h_short : W.firstMinimum < θ ^ Fintype.card n) (hκ : 1 ≤ κ) (hθκ_nonneg : 0 ≤ θ * κ)
    (hθκ_le : θ * κ ≤ 1) (h_discr : 8 * (Core.numInfPlaces E * card n) * rootDiscr E ≤ κ) :
    Nonempty (W.CuspFrame (θ * κ)) := by
  -- Take a short vector `ξ` and a Minkowski basis `y` of lengths `α 0 ≤ … ≤ α k`, `k + 1 = #n`.
  -- As `‖ξ‖ * α k ≥ 1`, the other lengths have a small product; pair them from both ends.
  obtain ⟨ξ, hξ, hξ_ne, hξ_short⟩ : ∃ ξ ∈ W.baseLattice, ξ ≠ 0 ∧ ‖W.archCoords ξ‖ < θ ^ card n := by
    by_contra! h_long
    exact h_short.not_ge
      (W.le_firstMinimum_iff.2 ⟨pow_le_one₀ (by nlinarith) (by nlinarith), h_long⟩)
  have hn : Nonempty n := (Function.ne_iff.mp hξ_ne).nonempty
  obtain ⟨k, hk⟩ : ∃ k : ℕ, card n = k + 1 := Nat.exists_eq_succ_of_ne_zero card_ne_zero
  obtain ⟨y, hy_indep, hy_mem, α_mono, α_prod⟩ : ∃ y : Fin (k + 1) → n → E,
      LinearIndependent E y ∧ (∀ j : Fin (k + 1), y j ∈ W.baseLattice) ∧
      (Monotone fun j : Fin (k + 1) ↦ ‖W.archCoords (y j)‖) ∧
      ∏ j : Fin (k + 1), ‖W.archCoords (y j)‖ ≤ κ ^ (k + 1) :=
    W.exists_basis_prod_norm_le hk hκ h_discr
  set α : Fin (k + 1) → ℝ := fun j ↦ ‖W.archCoords (y j)‖
  have h_last : 1 ≤ ‖W.archCoords ξ‖ * α (Fin.last k) :=
    W.one_le_norm_mul_of_span_eq_top hξ hξ_ne
      (hy_indep.span_eq_top_of_card_eq_finrank' (by simp [hk])) hy_mem fun j ↦ α_mono j.le_last
  have h_prod : ∏ j : Fin k, α j.castSucc < (θ * κ) ^ (k + 1) :=
    calc _ ≤ (∏ j : Fin k, α j.castSucc) * (‖W.archCoords ξ‖ * α (Fin.last k)) :=
          le_mul_of_one_le_right (by positivity) h_last
      _ = ‖W.archCoords ξ‖ * ∏ j : Fin (k + 1), α j := by rw [Fin.prod_univ_castSucc, mul_left_comm]
      _ ≤ ‖W.archCoords ξ‖ * κ ^ (k + 1) := by gcongr
      _ < θ ^ card n * κ ^ (k + 1) := by gcongr
      _ = (θ * κ) ^ (k + 1) := by rw [hk, mul_pow]
  obtain ⟨i, hi_le, hi_lt⟩ :
      ∃ i : Fin k, α i.castSucc ≤ α i.rev.castSucc ∧ α i.castSucc * α i.rev.castSucc < θ * κ :=
    exists_le_rev_and_mul_rev_lt (m := fun j ↦ α j.castSucc) hθκ_nonneg <|
      calc (∏ j : Fin k, α j.castSucc) ^ 2 < ((θ * κ) ^ (k + 1)) ^ 2 := by gcongr
        _ = (θ * κ) ^ ((k + 1) * 2) := (pow_mul ..).symm
        _ ≤ (θ * κ) ^ k := pow_le_pow_of_le_one hθκ_nonneg hθκ_le (by omega)
  -- The columns of `X j` are `y 0, …, y j`, the last one repeated.
  let e : n ≃ Fin (k + 1) := equivFinOfCardEq hk
  let X (j : Fin k) : Matrix n n E := (of fun a : n ↦ y (min (e a) j.castSucc))ᵀ
  have h_col (j : Fin k) (a : n) : (X j).col a ∈ W.latticeBall (α j.castSucc) :=
    ⟨hy_mem _, α_mono (min_le_right ..)⟩
  -- Lattice vectors whose lengths have product below `1` are orthogonal.
  have h_orth (j : Fin k) (hj : α j.castSucc ≤ α i.rev.castSucc) : (X i)ᴴ * (W.J * X j) = 0 := by
    refine funext₂ fun a b ↦ form_eq_zero_of_norm_mul_lt_one (h_col i a).1 (h_col j b).1 ?_
    calc _ ≤ α i.castSucc * α i.rev.castSucc :=
          mul_le_mul (h_col i a).2 ((h_col j b).2.trans hj) (norm_nonneg _) (norm_nonneg _)
      _ < 1 := hi_lt.trans_le hθκ_le
  -- The `k - i` independent columns of `X i.rev` lie in the orthogonal of the `i + 1` independent
  -- columns of `X i`, which has dimension `k - i`; so they span it.
  have h_range : (X i.rev).mulVecLin.range = ((X i)ᴴ * W.J).mulVecLin.ker := by
    refine eq_of_le_of_finrank_le (by simp [h_orth i.rev le_rfl, IsConcreteLE.le_iff, mul_assoc]) ?_
    have star_indep : LinearIndependent E fun j : Fin (k + 1) ↦ star (y j) :=
      hy_indep.map_of_injective_injective star (starAddEquiv : (n → E) ≃+ (n → E)).toAddMonoidHom
        (by simp) (by simp) (by simp)
    have rank_left : ((X i)ᴴ * W.J).rank = i + 1 :=
      (rank_mul_eq_left_of_isUnit_det _ _ ((isUnit_iff_isUnit_det _).1 W.isUnit_J)).trans
        (rank_of_apply_min e star_indep i.castSucc)
    have rank_right : (X i.rev).rank = i.rev + 1 :=
      (rank_transpose _).trans (rank_of_apply_min e hy_indep i.rev.castSucc)
    rw [← card_sub_rank_eq_finrank_ker, rank_left, ← rank, rank_right, hk, Fin.val_rev]
    omega
  exact ⟨{
    isotropicCols := X i, perpCols := X i.rev, lengthX := α i.castSucc, lengthY := α i.rev.castSucc
    ne_zero := fun h_zero ↦ hy_indep.ne_zero _ (funext fun a ↦ congrFun₂ h_zero a hn.some)
    isotropic := h_orth i hi_le, orthogonal := h_orth i.rev le_rfl
    spans := exists_mul_add_mul_eq_one h_range.ge
    col_isotropicCols_mem := h_col i, col_perpCols_mem := h_col i.rev
    lengthX_le := hi_le, length_mul_le := hi_lt.le }⟩

end AutomorphicForm
