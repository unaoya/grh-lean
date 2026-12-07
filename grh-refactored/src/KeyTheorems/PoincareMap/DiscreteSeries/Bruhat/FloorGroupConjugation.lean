module

public import KeyTheorems.PoincareMap.DiscreteSeries.Bruhat.FloorGroups

/-!
# Conjugation and projections for the floor groups

The floor fixers normalise the successive unipotent subgroups. Their matrix blocks describe
the induced maps on floor coordinates and the action on the frame Gram matrix.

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

/-! ### Conjugation and projections -/

/-- The fixer `H_l` of the floors below `l` normalises the unitriangular group `𝒩_{<l}` of these
floors. -/
lemma conj_mem_unipotentBelow (hσ : σ ∈ floorGroup l) (hg : g ∈ unipotentBelow l) :
    σ * g * σ⁻¹ ∈ unipotentBelow l :=
  -- `σ⁻¹` is block triangular for the levels that define `unipotentBelow l`.
  have h_tri :
      σ⁻¹.val.val.BlockTriangular fun i : 𝔰.BesselIndex ↦ if floorOf i < l then level i else 𝔰.ϱ :=
    fun _ ↦ by grind [inv_mem hσ, one_apply_ne]
  conj_mem_unitriangular (d := σ⁻¹.val) h_tri hg

/-- The fixer `H_{l+1}` of the floors up to `l` normalises the step `𝒩_l = H_l ∩ 𝒩_{<l+1}`. -/
lemma conj_mem_floorUnipotent (hg : g ∈ floorUnipotent l) (σ : T.G)
    (hσ : σ ∈ floorGroup (l + 1)) : σ * g * σ⁻¹ ∈ floorUnipotent l := by
  obtain ⟨hg_floor, hg_unipotent⟩ := mem_inf.1 hg
  have hσ_floor : σ ∈ floorGroup l := floorGroup_anti l.le_succ hσ
  exact mem_inf.2 ⟨mul_mem (mul_mem hσ_floor hg_floor) (inv_mem hσ_floor),
    conj_mem_unipotentBelow hσ hg_unipotent⟩

/-- Conjugation by the fixer `H_{l+1}` of the floors up to `l` keeps the entry at the frame vectors
`(f_a, f_{a+1})` of an element of the unitriangular group `𝒩_{<l}` of the floors below `l`. -/
lemma superdiag_conj_eq (hg : g ∈ unipotentBelow l) (hs : s ∈ floorGroup (l + 1)) :
    (s * g * s⁻¹).val (𝔰.besselFrame a.castSucc) (𝔰.besselFrame a.succ) =
      g.val (𝔰.besselFrame a.castSucc) (𝔰.besselFrame a.succ) := by
  by_cases ha : a < l
  · -- The row `a` of `s` and the column `a + 1` of `s⁻¹`, in the frame, are those of `1`.
    have h_row (k : 𝔰.BesselIndex) : s.val (𝔰.besselFrame a.castSucc) k =
        (1 : Matrix 𝔰.BesselIndex 𝔰.BesselIndex A) (𝔰.besselFrame a.castSucc) k :=
      apply_eq_one_apply_of_mem_floorGroup hs _ k (.inl (by simp [ha.le]))
    have h_col (k : 𝔰.BesselIndex) : s⁻¹.val k (𝔰.besselFrame a.succ) =
        (1 : Matrix 𝔰.BesselIndex 𝔰.BesselIndex A) k (𝔰.besselFrame a.succ) :=
      apply_eq_one_apply_of_mem_floorGroup (inv_mem hs) k _
        (.inr (by simp [floorOf_besselFrame, ha]))
    simp only [Subgroup.coe_mul, Units.val_mul, Matrix.mul_apply, h_row, h_col]
    simp [Matrix.one_apply]
  · -- Both matrices lie in `unipotentBelow l`, where this entry vanishes.
    grind [conj_mem_unipotentBelow (floorGroup_anti l.le_succ hs) hg]

section

omit [StarRing A]

/-- The column of the Gram matrix at an index `i` of a hyperbolic pair is the basis vector at the
other index of the pair. -/
@[simp]
lemma splitGram_col (i : 𝔰.BesselIndex) (hi : floorOf i < 𝔰.ϱ) :
    T.splitGram.col i = Pi.single (oppositeIndex i) 1 := by
  revert i
  simp [funext_iff, Pi.single_apply]

/-- At an index of a hyperbolic pair, the coordinate of `J e`, where `J = T.splitGram`, is the
coordinate of `e` at the other index of the pair. -/
lemma splitGram_mulVec_apply (i : 𝔰.BesselIndex) (hi : floorOf i < 𝔰.ϱ) :
    (T.splitGram *ᵥ e) i = e (oppositeIndex i) := by
  revert i
  simp [splitGram, fromBlocks_mulVec]

/-- At an index of a hyperbolic pair, the coordinate of `e J`, where `J = T.splitGram`, is the
coordinate of `e` at the other index of the pair. -/
lemma vecMul_splitGram_apply (i : 𝔰.BesselIndex) (hi : floorOf i < 𝔰.ϱ) :
    (e ᵥ* T.splitGram) i = e (oppositeIndex i) := by
  revert i
  simp [splitGram, vecMul_fromBlocks]

/-- Multiplication by `T.splitGram` on either side exchanges the two coordinates of a hyperbolic
pair. -/
@[simp] lemma splitGram_mulVec_and_vecMul_apply (i : 𝔰.BesselIndex) (hi : floorOf i < 𝔰.ϱ) :
    (T.splitGram *ᵥ e) i = e (oppositeIndex i) ∧
    (e ᵥ* T.splitGram) i = e (oppositeIndex i) :=
  ⟨splitGram_mulVec_apply i hi, vecMul_splitGram_apply i hi⟩

/-- The inclusion matrix of the indices of floor at least `l` extends a vector on these indices by
zero. -/
lemma inclMatrix_val_mulVec (u : {i : 𝔰.BesselIndex // l ≤ floorOf i} → A) (i : 𝔰.BesselIndex) :
    (inclMatrix A Subtype.val *ᵥ u) i = if h : l ≤ floorOf i then u ⟨i, h⟩ else 0 := by
  by_cases hi : l ≤ floorOf i <;>
    simp [inclMatrix, mulVec_eq_sum, Subtype.coe_eq_iff, hi, Matrix.one_apply]

end

/-- Let `l ≤ ϱ` and let `s` fix the basis vectors of floor below `l`. Applying the block of `s` on
the indices of floor at least `l` and then extending by zero is the same as extending by zero and
then applying `s`. -/
lemma inclMatrix_mulVec_floor_block (hl : l ≤ 𝔰.ϱ) (hs : s ∈ floorGroup l)
    (u : {i : 𝔰.BesselIndex // l ≤ floorOf i} → A) :
    inclMatrix A Subtype.val *ᵥ
        s.val.val.toSquareBlockProp (fun i : 𝔰.BesselIndex ↦ l ≤ floorOf i) *ᵥ u =
      s.val.val *ᵥ inclMatrix A Subtype.val *ᵥ u := by
  rw [mulVec_mulVec, mulVec_mulVec, mul_inclMatrix]
  congr 1
  ext i j
  -- Extend the column `j` of the block by zero; `s` vanishes in the rows of floor below `l`.
  change (inclMatrix A Subtype.val *ᵥ
    fun k : {i : 𝔰.BesselIndex // l ≤ floorOf i} ↦ s.val k j) i = s.val i j
  rw [inclMatrix_val_mulVec]
  split_ifs with hi
  · rfl
  · rw [apply_eq_one_apply_of_mem_floorGroup hs i j (.inl (by lia)), one_apply_ne (by grind)]

/-- For `σ` in the fixer `H_b` of the floors below `b` and `s` in `Q_{b+1}`, the column of `σ` at
the frame vector `f_b` vanishes in the rows of floor below `b` and is that of `σ * s` in the other
rows. -/
lemma floorGroup_apply_besselFrame (hσ : σ ∈ floorGroup b)
    (hs : s ∈ partialUnitriangularGroup (b + 1)) (i : 𝔰.BesselIndex) :
    σ.val i (𝔰.besselFrame b) =
      if floorOf i < b then 0 else (σ * s).val i (𝔰.besselFrame b) := by
  split_ifs with hi
  · grind [one_apply_ne]
  -- Compare `σ * 1` with `σ * s` term by term: row `i` of `σ` vanishes in the columns of floor
  -- below `b`, and in the other rows the column `𝔰.besselFrame b` of `s` is that of `1`.
  have h_term (k : 𝔰.BesselIndex) :
      σ.val i k * (1 : Matrix 𝔰.BesselIndex 𝔰.BesselIndex A) k (𝔰.besselFrame b) =
        σ.val i k * s.val k (𝔰.besselFrame b) := by
    by_cases hk : floorOf k < b
    · rw [mem_floorGroup.1 hσ i k hk, one_apply_ne (by grind), zero_mul, zero_mul]
    · grind
  simpa [Matrix.mul_apply, Matrix.one_apply] using
    Finset.sum_congr rfl fun k (_ : k ∈ Finset.univ) ↦ h_term k

/-- A column of `weylOn P p` on a floor that is exchanged has its only entry in the opposite row. -/
lemma weylOn_apply_of_swapped {p : ℕ → A} (i : 𝔰.BesselIndex) {k : 𝔰.BesselIndex}
    (hk : P (floorOf k) ∧ floorOf k < 𝔰.ϱ ∧ IsUnit (p (floorOf k))) :
    (weylOn P p : T.G).val i k =
      if i = oppositeIndex k then
        if level k < 𝔰.ϱ then p (floorOf k) else (star (p (floorOf k)))⁻¹ʳ
      else 0 := by
  simp [weylOn, hk]

/-- A column of `weylOn P p` on a floor that is not exchanged is that of the identity matrix. -/
lemma weylOn_apply_of_not_swapped {p : ℕ → A} (i : 𝔰.BesselIndex) {k : 𝔰.BesselIndex}
    (hk : ¬(P (floorOf k) ∧ floorOf k < 𝔰.ϱ ∧ IsUnit (p (floorOf k)))) :
    (weylOn P p : T.G).val i k = (1 : Matrix 𝔰.BesselIndex 𝔰.BesselIndex A) i k := by
  simp [weylOn, hk, Matrix.one_apply]

/-- The Weyl element of floor `l` fixes the basis vectors of floor below `l`. -/
@[simp]
lemma floorWeyl_mem_floorGroup {c : A} : floorWeyl l c ∈ T.floorGroup l :=
  mem_floorGroup.2 fun i _ h_floor ↦
    weylOn_apply_of_not_swapped i fun h_swapped ↦ h_floor.ne h_swapped.left

/-- The Weyl element `weylOn P p`, which exchanges the hyperbolic pairs on the floors satisfying
`P`, commutes with the fixer `H_l` of the floors below `l` if `P` holds only below `l`. -/
lemma commute_weylOn {p : ℕ → A} (hP : ∀ a : ℕ, P a → a < l) (hs : s ∈ floorGroup l) :
    Commute (weylOn P p) s := by
  classical
  ext i k
  have h_entry (i j : 𝔰.BesselIndex) (hij : floorOf i < l ∧ floorOf i < 𝔰.ϱ ∨ floorOf j < l) :
      s.val i j = if i = j then 1 else 0 := apply_eq_one_apply_of_mem_floorGroup hs i j hij
  have h_weyl (i j : 𝔰.BesselIndex) : (weylOn P p : T.G).val i j =
      if P (floorOf j) ∧ floorOf j < 𝔰.ϱ ∧ IsUnit (p (floorOf j)) then
        if i = oppositeIndex j then
          if level j < 𝔰.ϱ then p (floorOf j) else (star (p (floorOf j)))⁻¹ʳ
        else 0
      else if i = j then 1 else 0 := by
    grind only [weylOn_apply_of_swapped, weylOn_apply_of_not_swapped, Matrix.one_apply]
  -- Row `i` of `weylOn P p` vanishes outside the column `i'`, and column `k` outside the row `k'`.
  let i' : 𝔰.BesselIndex :=
    if P (floorOf i) ∧ floorOf i < 𝔰.ϱ ∧ IsUnit (p (floorOf i)) then oppositeIndex i else i
  let k' : 𝔰.BesselIndex :=
    if P (floorOf k) ∧ floorOf k < 𝔰.ϱ ∧ IsUnit (p (floorOf k)) then oppositeIndex k else k
  have h_left : (weylOn P p * s).val i k = (weylOn P p : T.G).val i i' * s.val i' k := by
    refine sum_eq_single i' fun j hj ↦ ?_
    change (weylOn P p : T.G).val i j * s.val j k = 0
    rw [h_weyl i j]
    by_cases h_swap : P (floorOf j) ∧ floorOf j < 𝔰.ϱ ∧ IsUnit (p (floorOf j))
    · have h_ne : i ≠ oppositeIndex j := by
        intro hij
        apply hj
        have h_floor : floorOf i = floorOf j := by rw [hij, floorOf_oppositeIndex]
        have h_i : P (floorOf i) ∧ floorOf i < 𝔰.ϱ ∧ IsUnit (p (floorOf i)) := by
          simpa only [h_floor] using h_swap
        simp only [i', ite_eq_left h_i, hij, oppositeIndex_oppositeIndex]
      rw [ite_eq_left h_swap, ite_eq_right h_ne, zero_mul]
    · have h_ne : i ≠ j := by
        intro hij
        exact hj (by simp [i', hij, h_swap])
      rw [ite_eq_right h_swap, ite_eq_right h_ne, zero_mul]
  have h_right : (s * weylOn P p).val i k = s.val i k' * (weylOn P p : T.G).val k' k :=
    sum_eq_single k' (by grind only)
  rw [h_left, h_right]
  -- On an exchanged floor, which is below `l`, the rows and columns of `s` are those of `1`.
  by_cases hi : P (floorOf i) ∧ floorOf i < 𝔰.ϱ ∧ IsUnit (p (floorOf i))
  · have hi' : i' = oppositeIndex i := ite_eq_left hi
    have h_floor : floorOf i' = floorOf i := by rw [hi', floorOf_oppositeIndex]
    have hli : floorOf i < l ∧ floorOf i < 𝔰.ϱ := ⟨hP _ hi.1, hi.2.1⟩
    rw [h_entry i' k (.inl (by rwa [h_floor]))]
    by_cases hk : P (floorOf k) ∧ floorOf k < 𝔰.ϱ ∧ IsUnit (p (floorOf k))
    · have hk' : k' = oppositeIndex k := ite_eq_left hk
      have hlk : floorOf k' < l := by rw [hk', floorOf_oppositeIndex]; exact hP _ hk.1
      rw [h_entry i k' (.inr hlk)]
      by_cases hik : i' = k
      · have hki : k' = i := by rw [hk', ← hik, hi', oppositeIndex_oppositeIndex]
        rw [ite_eq_left hik, ite_eq_left hki.symm, hik, hki, mul_one, one_mul]
      · have h_ne : i ≠ k' := by
          intro h
          apply hik
          rw [hi', h, hk', oppositeIndex_oppositeIndex]
        rw [ite_eq_right hik, ite_eq_right h_ne, mul_zero, zero_mul]
    · have hk' : k' = k := ite_eq_right hk
      have hik : i ≠ k := fun h ↦ hk (h ▸ hi)
      have hik' : i' ≠ k := by
        intro h
        apply hk
        simpa only [← h, h_floor] using hi
      rw [hk', h_entry i k (.inl hli), ite_eq_right hik', ite_eq_right hik, mul_zero, zero_mul]
  · have hi' : i' = i := ite_eq_right hi
    by_cases hk : P (floorOf k) ∧ floorOf k < 𝔰.ϱ ∧ IsUnit (p (floorOf k))
    · have hk' : k' = oppositeIndex k := ite_eq_left hk
      have h_floor : floorOf k' = floorOf k := by rw [hk', floorOf_oppositeIndex]
      have hlk : floorOf k < l := hP _ hk.1
      have hik : i ≠ k := fun h ↦ hi (h.symm ▸ hk)
      have hik' : i ≠ k' := by
        intro h
        apply hi
        simpa only [h, h_floor] using hk
      rw [hi', h_entry i k (.inr hlk), h_entry i k' (.inr (by rwa [h_floor])),
        ite_eq_right hik, ite_eq_right hik', mul_zero, zero_mul]
    · have hk' : k' = k := ite_eq_right hk
      rw [hi', hk', weylOn_apply_of_not_swapped i hi, weylOn_apply_of_not_swapped k hk,
        Matrix.one_apply, Matrix.one_apply, ite_eq_left rfl, ite_eq_left rfl, one_mul, mul_one]

@[simp]
lemma weylElem_zero : (weylElem 0 p : T.G) = 1 := by
  ext i k
  exact weylOn_apply_of_not_swapped i (by simp)

/-- The Weyl element of length `l + 1` is the Weyl element of floor `l` with parameter `p l` times
the Weyl element of length `l`. -/
lemma weylElem_succ : (weylElem (l + 1) p : T.G) = floorWeyl l (p l).val * weylElem l p := by
  ext i k
  by_cases hk : floorOf k < l ∧ floorOf k < 𝔰.ϱ
  · -- The right factor moves `k` to the opposite index, which the left factor fixes.
    have h_floor : floorOf (oppositeIndex k) ≠ l := by
      grind only [oppositeIndex_involutive_and_floorOf_level k]
    by_cases hi : i = oppositeIndex k <;>
      simp [weylElem, weylOn, floorWeyl, Matrix.mul_apply, hk, hk.left.le, h_floor, hi]
  · -- The right factor fixes `k`; both sides move it exactly when its floor is `l < ϱ`.
    have h_iff : floorOf k ≤ l ∧ floorOf k < 𝔰.ϱ ↔ floorOf k = l ∧ floorOf k < 𝔰.ϱ := by lia
    by_cases hl : floorOf k = l ∧ floorOf k < 𝔰.ϱ
    · simp [weylElem, weylOn, floorWeyl, Matrix.mul_apply, ← hl.left, hl.right]
    · simp [weylElem, weylOn, floorWeyl, Matrix.mul_apply, hk, h_iff, hl]

/-- The Weyl element of length `l` does not depend on the parameter `p l`. -/
@[simp]
lemma weylElem_update (c : Aˣ) : (weylElem l (Function.update p l c) : T.G) = weylElem l p := by
  ext i k
  by_cases hk : floorOf k < l ∧ floorOf k < 𝔰.ϱ
  · simp [weylElem, weylOn, Function.update_of_ne hk.left.ne]
  · simp [weylElem, weylOn, hk]

/-- The Weyl element of length `l` commutes with the fixer of the floors below `l`. -/
lemma commute_weylElem (hs : s ∈ floorGroup l) : Commute (weylElem l p) s :=
  commute_weylOn (fun _ ha ↦ ha) hs

/-- Conjugating the parameters inverts the Weyl element. -/
@[simp]
lemma weylElem_star : (weylElem l (star p) : T.G) = (weylElem l p)⁻¹ := by
  -- In `weylOn` the inverse matrix is by definition the one with the parameters `star p`.
  ext
  rfl

lemma weylElem_left_comm (hs : s ∈ floorGroup l) :
    weylElem l p * (s * g) = s * (weylElem l p * g) :=
  (commute_weylElem hs).left_comm g

lemma weylElem_inv_left_comm (hs : s ∈ floorGroup l) :
    (weylElem l p)⁻¹ * (s * g) = s * ((weylElem l p)⁻¹ * g) :=
  (commute_weylElem hs).inv_left.left_comm g

/-- For `s` in the fixer `H_l` of the floors below `l`, the Weyl element `w_p` of length `l` and its
inverse can be moved past `s` on the left. -/
lemma weylElem_mul_left_comm (hs : s ∈ floorGroup l) :
    weylElem l p * (s * g) = s * (weylElem l p * g) ∧
    (weylElem l p)⁻¹ * (s * g) = s * ((weylElem l p)⁻¹ * g) :=
  ⟨weylElem_left_comm hs, weylElem_inv_left_comm hs⟩

/-- The diagonal entry `b` of the frame Gram matrix of `σ τ⁻¹`, that is the hermitian product of
`f_b` and `σ τ⁻¹ f_b`, is the hermitian product of `σ⁻¹ f_b = orbitPoint b σ` and
`τ⁻¹ f_b = orbitPoint b τ` (for isometries `σ τ : T.G` and `b : Fin 𝔰.n`), where `f_b` is the frame
vector number `b`. -/
lemma frameGram_eq_form_orbitPoint :
    T.frameGram (σ * τ⁻¹).val b b = star (orbitPoint b σ) ⬝ᵥ T.splitGram *ᵥ orbitPoint b τ := by
  -- Move both vectors by the isometry `σ`, which takes `orbitPoint b σ` to the frame vector.
  rw [← U.form_mulVec_mulVec σ, orbitPoint_eq_iff.1 rfl, orbitPoint, mulVec_mulVec, mulVec_mulVec]
  simp [frameGram, mul_assoc]

/-- The hermitian product of `e_a` with its image `c e*_a` under the Weyl element of floor `a`
is `c`. -/
lemma frameGram_floorWeyl (c : Aˣ) :
    T.frameGram (floorWeyl a c : T.G).val a.castSucc a.castSucc = c := by
  simp [frameGram, floorWeyl, weylOn, level, Matrix.mul_apply]

end FloorGroups
end Floors
end PoincareMap

end
