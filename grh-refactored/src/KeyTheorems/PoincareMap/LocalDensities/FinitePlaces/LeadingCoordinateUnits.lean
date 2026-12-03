module

public import KeyTheorems.PoincareMap.LocalDensities.FinitePlaces.StandardLevel.FramesStandardLevel

/-!
# Units from the leading coordinates of a triangular frame

When a weight occurs once, the corresponding diagonal entry of a
block triangular invertible matrix is a unit. This unit describes
the values of that coordinate for integral vectors in the lattice.

## Relation to the literature

Source: undetermined. General facts on diagonal entries of block triangular matrices and integral
lattice vectors; no reference is recorded here.
-/

open Analysis ClassField CyclotomicTower DiscreteSeries Existence MatrixAlgebra NumberFields ThetaFunction UnitaryGroups Weil

@[expose] public section

open PoincareMap

noncomputable section

namespace PoincareMap.Floors
open MatrixAlgebra.Floors

open Matrix MeasureTheory Measure ENNReal Fintype FloorGroups InnerProductSpace Subgroup
  IntegralPlace Place Set PlaceData Size SemilocalField QuotientGroup Finset

variable {A ι : Type} {𝔰 : Shape} [SemilocalField A] [StarRing A] [P : IntegralPlace A]
  [Fintype ι] [DecidableEq ι] {m : ℕ} {T : 𝔰.Form A}

omit [StarRing A] P in
private lemma blockTriangular_inv_mulVec_apply {κ : Type} [Fintype κ] [DecidableEq κ]
    (b : GL κ A) (wt : κ → ℕ) (i : κ) (hb : b.val.BlockTriangular wt)
    (hi : ∀ l : κ, wt l = wt i → l = i) {v : κ → A}
    (hv : ∀ l : κ, wt i < wt l → v l = 0) :
    (b⁻¹.val *ᵥ v) i = b⁻¹.val i i * v i := by
  have h_inv_tri : b⁻¹.val.BlockTriangular wt := by
    simpa using blockTriangular_inv_of_blockTriangular hb
  refine sum_eq_single i (fun l _ hl ↦ ?_) (by simp)
  obtain h_lt | h_gt : wt l < wt i ∨ wt i < wt l := Nat.lt_or_gt_of_ne (mt (hi l) hl)
  · exact mul_eq_zero_of_left (h_inv_tri h_lt) _
  · exact mul_eq_zero_of_right _ (hv l h_gt)

omit [StarRing A] P in
lemma blockTriangular_mul_entry_inv_eq_one {κ : Type} [Fintype κ] [DecidableEq κ]
    (b : GL κ A) (wt : κ → ℕ) (i : κ) (hb : b.val.BlockTriangular wt)
    (hi : ∀ l : κ, wt l = wt i → l = i) :
    b.val i i * b⁻¹.val i i = 1 := by
  have h_one : (b⁻¹.val * b.val) i i = b⁻¹.val i i * b.val i i :=
    blockTriangular_inv_mulVec_apply b wt i hb hi (v := b.val.col i) (fun l hl ↦ hb hl)
  rw [mul_comm, ← h_one, Units.inv_mul, one_apply_eq]

/-- The unit at a diagonal entry whose weight occurs once in the triangular frame. -/
noncomputable def leadingCoordinateUnit {κ : Type} [Fintype κ] [DecidableEq κ]
    (b : GL κ A) (wt : κ → ℕ) (i : κ) (hb : b.val.BlockTriangular wt)
    (hi : ∀ l : κ, wt l = wt i → l = i) : Aˣ :=
  .mkOfMulEqOne (b.val i i) (b⁻¹.val i i) (blockTriangular_mul_entry_inv_eq_one b wt i hb hi)

lemma IntegralPlace.leadingCoordinateUnit_spec {n κ : Type} [Fintype n] [Fintype κ]
    [DecidableEq n] [DecidableEq κ] {X : Matrix n κ A} (wt : κ → ℕ) (i : κ)
    (hi : ∀ l : κ, wt l = wt i → l = i) (b : GL κ A) (hb_tri : b.val.BlockTriangular wt)
    (hXb : IsIntMatrix integers (X * b.val)) {L : Matrix κ n A}
    (hL : IsIntMatrix integers L) (hLXb : L * (X * b.val) = 1) (t : A) :
    let c := leadingCoordinateUnit b wt i hb_tri hi
    (∃ v : κ → A, X *ᵥ v ∈ intVectors P.integers n ∧ (∀ l : κ, wt i < wt l → v l = 0) ∧ v i = t) ↔
      c⁻¹.val * t ∈ P.integers := by
  let c := leadingCoordinateUnit b wt i hb_tri hi
  change _ ↔ c⁻¹.val * t ∈ P.integers
  have h_col (l : κ) (hl : wt i < wt l) : b.val l i = 0 := hb_tri hl
  refine ⟨?_, fun ht ↦ ?_⟩
  · -- For `v` in the lattice `b⁻¹ *ᵥ v = L *ᵥ X *ᵥ v` is integral.
    rintro ⟨v, hv_int, hv, rfl⟩
    have h_inv : b⁻¹.val = L * X := by
      rw [coe_units_inv, inv_eq_left_inv ((L.mul_assoc X b.val).trans hLXb)]
    change b⁻¹.val i i * v i ∈ integers
    rw [← blockTriangular_inv_mulVec_apply b wt i hb_tri hi hv, h_inv, ← mulVec_mulVec]
    exact hL.mulVec hv_int i
  · -- Conversely, `t` is the coordinate of the multiple `c⁻¹ * t` of the column `i` of `b`.
    refine ⟨(c⁻¹.val * t) • b.val.col i, fun k ↦ ?_, fun l hl ↦ by simp [h_col l hl], ?_⟩
    · rw [mulVec_smul]
      change c⁻¹.val * t * (X * b.val) k i ∈ integers
      exact mul_mem ht (hXb k i)
    · change c⁻¹.val * t * c.val = t
      rw [mul_right_comm, Units.inv_mul, one_mul]

end PoincareMap.Floors

end
