module

public import KeyTheorems.PoincareMap.LocalDensities.Places.DepthWeightsOnPositionBalls
public import KeyTheorems.PoincareMap.DiscreteSeries.Bruhat.FloorGroupConjugation
public import KeyTheorems.PoincareMap.DiscreteSeries.Bruhat.FloorGroups
public import KeyTheorems.PoincareMap.DiscreteSeries.Bruhat.FloorHeisenbergMeasures
public import KeyTheorems.PoincareMap.DiscreteSeries.Bruhat.FloorMeasures

/-!
# From stable frame products to the size of a position

Suppose each stable product set contains a unit with bounded inverse. A size
bound on the difference of the two box representatives then gives a size
bound on the matrix of the relative position.

## Main definitions and results

* `hasMatrixSize_of_nearTranslate` controls the floor factor of a box representative.
* `hasMatrixSize_sub_one_of_forall_stableProducts` bounds the relative position.

## Relation to the literature

Source: new. Part of the proof of the Poincaré map estimate, shown for this proof.
-/

open Analysis MatrixAlgebra NumberFields UnitaryGroups

@[expose] public section

open PoincareMap

namespace PoincareMap.Floors
open MatrixAlgebra.Floors

open Matrix MeasureTheory Measure ENNReal Sum Set Function FloorGroups Size Place TraceOne PlaceData
  HyperbolicBasis Finset

variable {A ι : Type} {𝔰 : Shape} [CommRing A] [StarRing A] [TopologicalSpace A] [MeasureSpace A]
  [Place A] [Fintype ι] [DecidableEq ι] {m j : ℕ} {p : ℕ → Aˣ} {a : Fin 𝔰.ϱ} {T : 𝔰.Form A}
  [IsHermitianUnit T.splitGram] {F : PlaceData ι T m} {Γ : Gauge F} {g x y : T.G}

/-- The relative position bound `9 + (4 * 5 + 12) * 𝔰.ϱ + 4` uses size 9 on the last quotient,
short duals of size 5 on each floor, and cost 4 to pass from lengths to matrix entries.
The fixed cost 12 per floor is `3 + 1 + 6 + 2` for taking a coefficient by the form, subtracting
the dual component, comparing the forms at the two points, and subtracting the three lift terms. -/
def relativePositionSizeExponent (𝔰 : Shape) : ℕ :=
  9 + (4 * 5 + 12) * 𝔰.ϱ + 4

/-- The relative position exponent fits below `99 * 𝔰.n` for comparison with the shell budgets. -/
lemma relativePositionSizeExponent_le (𝔰 : Shape) :
    relativePositionSizeExponent 𝔰 ≤ 99 * 𝔰.n := by
  change 9 + (4 * 5 + 12) * 𝔰.ϱ + 4 ≤ 99 * (𝔰.ϱ + 1)
  omega

namespace Gauge

/-- Size bounds for the floor factor of a given translate into the box. -/
lemma hasMatrixSize_of_nearTranslate (hj : j ≤ 𝔰.ϱ) (hp : Γ.IsHead j p) {ξ : T.G}
    (hξ : ξ ∈ partialUnitriangularGroup j) (h_box : ξ * g ∈ F.boxSet)
    (h_near : F.IsNear j ((weylElem j p)⁻¹ * g)) :
    let σ := (floorFactors j ξ).1
    σ ∈ floorGroup j ∧
      Γ.HasMatrixSize (60 * 𝔰.n ^ 2) (σ * g).val.val ∧
      Γ.HasMatrixSize (99 * 𝔰.n ^ 2) (σ * ((weylElem j p)⁻¹ * g)).val.val := by
  let σ := (floorFactors j ξ).1
  let ν := (floorFactors j ξ).2
  obtain ⟨hσ, hν, h_eq⟩ := floorFactors_spec hξ
  rw [h_eq] at h_box
  -- Apply `hasMatrixSize_of_isHead` to `σ * g` and `σ * ν * σ⁻¹`; `σ` commutes with `weylElem j p`.
  have h_comm : σ * ((weylElem j p)⁻¹ * g) = (weylElem j p)⁻¹ * (σ * g) :=
    (weylElem_mul_left_comm hσ).right.symm
  have h_conj : σ * ν * σ⁻¹ ∈ T.unipotentBelow j := conj_mem_unipotentBelow hσ hν
  have h_conj_box : σ * ν * σ⁻¹ * (σ * g) ∈ F.boxSet := by simpa using h_box
  rw [← isNear_mul_iff (mem_partialUnitriangularGroup_of_mem_floorGroup hσ), h_comm] at h_near
  refine ⟨hσ, ?_⟩
  rw [h_comm]
  exact hasMatrixSize_of_isHead Γ.hasMatrixSize_boxSet hj h_near
    ⟨unipotentBelow_le_partialUnitriangularGroup h_conj, h_conj_box⟩ hp h_conj

/-- Let the unit c lie in 𝔡_a = `F.stableProducts a x y`, the set of products ⟨e_a, ω⟩ with the
vectors ω that are stable at x and x y, and let c⁻¹ have size 1. Then e_a has a short dual of size 5
for the points x and x y modulo the level `F.levelUnit` (`Γ.HasShortDual`): divide a stable vector
by its product c with e_a. -/
lemma hasShortDual_of_mem_stableProducts {c : Aˣ} (hc : ↑c ∈ F.stableProducts a x y)
    (hc_size : ↑c⁻¹ ∈ Γ.ofSize 1) : Γ.HasShortDual F.levelUnit x (x * y) a 5 := by
  obtain ⟨ω, ⟨h_orth, ω', h_congr, h_close⟩, hω⟩ :
      ∃ ω : 𝔰.BesselIndex → A, F.IsStable a x (x * y) ω ∧ ω (eStar a) = c := hc
  obtain ⟨h_len, h_agree⟩ : x⁻¹.val.val *ᵥ ω ∈ Γ.vecsOfSize 1 ∧
      F.levelUnit⁻¹.val • (x⁻¹.val.val *ᵥ ω - (x * y)⁻¹.val.val *ᵥ ω') ∈ Γ.vecsOfSize 1 :=
    Γ.mem_vecsOfSize_of_mem_closePairs h_close
  refine ⟨c⁻¹.val • ω, h_orth.smul _, by simp [hω], ?_, c⁻¹.val • ω', h_congr.smul _, ?_⟩
  · simpa only [LengthLeAt, mulVec_smul] using
      mem_vecsOfSize_mono (smul_mem_vecsOfSize hc_size h_len)
  · simpa only [mulVec_smul, ← smul_sub, smul_comm F.levelUnit⁻¹.val] using
      mem_vecsOfSize_mono (smul_mem_vecsOfSize hc_size h_agree)

/-- If `v * y ∈ F.boxSet` and `(v y - u x) / F.levelUnit` has size 2, the lengths read at
`x` and `y` differ by at most size 9 modulo the level
(`Γ.HasCongruentLiftsWithSizeBound`). Here `u, v` belong to the Bessel unipotent group.
For `ω` orthogonal to all `e_b` with `b < ϱ`, if `x⁻¹ ω` has size `i`, then
`(x⁻¹ ω - y⁻¹ ω') / F.levelUnit` has size `i + 9` for some `ω'` congruent to `ω` modulo the
`e_b`. -/
lemma hasCongruentLiftsWithSizeBound_last_quotient_of_close {u v : T.G}
    (hu : u ∈ T.besselU) (hv : v ∈ T.besselU) (hy : v * y ∈ F.boxSet)
    (h_close : Γ.HasMatrixSize 2 (F.levelUnit⁻¹.val • ((v * y).val.val - (u * x).val.val))) :
    Γ.HasCongruentLiftsWithSizeBound F.levelUnit x y 𝔰.ϱ 9 := by
  -- The lift is `v⁻¹ u ω`, and `x⁻¹ ω - y⁻¹ v⁻¹ u ω = (v y)⁻¹ (v y - u x) x⁻¹ ω`.
  intro i ω hω hω_len
  have h_mem : v⁻¹ * u ∈ unipotentBelow 𝔰.ϱ :=
    (unipotentBelow_eq_besselU .refl).ge (mul_mem (inv_mem hv) hu)
  refine ⟨(v⁻¹ * u).val.val *ᵥ ω, hω.congrBelow_mulVec h_mem, ?_⟩
  have h_eq : F.levelUnit⁻¹.val • (x⁻¹.val.val *ᵥ ω - y⁻¹.val.val *ᵥ (v⁻¹ * u).val.val *ᵥ ω) =
      ((v * y)⁻¹.val.val * (F.levelUnit⁻¹.val • ((v * y).val.val - (u * x).val.val))) *ᵥ
        x⁻¹.val.val *ᵥ ω := by
    simp [smul_mulVec, sub_mulVec, mul_sub, sub_mul, mul_assoc, smul_sub]
  rw [h_eq]
  have h_size : Γ.HasMatrixSize 1 (v * y).val.val := Γ.hasMatrixSize_boxSet hy
  exact mem_vecsOfSize_mono ((h_size.inv.mul h_close).mulVec hω_len)

/-- Bounded depths bound the position. Let u x and v x y lie in the box `F.boxSet` for some u, v in
the Bessel unipotent group `T.besselU`, with (v x y - u x) / `F.levelUnit` of size 2, where
`F.levelUnit` is the level. If each set 𝔡_a = `F.stableProducts a x y` contains a unit whose inverse
has size 1, then (y - 1) / `F.levelUnit` has size
`relativePositionSizeExponent 𝔰` (`Γ.HasMatrixSize`). -/
lemma hasMatrixSize_sub_one_of_forall_stableProducts
    (h_pair : ∃ u ∈ T.besselU, ∃ v ∈ T.besselU,
      u * x ∈ F.boxSet ∧
      v * (x * y) ∈ F.boxSet ∧
      Γ.HasMatrixSize 2 (F.levelUnit⁻¹.val • ((v * (x * y)).val.val - (u * x).val.val)))
    (h_unit : ∀ a : Fin 𝔰.ϱ, ∃ c : Aˣ, ↑c ∈ F.stableProducts a x y ∧ ↑c⁻¹ ∈ Γ.ofSize 1) :
    Γ.HasMatrixSize (relativePositionSizeExponent 𝔰) (F.levelUnit⁻¹.val • (y.val.val - 1)) := by
  -- The frame is balanced at both points. Descend from Y^(ϱ) to the whole space.
  obtain ⟨u, hu, v, hv, hx, hy, h_close⟩ := h_pair
  have h_dual (a : Fin 𝔰.ϱ) : Γ.HasShortDual F.levelUnit x (x * y) a 5 := by
    obtain ⟨c, hc, hc_size⟩ : ∃ c : Aˣ, ↑c ∈ F.stableProducts a x y ∧ ↑c⁻¹ ∈ Γ.ofSize 1 := h_unit a
    exact hasShortDual_of_mem_stableProducts hc hc_size
  have h_top : Γ.HasCongruentLiftsWithSizeBound F.levelUnit x (x * y) 𝔰.ϱ 9 :=
    hasCongruentLiftsWithSizeBound_last_quotient_of_close hu hv hy h_close
  -- Each floor adds `4 * 5 + 12` to the length bound.
  have h_differ : Γ.HasCongruentLiftsWithSizeBound F.levelUnit x (x * y) 0 (9 + (4 * 5 + 12) * 𝔰.ϱ) :=
    h_top.on_whole_space_of_hasShortDual F.star_levelUnit Γ.levelUnit_mem_ofSize le_rfl
      (fun a ha ↦ (isBalanced_of_isNear (j := 𝔰.ϱ)
        (mem_partialUnitriangularGroup_of_mem_besselU hu) hx ha).inducedLengthLe)
      (fun a ha ↦ (isBalanced_of_isNear (j := 𝔰.ϱ)
        (mem_partialUnitriangularGroup_of_mem_besselU hv) hy ha).inducedLengthLe) fun a _ ↦ h_dual a
  exact h_differ.hasMatrixSize_sub_one F.star_levelUnit

/-- The multiplier used to construct a stable product below the head. -/
def stableProductUnit (Γ : Gauge F) : Aˣ := Γ.closePairUnit (8 * 𝔰.ϱ + 7)

-- Keeps definitional checks from unfolding the finite sums.
/-- Let j ≤ ϱ, let the heads p, q of length j be adapted (`Γ.IsHead`), and let the inverse of the
level `F.levelUnit` have size 1 (`Γ.ofSize 1`). Let x, x y, w_p⁻¹ x and w_q⁻¹ x y be near at j
(`F.IsNear`), where w_p = `weylElem j p` and w_q = `weylElem j q`. For a < j, the e*_a vector
has length at most 8ϱ + 7 from both points x and x y. The common multiplier
`Γ.closePairUnit (8 * 𝔰.ϱ + 7)` gives a unit in `F.stableProducts a x y` whose inverse has size
10 n (`Γ.ofSize (10 * 𝔰.n)`). -/
lemma stableProductUnit_spec {q : ℕ → Aˣ} (hj : j ≤ 𝔰.ϱ) (hp : Γ.IsHead j p)
    (hq : Γ.IsHead j q) (hM : ↑F.levelUnit⁻¹ ∈ Γ.ofSize 1) (hx : F.IsNear j x)
    (hy : F.IsNear j (x * y)) (h_near_x : F.IsNear j ((weylElem j p)⁻¹ * x))
    (h_near_y : F.IsNear j ((weylElem j q)⁻¹ * (x * y))) (ha : a < j) :
    ↑Γ.stableProductUnit ∈ F.stableProducts a x y ∧
      ↑Γ.stableProductUnit⁻¹ ∈ Γ.ofSize (10 * 𝔰.n) := by
  -- At `z = x` and `z = x y` the vector `z⁻¹ e*_a` has size `8 ϱ + 7`, so a small multiple of
  -- `e*_a` is short from both points.
  have h_len {z : T.G} {r : ℕ → Aˣ} (hr : Γ.IsHead j r) (hz : F.IsNear j z)
      (h_near : F.IsNear j ((weylElem j r)⁻¹ * z)) :
      Γ.LengthLeAt z (8 * 𝔰.ϱ + 7) (Pi.single (eStar a) 1) := by
    obtain ⟨s, hs, h_box⟩ : ∃ s ∈ partialUnitriangularGroup j, s * z ∈ F.boxSet := hz
    have h_col : s.val.val *ᵥ Pi.single (eStar a) 1 ∈ Γ.vecsOfSize (8 * 𝔰.ϱ + 1) :=
      dual_mem_vecsOfSize Γ.hasMatrixSize_boxSet hj h_near ⟨hs, h_box⟩ hr ha
    have h_eq : z⁻¹.val.val *ᵥ Pi.single (eStar a) 1 =
        (s * z)⁻¹.val.val *ᵥ s.val.val *ᵥ Pi.single (eStar a) 1 := by
      rw [mulVec_mulVec]
      simp [mul_assoc]
    rw [LengthLeAt, h_eq]
    exact mem_vecsOfSize_mono ((Γ.hasMatrixSize_boxSet h_box).inv.mulVec h_col)
  let c := Γ.stableProductUnit
  obtain ⟨hc_size, hc⟩ := Γ.closePairUnit_spec (8 * 𝔰.ϱ + 7) hM
  let ω : 𝔰.BesselIndex → A := c.val • Pi.single (eStar a) 1
  have h_short : F.IsShortFrom x (x * y) ω := by
    simpa only [ω, c, stableProductUnit, IsShortFrom, mulVec_smul] using
      hc _ (h_len hp hx h_near_x) _ (h_len hq hy h_near_y)
  have h_orth : IsOrthogonalBelow a ω := fun b hb ↦ by
    have h_ne : b ≠ a := Fin.ne_of_lt hb
    simp [ω, h_ne]
  exact ⟨⟨ω, h_short.isStable h_orth, by simp [ω, c]⟩, mem_ofSize_mono hc_size⟩

/-- Let j ≤ `𝔰.ϱ` and let the heads p, q of length j be adapted to the gauge S. If j ≠ 0, let the
inverse of the level M = `F.levelUnit` have size 1 for S (`hM`), and let the numbers of size 10
`𝔰.n` for S have size 1 for Γ (`hS`). Let u x and v x y lie in the box `F.boxSet` for some u, v in
the Bessel unipotent group `T.besselU`, with (v x y - u x) / M of size 2. Let w_p⁻¹ x and w_q⁻¹ x y
be near at j (`F.IsNear`), where w_p = `weylElem j p` and w_q = `weylElem j q`. If each
𝔡_a = `F.stableProducts a x y` with a ≥ j contains a unit whose inverse has size 1, then (y - 1) / M
has size `relativePositionSizeExponent 𝔰`. Sizes refer to Γ unless S is named. -/
lemma hasMatrixSize_sub_one_of_stableProducts {q : ℕ → Aˣ} (S : Gauge F) (hj : j ≤ 𝔰.ϱ)
    (hp : S.IsHead j p) (hq : S.IsHead j q) (hM : j ≠ 0 → ↑F.levelUnit⁻¹ ∈ S.ofSize 1)
    (hS : j ≠ 0 → S.ofSize (10 * 𝔰.n) ⊆ Γ.ofSize 1)
    (h_pair : ∃ u ∈ T.besselU, ∃ v ∈ T.besselU,
      u * x ∈ F.boxSet ∧
      v * (x * y) ∈ F.boxSet ∧
      Γ.HasMatrixSize 2 (F.levelUnit⁻¹.val • ((v * (x * y)).val.val - (u * x).val.val)))
    (h_near_x : F.IsNear j ((weylElem j p)⁻¹ * x))
    (h_near_y : F.IsNear j ((weylElem j q)⁻¹ * (x * y)))
    (h_unit : ∀ a : Fin 𝔰.ϱ, j ≤ a.val →
      ∃ c : Aˣ, ↑c ∈ F.stableProducts a x y ∧ ↑c⁻¹ ∈ Γ.ofSize 1) :
    Γ.HasMatrixSize (relativePositionSizeExponent 𝔰) (F.levelUnit⁻¹.val • (y.val.val - 1)) := by
  -- Below `j` the heads provide the units, from `j` on the hypothesis `h_unit` does.
  refine hasMatrixSize_sub_one_of_forall_stableProducts h_pair fun a ↦ ?_
  by_cases ha : a < j
  · obtain ⟨u, hu, v, hv, hx, hy, -⟩ := h_pair
    have hj_ne : j ≠ 0 := by lia
    have hx_near : F.IsNear j x := ⟨u, mem_partialUnitriangularGroup_of_mem_besselU hu, hx⟩
    have hy_near : F.IsNear j (x * y) := ⟨v, mem_partialUnitriangularGroup_of_mem_besselU hv, hy⟩
    obtain ⟨hc, hc_size⟩ :=
      S.stableProductUnit_spec hj hp hq (hM hj_ne) hx_near hy_near h_near_x h_near_y ha
    exact ⟨S.stableProductUnit, hc, hS hj_ne hc_size⟩
  · exact h_unit a (by lia)

end Gauge

end PoincareMap.Floors
