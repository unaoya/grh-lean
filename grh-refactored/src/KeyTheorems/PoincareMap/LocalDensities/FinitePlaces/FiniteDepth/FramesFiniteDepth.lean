module

public import KeyTheorems.PoincareMap.LocalDensities.Places.FrameDepth
public import KeyTheorems.PoincareMap.LocalDensities.FinitePlaces.FiniteDepth.FiniteHeadGauges
public import KeyTheorems.PoincareMap.DiscreteSeries.Bruhat.FloorGroups

/-!
# Small stable products at a finite place

A self-adjoint common multiple of the stable-product generators
controls the common denominator. A large denominator therefore
forces a floor at which the ideal of stable products has small
volume.

## Relation to the literature

Source: new. Part of the proof of the Poincaré map estimate, shown for this proof.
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
  [Fintype ι] [DecidableEq ι] {m : ℕ} {T : 𝔰.Form A} [IsHermitianUnit T.splitGram]

variable {F : PlaceData ι T (m + 1)} {x y : T.G} (Z : F.IntermediateGroup)

namespace IntegralPlace.IsLargeLatticeData

variable [h : IsLargeLatticeData F]

/-- Let `d i`, `i < ϱ`, be units of `A` lying in `integers`, and let `σ ≤ 1` satisfy `σ ^ 2 ≤ |d i|`
for `j ≤ i`. Then the `d i` with `j ≤ i` have a common multiple `C` in `integers`, a unit of `A`
fixed by the involution, of modulus at least `σ ^ (4 n)`. -/
noncomputable def selfAdjointCommonMultiple (j : ℕ) (d : Fin 𝔰.ϱ → Aˣ) : Aˣ :=
  ∏ i : Fin 𝔰.ϱ with j ≤ i.val, d i * star (d i)

/-- Specification of the expression from `exists_star_eq_common_multiple`. -/
lemma selfAdjointCommonMultiple_spec {j : ℕ} {d : Fin 𝔰.ϱ → Aˣ}
    (hd_int : ∀ i : Fin 𝔰.ϱ, (d i).val ∈ P.integers) {σ : ℝ≥0∞} (hσ_le : σ ≤ 1)
    (hd_modulus : ∀ i : Fin 𝔰.ϱ, j ≤ i → σ ^ 2 ≤ P.modulus (d i)) :
    let C := selfAdjointCommonMultiple j d
    C.val ∈ P.integers ∧ star C.val = C.val ∧
      (∀ i : Fin 𝔰.ϱ, j ≤ i → (C / d i).val ∈ P.integers) ∧
      σ ^ (4 * 𝔰.n) ≤ P.modulus C := by
  have hd_star (i : Fin 𝔰.ϱ) : star (d i).val ∈ P.integers :=
    isAdelic.toIsStarStable.star_mem (hd_int i)
  let C : Aˣ := ∏ i : Fin 𝔰.ϱ with j ≤ i.val, d i * star (d i)
  have hC : C.val ∈ P.integers := by simp [C, hd_int, hd_star, prod_mem, mul_mem]
  have hC_star : star C.val = C.val := by simp [C, mul_comm]
  have hC_div (i : Fin 𝔰.ϱ) (hi : j ≤ i) : (C / d i).val ∈ P.integers := by
    have h_quot : C / d i = (∏ k ∈ ({k : Fin 𝔰.ϱ | j ≤ k.val} : Finset (Fin 𝔰.ϱ)).erase i, d k) *
        ∏ k : Fin 𝔰.ϱ with j ≤ k.val, star (d k) := by
      simp [C, hi, prod_mul_distrib, mul_div_right_comm, prod_erase_eq_div]
    simp [h_quot, hd_int, hd_star, prod_mem, mul_mem]
  have h_card : 2 * 2 * #{i : Fin 𝔰.ϱ | j ≤ i.val} ≤ 4 * 𝔰.n := by grind [card_finset_fin_le]
  change C.val ∈ P.integers ∧ star C.val = C.val ∧
      (∀ i : Fin 𝔰.ϱ, j ≤ i → (C / d i).val ∈ P.integers) ∧
      σ ^ (4 * 𝔰.n) ≤ P.modulus C
  refine ⟨hC, hC_star, hC_div, ?_⟩
  calc σ ^ (4 * 𝔰.n)
    _ ≤ ∏ i : Fin 𝔰.ϱ with j ≤ i.val, (σ ^ 2) ^ 2 := by
      simpa [← pow_mul] using pow_le_pow_right_of_le_one' hσ_le h_card
    _ ≤ ∏ i : Fin 𝔰.ϱ with j ≤ i.val, P.modulus (d i) ^ 2 :=
      prod_le_prod fun i hi ↦ pow_le_pow_left' (hd_modulus i (by simpa using hi)) 2
    _ = P.modulus C := by simp [C, sq]

open scoped Classical in
/-- The frame indices from `j` on for which the volume of the stable products is at most `σ²`. -/
noncomputable def smallStableProductIndices (F : PlaceData ι T (m + 1)) (j : ℕ)
    (σ : ℝ≥0∞) (y x : T.G) : Finset (Fin 𝔰.ϱ) :=
  univ.filter fun i : Fin 𝔰.ϱ ↦ j ≤ i.val ∧ volume (F.stableProducts i y x) ≤ σ ^ 2

/-- The first index passing the volume bound. -/
noncomputable def smallStableProductIndex {F : PlaceData ι T (m + 1)} {j : ℕ}
    {σ : ℝ≥0∞} {y x : T.G} (h : (smallStableProductIndices F j σ y x).Nonempty) : Fin 𝔰.ϱ :=
  Finset.min' _ h

lemma smallStableProductIndex_spec {F : PlaceData ι T (m + 1)} {j : ℕ} {σ : ℝ≥0∞}
    {y x : T.G} (h : (smallStableProductIndices F j σ y x).Nonempty) :
    j ≤ (smallStableProductIndex h).val ∧
      volume (F.stableProducts (smallStableProductIndex h) y x) ≤ σ ^ 2 := by
  have hi := Finset.min'_mem (smallStableProductIndices F j σ y x) h
  simpa only [smallStableProductIndices, smallStableProductIndex, Finset.mem_filter,
    Finset.mem_univ, true_and] using hi

/-- Let `F` be a large lattice datum with level unit `g`, let `Z` be a group between the congruence
subgroup of level `g` and the group of integral points, let `n = 𝔰.n`, and let `Γ` be the gauge of
scale `α`, in which size 1 means that `α` times the element lies in `integers` and
`Γ.loss = 2 / modulus α`. Let `c` divide every common denominator in `integers` of the entries of
`(x - 1) / g`, let `σ < 1` satisfy
`modulus c * Γ.loss ^ (10 * n * relativePositionSizeExponent 𝔰) ≤ σ ^ (400 n²)`, let `p`, `q`
be heads of length `j ≤ ϱ` for `Γ`, and let `g⁻¹` have size 1 if `j ≠ 0`. Suppose that the Bessel
vectors of `Z` at `y` and `y * x` are not orthogonal and that these two points, moved back by the
Weyl elements `weylElem j p` and `weylElem j q`, are near at `j`. Then for some `i ≥ j` the set
`F.stableProducts i y x`, the coordinates at the dual of e_i of the vectors that are stable at `y`
and `y * x`, has volume at most `σ ^ 2`. -/
theorem smallStableProductIndices_nonempty {F : PlaceData ι T (m + 1)} [h : IsLargeLatticeData F]
    {x y : T.G} (Z : F.IntermediateGroup) {j : ℕ} {p q : ℕ → Aˣ} {Γ : Gauge F} (hj : j ≤ 𝔰.ϱ)
    {α : Aˣ} {hα_mem : α.val ∈ integers} {hα_star : star α.val = α.val}
    (hΓ : Γ = h.gauge α hα_mem hα_star) (hp_head : Γ.IsHead j p) (hq_head : Γ.IsHead j q)
    (hg_size : j ≠ 0 → F.levelUnit⁻¹.val ∈ Γ.ofSize 1) {c : Aˣ} {σ : ℝ≥0∞} (hσ_lt : σ < 1)
    (hσ_bound : P.modulus c * Γ.loss ^ (10 * 𝔰.n * relativePositionSizeExponent 𝔰) ≤
      σ ^ (400 * 𝔰.n ^ 2))
    (h_den : ∀ ε : A, ε ∈ integers →
      (∀ i k : 𝔰.BesselIndex, ε * (F.levelUnit⁻¹.val • (x.val.val - 1)) i k ∈ integers) →
        c⁻¹.val * ε ∈ integers)
    (h_pair : ⟪Z.besselVector y, Z.besselVector (y * x)⟫_ℂ ≠ 0)
    (hp_near : F.IsNear j ((weylElem j p)⁻¹ * y))
    (hq_near : F.IsNear j ((weylElem j q)⁻¹ * (y * x))) :
    (smallStableProductIndices F j σ y x).Nonempty := by
  classical
  change ∃ i, i ∈ smallStableProductIndices F j σ y x
  simp only [smallStableProductIndices, Finset.mem_filter, Finset.mem_univ, true_and]
  by_contra! h_large
  -- Each ideal holds a unit `d i` lying in `integers` whose modulus bounds the volume of the ideal.
  have h_units (i : Fin 𝔰.ϱ) : ∃ d : Aˣ, d.val ∈ integers ∧ d.val ∈ F.stableProducts i y x ∧
      volume (F.stableProducts i y x) ≤ P.modulus d :=
    exists_unit_mem_stableProducts Z i x h_pair
  choose d hd_int hd_mem hd_vol using h_units
  have spec := selfAdjointCommonMultiple_spec hd_int hσ_lt.le fun i hi ↦
    (h_large i hi).le.trans (hd_vol i)
  set C := selfAdjointCommonMultiple j d
  obtain ⟨hC, hC_star, hC_div, hC_md⟩ := spec
  -- In the gauge of scale `α ^ (10 * 𝔰.n) * C` every `(d i)⁻¹`, `j ≤ i`, has size 1, so by
  -- `Gauge.hasMatrixSize_sub_one_of_stableProducts` the matrix
  -- `(x - 1) / g` has size `relativePositionSizeExponent 𝔰`.
  have h_scale : (α ^ (10 * 𝔰.n) * C).val ∈ integers := mul_mem (pow_mem hα_mem _) hC
  let Γ' : Gauge F :=
    h.gauge (α ^ (10 * 𝔰.n) * C) h_scale (by simp [hα_star, hC_star, mul_comm])
  have h_subset : Γ.ofSize (10 * 𝔰.n) ⊆ Γ'.ofSize 1 := by
    intro b hb
    have hb_int : α.val ^ (10 * 𝔰.n) * b ∈ integers := by simpa [hΓ] using hb
    simpa [Γ', mul_left_comm C.val, mul_assoc] using mul_mem hC hb_int
  have hd_inv (i : Fin 𝔰.ϱ) (hi : j ≤ i) : (d i)⁻¹.val ∈ Γ'.ofSize 1 := by
    simpa [Γ', mul_assoc, div_eq_mul_inv] using mul_mem (pow_mem hα_mem _) (hC_div i hi)
  have h_size : Γ'.HasMatrixSize (relativePositionSizeExponent 𝔰)
      (F.levelUnit⁻¹.val • (x.val.val - 1)) :=
    Γ'.hasMatrixSize_sub_one_of_stableProducts Γ hj hp_head hq_head hg_size (fun _ ↦ h_subset)
      (exists_mem_boxSet_hasMatrixSize_of_inner_ne_zero Z h_pair) hp_near hq_near
      fun i hi ↦ ⟨d i, hd_mem i, hd_inv i hi⟩
  -- That power of the scale is then a common denominator, so `c` divides it.
  have h_entries (i k : 𝔰.BesselIndex) :
      (α ^ (10 * 𝔰.n) * C).val ^ (relativePositionSizeExponent 𝔰) *
        (F.levelUnit⁻¹.val • (x.val.val - 1)) i k ∈
        integers :=
    h_size i k
  have h_dvd : c⁻¹.val * (α ^ (10 * 𝔰.n) * C).val ^ (relativePositionSizeExponent 𝔰) ∈ integers :=
    h_den _ (pow_mem h_scale _) h_entries
  have h_md : P.modulus (c⁻¹ * C ^ (relativePositionSizeExponent 𝔰)).val ≤
      Γ.loss ^ (10 * 𝔰.n * relativePositionSizeExponent 𝔰) := by
    refine Γ.modulus_le _ _ ?_
    simpa [hΓ, ← pow_mul, mul_left_comm c⁻¹.val, mul_pow] using h_dvd
  -- One more power of σ gives the strict comparison because σ < 1.
  have h_depth_exp : (4 * 𝔰.n) * relativePositionSizeExponent 𝔰 + 1 ≤ 400 * 𝔰.n ^ 2 := by
    have hn : 1 ≤ 𝔰.n := Nat.succ_pos _
    have hn_sq : 1 ≤ 𝔰.n ^ 2 := one_le_pow₀ hn
    have h_mul := Nat.mul_le_mul_left (4 * 𝔰.n) (relativePositionSizeExponent_le 𝔰)
    nlinarith only [hn_sq, h_mul]
  let X : ℝ≥0∞ := P.modulus (C ^ (relativePositionSizeExponent 𝔰)).val
  have hX_zero : X ≠ 0 := by simp [X]
  have hX_top : X ≠ ∞ := by simp [X]
  have hX_lt : X < X :=
    calc X = P.modulus c * P.modulus (c⁻¹ * C ^ (relativePositionSizeExponent 𝔰)).val := by
          simp [X, ← map_mul]
      _ ≤ σ ^ (400 * 𝔰.n ^ 2) := by grw [h_md, hσ_bound]
      _ ≤ σ * (σ ^ (4 * 𝔰.n)) ^ (relativePositionSizeExponent 𝔰) := by
        simpa only [← pow_mul, ← pow_succ'] using
          pow_le_pow_right_of_le_one' hσ_lt.le h_depth_exp
      _ ≤ σ * X := by grw [hC_md, ← map_pow, ← C.val_pow_eq_pow_val]
      _ < X := by simpa using ENNReal.mul_lt_mul_left hX_zero hX_top hσ_lt
  exact hX_lt.false

end IntegralPlace.IsLargeLatticeData

end PoincareMap.Floors

end
