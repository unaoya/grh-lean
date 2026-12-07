module

public import KeyTheorems.PoincareMap.LocalDensities.FinitePlaces.StandardLevel.LatticePlaceData
public import KeyTheorems.PoincareMap.DiscreteSeries.Bruhat.FloorConvolutions
public import KeyTheorems.PoincareMap.DiscreteSeries.Bruhat.FloorGroupConjugation
public import KeyTheorems.PoincareMap.DiscreteSeries.Bruhat.FloorGroups
public import KeyTheorems.PoincareMap.DiscreteSeries.Bruhat.FloorHeisenbergMeasures
public import KeyTheorems.PoincareMap.DiscreteSeries.Bruhat.FloorMeasures
public import Representations.UnitaryGroups.Adelic.HermitianIsometries.AdelicWittExtension
public import Representations.UnitaryGroups.Adelic.HermitianIsometries.EichlerIsometries

/-!
# Place data and gauges at a finite place from the lattice of integral vectors

The estimates on the tower of unitary groups are proved for an abstract place `A` (a
`PoincareMap.Floors.Place`) with a place datum (`PoincareMap.Floors.PlaceData`) and a gauge (`PoincareMap.Floors.Gauge`).
This file supplies these data at a finite place `PoincareMap.Floors.IntegralPlace`, whose ring of integers
is `integers`, from the lattice of integral vectors. A finite place in this sense may be a finite
set of finite places read as one ring.

* `PoincareMap.Floors.IntegralPlace.IsLatticeData`: the lattice datum.
* `PoincareMap.Floors.IntegralPlace.IsLargeLatticeData`,
  `PoincareMap.Floors.IntegralPlace.IsLargeLatticeData.gauge`: such a datum with rank bounds, a character
  trivial on traces and a unimodular group, and its gauges.
* `PoincareMap.Floors.IntegralPlace.IsLargeLatticeData.heisenbergMeasure_eq_floorModulus`,
  `PoincareMap.Floors.IntegralPlace.IsLargeLatticeData.ascConv_mconv_unitaryLevel_coset`: masses of the
  congruence subgroup `K(g)` and its cosets.
* `PoincareMap.Floors.IntegralPlace.IsLargeLatticeData.groupMeasure_boxSet_le`,
  `PoincareMap.Floors.IntegralPlace.IsLargeLatticeData.le_partialGroupMeasure_boxSet`,
  `PoincareMap.Floors.IntegralPlace.IsLargeLatticeData.isHaarMeasure_groupMeasure`: bounds for the mass of
  the group of integral isometries, and the fact that `F.groupMeasure` is a Haar measure.

The form `h` has Gram matrix `T.splitGram`: `ϱ` hyperbolic planes and a middle block `T`. The number
`ϱ` comes from the shape `𝔰`. `MatrixAlgebra.unitaryLevel integers g J` is the congruence subgroup `K(g)` of
the unitary group (integral elements congruent to `1` modulo `g`), `P.modulus u` is the factor by
which a unit `u` scales the volume, and `z` is the last vector of the frame e_0, …, e_(ϱ-1), z.

Notions from other files:
* `PoincareMap.latticeMiddleGram`: The Gram matrix of X₀ ⊕ Az in the basis x_i (i ≠ k₀), v, z, where
  v = x_{k₀}/p̄ + z/N and N = p p̄.
* `NumberFields.idealZeta`: The ideal zeta sum ∑ [R : I]^(−s) over the ideals I of finite index in R, for a
  natural number s, with values in [0, ∞].
* `PoincareMap.Floors.HyperbolicBasis`: A basis of the middle block made of a first hyperbolic pair, `m`
  more pairs and an orthonormal part indexed by `ι`.
* `MatrixAlgebra.Shape.Form.besselU`, `MatrixAlgebra.Shape.Form.besselH`: The block upper unitriangular isometries, and
  the isometries that fix all basis vectors outside X₀.

## Relation to the literature

Source: new. Part of the proof of the Poincaré map estimate, shown for this proof.

See `KeyTheorems.PoincareMap.MainTerm.OpenCellMoment` for the global estimate.
-/

open Analysis ClassField CyclotomicTower DiscreteSeries Existence MatrixAlgebra NumberFields ThetaFunction UnitaryGroups Weil

@[expose] public section

open PoincareMap

noncomputable section

namespace PoincareMap.Floors
open MatrixAlgebra.Floors

open Matrix MeasureTheory Measure ENNReal Sum Fintype PlaceData FloorGroups Pointwise Place
  SemilocalField Finset

variable {ι : Type} {𝔰 : Shape} [Fintype ι] [DecidableEq ι] {m : ℕ}
  {A : Type} [SemilocalField A] [StarRing A] [P : IntegralPlace A]
  {T : 𝔰.Form A} [IsHermitianUnit T.splitGram] {g : Aˣ} (F : PlaceData ι T m)

/-! ### Large lattice data: gauges and masses -/

namespace IntegralPlace.IsLargeLatticeData

variable {F : PlaceData ι T (m + 1)} [h : P.IsLargeLatticeData F]

/-- The close pairs of a large lattice datum are the pairs of integral vectors congruent modulo the
level. -/
theorem closePairs_eq : F.closePairs = P.congruentPairs 𝔰 F.levelUnit := by
  obtain ⟨-, -, -, h_close, -⟩ := h.volume_le_and_boxSet_closePairs_positions_eq
  exact h_close

/-- An integral unit `α` of `A` has `modulus α ≤ 1`, so `2 ≤ 2 / modulus α`. -/
lemma two_le_two_div_modulus {α : Aˣ} (hα : α.val ∈ integers) : 2 ≤ 2 / P.modulus α := by
  grw [modulus_le_one α hα, div_one]

/-- For a unit `α` of `A`, the inverse modulus of `α ^ j` is at most `(2 / modulus α) ^ j`. -/
lemma inv_modulus_pow_le (α : Aˣ) (j : ℕ) : (P.modulus (α ^ j).val)⁻¹ ≤ (2 / P.modulus α) ^ j := by
  grw [← one_le_two]
  simp [ENNReal.inv_pow]

include h in
/-- Let `F` be a large lattice datum with `m + 1` further pairs, so that the ideal zeta sum
`ζ = idealZeta P.integers m` is at most 2, and let `α` be an integral unit of `A`. The bound
`ζ * modulus (α ^ j) ^ (-n)`, which occurs for masses on quadrics, is at most `(2 / modulus α) ^ k`
if `j * n + 1 ≤ k`. -/
lemma idealZeta_mul_inv_modulus_pow_le {α : Aˣ} (hα : α.val ∈ integers) {j n k : ℕ}
    (hk : j * n + 1 ≤ k) :
    idealZeta P.integers m * (P.modulus (α ^ j).val)⁻¹ ^ n ≤ (2 / P.modulus α) ^ k := by
  have h_two : 2 ≤ 2 / P.modulus α := two_le_two_div_modulus hα
  have h_zeta : idealZeta P.integers m ≤ 2 := le_two_of_pow_le_ofReal h.zeta_le_and_le_card.1
  calc idealZeta P.integers m * (P.modulus (α ^ j).val)⁻¹ ^ n
    _ ≤ 2 / P.modulus α * ((2 / P.modulus α) ^ j) ^ n := by
      grw [h_zeta.trans h_two, inv_modulus_pow_le]
    _ = (2 / P.modulus α) ^ (j * n + 1) := by rw [← pow_mul, ← pow_succ']
    _ ≤ (2 / P.modulus α) ^ k := pow_le_pow_right₀ (one_le_two.trans h_two) hk

/-- The box of a large lattice datum is the group of integral isometries. -/
theorem boxSet_eq : F.boxSet = unitaryLevel integers 1 T.splitGram := by
  simp only [h.volume_le_and_boxSet_closePairs_positions_eq]

include h in
/-- If `F` is a large lattice datum (`P.IsLargeLatticeData F`), the Gram matrix `T.splitGram` is
hermitian and invertible over `integers`, that is, unimodular. -/
theorem isUnimodular_splitGram : IsUnimodular integers T.splitGram :=
  h.integral_data.1

/-- At a large lattice datum the basis matrix has entries in `integers`. -/
theorem isIntMatrix_basisMatrix : IsIntMatrix integers F.basisMatrix := by
  simp only [h.integral_data]

include h in
/-- At a large lattice datum with `m + 1` further hyperbolic pairs, the ideal zeta sum of
`P.integers` at `m` is at most `2`. -/
theorem idealZeta_le_two : idealZeta P.integers m ≤ 2 :=
  le_two_of_pow_le_ofReal h.zeta_le_and_le_card.1

include h in
/-- At a large lattice datum the form `T.splitGram` takes integral values on integral vectors. -/
theorem star_dotProduct_splitGram_mulVec_mem {v w : 𝔰.BesselIndex → A}
    (hv : v ∈ intVectors integers 𝔰.BesselIndex) (hw : w ∈ intVectors integers 𝔰.BesselIndex) :
    star v ⬝ᵥ T.splitGram *ᵥ w ∈ integers :=
  sum_mem fun i _ ↦ mul_mem (isAdelic.toIsStarStable.star_mem (hv i))
    (h.isUnimodular_splitGram.isIntMatrix.mulVec hw i)

include h in
/-- The quadrics of a block. The place datum has m + 1 further hyperbolic pairs, so a block has rank
2 m + 4. Its volume disintegrates along the standard form into an s-finite kernel, and on each
quadric the points y with u y integral, u a unit, have mass at most ζ |u|^(-(2 m + 3)), where ζ is
the ideal zeta sum `idealZeta P.integers m`. -/
lemma exists_kernel_isDisintegration_coordinateBox_le :
    ∃ q : ProbabilityTheory.Kernel (skewAdjoint A) (Fin F.blockRank → A),
      ProbabilityTheory.IsSFiniteKernel q ∧
      IsDisintegration volume 1 q ∧
      ∀ (β : skewAdjoint A) (u : Aˣ),
        q β (coordinateBox (Fin F.blockRank) {x : A | u.val * x ∈ P.integers}) ≤
          idealZeta P.integers m * (P.modulus u)⁻¹ ^ (2 * m + 3) := by
  have h_rank : 2 ≤ Fintype.card (Fin F.blockRank) := by simp [PlaceData.blockRank]
  obtain ⟨B, hB⟩ := P.exists_hyperbolic_basis h_rank
  exact ⟨P.standardQuadricKernel B, P.standardQuadricKernel_spec h.psi_add_star
    h.idealZeta_le_two (Fintype.card_fin _) (by lia) hB⟩

/-- For a large lattice datum `F`, the elements of `F.productDifferences` are integral. These are
the numbers (h(ω₁, ω'₁) - h(ω₂, ω'₂)) / g, where g = `F.levelUnit`, h is the form `T.splitGram`, and
(ω₁, ω₂), (ω'₁, ω'₂) are pairs in `F.closePairs`. -/
lemma mem_of_mem_productDifferences {c : A} (hc : c ∈ F.productDifferences) : c ∈ P.integers := by
  obtain ⟨z, hz, z', hz', rfl⟩ : ∃ z ∈ F.closePairs, ∃ z' ∈ F.closePairs,
      c = F.levelUnit⁻¹ * (star z.1 ⬝ᵥ T.splitGram *ᵥ z'.1 - star z.2 ⬝ᵥ T.splitGram *ᵥ z'.2) := hc
  rw [closePairs_eq] at hz hz'
  obtain ⟨hz_int, hz_cong⟩ := hz
  obtain ⟨hz'_int, hz'_cong⟩ := hz'
  obtain ⟨-, -, hg, -⟩ := h.integral_data
  -- Write `z.1 - z.2 = g • b` and `z'.1 - z'.2 = g • d` with `b` and `d` integral.
  let b : 𝔰.BesselIndex → A := F.levelUnit⁻¹.val • (z.1 - z.2)
  let d : 𝔰.BesselIndex → A := F.levelUnit⁻¹.val • (z'.1 - z'.2)
  have h_gap : F.levelUnit⁻¹ * (star z.1 ⬝ᵥ T.splitGram *ᵥ z'.1 - star z.2 ⬝ᵥ T.splitGram *ᵥ z'.2) =
      star z.1 ⬝ᵥ T.splitGram *ᵥ d + star b ⬝ᵥ T.splitGram *ᵥ z'.1 -
        F.levelUnit * star b ⬝ᵥ T.splitGram *ᵥ d := by
    have h_star : star F.levelUnit⁻¹.val = F.levelUnit⁻¹.val := by
      simp [← inverse_star_unit, F.star_levelUnit]
    simp only [b, d, mulVec_sub, mulVec_smul, star_smul, star_sub, h_star, smul_sub,
      dotProduct_sub, sub_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul]
    grind [F.levelUnit.mul_inv]
  rw [h_gap]
  exact sub_mem (add_mem (h.star_dotProduct_splitGram_mulVec_mem hz_int hz'_cong)
    (h.star_dotProduct_splitGram_mulVec_mem hz_cong hz'_int))
    (mul_mem hg (h.star_dotProduct_splitGram_mulVec_mem hz_cong hz'_cong))

/-- Let `F` be a large lattice datum, `x` an integral isometry, and `z = y⁻¹ u y k` with `u` in
`T.besselU` and `k` in `F.congruenceSubgroup`. Let `v` have `ϱ` rows, and let `σ` split
`F.FreeIndex` into `3 ϱ` excepted indices and `d` others, listed by `σ ∘ inr`. There is a matrix `V`
invertible over the integers such that every integral combination `ω` of its columns at these `d`
indices is in `F.commonVectors x z v`: `v ω = 0`, and (x⁻¹ w, (x z)⁻¹ w) is a close pair for the
vector `w = F.orthonormalPart *ᵥ ω`. -/
lemma exists_intGL_mulVec_mem_commonVectors {x y u k : T.G}
    (hx : x ∈ unitaryLevel integers 1 T.splitGram)
    (hu : u ∈ T.besselU) (hk : k ∈ F.congruenceSubgroup) (v : Matrix (Fin 𝔰.ϱ) F.FreeIndex A)
    {d : ℕ} (σ : SplitIndex 𝔰.ϱ (Fin 𝔰.ϱ) ⊕ Fin d ≃ F.FreeIndex)
    (ops : Option (ValuationPairOps P.integers) := none) :
    ∃ V ∈ intGL F.FreeIndex P.integers, ∀ t ∈ intVectors P.integers (Fin d),
      V.val.submatrix id (σ ∘ inr) *ᵥ t ∈ F.commonVectors x (y⁻¹ * u * y * k) v := by
  -- A column operation `V` clears `3 ϱ` rows outside `3 ϱ` columns: the rows of `v`, the last `ϱ`
  -- rows of `N`, and the first `ϱ` rows of `(u⁻¹ - 1) N`. `Y` has the other columns.
  let N : Matrix 𝔰.BesselIndex F.FreeIndex A := (y * x⁻¹).val.val * F.orthonormalPart
  let C : Matrix (Fin 𝔰.ϱ ⊕ Fin 𝔰.ϱ ⊕ Fin 𝔰.ϱ) F.FreeIndex A :=
    fromRows v (N ∘ inr ∘ inr ⊕ᵥ ((u⁻¹.val.val - 1) * N) ∘ inl)
  let indices := Function.Embedding.trans Function.Embedding.inl σ.toEmbedding
  obtain ⟨V, hV, h_clear⟩ := match ops with
    | some split => split.exists_clearCols C indices
    | none => isAdelic.isValuationPair.exists_mul_clear_cols C indices
  let Y : Matrix F.FreeIndex (Fin d) A := V.val.submatrix id (σ ∘ inr)
  have h_zero (a : Fin 𝔰.ϱ ⊕ Fin 𝔰.ϱ ⊕ Fin 𝔰.ϱ) (j : Fin d) : (C * Y) a j = 0 :=
    h_clear a (σ (inr j)) (by simp [indices])
  have h_orth : v * Y = 0 := ext fun a ↦ h_zero (inl a)
  -- `u⁻¹` fixes the columns of `N Y`: off the first rows it is the identity except in the last
  -- columns (`apply_inr_of_mem_besselU`), and these meet the last rows of `N Y`, which vanish
  have h_fix : (u⁻¹.val.val - 1) * N * Y = 0 := by
    ext (i | i) j
    · exact h_zero (inr (inr i)) j
    · have h_last (a : Fin 𝔰.ϱ) : (N * Y) (eStar a) j = 0 := h_zero (inr (inl a)) j
      have hu_inv : u⁻¹ ∈ T.besselU := inv_mem hu
      generalize u⁻¹ = u' at hu_inv ⊢
      simp [Matrix.mul_assoc, mul_apply (N := N * Y), apply_inr_of_mem_besselU hu_inv, h_last,
        Matrix.one_apply]
  -- so `(x z)⁻¹ = k⁻¹ y⁻¹ u⁻¹ y x⁻¹` acts on the columns as `k⁻¹ x⁻¹`
  let W : Matrix 𝔰.BesselIndex (Fin d) A := x⁻¹.val.val * (F.orthonormalPart * Y)
  have h_act : (x * (y⁻¹ * u * y * k))⁻¹.val.val * (F.orthonormalPart * Y) = k⁻¹.val.val * W := by
    rw [Matrix.mul_assoc, Matrix.sub_mul, Matrix.one_mul, sub_eq_zero] at h_fix
    calc
      _ = (k⁻¹ * y⁻¹).val.val * (u⁻¹.val.val * (N * Y)) := by simp [N, Matrix.mul_assoc]
      _ = (k⁻¹ * y⁻¹).val.val * (N * Y) := by rw [h_fix]
      _ = k⁻¹.val.val * W := by simp [N, W, Matrix.mul_assoc]
  have h_int : IsIntMatrix integers W :=
    (inv_mem hx).1.isIntMatrix.mul (by simp [mul_apply, h.isIntMatrix_basisMatrix _, Y,
      hV.isIntMatrix _, IsIntMatrix, mul_mem, sum_mem])
  have h_cong : IsIntMatrix integers (F.levelUnit⁻¹.val • (W - k⁻¹.val.val * W)) := by
    simpa [← smul_neg, Matrix.sub_mul, Units.smul_def] using ((inv_mem hk).2.mul h_int).neg
  refine ⟨V, hV, fun t ht ↦ ⟨?_, ?_⟩⟩
  · rw [mulVec_mulVec, h_orth, zero_mulVec]
  · rw [IsShortFrom, closePairs_eq]
    simp only [mulVec_mulVec]
    rw [h_act]
    exact ⟨h_int.mulVec ht, by simpa only [smul_mulVec, sub_mulVec] using h_cong.mulVec ht⟩

/-- Evaluate the common-vector bound using a matrix of common columns. -/
noncomputable def commonColumnBound {r : Type}
    (i : r) (Y : Matrix F.FreeIndex r A) (u : F.FreeIndex → A) : ℝ≥0∞ :=
  P.contentIndex i (Yᴴ *ᵥ u)

/-- Let `F` be a large lattice datum, `α` an integral unit of `A`, and `S` the sizes for which size
`j` means that `α ^ j * c` is integral. Let `x` be an integral isometry (`F.boxSet`), `z` a product
`y⁻¹ u y k` with `u` in `T.besselU` and `k` in `F.congruenceSubgroup` (`F.positions`), and
W = `F.commonVectors x z v`. Some measurable φ is an `IsCommonBound` with loss `2 / P.modulus α`:
φ(w) bounds 1 / vol ⟨w, W⟩ and the volume of the `c` with ⟨c w, W⟩ ⊆ `F.productDifferences`, and the
integral of `φ ^ F.volumeExponent` over the vectors of size `j` is at most
`(2 / P.modulus α) ^ (99 * 𝔰.n * (j + 1))`. -/
lemma exists_isCommonBound {α : Aˣ} (hα : α.val ∈ integers) {S : Size T}
    (hS : ∀ j : ℕ, S.ofSize j = {c : A | α ^ j * c ∈ integers}) {x z : T.G} (hx : x ∈ F.boxSet)
    (hz : z ∈ F.positions) (v : Matrix (Fin 𝔰.ϱ) F.FreeIndex A)
    (ops : Option (ValuationPairOps P.integers) := none) :
    ∃ φ : (F.FreeIndex → A) → ℝ≥0∞,
      F.IsCommonBound S (2 / P.modulus α) (F.commonVectors x z v) φ := by
  -- Take for φ(u) the content index of `Yᴴ u`, where the integral combinations of the columns of
  -- `Y` are common vectors.
  obtain ⟨-, hm, h_card⟩ := h.zeta_le_and_le_card
  simp only [h.volume_le_and_boxSet_closePairs_positions_eq] at hx hz
  obtain ⟨_, ⟨y, n, hn, rfl⟩, k, hk, rfl⟩ := Set.mem_mul.1 hz
  have σ : SplitIndex 𝔰.ϱ (Fin 𝔰.ϱ) ⊕ Fin (F.volumeExponent + (m + 5)) ≃ F.FreeIndex :=
    equivOfCardEq <| by
      simp only [volumeExponent, Fintype.card_sum, Fintype.card_fin]
      lia
  obtain ⟨V, hV, h_common⟩ : ∃ V ∈ intGL F.FreeIndex P.integers,
      ∀ t ∈ intVectors P.integers (Fin (F.volumeExponent + (m + 5))),
        V.val.submatrix id (σ ∘ inr) *ᵥ t ∈ F.commonVectors x (y⁻¹ * n * y * k) v :=
    h.exists_intGL_mulVec_mem_commonVectors hx hn hk v σ ops
  set Y : Matrix F.FreeIndex (Fin (F.volumeExponent + (m + 5))) A := V.val.submatrix id (σ ∘ inr)
  have h_adj (u : F.FreeIndex → A) (t : Fin (F.volumeExponent + (m + 5)) → A) :
      star u ⬝ᵥ Y *ᵥ t = star (Yᴴ *ᵥ u) ⬝ᵥ t := by
    simp [star_mulVec, dotProduct_mulVec]
  refine ⟨commonColumnBound 0 Y, ?_⟩
  unfold commonColumnBound
  refine ⟨by fun_prop, fun u ↦ le_iInf fun h_unit ↦ ?_,
    fun u ↦ le_iInf fun _ ↦ measure_mono fun c hc i ↦ ?_, fun j ↦ ?_⟩
  · -- if `t` is the content of `Yᴴ u`, the products of `u` with common vectors fill
    -- `star t • integers`
    obtain ⟨t, r, hr, hrt, ht⟩ : ∃ t : Aˣ, ∃ r ∈ intVectors integers _, r ⬝ᵥ Yᴴ *ᵥ u = t ∧
        ∀ c : A, (∀ j, c * (Yᴴ *ᵥ u) j ∈ integers) ↔ t * c ∈ integers := exists_content h_unit ops
    have h_vol : P.modulus (star t).val ≤ volume
        ((fun w : F.FreeIndex → A ↦ star u ⬝ᵥ w) '' F.commonVectors x (y⁻¹ * n * y * k) v) := by
      refine modulus_le_volume fun a ha ↦ ⟨Y *ᵥ (a • star r), h_common _ fun i ↦ ?_, ?_⟩
      · exact mul_mem ha (isAdelic.toIsStarStable.star_mem (hr i))
      · simp [star_dotProduct_star, h_adj, hrt, mul_comm]
    simpa [ht] using ENNReal.inv_le_inv.2 h_vol
  · -- test the condition on `c` at the `i`-th column of `Y`
    have h_mem : star (c • u) ⬝ᵥ Y *ᵥ Pi.single i 1 ∈ integers :=
      h.mem_of_mem_productDifferences (hc _ (h_common _ (single_mem_intVectors i)))
    have h_star : c * (Yᴴ *ᵥ u) i = star (star (c • u) ⬝ᵥ Y *ᵥ Pi.single i 1) := by
      rw [h_adj, dotProduct_single, mul_one, Pi.star_apply, star_star, mulVec_smul]
      rfl
    rw [h_star]
    exact isAdelic.toIsStarStable.star_mem h_mem
  · simp only [Size.vecsOfSize, hS]
    calc
      _ ≤ idealZeta P.integers m * (P.modulus (α ^ j).val)⁻¹ ^ (3 * 𝔰.ϱ + (m + 5)) :=
        lintegral_contentIndex_pow_le h.idealZeta_le_two σ 0 (α ^ j) hV
          ⟨by simp +arith, Fintype.card_fin _, by lia⟩ ops
      _ ≤ (2 / P.modulus α) ^ (99 * 𝔰.n * (j + 1)) :=
        h.idealZeta_mul_inv_modulus_pow_le hα (by rw [Shape.n] at hm ⊢; nlinarith)

/-- The gauge of scale `α` at a large lattice datum, for an integral self-conjugate unit `α` of `A`:
a number `x` has size `j` if `α ^ j * x` is integral, and the field `loss` is `2 / P.modulus α`. -/
@[simp]
def gauge (α : Aˣ := 1) (hα : α.1 ∈ integers := by simp)
    (sα : star α.1 = α := by simp [*] <;> ring)
    (ops : Option (ValuationPairOps P.integers) := none) :
    Gauge F where
  ofSize j := {x : A | α ^ j * x ∈ integers}
  loss := 2 / P.modulus α
  mul_mem_ofSize hx hy := by grind [integers.mul_mem hx hy]
  sum_mem_ofSize := by simp_all [pow_succ', mul_assoc, mul_sum, mul_mem, sum_mem]
  neg_mem_iff_and_star_mem_iff := by
             refine ⟨by simp, fun hx ↦ ?_, fun hx ↦ ?_⟩ <;> simpa [sα] using isAdelic.1.1 hx
  zero_one_mem_ofSize := by simp [pow_mem hα]
  splitGram_and_inv_mem := by
          simp [hα, h.integral_data.1.isIntMatrix _,
            h.integral_data.1.isUnit_det_and_isIntMatrix_inv.2 _, mul_mem]
  isCompact_ofSize j := isCompact_O.preimage_smul (α ^ j)
  two_le_loss := two_le_two_div_modulus hα
  loss_ne_top := by simp [div_eq_top]
  pairs_le := h.zeta_le_and_le_card.2.1
  one_le_kernelBound := by simp [data_normalised]
  levelUnit_mem_ofSize := by simp [hα, h.integral_data, mul_mem]
  hasMatrixSize_basisMatrix := by simp [hα, h.integral_data.2.1 _, Size.HasMatrixSize, mul_mem]
  traceOne_div_mem_ofSize := by simp [hα, data_normalised, mul_mem]
  hasMatrixSize_boxSet := by
          simp_all [h.volume_le_and_boxSet_closePairs_positions_eq, unitaryLevel, mem_intGL,
            -Sum.forall, Size.HasMatrixSize, mul_mem]
  mem_vecsOfSize_of_mem_closePairs ω₁ ω₂ hω := by
    rw [closePairs_eq] at hω
    exact ⟨fun i ↦ mul_mem (pow_mem hα 1) (hω.1 i), fun i ↦ mul_mem (pow_mem hα 1) (hω.2 i)⟩
  closePairUnit i := α ^ (i + 1)
  closePairUnit_spec i hM := by
    -- Take `c = α ^ (i + 1)`: one factor `α` clears the denominator `g`, the others those of the
    -- vectors.
    have h_inv : (α : A) ^ (i + 2) * (α ^ (i + 1))⁻¹.val = α := by
      rw [pow_succ', mul_assoc, ← Units.val_pow_eq_pow_val, Units.mul_inv, mul_one]
    refine ⟨by rwa [Set.mem_ofPred, h_inv], fun ω₁ h₁ ω₂ h₂ ↦ ?_⟩
    rw [closePairs_eq]
    refine ⟨fun k ↦ by simpa [pow_succ', mul_assoc] using mul_mem hα (h₁ k), fun k ↦ ?_⟩
    convert integers.mul_mem hM (integers.sub_mem (h₁ k) (h₂ k)) using 1
    simp
    ring
  modulus_le j u hu := (inv_modulus_pow_le α j).trans'
         (by simpa [mul_comm] using modulus_le_one (α ^ j * u) hu)
  volume_ofSize_le j := (volume_setOf_mul_mem (α ^ j)).trans_le <| (inv_modulus_pow_le α j).trans <|
    by
           bound [one_le_two.trans (two_le_two_div_modulus hα)]
  two_mul_blockRank_le := by
    obtain ⟨-, hm, h_rank⟩ := h.zeta_le_and_le_card
    simp only [blockRank]
    lia
  exists_blockKernel := by
                 obtain ⟨l, h_sfinite, h_dis, h_mass⟩ :=
                   h.exists_kernel_isDisintegration_coordinateBox_le
                 exact ⟨l, h_sfinite, h_dis, fun β j ↦
                   (h_mass β (α ^ j)).trans
                     (h.idealZeta_mul_inv_modulus_pow_le hα (by simp only [blockRank]; nlinarith))⟩
  exists_commonBound _ hx _ hz v := h.exists_isCommonBound hα (fun _ ↦ rfl) hx hz v ops

include h in
/-- At a large lattice datum `F`, let `g` be an integral self-conjugate unit of `A`, `a < 𝔰.ϱ`, and
`S` a subgroup of the unipotent group `unipotentBelow a` of the floors below `a`. Some `u ∈ S` moves
the point `P.heisenbergElem a (v, β)` of the Heisenberg group of floor `a` into the congruence
subgroup `unitaryLevel integers g T.splitGram` exactly when every entry of `g⁻¹ * v` and also
`g⁻¹ * β` are integral. -/
lemma exists_mul_heisenbergElem_mem_unitaryLevel_iff
    (hg : g.val ∈ integers ∧ star g.val = g) (a : Fin 𝔰.ϱ) {S : Subgroup T.G}
    (hS : S ≤ unipotentBelow a) (v : {i : 𝔰.BesselIndex // a + 1 ≤ floorOf i} → A)
    (β : skewAdjoint A) :
    (∃ u ∈ S, u * P.heisenbergElem (T := T) a (v, β) ∈ unitaryLevel integers g T.splitGram) ↔
      (∀ i : {i : 𝔰.BesselIndex // a + 1 ≤ floorOf i}, g⁻¹.val * v i ∈ integers) ∧
      g⁻¹.val * (β : A) ∈ integers := by
  -- Write the extension of `v` by zero as `g • w`; then `v / g` is integral if and only if `w` is.
  obtain ⟨w, hw⟩ : ∃ w : 𝔰.BesselIndex → A, g • w = inclMatrix A Subtype.val *ᵥ v :=
    MulAction.surjective g _
  have h_int : (∀ i, g⁻¹.val * v i ∈ integers) ↔ w ∈ intVectors integers 𝔰.BesselIndex := by
    rw [← inv_smul_smul g w, hw]
    simp [inclMatrix_val_mulVec, dite_mem, intVectors, Units.smul_def]
  obtain ⟨hg_mem, hg_star⟩ := hg
  rw [h_int]
  constructor
  · -- In the gauge of scale `1`, the column of `e*_a` gives `w` and `(β - τ h(v, v)) / g`.
    rintro ⟨u, hu, -, h_cong⟩
    obtain ⟨hw_int, hβ⟩ := h.gauge.mem_vecsOfSize_and_mem_ofSize_of_heisenbergElem (i := 0) (u := g)
      (t := (v, β)) ⟨u, hS hu, fun i ↦ by simpa [Units.smul_def] using h_cong i (eStar a)⟩
    rw [← hw] at hw_int hβ
    replace hw_int : w ∈ intVectors integers 𝔰.BesselIndex := fun i ↦ by
      simpa [Units.smul_def] using hw_int i
    replace hβ : g⁻¹.val * (β : A) - P.element * g * star w ⬝ᵥ T.splitGram *ᵥ w ∈ integers := by
      simpa [Units.smul_def, mulVec_smul, hg_star, mul_sub, mul_left_comm, mul_assoc] using hβ
    have h_form : P.element * g * star w ⬝ᵥ T.splitGram *ᵥ w ∈ integers := by
      simp [data_normalised, mul_mem, hg_mem, h.star_dotProduct_splitGram_mulVec_mem hw_int hw_int]
    exact ⟨hw_int, by simpa using add_mem hβ h_form⟩
  · -- Take `u = 1`: with `e = e_a`, the Eichler map minus `1`, divided by `g`, is
    -- `(w - s e) h(e, ·) - e h(w, ·)` with `s` integral.
    rintro ⟨hw_int, hβ⟩
    let e : 𝔰.BesselIndex → A := Pi.single (inl a) 1
    let s : A := P.element * g * star w ⬝ᵥ T.splitGram *ᵥ w - g⁻¹.val * (β : A)
    have hJ : IsIntMatrix integers T.splitGram := h.isUnimodular_splitGram.isIntMatrix
    have he : e ∈ intVectors integers 𝔰.BesselIndex := single_mem_intVectors _
    have hs : s ∈ integers := sub_mem (mul_mem (mul_mem data_normalised.1 hg_mem)
      (h.star_dotProduct_splitGram_mulVec_mem hw_int hw_int)) hβ
    have hws : w - s • e ∈ intVectors integers 𝔰.BesselIndex :=
      fun i ↦ sub_mem (hw_int i) (mul_mem hs (he i))
    have h_param : P.element * star (g • w) ⬝ᵥ T.splitGram *ᵥ (g • w) - (β : A) = g * s := by
      simp [s, Units.smul_def, mulVec_smul, hg_star, mul_sub, mul_left_comm, mul_assoc]
    have h_eichler : eichlerMap T.splitGram e (-(g • w)) (g * s) - 1 =
        g • (vecMulVec (w - s • e) (star e ᵥ* T.splitGram) -
          vecMulVec e (star w ᵥ* T.splitGram)) := by
      ext i j
      simp only [eichlerMap, Units.smul_def, star_neg, star_smul, hg_star, neg_vecMul, smul_vecMul,
        Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, vecMulVec_apply, Pi.add_apply,
        Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
      ring
    refine ⟨1, S.one_mem, h.isUnimodular_splitGram.mem_unitaryLevel hg_mem ?_⟩
    simp only [one_mul, TraceOne.heisenbergElem, ← hw]
    change IsIntMatrix integers (g⁻¹ • (eichlerMap T.splitGram e (-(g • w)) _ - 1))
    rw [h_param, h_eichler, inv_smul_smul]
    exact .sub (isIntMatrix_vecMulVec_star_vecMul hJ hws he)
      (isIntMatrix_vecMulVec_star_vecMul hJ he hw_int)

/-- For a large lattice datum, an integral self-conjugate unit `g` of `A`, `a < ϱ` and a subgroup
`S` of the unipotent group `unipotentBelow a` of the floors below `a`, the set `S·K(g)` has mass
`F.floorModulus a g = modulus g ^ (𝔰.k + 1 + 2(ϱ − a − 1) + 1/2)` for the measure
`heisenbergMeasure a` of the Heisenberg group of floor `a`. -/
theorem heisenbergMeasure_eq_floorModulus (hg : g.val ∈ integers ∧ star g.val = g) (a : Fin 𝔰.ϱ)
    {S : Subgroup T.G} (hS : S ≤ unipotentBelow a) :
    heisenbergMeasure a
        {y : U T.splitGram | ∃ u ∈ S, u * (y * 1) ∈ unitaryLevel integers g T.splitGram} =
      F.floorModulus a g := by
  -- `heisenbergMeasure a` is the image of `dv dβ` under the Heisenberg chart, and the preimage of
  -- `S·K(g)` is a box.
  have h_chart : P.heisenbergElem (T := T) a ⁻¹'
      {y : U T.splitGram | ∃ u ∈ S, u * (y * 1) ∈ unitaryLevel integers g T.splitGram} =
      Set.univ.pi (fun _ ↦ {x : A | g⁻¹.val * x ∈ integers}) ×ˢ
        {β : skewAdjoint A | g⁻¹.val * (β : A) ∈ integers} := by
    ext ⟨v, β⟩
    simpa only [Set.mem_preimage, Set.mem_ofPred, mul_one, Set.mem_prod, Set.mem_univ_pi] using
      h.exists_mul_heisenbergElem_mem_unitaryLevel_iff hg a hS v β
  have h_star : star g⁻¹.val = g⁻¹.val := by simp [← inverse_star_unit, hg]
  -- each coordinate of floor above `a` contributes `modulus g`, and `β` contributes
  -- `modulus g ^ (1 / 2)`
  rw [heisenbergMeasure, dite_eq_left a.is_lt,
    map_apply (by fun_prop) measurableSet_exists_mul_mem_level, h_chart, prod_prod,
    skewMeasure_setOf_mul_mem g⁻¹ h_star, volume_pi_pi, prod_const, Finset.card_univ,
    card_subtype_succ_le_floorOf_eq]
  simp [floorModulus, inv_rpow]

/-- For a large lattice datum `F` (`P.IsLargeLatticeData F`), a self-conjugate unit `g` of `A` in
`integers`, and `j ≤ 𝔰.ϱ` (the number of hyperbolic planes), the convolution
`ascConv heisenbergMeasure j` of the Heisenberg measures `heisenbergMeasure l`, `l < j`, gives the
congruence subgroup `unitaryLevel integers g T.splitGram` the mass `∏ l < j, F.floorModulus l g`.
Each factor is
|g|^(r+1/2), where r is the rank of the vector part of floor `l`. -/
theorem ascConv_unitaryLevel (hg : g.val ∈ integers ∧ star g.val = g) (j : ℕ) (hj : j ≤ 𝔰.ϱ) :
    ascConv heisenbergMeasure j (unitaryLevel integers g T.splitGram : Set (U T.splitGram)) =
      ∏ l ∈ Finset.range j, F.floorModulus l g := by
  induction j with
  | zero => simp [ascConv]
  | succ j ih =>
    -- unfolding splits off the factor `heisenbergMeasure j`, of mass `F.floorModulus j g`
    rw [prod_range_succ, ← ih (by lia), ← heisenbergMeasure_eq_floorModulus hg ⟨j, hj⟩ le_rfl,
      ← ascConv_mconv_unfolding]
    simp [ascConv]

variable {c : T.G} {θ : Measure T.G} [SFinite θ]

/-- Unfolding over all floors. Let `F` be a large lattice datum and `g` a self-conjugate unit of `A`
in `integers`. Write `K(g) = unitaryLevel integers g T.splitGram`. Then the convolution
`ascConv heisenbergMeasure (𝔰.ϱ + 2) ∗ₘ θ` gives the coset `K(g) c⁻¹` the mass
`∏ l < 𝔰.ϱ, F.floorModulus l g` times the `θ`-mass of `𝖴 K(g) c⁻¹`. Here `𝖴` is the Bessel unipotent
group `T.besselU`. -/
theorem ascConv_mconv_unitaryLevel_coset (hg : g.val ∈ integers ∧ star g.val = g) :
    (ascConv heisenbergMeasure (𝔰.ϱ + 2) ∗ₘ θ)
        {y : T.G | y * c ∈ unitaryLevel integers g T.splitGram} =
      (∏ l ∈ Finset.range 𝔰.ϱ, F.floorModulus l g) *
        θ {y : T.G | ∃ u ∈ T.besselU, u * (y * c) ∈ unitaryLevel integers g T.splitGram} := by
  -- The two top floors contribute the unit mass at `1`.
  have h_top : ascConv (T := T) heisenbergMeasure (𝔰.ϱ + 2) = ascConv heisenbergMeasure 𝔰.ϱ := by
    simp [ascConv]
  rw [ascConv_mconv_unfolding, h_top, h.ascConv_unitaryLevel hg 𝔰.ϱ le_rfl]
  simp [unipotentBelow_eq_besselU]

/-- For a large lattice datum `F` at a finite place, the box `F.boxSet`, which is the group of
integral isometries, has `F.groupMeasure`-mass at most `1 + 2⁻¹ ^ n`, where `n = ϱ + 1`. -/
theorem groupMeasure_boxSet_le : F.groupMeasure F.boxSet ≤ ENNReal.ofReal (1 + 2⁻¹ ^ 𝔰.n) := by
  -- Unfolding at level `1` bounds `F.groupMeasure F.boxSet` by the mass of the frames near the box,
  -- and each of the `𝔰.n` floors contributes at most `idealZeta P.integers m`: for the gauge of
  -- scale `1` every `ofSize j` is `P.integers`, of volume `1`.
  have h_floor (l : Fin 𝔰.n) : F.FloorMassLe l (idealZeta P.integers m) 1 := by
    -- Solve the equation in a block. The other coordinates are free in `P.integers`.
    obtain ⟨q, _, h_dis, h_mass⟩ := h.exists_kernel_isDisintegration_coordinateBox_le
    let blk' := h.gauge.firstBlockIndex
    let blk := h.gauge.secondBlockIndex
    have h_inj := h.gauge.blockIndices_spec
    have h_blocks : Function.Injective (blk' ⊕ᵥ blk) := h_inj.comp inr_injective
    have h_blk : Function.Injective blk := h_blocks.comp inr_injective
    -- `mid` places the orthonormal indices among the indices of the hyperbolic form
    let mid : ι → FloorPairs l (m + 1) ⊕ ι ⊕ FloorPairs l (m + 1) := inr ∘ inl
    have h_mid : Function.Injective mid := inr_injective.comp inl_injective
    refine h.gauge.floorMassLe_one_of_le l fun β ↦ ?_
    have h_solved : IsSolvedIn (inr ∘ mid ∘ blk)
        (quadricMeasure (hyperbolicGram (FloorPairs l (m + 1)) (1 : Matrix ι ι A)) β) P.integers
        (idealZeta P.integers m) := by
      refine h_dis.isSolvedIn_quadricMeasure (h_mass := fun b ↦ by simpa using h_mass b 1)
        (hT := ?_) (h_inj := h_mid.comp h_blk) (h_orth := ?_) β
      · simp [fromBlocks_conjTranspose, conjTranspose_fromRows_eq_fromCols_conjTranspose,
          conjTranspose_fromCols_eq_fromRows_conjTranspose]
      · rintro i (k | k | k) <;> simp [mid, Matrix.one_apply]
    have h_disjoint : Function.Injective ((inr ∘ mid ∘ blk') ⊕ᵥ (inr ∘ mid ∘ blk) :
        Fin F.blockRank ⊕ Fin F.blockRank →
          Fin 2 ⊕ FloorPairs l (m + 1) ⊕ ι ⊕ FloorPairs l (m + 1)) := by
      simpa only [comp_elim] using inr_injective.comp (h_mid.comp h_blocks)
    simpa [SemilocalField.volume_O, volume_coordinateBox, Size.vecsOfSize, -Sum.forall] using!
      h_solved.setLIntegral_le isOpen_O.measurableSet h_disjoint measurable_one
  calc F.groupMeasure F.boxSet
    _ ≤ F.quotientMeasureFrom 0 {g : T.G | F.IsNear (𝔰.ϱ + 2) (g * 1)} := by
      simpa [h.boxSet_eq, floorModulus, IsNear, partialGroupMeasure_zero_eq] using
        (h.ascConv_mconv_unitaryLevel_coset (g := 1) (c := 1) (by simp)).le
    _ ≤ idealZeta P.integers m ^ 𝔰.n := F.quotientMeasureFrom_isNear_le h_floor 0 1
    _ ≤ ENNReal.ofReal (1 + 2⁻¹ ^ 𝔰.n) := h.zeta_le_and_le_card.1

/-- The box of a large lattice datum is a group, so its mass for a convolution `σ ∗ₘ θ` is at least
the product of its masses for `σ` and `θ`. -/
lemma mul_le_mconv_boxSet (σ θ : Measure T.G) [SFinite θ] :
    σ F.boxSet * θ F.boxSet ≤ (σ ∗ₘ θ) F.boxSet := by
  grw [← prod_prod, mconv, ← le_map_apply (by fun_prop), boxSet_eq]
  exact measure_mono fun z ⟨hz₁, hz₂⟩ ↦ mul_mem hz₁ hz₂

/-- Let `F` be a large lattice datum. The measure `weylLaw l` is the image of `modulus c ^ d dc`
under `c ↦ (floorWeyl l c)⁻¹`, for a natural number `d` depending on the floor `l`. It gives the box
`F.boxSet` mass at least the volume of `P.intUnits`, the set of units of the ring of integers. -/
lemma volume_intUnits_le_weylLaw_boxSet (l : ℕ) : volume P.intUnits ≤ weylLaw l F.boxSet := by
  -- For a unit `u` of `P.integers` the Weyl element `floorWeyl l u` lies in the box, and the
  -- density `modulus u ^ d` is at least `1`.
  have h_mem : P.intUnits ⊆ (fun c : A ↦ (floorWeyl (T := T) l c)⁻¹) ⁻¹' F.boxSet := by
    rintro _ ⟨hu, u, hu_inv, rfl⟩
    rw [boxSet_eq]
    refine inv_mem (h.isUnimodular_splitGram.mem_unitaryLevel integers.one_mem ?_)
    simp [floorWeyl, weylOn, Matrix.one_apply, hu, hu_inv, IsIntMatrix, ite_mem,
      IsStarStable.star_mem, sub_mem]
  have h_density (d : ℕ) : ∀ c ∈ P.intUnits, 1 ≤ P.modulus c ^ d := by
    rintro _ ⟨-, u, hu_inv, rfl⟩
    exact one_le_pow₀ (by simpa using modulus_le_one _ hu_inv)
  let d : ℕ := 𝔰.k + 1 + 2 * (𝔰.ϱ - (l + 1))
  calc volume P.intUnits
    _ ≤ ∫⁻ c in P.intUnits, P.modulus c ^ d := by
      grw [← meas_le_lintegral₀ (by fun_prop) (h_density d), restrict_eq_self _ subset_rfl]
    _ ≤ volume.withDensity (fun c : A ↦ P.modulus c ^ d) P.intUnits := withDensity_apply_le _ _
    _ ≤ volume.withDensity (fun c : A ↦ P.modulus c ^ d)
          ((fun c : A ↦ (floorWeyl (T := T) l c)⁻¹) ⁻¹' F.boxSet) := measure_mono h_mem
    _ ≤ weylLaw l F.boxSet := le_map_apply (by fun_prop) _

/-- Let `F` be a large lattice datum at a finite place. Let `l + i = 𝔰.ϱ`. The measure
`F.partialGroupMeasure l (i + 2)` convolves the Heisenberg and floor measures of the `i + 2` floors
from `l` on. It gives the box `F.boxSet`, the group of integral isometries, mass at least
`volume P.intUnits ^ (i + 1)`. -/
theorem le_partialGroupMeasure_boxSet (i l : ℕ) (hl : l + i = 𝔰.ϱ) :
    volume P.intUnits ^ (i + 1) ≤ F.partialGroupMeasure l (i + 2) F.boxSet := by
  -- Each floor contributes at least `volume P.intUnits`; descend from the top floor.
  induction i generalizing l with
  | zero =>
    obtain rfl : l = 𝔰.ϱ := hl
    obtain ⟨h_theta, -, h_norm, -⟩ := h.volume_le_and_boxSet_closePairs_positions_eq
    calc volume P.intUnits ^ (0 + 1)
      _ ≤ F.measureH F.boxSet * F.topFloorMeasure F.boxSet := by simpa [h_norm] using h_theta
      _ ≤ (F.measureH ∗ₘ F.topFloorMeasure) F.boxSet := h.mul_le_mconv_boxSet _ _
      _ = F.partialGroupMeasure 𝔰.ϱ (0 + 2) F.boxSet := by simp [descConv, floorMeasure]
  | succ i ih =>
    have h_eta : heisenbergMeasure l F.boxSet = 1 := by
      simpa [floorModulus, ← h.boxSet_eq] using
        h.heisenbergMeasure_eq_floorModulus (g := 1) (by simp) ⟨l, by lia⟩ bot_le
    calc volume P.intUnits ^ (i + 1 + 1)
      _ ≤ F.partialGroupMeasure (l + 1) (i + 2) F.boxSet *
          (heisenbergMeasure l F.boxSet * (weylLaw l F.boxSet * heisenbergMeasure l F.boxSet)) := by
        rw [h_eta, mul_one, one_mul, pow_succ]
        exact mul_le_mul' (ih (l + 1) (by lia)) (h.volume_intUnits_le_weylLaw_boxSet l)
      _ ≤ (F.partialGroupMeasure (l + 1) (i + 2) ∗ₘ
            (heisenbergMeasure l ∗ₘ (weylLaw l ∗ₘ heisenbergMeasure l))) F.boxSet := by
        grw [h.mul_le_mconv_boxSet, h.mul_le_mconv_boxSet, h.mul_le_mconv_boxSet]
      _ = F.partialGroupMeasure l (i + 1 + 2) F.boxSet := by
        have hl_lt : l < 𝔰.ϱ := by lia
        simp [descConv, floorMeasure, hl_lt]

/-- For a large lattice datum, `F.groupMeasure` is a Haar measure. -/
instance isHaarMeasure_groupMeasure : F.groupMeasure.IsHaarMeasure := by
  -- `F.groupMeasure` is right invariant, so it is a multiple `d • ν` of a unimodular Haar measure
  let ν := F.unimodularMeasure
  let : ν.IsHaarMeasure := h.unimodular_spec.1
  let : ν.IsMulRightInvariant := h.unimodular_spec.2
  let d := rightHaarScale ν F.groupMeasure
  have hd : F.groupMeasure = d • ν := rightHaarScale_spec ν F.isMulRightInvariant_groupMeasure
  have hd_zero : d ≠ 0 := fun h_zero ↦ by simp [h_zero, partialGroupMeasure_ne_zero] at hd
  -- `d` is finite because the box has finite mass for `F.groupMeasure` and non-zero mass for `ν`
  have hd_top : d ≠ ∞ := by
    intro h_top
    have h_box : ν F.boxSet ≠ 0 := by
      rw [boxSet_eq]
      exact unitaryLevel_open_compact.1.measure_ne_zero ν ⟨1, one_mem _⟩
    simpa [hd, h_top, h_box] using h.groupMeasure_boxSet_le
  rw [hd]
  exact .smul _ hd_zero hd_top

end IntegralPlace.IsLargeLatticeData

end PoincareMap.Floors

end
