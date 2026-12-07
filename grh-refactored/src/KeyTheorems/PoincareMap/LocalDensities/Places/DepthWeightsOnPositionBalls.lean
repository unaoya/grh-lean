module

public import KeyTheorems.PoincareMap.LocalDensities.Places.InverseDepthWeights
public import KeyTheorems.PoincareMap.DiscreteSeries.Bruhat.FloorConvolutions
public import KeyTheorems.PoincareMap.DiscreteSeries.Bruhat.FloorGroupConjugation
public import KeyTheorems.PoincareMap.DiscreteSeries.Bruhat.FloorGroups
public import KeyTheorems.PoincareMap.DiscreteSeries.Bruhat.FloorHeisenbergMeasures
public import KeyTheorems.PoincareMap.DiscreteSeries.Bruhat.FloorMeasures

/-!
# The depth weight on a position ball

At each floor, integrating the depth weight costs a factor `positionFloorIntegralBound`, made of the
floor modulus, the kernel bound and the gauge loss. Multiplying those factors controls
the integral along the first floors on the position ball.

## Main definitions and results

* `positionFloorIntegralBound` is the bound for the contribution of one floor.
* `lintegral_depthWeight_le` gives the bound on the position ball.

## Relation to the literature

Source: new. Part of the proof of the Poincaré map estimate, shown for this proof.
-/

open Analysis MatrixAlgebra NumberFields UnitaryGroups

@[expose] public section

open PoincareMap

namespace PoincareMap.Floors.Gauge
open MatrixAlgebra.Floors

open Matrix MeasureTheory BesselIndex ENNReal Fintype FloorGroups ProbabilityTheory Size Set
  PlaceData U
  Place Finset

variable {A ι : Type} [CommRing A] [StarRing A] [TopologicalSpace A] [MeasureSpace A] [P : Place A]
  {𝔰 : Shape} [Fintype ι] [DecidableEq ι] {m j : ℕ} {T : 𝔰.Form A} [IsHermitianUnit T.splitGram]
  {F : PlaceData ι T m} (Γ : Gauge F) {x : T.G} (a : Fin 𝔰.ϱ) {p : ℕ → Aˣ}

/-- The integral bound for floor l on the position ball: |M|^(r_l+1/2) c^(rank X') Λ^(4900 n),
where |M|^(r_l+1/2) = `F.floorModulus l`, c = `P.kernelBound` and X' has the basis `F.FreeIndex`.
The name `floorConst` referred to this one-floor contribution. -/
noncomputable def positionFloorIntegralBound (l : ℕ) : ℝ≥0∞ :=
  F.floorModulus l * P.kernelBound ^ Fintype.card F.FreeIndex * Γ.loss ^ (4900 * 𝔰.n)

/-- The one-floor depth integral estimate fits within the position-ball bound. -/
lemma floorModulus_mul_lossPow_le_positionFloorIntegralBound (l : ℕ) :
    F.floorModulus l * Γ.loss ^ (4600 * 𝔰.n) ≤ Γ.positionFloorIntegralBound l := by
  grw [positionFloorIntegralBound, ← Γ.one_le_kernelBound, one_pow, mul_one]
  gcongr
  · exact Γ.one_le_loss
  · norm_num

/-- An identity for the Heisenberg group of floor a. Let ⟨·, ·⟩ be the form of `T.splitGram`. For
t = (ω, β) let n = `P.heisenbergElem a t`, with ω extended by zero. Let ζ, ζ' be congruent modulo
the e_b, b < a, and let o be orthogonal to the e_b, b ≤ a. Then ⟨ζ, o⟩ - ⟨n⁻¹ ζ', o⟩ is the
conjugate of ⟨e_a, ζ⟩ = `ζ (eStar a)` times ⟨ω, o⟩. -/
lemma form_sub_form_heisenbergElem_inv_mulVec {ζ ζ' o : 𝔰.BesselIndex → A}
    (h_congr : CongrBelow a ζ ζ') (ho : IsOrthogonalBelow (a + 1) o)
    (t : ({i : 𝔰.BesselIndex // a + 1 ≤ floorOf i} → A) × skewAdjoint A) :
    star ζ ⬝ᵥ T.splitGram *ᵥ o -
        star ((P.heisenbergElem (T := T) a t)⁻¹.val.val *ᵥ ζ') ⬝ᵥ T.splitGram *ᵥ o =
      star (ζ (eStar a)) * star (inclMatrix A Subtype.val *ᵥ t.1) ⬝ᵥ T.splitGram *ᵥ o := by
  set n : T.G := P.heisenbergElem a t with hn
  set ω : 𝔰.BesselIndex → A := inclMatrix A Subtype.val *ᵥ t.1 with hω
  have h_move : n *ᵥ o = o - (star ω ⬝ᵥ T.splitGram *ᵥ o) • Pi.single (Sum.inl a) 1 := by
    simp [hn, hω, heisenbergElem_mulVec, ho a a.val.lt_succ_self, sub_eq_add_neg]
  have h_unitary : star ((n⁻¹ : T.G) *ᵥ ζ') ⬝ᵥ T.splitGram *ᵥ o =
      star ζ' ⬝ᵥ T.splitGram *ᵥ n *ᵥ o := by
    simpa using (form_mulVec_mulVec n ((n⁻¹ : T.G) *ᵥ ζ') o).symm
  have h_lift : star ζ' ⬝ᵥ T.splitGram *ᵥ o = star ζ ⬝ᵥ T.splitGram *ᵥ o :=
    h_congr.form_eq_left (fun b hb ↦ ho b (hb.trans a.val.lt_succ_self)) a.isLt.le
  have h_frame : star ζ' ⬝ᵥ T.splitGram *ᵥ Pi.single (Sum.inl a) 1 = star (ζ (eStar a)) := by
    simp [splitGram_col, h_congr.apply_eStar a.isLt.le]
  rw [h_unitary, h_move, mulVec_sub, mulVec_smul, dotProduct_sub, dotProduct_smul, h_lift, h_frame]
  simp [mul_comm]

/-- The translates under U_(<l) of the points that are close to g: the z for which g⁻¹ ν z is a
close position for some ν in U_(<l). -/
def closeBelow (l : ℕ) (g : T.G) : Set T.G :=
  {z : T.G | ∃ ν ∈ unipotentBelow l, g⁻¹ * (ν * z) ∈ Γ.positionsOfSize}

/-- Two points of the position ball: if g lies in the box K = `F.boxSet` and x, y lie in the
position ball (`Γ.positionsOfSize`), then all entries of (g x (g y)⁻¹ - 1) / M have size 14, where
M = `F.levelUnit` is the level. -/
lemma hasMatrixSize_mul_inv_sub_one {g x y : T.G} (hg : g ∈ F.boxSet) (hx : x ∈ Γ.positionsOfSize)
    (hy : y ∈ Γ.positionsOfSize) :
    Γ.HasMatrixSize 14 (F.levelUnit⁻¹.val • ((g * x * (g * y)⁻¹).val.val - 1)) := by
  have hx_size : Γ.HasMatrixSize 1 (F.levelUnit⁻¹.val • (x.val.val - 1)) := hx.2
  have hy_size : Γ.HasMatrixSize 1 (F.levelUnit⁻¹.val • (y.val.val - 1)) := hy.2
  -- `y = M ((y - 1) / M) - (-1)` has size `3`, so `g y` has size `5` and its inverse size `9`.
  have hy_entries : Γ.HasMatrixSize 3 y.val.val := by
    intro a b
    have h_sub_one : F.levelUnit.val * (F.levelUnit⁻¹.val • (y.val.val - 1)) a b ∈ Γ.ofSize 2 :=
      Γ.mul_mem_ofSize Γ.levelUnit_mem_ofSize (hy_size a b)
    have h_neg_one : -(1 : Matrix 𝔰.BesselIndex 𝔰.BesselIndex A) a b ∈ Γ.ofSize 2 :=
      Γ.neg_mem_iff_and_star_mem_iff.1.2 (HasMatrixSize.one a b)
    simpa using sub_mem_ofSize h_sub_one h_neg_one
  have h_inv : Γ.HasMatrixSize 9 (g * y)⁻¹.val.val :=
    HasMatrixSize.inv (x := g * y) ((Γ.hasMatrixSize_boxSet hg).mul hy_entries)
  have h_diff : Γ.HasMatrixSize 4
      (g.val.val * (F.levelUnit⁻¹.val • (x.val.val - 1) - F.levelUnit⁻¹.val • (y.val.val - 1))) :=
    (Γ.hasMatrixSize_boxSet hg).mul (hx_size.sub hy_size)
  -- The matrix is `g ((x - 1) / M - (y - 1) / M) (g y)⁻¹`, of size `4 + 9 + 1`.
  simpa [mul_assoc, smul_sub, mul_sub, sub_mul] using h_diff.mul h_inv

omit [TopologicalSpace A] [MeasureSpace A] [Fintype ι] [DecidableEq ι] P
  [IsHermitianUnit T.splitGram] in
/-- The column at `eStar a` of the corrected inverse unipotent matrix. -/
def closeBelowLift (a : Fin 𝔰.ϱ) (n ν : T.G) : 𝔰.BesselIndex → A :=
  ((n⁻¹ * ν⁻¹ * n⁻¹⁻¹ * n⁻¹).val.val - 1) *ᵥ Pi.single (eStar a) 1

/-- The range of the coordinates on a Heisenberg group. Let g lie in the box `F.boxSet` and let g⁻¹
y lie in the position ball (`Γ.positionsOfSize`). Let n lie in the Heisenberg group
`floorUnipotent a` of floor a, with g⁻¹ ν n y in the position ball for some ν in `unipotentBelow a`
(`Γ.closeBelow`). Let v be the e*_a column of the matrix y (ν n y)⁻¹ - 1, given by
`closeBelowLift a n ν`. It differs from (n⁻¹ - 1) e*_a by a combination of the e_b, b < a
(`CongrBelow`), and all entries of `F.levelUnit⁻¹ • v` have size 17 (`Γ.vecsOfSize 17`). -/
lemma closeBelowLift_spec {g y n : T.G} (hg : g ∈ F.boxSet)
    (hy : g⁻¹ * y ∈ Γ.positionsOfSize) (hn : n ∈ floorUnipotent a)
    {ν : T.G} (hν : ν ∈ unipotentBelow a)
    (h_pos : g⁻¹ * (ν * (n * y)) ∈ Γ.positionsOfSize) :
    let v := closeBelowLift a n ν
    CongrBelow a ((n⁻¹.val.val - 1) *ᵥ Pi.single (eStar a) 1) v ∧
      F.levelUnit⁻¹.val • v ∈ Γ.vecsOfSize 17 := by
  -- Up to a factor in U_(<a), `n⁻¹` is the quotient `y (ν n y)⁻¹` of two points close to `g`.
  obtain ⟨hn_floor, -⟩ := Subgroup.mem_inf.1 hn
  set μ : T.G := n⁻¹ * ν⁻¹ * n⁻¹⁻¹ with hμ
  have h_mem : μ ∈ unipotentBelow a := conj_mem_unipotentBelow (inv_mem hn_floor) (inv_mem hν)
  have h_quotient : g * (g⁻¹ * y) * (g * (g⁻¹ * (ν * (n * y))))⁻¹ = μ * n⁻¹ := by
    rw [hμ]
    group
  have h_size : Γ.HasMatrixSize 14 (F.levelUnit⁻¹.val • ((μ * n⁻¹).val.val - 1)) := by
    rw [← h_quotient]
    exact Γ.hasMatrixSize_mul_inv_sub_one hg hy h_pos
  simp only [closeBelowLift, ← hμ]
  refine ⟨congrBelow_sub_one_mulVec (inv_mem hn_floor) h_mem, fun i ↦ ?_⟩
  simp only [Pi.smul_apply, mulVec_single_one]
  -- This column inherits the size bound 14 of the matrix.
  exact mem_ofSize_mono (h_size i (eStar a))

omit [TopologicalSpace A] [MeasureSpace A] [Fintype ι] [DecidableEq ι] P
  [IsHermitianUnit T.splitGram] in
/-- Moving a point and a vector by unitary elements: ⟨(g g⁻¹ n y)⁻¹ ζ, (g g⁻¹ y)⁻¹ o⟩ = ⟨n⁻¹ ζ, o⟩
for the form ⟨·, ·⟩ of `T.splitGram`. -/
lemma form_inv_mulVec_inv_mulVec_cancel (g n y : T.G) (ζ o : 𝔰.BesselIndex → A) :
    star ((g * (g⁻¹ * (n * y)))⁻¹.val.val *ᵥ ζ) ⬝ᵥ T.splitGram *ᵥ (g * (g⁻¹ * y))⁻¹.val.val *ᵥ o =
      star (n⁻¹.val.val *ᵥ ζ) ⬝ᵥ T.splitGram *ᵥ o := by
  rw [mul_inv_cancel_left, mul_inv_cancel_left, ← form_mulVec_mulVec y]
  simp

/-- The product of c (ω / M)_X with a vector u of X' is c̄ ⟨ω, u⟩ / M, where M = `F.levelUnit` is
the level, u is read as the combination `F.orthonormalPart *ᵥ u` of the orthonormal vectors, and
y_X = `F.orthonormalPartᴴ *ᵥ T.splitGram *ᵥ y`. -/
lemma star_smul_orthonormalPart_dotProduct (c : A) (ω : 𝔰.BesselIndex → A) (u : F.FreeIndex → A) :
    star (c • F.orthonormalPartᴴ *ᵥ T.splitGram *ᵥ F.levelUnit⁻¹.val • ω) ⬝ᵥ u =
      F.levelUnit⁻¹.val * (star c * star ω ⬝ᵥ T.splitGram *ᵥ F.orthonormalPart *ᵥ u) := by
  -- `mulVec_mulVec` and `fromRows_mulVec` would merge or unfold the products on the right.
  simp [star_mulVec_dotProduct, mulVec_smul, ← inverse_star_unit, star_levelUnit,
    IsHermitianUnit.conjTranspose_eq, -mulVec_mulVec, -fromRows_mulVec, mul_left_comm]

/-- On a floor, the skew coordinate contributes 19 to the exponent and the vector volume
contributes the two terms from the size bound at 17. -/
private lemma depthIntegralLossExponent_le (𝔰 : Shape) :
    (17 + 2) + (99 * 𝔰.n * (17 + 6) + 99 * 𝔰.n * (17 + 4 + 1)) ≤ 4600 * 𝔰.n := by
  have hn : 1 ≤ 𝔰.n := Nat.succ_pos _
  omega

/-- Let g lie in the box `F.boxSet` and let g⁻¹ y lie in the position ball (`Γ.positionsOfSize`).
Consider the integral of depth^(-s) of e_a at the points g and n y, over the n in the Heisenberg
group of floor a (measure `heisenbergMeasure a`) with n y in `Γ.closeBelow a g`. It is at most
|M|^(r+1/2) Λ^(4600 n), where the first factor is `F.floorModulus a`, Λ = `Γ.loss`, and the n in the
exponent is `𝔰.n`. Here M = `F.levelUnit` is the level, s = `F.volumeExponent`, and r is the number
of coordinates of the vector part of that group. The inverse depth `(F.invStableProductVolume a z x)⁻¹` is the volume
of the products of e_a with the vectors that are stable at z and z x. -/
lemma lintegral_heisenbergMeasure_inv_depth_le {g y : T.G} (hg : g ∈ F.boxSet)
    (hy : g⁻¹ * y ∈ Γ.positionsOfSize) :
    ∫⁻ n : T.G, (Γ.closeBelow a g).indicator
        (fun z : T.G ↦ (F.invStableProductVolume a g (g⁻¹ * z))⁻¹ ^ F.volumeExponent) (n * y)
      ∂heisenbergMeasure a ≤ F.floorModulus a * Γ.loss ^ (4600 * 𝔰.n) := by
  -- Pair a stable vector with the vectors that are common to `g` and `y`: the inverse depth at `g`
  -- and `n(ω, β) y` is at most `φ(ω_X / M)`.
  obtain ⟨φ, hφ⟩ : ∃ φ : (F.FreeIndex → A) → ℝ≥0∞,
      F.IsCommonBound Γ.toSize Γ.loss (F.commonVectors g (g⁻¹ * y) 0) φ :=
        Γ.exists_commonBound g hg _ hy.left 0
  have hφ_meas : Measurable φ := hφ.measurable
  have h_depth (t : ({i : 𝔰.BesselIndex // a + 1 ≤ floorOf i} → A) × skewAdjoint A) :
      (F.invStableProductVolume a g (g⁻¹ * (P.heisenbergElem a t * y)))⁻¹ ≤
        φ (F.orthonormalPartᴴ *ᵥ T.splitGram *ᵥ F.levelUnit⁻¹.val • inclMatrix A Subtype.val *ᵥ
          t.1) := by
    grw [invStableProductVolume, inv_inv, ← hφ.volume_le]
    gcongr
    rintro _ ⟨ζ, ⟨-, ζ', h_congr, h_close⟩, rfl⟩ u ⟨-, h_short⟩
    -- the two close pairs are those of the stable vector `ζ` and of the common vector `u`
    refine ⟨_, h_close, _, h_short, ?_⟩
    -- by unitarity `g` and `y` drop out, and the identity for the Heisenberg group is left
    rw [form_mulVec_mulVec, form_inv_mulVec_inv_mulVec_cancel,
      form_sub_form_heisenbergElem_inv_mulVec a h_congr
        (isOrthogonalBelow_orthonormalPart_mulVec u),
      star_smul_orthonormalPart_dotProduct]
  have h_volume : ∫⁻ ω in Γ.vecsOfSize 17,
      φ (F.orthonormalPartᴴ *ᵥ T.splitGram *ᵥ ω) ^ F.volumeExponent ∂floorVolume a.succ ≤
      Γ.loss ^ (99 * 𝔰.n * (17 + 6)) * Γ.loss ^ (99 * 𝔰.n * (17 + 4 + 1)) :=
    setLIntegral_orthonormalPart_le (.inl rfl) (hφ.lintegral_le (17 + 4))
  rw [← one_mul (F.floorModulus a * _)]
  refine lintegral_heisenbergMeasure_le (j := 17) F.levelUnit h_volume (fun t h_ne ↦ ?_)
    (hB := by
      rw [← pow_add, ← pow_add]
      gcongr
      · exact Γ.one_le_loss
      · exact depthIntegralLossExponent_le 𝔰)
  have h_close : P.heisenbergElem a t * y ∈ Γ.closeBelow a g := mem_of_indicator_ne_zero h_ne
  constructor
  · obtain ⟨ν, hν, h_pos⟩ := h_close
    exact ⟨closeBelowLift a (P.heisenbergElem a t) ν,
      Γ.closeBelowLift_spec a hg hy (heisenbergElem_mem_floorUnipotent a t) hν h_pos⟩
  · grw [one_mul, indicator_of_mem h_close, h_depth t]

/-- One floor of the weight `F.depthWeight`. The weight of length j is the product over the first j
vectors e_l of depth^(-s), where s = `F.volumeExponent` and the depth `F.invStableProductVolume` is the inverse
volume of 𝔡_l. Let g lie in the box `F.boxSet`. Suppose that C ≠ ∞ bounds, for all y, the integral
of `Γ.positionsOfSize.indicator (F.depthWeight a g)` at g⁻¹ ν y over ν. The measure in ν is
`ascConv heisenbergMeasure a`, the convolution of the Heisenberg measures of the floors below a.
Then for all y the same integral of length a + 1 is at most C |M|^(r+1/2) Λ^(4600 n). Here
|M|^(r+1/2) = `F.floorModulus a`, M = `F.levelUnit` is the level, r is the rank of the vector part
of the Heisenberg group of floor a, Λ = `Γ.loss` and n = `𝔰.n`. -/
lemma lintegral_depthWeight_succ_le {g : T.G} {C : ℝ≥0∞} (hg : g ∈ F.boxSet) (hC_ne : C ≠ ∞)
    (hC : ∀ y : T.G, ∫⁻ ν : T.G, Γ.positionsOfSize.indicator (F.depthWeight a g) (g⁻¹ * (ν * y))
      ∂ascConv heisenbergMeasure a ≤ C) (y : T.G) :
    ∫⁻ ν : T.G, Γ.positionsOfSize.indicator (F.depthWeight (a + 1) g) (g⁻¹ * (ν * y))
      ∂ascConv heisenbergMeasure (a + 1) ≤ C * (F.floorModulus a * Γ.loss ^ (4600 * 𝔰.n)) := by
  have h_meas : MeasurableSet Γ.positionsOfSize := Γ.measurableSet_positionsOfSize
  -- Unless the integral is zero, some `g⁻¹ * (τ * y)` is a close position. Translate by `τ`.
  by_cases h_zero : ∫⁻ ν : T.G, Γ.positionsOfSize.indicator (F.depthWeight (a + 1) g)
      (g⁻¹ * (ν * y)) ∂ascConv heisenbergMeasure (a + 1) = 0
  · exact h_zero.trans_le zero_le
  obtain ⟨τ, hτ, h_ne⟩ : ∃ τ ∈ unipotentBelow (a + 1),
      Γ.positionsOfSize.indicator (F.depthWeight (a + 1) g) (g⁻¹ * (τ * y)) ≠ 0 :=
    exists_ne_zero_of_ae ae_ascConv_mem_unipotentBelow h_zero
  have hy : g⁻¹ * (τ * y) ∈ Γ.positionsOfSize := mem_of_indicator_ne_zero h_ne
  -- On a coset `U_(<a) z` the depth of `e_a` is constant, so it leaves the integral.
  have h_coset (z : T.G) :
      ∫⁻ ν : T.G, Γ.positionsOfSize.indicator (F.depthWeight (a + 1) g) (g⁻¹ * (ν * z))
        ∂ascConv heisenbergMeasure a ≤ C * (Γ.closeBelow a g).indicator
          (fun z : T.G ↦ (F.invStableProductVolume a g (g⁻¹ * z))⁻¹ ^ F.volumeExponent) z := by
    by_cases hz_zero : ∫⁻ ν : T.G, Γ.positionsOfSize.indicator (F.depthWeight (a + 1) g)
        (g⁻¹ * (ν * z)) ∂ascConv heisenbergMeasure a = 0
    · exact hz_zero.trans_le zero_le
    obtain ⟨ν₀, hν₀, h_ne⟩ : ∃ ν₀ ∈ unipotentBelow a,
        Γ.positionsOfSize.indicator (F.depthWeight (a + 1) g) (g⁻¹ * (ν₀ * z)) ≠ 0 :=
      exists_ne_zero_of_ae ae_ascConv_mem_unipotentBelow hz_zero
    have hz : z ∈ Γ.closeBelow a g := ⟨ν₀, hν₀, mem_of_indicator_ne_zero h_ne⟩
    grw [indicator_of_mem hz, ← hC z, ← lintegral_mul_const _ (by fun_prop)]
    refine lintegral_le_of_ae_imp ae_ascConv_mem_unipotentBelow fun ν hν ↦ ?_
    rw [← indicator_mul_const, ← invStableProductVolume_unipotentBelow_mul hν]
    exact indicator_le_indicator depthWeight_succ.le
  have h_right_inv : ascConv heisenbergMeasure (a + 1) ∗ₘ .dirac τ =
      ascConv heisenbergMeasure (a + 1) :=
    (ascConv_heisenbergMeasure_invariant hτ).left
  calc
    _ = ∫⁻ ν : T.G, Γ.positionsOfSize.indicator (F.depthWeight (a + 1) g) (g⁻¹ * (ν * τ * y))
          ∂ascConv heisenbergMeasure (a + 1) := by
      conv_lhs => rw [← h_right_inv, lintegral_mconv_dirac]
    _ = ∫⁻ n : T.G, ∫⁻ ν : T.G, Γ.positionsOfSize.indicator (F.depthWeight (a + 1) g)
          (g⁻¹ * (ν * (n * (τ * y)))) ∂ascConv heisenbergMeasure a ∂heisenbergMeasure a := by
      -- Fubini: the measure of length `a + 1` is that of length `a` convolved with floor `a`
      rw [ascConv, lintegral_mconv_symm (by fun_prop)]
      simp only [mul_assoc]
    _ ≤ ∫⁻ n : T.G, C * (Γ.closeBelow a g).indicator
          (fun z : T.G ↦ (F.invStableProductVolume a g (g⁻¹ * z))⁻¹ ^ F.volumeExponent) (n * (τ * y))
          ∂heisenbergMeasure a :=
      lintegral_mono fun n ↦ h_coset (n * (τ * y))
    _ ≤ C * (F.floorModulus a * Γ.loss ^ (4600 * 𝔰.n)) := by
      grw [lintegral_const_mul' _ _ hC_ne, Γ.lintegral_heisenbergMeasure_inv_depth_le a hg hy]

/-- The integral of the weight over the position ball. Let j ≤ ϱ and let g be near at j (ξ g lies in
the box for some ξ in `partialUnitriangularGroup j`). The weight `F.depthWeight j` is the product of
the powers depth^(-s), s = `F.volumeExponent`, over the first j frame vectors. Integrate it at the
points g and ν y, over the ν for which g⁻¹ ν y lies in the position ball (`Γ.positionsOfSize`),
against the convolution of the Heisenberg measures of the floors below j. The result is at most the
product of the constants `Γ.positionFloorIntegralBound l`, l < j. -/
lemma lintegral_depthWeight_le (hj : j ≤ 𝔰.ϱ) (g y : T.G) (h_near : F.IsNear j g) :
    ∫⁻ ν : T.G, Γ.positionsOfSize.indicator (F.depthWeight j g) (g⁻¹ * (ν * y))
      ∂ascConv heisenbergMeasure j ≤ ∏ l ∈ Finset.range j, Γ.positionFloorIntegralBound l := by
  -- Move both points by the element `γ * n` of `R^(j)` that takes `g` into the box `F.boxSet`,
  -- then use induction on the length.
  have h_meas : MeasurableSet Γ.positionsOfSize := Γ.measurableSet_positionsOfSize
  obtain ⟨ξ, hξ, hg⟩ : ∃ ξ ∈ partialUnitriangularGroup j, ξ * g ∈ F.boxSet := h_near
  obtain ⟨γ, hγ, n, hn, rfl⟩ : ∃ γ ∈ floorGroup j, ∃ n ∈ unipotentBelow j, ξ = γ * n :=
    exists_floorGroup_mul_unipotentBelow hξ
  have h_floors (a : ℕ) (ha : a ≤ 𝔰.ϱ) (y : T.G) :
      ∫⁻ ν, Γ.positionsOfSize.indicator (F.depthWeight a (γ * n * g)) ((γ * n * g)⁻¹ * (ν * y))
        ∂ascConv heisenbergMeasure a ≤ ∏ l ∈ .range a,
          F.floorModulus l * Γ.loss ^ (4600 * 𝔰.n) := by
    induction a generalizing y with
    | zero => simp [depthWeight, ascConv, indicator_apply_le']
    | succ a ih =>
      have h_ne_top : ∏ l ∈ .range a, F.floorModulus l * Γ.loss ^ (4600 * 𝔰.n) ≠ ∞ :=
        prod_ne_top fun l _ ↦ by simp [floorModulus, mul_eq_top, Γ.loss_ne_top]
      rw [prod_range_succ]
      exact Γ.lintegral_depthWeight_succ_le ⟨a, ha⟩ hg h_ne_top (ih (by lia)) y
  have h_left_inv : .dirac n⁻¹ ∗ₘ ascConv heisenbergMeasure j = ascConv heisenbergMeasure j :=
    (ascConv_heisenbergMeasure_invariant (inv_mem hn)).right
  calc
    _ = ∫⁻ ν, Γ.positionsOfSize.indicator (F.depthWeight j g) (g⁻¹ * (n⁻¹ * (γ⁻¹ * ν * γ) * y))
          ∂ascConv heisenbergMeasure j := by
      -- the measure is invariant under `n⁻¹` and under conjugation by `γ`
      conv_lhs => rw [← h_left_inv, lintegral_dirac_mconv,
        lintegral_eq_of_dirac_mconv_eq (ascConv_heisenbergMeasure_dirac_comm γ hγ)]
    _ = ∫⁻ ν, Γ.positionsOfSize.indicator (F.depthWeight j (γ * n * g))
        ((γ * n * g)⁻¹ * (ν * (γ * y))) ∂ascConv heisenbergMeasure j := by
      have h_weight : F.depthWeight j (γ * n * g) = F.depthWeight j g :=
        funext fun z ↦ depthWeight_mul_left hξ
      rw [h_weight]
      simp [mul_assoc]
    _ ≤ ∏ l ∈ .range j, F.floorModulus l * Γ.loss ^ (4600 * 𝔰.n) := h_floors j hj (γ * y)
    _ ≤ _ := Finset.prod_le_prod fun l _ ↦ Γ.floorModulus_mul_lossPow_le_positionFloorIntegralBound l

end PoincareMap.Floors.Gauge
