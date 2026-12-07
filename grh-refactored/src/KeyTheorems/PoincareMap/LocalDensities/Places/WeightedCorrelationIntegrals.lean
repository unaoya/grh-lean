module

public import KeyTheorems.PoincareMap.LocalDensities.Places.FrameDepth
public import KeyTheorems.PoincareMap.DiscreteSeries.Bruhat.FloorConvolutions
public import KeyTheorems.PoincareMap.DiscreteSeries.Bruhat.FloorGroups
public import KeyTheorems.PoincareMap.DiscreteSeries.Bruhat.FloorHeisenbergMeasures

/-!
# Weighted integrals of partial correlations

Cauchy–Schwarz bounds the integral of the absolute correlation on a
floor by weighted square integrals. The recurrence for the floor
measures gives the corresponding estimates over several floors.

## Relation to the literature

Source: new. Weighted bounds for partial correlations on the floors of the Poincaré map estimate,
shown for this proof.
-/

open Analysis MatrixAlgebra NumberFields UnitaryGroups

@[expose] public section

open PoincareMap

namespace PoincareMap.Floors.PlaceData
open MatrixAlgebra.Floors

open MeasureTheory Measure ProbabilityTheory FloorGroups Set

variable {R ι : Type} {𝔰 : Shape} [CommRing R] [StarRing R] [TopologicalSpace R] [MeasureSpace R]
  [Place R] [Fintype ι] [DecidableEq ι] {m j l : ℕ} {K : ENNReal}
  {T : 𝔰.Form R} [IsHermitianUnit T.splitGram]
  {F : PlaceData ι T m} {x g y : T.G} {k : T.G → T.G → ℂ} {d : T.G}

/-! ### Estimates for pairing kernels -/

/-- If the kernel vanishes along the floor orbit, its pivot integral is zero. -/
lemma floorCorrelationL1Norm_eq_zero_of_vanishes
    (h_zero : ∀ x ∈ floorGroup l, k (x * g) (x * y) = 0) :
    F.floorCorrelationL1Norm l k g y = 0 := by
  rw [floorCorrelationL1Norm]
  refine lintegral_eq_zero_of_ae_eq_zero (ae_floorMeasure_mem.mono fun σ hσ ↦ ?_)
  have h_integrand (x : T.G) (hx : x ∈ floorGroup (l + 1)) :
      k (x * (σ * g)) (x * (σ * y)) = 0 := by
    simpa only [mul_assoc] using h_zero (x * σ) (mul_mem (floorGroup_anti l.le_succ hx) hσ)
  have h_correlation : F.partialCorrelation (l + 1) k (σ * g) (σ * y) = 0 :=
    integral_eq_zero_of_ae ((ae_descConv_mem ae_floorMeasure_mem).mono h_integrand)
  change ‖F.partialCorrelation (l + 1) k (σ * g) (σ * y)‖ₑ = 0
  rw [h_correlation, enorm_zero]

/-- If the pivot integral is nonzero, the kernel is nonzero at some point of the floor orbit. -/
lemma exists_ne_zero_of_floorCorrelationL1Norm_ne_zero (h : F.floorCorrelationL1Norm l k g y ≠ 0) :
    ∃ x ∈ floorGroup l, k (x * g) (x * y) ≠ 0 := by
  by_contra! h_zero
  exact h (floorCorrelationL1Norm_eq_zero_of_vanishes h_zero)

/-- For `l ≤ 𝔰.ϱ`, the integral over σ against θ_l = `F.floorMeasure l` of the squared modulus of
the correlation `F.partialCorrelation (l + 1) k` from floor l + 1 on, taken at (σ g, σ (g x)), is at
most `F.weightedSquareSum k x l g` divided by `F.depthWeight l g x`. -/
lemma lintegral_partialCorrelation_sq_le (hl : l ≤ 𝔰.ϱ) :
    ∫⁻ σ : T.G, ‖F.partialCorrelation (l + 1) k (σ * g) (σ * (g * x))‖ₑ ^ 2 ∂F.floorMeasure l ≤
      F.weightedSquareSum k x l g / F.depthWeight l g x := by
  -- The weight is invariant under `floorGroup l`, so it leaves the integral of `F.weightedSquare`,
  -- a part of `F.weightedSquareSum`.
  have h_ne_zero : F.depthWeight l g x ≠ 0 := by simp
  have h_ne_top : F.depthWeight l g x ≠ ⊤ := by simp
  have h_square : ∀ σ ∈ floorGroup l,
      ‖F.partialCorrelation (l + 1) k (σ * g) (σ * (g * x))‖ₑ ^ 2 * F.depthWeight l g x =
        F.weightedSquare l k x (σ * g) := by
    intro σ hσ
    simp [weightedSquare, mem_partialUnitriangularGroup_of_mem_floorGroup hσ, mul_assoc, mul_comm]
  rw [ENNReal.le_div_iff_mul_le (.inl h_ne_zero) (.inl h_ne_top),
    ← lintegral_mul_const' _ _ h_ne_top, lintegral_floorMeasure_congr rfl h_square]
  grw [weightedSquareSum, ite_eq_left (Nat.lt_succ_of_le hl), ← le_self_add]

namespace IsPairingKernel

/-! ### Weighted squares and their sums over the floors -/

/-- For a pairing kernel `k` at any floor `j`, the sum `F.weightedSquareSum k x l g` of the weighted
squares over the floors from `l` on is jointly measurable in the points `x` and `g` of the group. -/
@[fun_prop]
lemma measurable_weightedSquareSum (hk : F.IsPairingKernel j k d) :
    Measurable ↿(fun x g : T.G ↦ F.weightedSquareSum k x l g) := by
  -- Descending induction on the floor `l`, along the recursion of `weightedSquareSum`; from `𝔰.n`
  -- on the function vanishes. The recursion is run at the points `x = g = 1`, which the statement
  -- does not mention: they only fill the arguments, here and in the induction hypothesis.
  fun_induction F.weightedSquareSum k 1 l 1 with
  | case1 l _ hl ih =>
    have h_succ : Measurable ↿(fun x g : T.G ↦ F.weightedSquareSum k x (l + 1) g) := ih 1
    simp only [weightedSquareSum.eq_1 _ _ _ l, hl, ite_true]
    fun_prop
  | case2 l _ hl =>
    simp only [weightedSquareSum.eq_1 _ _ _ l, hl, ite_false]
    fun_prop

/-- Let `k` be a pairing kernel at floor `j`: it obeys the rules of a correlation ⟪W g, W (d y)⟫,
with `d` commuting with `floorGroup j`. Consider the weighted square `F.weightedSquare j k x`. It is
left invariant under R^(j+1) = `partialUnitriangularGroup (j + 1)`. It vanishes at the points g that
are not near at `j + 1`. -/
lemma fixesLeft_weightedSquare_and_eq_zero (hk : F.IsPairingKernel j k d) :
    (partialUnitriangularGroup (j + 1)).FixesLeft (F.weightedSquare j k x) ∧
    ∀ g : T.G, ¬F.IsNear (j + 1) g → F.weightedSquare j k x g = 0 := by
  refine ⟨fun s hs g ↦ ?_, fun g hg ↦ ?_⟩
  · -- Write `s = γ ν`: weight and kernel are invariant under `γ`; `ν` fixes the weight and
    -- multiplies the kernel by a character value, of modulus one.
    have hs_low : s ∈ partialUnitriangularGroup j := partialUnitriangularGroup_anti le_self_add hs
    obtain ⟨γ, hγ, ν, hν, rfl⟩ : ∃ γ ∈ floorGroup j, ∃ ν ∈ unipotentBelow j, s = γ * ν :=
      exists_floorGroup_mul_unipotentBelow hs_low
    have hγ_up : γ ∈ partialUnitriangularGroup (j + 1) :=
      (mul_mem_cancel_right (unipotentBelow_le_partialUnitriangularGroup hν)).1 hs
    have h_weight : F.depthWeight j (γ * ν * g) x = F.depthWeight j g x := by simp [hs_low]
    have h_norm : ‖F.partialCorrelation (j + 1) k (γ * (ν * g)) (γ * (ν * (g * x)))‖ₑ =
        ‖F.partialCorrelation (j + 1) k g (g * x)‖ₑ := by
      rw [hk.partialCorrelation_mul_left j.le_succ ⟨hγ_up, hγ⟩, hk.equivariance hν hν]
      simp [← ofReal_norm]
    rw [weightedSquare, weightedSquare, h_weight, ← h_norm]
    simp only [mul_assoc]
  · have h_zero : F.partialCorrelation (j + 1) k g (g * x) = 0 :=
      not_imp_comm.1 hk.isNear_of_partialCorrelation_ne_zero hg
    simp [h_zero]

/-- Let `k` be a pairing kernel at floor `j`: it obeys the rules of a correlation ⟪W g, W (d y)⟫,
`d` commuting with `floorGroup j`. The sum 𝖻_j = `F.weightedSquareSum k x j` of the integrated
weighted squares of `k` over the floors from `j` on is left invariant under
R^(j) = `partialUnitriangularGroup j` and vanishes at the points g that are not near at `j`. -/
lemma fixesLeft_weightedSquareSum_and_eq_zero (hk : F.IsPairingKernel j k d) (x : T.G) :
    (partialUnitriangularGroup j).FixesLeft (F.weightedSquareSum k x j) ∧
    ∀ g : T.G, ¬F.IsNear j g → F.weightedSquareSum k x j g = 0 := by
  -- Descending induction on the floor `j`, along the recursion of `weightedSquareSum`; from `𝔰.n`
  -- on the function vanishes. The recursion is run at the point `g = 1`, which the statement does
  -- not mention: it only fills the argument, here and in the induction hypothesis.
  fun_induction F.weightedSquareSum k x j 1 with
  | case2 j _ hj => simp [weightedSquareSum.eq_1 _ _ _ j, hj]
  | case1 j _ hj ih =>
    obtain ⟨h_sum_inv, h_sum_far⟩ :
        (partialUnitriangularGroup (j + 1)).FixesLeft (F.weightedSquareSum k x (j + 1)) ∧
          ∀ g : T.G, ¬F.IsNear (j + 1) g → F.weightedSquareSum k x (j + 1) g = 0 :=
      ih 1 (hk.mono j.le_succ)
    obtain ⟨h_square_inv, h_square_far⟩ :
        (partialUnitriangularGroup (j + 1)).FixesLeft (F.weightedSquare j k x) ∧
          ∀ g : T.G, ¬F.IsNear (j + 1) g → F.weightedSquare j k x g = 0 :=
      hk.fixesLeft_weightedSquare_and_eq_zero
    simp only [Subgroup.FixesLeft, weightedSquareSum.eq_1 _ _ _ j, hj, ite_true]
    refine ⟨fun s hs g ↦ ?_, fun g hg ↦ ?_⟩
    · -- The integrand is invariant under `partialUnitriangularGroup (j + 1)`, so
      -- `lintegral_floorMeasure_mul_right` absorbs `s`.
      have h_inv :
          (partialUnitriangularGroup (j + 1) ⊓ ⊤).FixesLeft fun σ : T.G ↦
            F.weightedSquare j k x (σ * g) + F.weightedSquareSum k x (j + 1) (σ * g) :=
        fun s ⟨hs, _⟩ σ ↦ by simp only [mul_assoc, h_square_inv s hs, h_sum_inv s hs]
      simpa only [mul_assoc] using lintegral_floorMeasure_mul_right le_top h_inv ⟨hs, ⟨⟩⟩
    · -- For `σ` in `floorGroup j` the point `σ g` is not near at `j + 1`, so the integrand
      -- vanishes.
      refine lintegral_eq_zero_of_ae_eq_zero (F.ae_floorMeasure_mem.mono fun σ hσ ↦ ?_)
      have h_far : ¬F.IsNear (j + 1) (σ * g) := fun h_near ↦ hg (h_near.of_floorGroup_mul hσ)
      change F.weightedSquare j k x (σ * g) + F.weightedSquareSum k x (j + 1) (σ * g) = 0
      rw [h_square_far _ h_far, h_sum_far _ h_far, add_zero]

/-- Cauchy–Schwarz on floor `l` for a pairing kernel `k`. Suppose that for every point z the
θ_l-integral of u(σz) over the σ with σz near at `l + 1` is at most `K`, and that ‖k_{l+1}(σg,
σy)‖² ≤ u(σg)·v(σ) for σ in `floorGroup l`, with `u` and `v` measurable. Then the square of
`F.floorCorrelationL1Norm l k g y`, the θ_l-integral of ‖k_{l+1}(σg, σy)‖, is at most `K` times the
θ_l-integral of `v`. -/
lemma floorCorrelationL1Norm_sq_le (hk : F.IsPairingKernel j k d) {u v : T.G → ENNReal}
    (h_mass : F.FloorMassLe l K u)
    (h_bound : ∀ σ ∈ floorGroup l,
      ‖F.partialCorrelation (l + 1) k (σ * g) (σ * y)‖ₑ ^ 2 ≤ u (σ * g) * v σ)
    (hu : Measurable u := by fun_prop) (hv : Measurable v := by fun_prop) :
    F.floorCorrelationL1Norm l k g y ^ 2 ≤ K * ∫⁻ σ : T.G, v σ ∂F.floorMeasure l := by
  classical
  -- `F.floorMeasure l` lives on `floorGroup l`, so the integrand may be cut to that group; the cut
  -- function `f` vanishes outside the set `N` on which `h_mass` bounds the integral of `u`.
  let f : T.G → ENNReal :=
    indicator (T.floorGroup l) fun σ ↦ ‖F.partialCorrelation (l + 1) k (σ * g) (σ * y)‖ₑ
  let N : Set T.G := {σ | F.IsNear (l + 1) (σ * g)}
  have h_supp : f.support ⊆ N := by
    intro σ hσ
    obtain ⟨-, h_ne⟩ := indicator_apply_ne_zero.1 hσ
    exact hk.isNear_of_partialCorrelation_ne_zero (enorm_ne_zero.1 h_ne)
  have h_sq (σ : T.G) : f σ ^ 2 ≤ u (σ * g) * v σ := by
    by_cases hσ : σ ∈ floorGroup l
    · simpa [f, hσ] using h_bound σ hσ
    · simp [f, hσ]
  calc
    F.floorCorrelationL1Norm l k g y ^ 2 = (∫⁻ σ in N, f σ ∂F.floorMeasure l) ^ 2 := by
      rw [setLIntegral_eq_of_support_subset h_supp, lintegral_floorMeasure_congr rfl eqOn_indicator,
        floorCorrelationL1Norm]
    _ ≤ (∫⁻ σ in N, u (σ * g) ∂F.floorMeasure l) * ∫⁻ σ in N, v σ ∂F.floorMeasure l :=
      sq_lintegral_le (by fun_prop) (by fun_prop) h_sq
    _ ≤ K * ∫⁻ σ, v σ ∂F.floorMeasure l := by grw [h_mass g, setLIntegral_le_lintegral]

/-- Cauchy–Schwarz on floor `l` for a pairing kernel `k`, without a weight: if for every `g` the σ
with σ g near at `l + 1` have θ_l-mass at most `K` (`F.FloorMassLe l K 1`), where
θ_l = `F.floorMeasure l`, then the square of `F.floorCorrelationL1Norm l k g y` is at most `K` times the
θ_l-integral of ‖`F.partialCorrelation (l + 1) k (σ * g) (σ * y)`‖². -/
lemma floorCorrelationL1Norm_sq_le_of_floorMassLe_one (hk : F.IsPairingKernel j k d)
    (h_mass : F.FloorMassLe l K 1) :
    F.floorCorrelationL1Norm l k g y ^ 2 ≤
      K * ∫⁻ σ : T.G, ‖F.partialCorrelation (l + 1) k (σ * g) (σ * y)‖ₑ ^ 2 ∂F.floorMeasure l :=
  hk.floorCorrelationL1Norm_sq_le h_mass fun _ _ ↦ (one_mul _).ge

/-- Let `k` be a pairing kernel at any floor `j`, and let `l ≤ 𝔰.ϱ`. Then
`F.weightedSquareIntegral l k x`, the integral of `F.weightedSquareSum k x l` against θ_{l−1} ∗ ⋯ ∗
θ₀, is the integral of the weighted square `F.weightedSquare l k x` against θ_l ∗ ⋯ ∗ θ₀ plus
`F.weightedSquareIntegral (l + 1) k x`. -/
lemma weightedSquareIntegral_eq_add_succ (hk : F.IsPairingKernel j k d) (hl : l ≤ 𝔰.ϱ) :
    F.weightedSquareIntegral l k x =
      ∫⁻ g : T.G, F.weightedSquare l k x g ∂descConv F.floorMeasure 0 (l + 1) +
        F.weightedSquareIntegral (l + 1) k x := by
  -- Split off the last factor `F.floorMeasure l` of `descConv F.floorMeasure 0 (l + 1)`; the inner
  -- integral is `F.weightedSquareSum k x l`.
  rw [weightedSquareIntegral, weightedSquareIntegral, ← lintegral_add_left (by fun_prop),
    descConv_succ, lintegral_mconv_symm (by fun_prop)]
  exact lintegral_congr fun g ↦ by rw [weightedSquareSum, ite_eq_left (Nat.lt_succ_of_le hl)]

/-- For a pairing kernel `k` and `l ≤ 𝔰.n`, `F.weightedSquareIntegral l k x`, the integrated sum of
the weighted squared correlations from floor `l` on, is at most `F.weightedSquareIntegral 0 k x`,
the same quantity taken over all floors. -/
lemma weightedSquareIntegral_le_weightedSquareIntegral_zero (hk : F.IsPairingKernel j k d)
    (hl : l ≤ 𝔰.n) :
    F.weightedSquareIntegral l k x ≤ F.weightedSquareIntegral 0 k x := by
  induction l with
  | zero => rfl
  | succ l ih => grw [← ih (by lia), hk.weightedSquareIntegral_eq_add_succ (l := l) (by lia),
    ← le_add_self]

end IsPairingKernel

end PoincareMap.Floors.PlaceData

noncomputable section

namespace PoincareMap.Floors
open MatrixAlgebra.Floors

open Matrix MeasureTheory Measure ENNReal Fintype FloorGroups ComplexConjugate InnerProductSpace
  PlaceData Finset Function RCLike Place

variable {A : Type} [CommRing A] [StarRing A] [TopologicalSpace A] [MeasureSpace A] [P : Place A]
  {ι : Type} [Fintype ι] [DecidableEq ι] {m : ℕ} {𝔰 : Shape} {j : ℕ}
  {T : 𝔰.Form A} [IsHermitianUnit T.splitGram] {F : PlaceData ι T m} {p q : ℕ → Aˣ}
  {I : Type} [Fintype I] {W : T.G → EuclideanSpace ℂ I} {x : T.G} (Γ Γ' : Gauge F)

/-! ### Integrals of inverse depth weights and weighted squares over several floors -/

/-- Deep vectors are rare, one floor. Let `Γ` be a gauge for the data `F` of a place, with constant
Λ = `Γ.loss`, let n = `𝔰.n` = ϱ + 1 be the number of floors, each with its measure
`F.floorMeasure a`, and let `x` lie in `F.positions`. The inverse depth weight
`F.invDepthWeight (a + 1) x` at `σ g` has integral over the `σ` of floor `a` at most Λ^(10⁴ n) times
the inverse depth weight of length `a` at `g`. -/
lemma Gauge.lintegral_invDepthWeight_floorMeasure_le {x : T.G} (Γ : Gauge F) (hx : x ∈ F.positions)
    (a : Fin 𝔰.ϱ) (g : T.G) :
    ∫⁻ σ : T.G, F.invDepthWeight (a + 1) x (σ * g) ∂F.floorMeasure a ≤
      Γ.loss ^ (10 ^ 4 * 𝔰.n) * F.invDepthWeight a x g := by
  -- On floor `a` the integrand is `F.invDepthWeight a x g` times the power of the depth, cut to the
  -- near points.
  have h_set : MeasurableSet {σ : T.G | F.IsNear (a + 1) (σ * g)} :=
    measurable_mul_const g measurableSet_isNear
  have h_eq : ∀ σ ∈ floorGroup a.val, F.invDepthWeight (a + 1) x (σ * g) =
      {σ : T.G | F.IsNear (a + 1) (σ * g)}.indicator
        (fun σ : T.G ↦ F.invStableProductVolume a (σ * g) x ^ F.volumeExponent * F.invDepthWeight a x g) σ := by
    intro σ hσ
    by_cases h_near : F.IsNear (a + 1) (σ * g)
    · simp [invDepthWeight, h_near, h_near.of_floorGroup_mul hσ, depthWeight_succ, ENNReal.mul_inv,
        mem_partialUnitriangularGroup_of_mem_floorGroup hσ, invStableProductVolume_ne_zero, invStableProductVolume_ne_top,
          ENNReal.inv_pow,
        mul_comm]
    · simp [invDepthWeight, h_near]
  rw [lintegral_floorMeasure_congr rfl h_eq, lintegral_indicator h_set,
    lintegral_mul_const _ (by fun_prop)]
  grw [Γ.floorMassLe_invStableProductVolume_pow a hx g]

/-- Deep vectors are rare, several floors. Let `Γ` be a gauge for the place datum `F`, with constant
Λ = `Γ.loss`, let n = `𝔰.n` and `l + i ≤ ϱ`, and let `x` lie in `F.positions`. The inverse depth
weight of length `l + i` at `σ g` has integral over the `σ` in the `i` floors from `l` on at most
Λ^(10⁴ n i) times the inverse depth weight of length `l` at `g`. -/
lemma Gauge.lintegral_invDepthWeight_descConv_le {x : T.G} (Γ : Gauge F) (hx : x ∈ F.positions)
    {l i : ℕ} (hi : l + i ≤ 𝔰.ϱ) (g : T.G) :
    ∫⁻ σ : T.G, F.invDepthWeight (l + i) x (σ * g) ∂descConv F.floorMeasure l i ≤
      (Γ.loss ^ (10 ^ 4 * 𝔰.n)) ^ i * F.invDepthWeight l x g := by
  induction i generalizing l g with
  | zero => simp [descConv]
  | succ i ih =>
    let C : ℝ≥0∞ := Γ.loss ^ (10 ^ 4 * 𝔰.n)
    -- Integrate over floor `l` last, and apply the bound for the floors from `l + 1` on.
    calc ∫⁻ σ, F.invDepthWeight (l + (i + 1)) x (σ * g) ∂descConv F.floorMeasure l (i + 1)
        = ∫⁻ τ, ∫⁻ σ, F.invDepthWeight (l + 1 + i) x (σ * (τ * g))
            ∂descConv F.floorMeasure (l + 1) i ∂F.floorMeasure l := by
          rw [descConv, lintegral_mconv_symm (by fun_prop)]
          simp only [mul_assoc, add_assoc, add_comm 1 i]
      _ ≤ ∫⁻ τ, C ^ i * F.invDepthWeight (l + 1) x (τ * g) ∂F.floorMeasure l :=
          lintegral_mono fun τ ↦ ih (by lia) (τ * g)
      _ ≤ C ^ i * (C * F.invDepthWeight l x g) := by
          rw [lintegral_const_mul _ (by fun_prop)]
          grw [Γ.lintegral_invDepthWeight_floorMeasure_le hx ⟨l, by lia⟩]
      _ = C ^ (i + 1) * F.invDepthWeight l x g := by rw [pow_succ, mul_assoc]

/-- Let `k` be a pairing kernel at any floor `j`, `x` any point of the group and `l + i ≤ ϱ`. The
weighted square of floor `l + i`, taken at the pair `σ g`, `σ g x`, has integral over `σ` against
the convolution of the measures of the floors from `l` to `l + i` at most
`F.weightedSquareSum k x l g`, of which it is one term once the recursion is unfolded. -/
lemma PlaceData.IsPairingKernel.lintegral_weightedSquare_le_weightedSquareSum {x : T.G}
    {k : T.G → T.G → ℂ} {d : T.G} (hK : F.IsPairingKernel j k d) {l i : ℕ} (hi : l + i ≤ 𝔰.ϱ)
    (g : T.G) :
    ∫⁻ σ : T.G, F.weightedSquare (l + i) k x (σ * g) ∂descConv F.floorMeasure l (i + 1) ≤
      F.weightedSquareSum k x l g := by
  induction i generalizing l g with
  | zero =>
    grw [weightedSquareSum, ite_eq_left (by lia), ← le_self_add]
    simp [descConv]
  | succ i ih =>
    calc ∫⁻ σ, F.weightedSquare (l + (i + 1)) k x (σ * g) ∂descConv F.floorMeasure l (i + 1 + 1)
        = ∫⁻ τ, ∫⁻ σ, F.weightedSquare (l + 1 + i) k x (σ * (τ * g))
            ∂descConv F.floorMeasure (l + 1) (i + 1) ∂F.floorMeasure l := by
          rw [descConv, lintegral_mconv_symm (by fun_prop)]
          simp only [mul_assoc, add_assoc, add_comm 1 i]
      _ ≤ ∫⁻ τ, F.weightedSquareSum k x (l + 1) (τ * g) ∂F.floorMeasure l :=
          lintegral_mono fun τ ↦ ih (by lia) (τ * g)
      _ ≤ F.weightedSquareSum k x l g := by
          conv_rhs => rw [weightedSquareSum, ite_eq_left (by lia)]
          exact lintegral_mono fun τ ↦ le_add_self

/-- Let μ be a measure on the group, in the variable x, let j ≤ ϱ and let k be a pairing kernel at
floor j. If for every floor l with `j ≤ l ≤ 𝔰.ϱ` the integral of the weighted square of floor l,
over g against the convolution θ_l ∗ ⋯ ∗ θ₀ of the floor measures and over x against μ, is at most
`c`, then the weighted square integral `F.weightedSquareIntegral j k x` has μ-integral at most
`𝔰.n * c`. -/
theorem lintegral_weightedSquareIntegral_le_of_lintegral_le {k : T.G → T.G → ℂ} {d : T.G} {c : ℝ≥0∞}
    {μ : Measure T.G} (hK : F.IsPairingKernel j k d) (hj : j ≤ 𝔰.ϱ)
    (h_term : ∀ {l : ℕ}, j ≤ l → l ≤ 𝔰.ϱ →
      ∫⁻ x : T.G, ∫⁻ g : T.G, F.weightedSquare l k x g ∂descConv F.floorMeasure 0 (l + 1) ∂μ ≤ c) :
    ∫⁻ x : T.G, F.weightedSquareIntegral j k x ∂μ ≤ 𝔰.n * c := by
  -- Add up the terms, from the top floor down to floor `j`.
  have h_partial (l : ℕ) (hjl : j ≤ l) (hl : l ≤ 𝔰.ϱ + 1) :
      l * c + ∫⁻ x, F.weightedSquareIntegral l k x ∂μ ≤ 𝔰.n * c := by
    induction hl using Nat.decreasingInduction with
    | self => simp [weightedSquareIntegral, weightedSquareSum]
    | of_succ l hl ih =>
      have hl' : l ≤ 𝔰.ϱ := by lia
      calc l * c + ∫⁻ x, F.weightedSquareIntegral l k x ∂μ
          ≤ l * c + (c + ∫⁻ x, F.weightedSquareIntegral (l + 1) k x ∂μ) := by
            simp only [hK.weightedSquareIntegral_eq_add_succ hl']
            grw [lintegral_add_left (by fun_prop), h_term hjl hl']
        _ = (l + 1 : ℕ) * c + ∫⁻ x, F.weightedSquareIntegral (l + 1) k x ∂μ := by
            rw [Nat.cast_succ, add_one_mul, add_assoc]
        _ ≤ 𝔰.n * c := ih (by lia)
  exact le_add_self.trans (h_partial j le_rfl hj.step)

end PoincareMap.Floors

end
