module

public import KeyTheorems.PoincareMap.LocalDensities.Places.PlaceGauge
public import KeyTheorems.PoincareMap.DiscreteSeries.Bruhat.FloorBesselSubgroups
public import KeyTheorems.PoincareMap.DiscreteSeries.Bruhat.FloorConvolutions
public import KeyTheorems.PoincareMap.DiscreteSeries.Bruhat.FloorGroups

/-!
# Pairing kernels and partial correlations

A pairing kernel satisfies a character law and a uniform bound on
absolute integrals. Integration over the floors from `l` on gives
`PlaceData.partialCorrelation`. The weighted squares of these partial
correlations give the second moments of a frame.

The global estimate is in `KeyTheorems.PoincareMap.MainTerm.OpenCellMoment`.

## Relation to the literature

Source: new. Part of the proof of the Poincaré map estimate, shown for this proof.
-/

open Analysis MatrixAlgebra NumberFields UnitaryGroups

@[expose] public section

open PoincareMap

noncomputable section

namespace PoincareMap.Floors
open MatrixAlgebra.Floors

section LevelGauge

open Matrix MeasureTheory Measure BesselIndex ENNReal Fintype FloorGroups Place TraceOne Function
  Filter

variable {A : Type} [CommRing A] [StarRing A] [TopologicalSpace A] [MeasureSpace A] [P : Place A]
  {ι : Type} [Fintype ι] [DecidableEq ι] {𝔰 : Shape} {T : 𝔰.Form A} {m : ℕ}
  [IsHermitianUnit T.splitGram] (F : PlaceData ι T m)

namespace PlaceData

variable (j : ℕ) (k : T.G → T.G → ℂ) (w x g y : T.G) (K : ℝ≥0∞)

/-- The correlation from floor j on: the integral of k(x g, x y) in x for `F.quotientMeasureFrom j`,
the measure on G that represents the quotient (U ∩ G^(j)) ∖ G^(j), where U = `besselU`. -/
def partialCorrelation : ℂ := ∫ x : T.G, k (x * g) (x * y) ∂F.quotientMeasureFrom j

/-- The least uniform bound on absolute integrals of `k` at floor `l`. -/
def pairingIntegralBound (l : ℕ) : ℝ≥0∞ :=
  ⨆ g : T.G, ⨆ y : T.G, ∫⁻ x : T.G, ‖k (x * g) (x * y)‖ₑ ∂F.quotientMeasureFrom l

/-- Every absolute integral is bounded by the supremum over both arguments. -/
lemma lintegral_le_pairingIntegralBound (l : ℕ) (g y : T.G) :
    (∫⁻ x : T.G, ‖k (x * g) (x * y)‖ₑ ∂F.quotientMeasureFrom l) ≤ F.pairingIntegralBound k l := by
  unfold pairingIntegralBound
  exact le_iSup_of_le g (le_iSup_of_le y le_rfl)

/-- The rules for a kernel k on G × G and an element w that commutes with G^(j). They hold for the
correlation k(g, y) = ⟪W g, W (w y)⟫ of a Bessel function W. -/
structure IsPairingKernel : Prop where
  /-- The kernel is jointly measurable. -/
  measurable : Measurable ↿k
  /-- For n, n' in U_(<l) = `unipotentBelow l`, putting n before g and n' before y multiplies the
  correlation from floor l + 1 on by ψ((σ₀(w n' w⁻¹) - σ₀(n)) / M), where σ₀ = `simpleRootSum`, ψ is
  the additive character of the place and M = `F.levelUnit` is the level. -/
  equivariance : ∀ {l : ℕ} {n n' : T.G}, n ∈ unipotentBelow l → n' ∈ unipotentBelow l → ∀ g y : T.G,
    F.partialCorrelation (l + 1) k (n * g) (n' * y) =
      ψ (F.levelUnit⁻¹.val * (simpleRootSum (w * n' * w⁻¹) - simpleRootSum n)) *
        F.partialCorrelation (l + 1) k g y
  /-- The element w commutes with G^(j). -/
  conj_eq_self : ∀ s ∈ floorGroup j, w * s * w⁻¹ = s
  /-- The supremum of the absolute integrals over both arguments is finite. -/
  pairingIntegralBound_lt_top (l : ℕ) : F.pairingIntegralBound k l < ∞
  /-- If the correlation of g and y from floor l on is not zero, then g is near at l. -/
  isNear_of_partialCorrelation_ne_zero : ∀ {l : ℕ} {g y : T.G},
    F.partialCorrelation l k g y ≠ 0 → F.IsNear l g

/-- The function of z that is the inverse of the weight `F.depthWeight j z x` of length j at the
points z and z x if z is near at j, and 0 elsewhere. -/
def invDepthWeight : T.G → ℝ≥0∞ :=
  {z : T.G | F.IsNear j z}.indicator fun z : T.G ↦ (F.depthWeight j z x)⁻¹

/-- The integral over the σ in floor j of the modulus of the correlation of σ g and σ y from floor
j + 1 on. The name `pivotL1Norm` referred to the transition from floor `j + 1` to floor `j`. -/
def floorCorrelationL1Norm : ℝ≥0∞ :=
  ∫⁻ σ : T.G, ‖F.partialCorrelation (j + 1) k (σ * g) (σ * y)‖ₑ ∂F.floorMeasure j

/-- The weight of length j times the squared modulus of the correlation from floor j + 1 on, both
taken at the points g and g x. -/
abbrev weightedSquare : ℝ≥0∞ := F.depthWeight j g x * ‖F.partialCorrelation (j + 1) k g (g * x)‖ₑ ^
  2

/-- The function b_j(g) = ∫ (a_j + b_{j+1})(σ g) dθ_j(σ) for j < n = `𝔰.n`, and 0 for j ≥ n, where
a_j is `PoincareMap.Floors.PlaceData.weightedSquare` at the position x and θ_j = `F.floorMeasure j`. -/
def weightedSquareSum (x : T.G) (j : ℕ) (g : T.G) : ℝ≥0∞ :=
  if j < 𝔰.n then
    ∫⁻ σ : T.G,
      F.weightedSquare j k x (σ * g) + weightedSquareSum x (j + 1) (σ * g) ∂F.floorMeasure j
  else
    0

/-- The integral of `F.weightedSquareSum k x j`, the sum of the weighted squared correlations from
floor j on, over the floors below j. -/
def weightedSquareIntegral : ℝ≥0∞ := ∫⁻ g : T.G,
  F.weightedSquareSum k x j g ∂descConv F.floorMeasure 0 j

end PlaceData

end LevelGauge

end PoincareMap.Floors

end

section

namespace PoincareMap.Floors.PlaceData
open MatrixAlgebra.Floors

open MeasureTheory Measure ProbabilityTheory FloorGroups Set

variable {R ι : Type} {𝔰 : Shape} [CommRing R] [StarRing R] [TopologicalSpace R] [MeasureSpace R]
  [Place R] [Fintype ι] [DecidableEq ι] {m j l : ℕ} {T : 𝔰.Form R} [IsHermitianUnit T.splitGram]
  {F : PlaceData ι T m} {g y : T.G} {s : T.G} {k : T.G → T.G → ℂ} {d : T.G}

namespace IsPairingKernel

/-! ### The averaged kernel -/

/-- For a pairing kernel `k`, the correlation from floor `l` on is jointly strongly measurable. -/
@[fun_prop]
lemma stronglyMeasurable_partialCorrelation (hk : F.IsPairingKernel j k d) :
    StronglyMeasurable ↿(F.partialCorrelation l k) := by
  have h_meas : Measurable ↿k := hk.measurable
  exact .integral_prod_right (by fun_prop)

/-- If `k` is a pairing kernel at floor `j`, it is one at every floor `l ≥ j`, with the same `d`. -/
lemma mono (hk : F.IsPairingKernel j k d) (h : j ≤ l) : F.IsPairingKernel l k d :=
  { hk with conj_eq_self := fun s hs ↦ hk.conj_eq_self s (floorGroup_anti h hs) }

/-- For a pairing kernel `k`, the integral over the floors from `l` on that defines
`F.partialCorrelation l k g y` converges absolutely. -/
lemma integrable_quotientMeasureFrom (hk : F.IsPairingKernel j k d) (l : ℕ) (g y : T.G) :
    Integrable (fun x : T.G ↦ k (x * g) (x * y)) (F.quotientMeasureFrom l) := by
  have h_meas : Measurable ↿k := hk.measurable
  exact ⟨Measurable.aestronglyMeasurable (by fun_prop),
    (F.lintegral_le_pairingIntegralBound k l g y).trans_lt (hk.pairingIntegralBound_lt_top l)⟩

/-- For a pairing kernel `k`, the function x ↦ k(x g, x y) is integrable for the convolution of the
measure of the floors from `l + 1` on with the measure of floor `l`. -/
lemma integrable_quotientMeasureFrom_mconv_floorMeasure (hk : F.IsPairingKernel j k d) (l : ℕ)
    (g y : T.G) :
    Integrable (fun x : T.G ↦ k (x * g) (x * y))
      (F.quotientMeasureFrom (l + 1) ∗ₘ F.floorMeasure l) := by
  rw [← F.quotientMeasureFrom_eq_succ_mconv]
  exact hk.integrable_quotientMeasureFrom l g y

/-- For a pairing kernel `k`, the correlation `F.partialCorrelation (l + 1) k (σ * g) (σ * y)` from
floor `l + 1` on is integrable in σ for the measure `F.floorMeasure l` of floor `l`. -/
lemma integrable_partialCorrelation_succ (hk : F.IsPairingKernel j k d) :
    Integrable (fun σ : T.G ↦ F.partialCorrelation (l + 1) k (σ * g) (σ * y))
      (F.floorMeasure l) := by
  have h_prod : Integrable (fun p : T.G × T.G ↦ k (p.1 * p.2 * g) (p.1 * p.2 * y))
      ((F.quotientMeasureFrom (l + 1)).prod (F.floorMeasure l)) :=
    (hk.integrable_quotientMeasureFrom_mconv_floorMeasure l g y).comp_measurable measurable_mul
  simp only [partialCorrelation, ← mul_assoc]
  exact h_prod.integral_prod_right

/-- For a pairing kernel `k`, the correlation `F.partialCorrelation l k g y` from floor `l` on is
the integral of `F.partialCorrelation (l + 1) k (σ * g) (σ * y)` in σ for the measure
`F.floorMeasure l` of floor `l`. -/
lemma partialCorrelation_eq_integral_floorMeasure (hk : F.IsPairingKernel j k d) :
    F.partialCorrelation l k g y =
      ∫ σ : T.G, F.partialCorrelation (l + 1) k (σ * g) (σ * y) ∂F.floorMeasure l := by
  -- `F.quotientMeasureFrom l` is `F.quotientMeasureFrom (l + 1)` convolved with `F.floorMeasure l`;
  -- the claim is Fubini's theorem on the product of the two.
  have h_int : Integrable (fun x : T.G ↦ k (x * g) (x * y))
      (F.quotientMeasureFrom (l + 1) ∗ₘ F.floorMeasure l) :=
    hk.integrable_quotientMeasureFrom_mconv_floorMeasure l g y
  calc F.partialCorrelation l k g y
    _ = ∫ x : T.G, k (x * g) (x * y) ∂(F.quotientMeasureFrom (l + 1) ∗ₘ F.floorMeasure l) := by
      rw [partialCorrelation, F.quotientMeasureFrom_eq_succ_mconv (l := l)]
    _ = ∫ x : T.G, ∫ σ : T.G, k (x * σ * g) (x * σ * y)
          ∂F.floorMeasure l ∂F.quotientMeasureFrom (l + 1) := integral_mconv h_int
    _ = ∫ σ : T.G, ∫ x : T.G, k (x * σ * g) (x * σ * y)
          ∂F.quotientMeasureFrom (l + 1) ∂F.floorMeasure l :=
      integral_integral_swap (h_int.comp_measurable measurable_mul)
    _ = ∫ σ : T.G, F.partialCorrelation (l + 1) k (σ * g) (σ * y) ∂F.floorMeasure l := by
      simp only [partialCorrelation, mul_assoc]

/-- For a pairing kernel `k`, the modulus of the correlation from floor `l` on is at most
`F.floorCorrelationL1Norm l k g y`, the integral over floor `l` of the modulus of the correlation from floor
`l + 1` on. -/
lemma enorm_partialCorrelation_le (hk : F.IsPairingKernel j k d) :
    ‖F.partialCorrelation l k g y‖ₑ ≤ F.floorCorrelationL1Norm l k g y := by
  rw [hk.partialCorrelation_eq_integral_floorMeasure]
  exact enorm_integral_le_lintegral_enorm _

/-- Let `k` satisfy `F.IsPairingKernel j k d` with `j ≤ l`. Then `F.partialCorrelation l k`, the
integral of k(x g, x y) in x for `F.quotientMeasureFrom l`, is unchanged when both arguments are
left translated by the same `s` in R^(l) ∩ G^(j). -/
lemma partialCorrelation_mul_left (hk : F.IsPairingKernel j k d) (hl : j ≤ l)
    (hs : s ∈ partialUnitriangularGroup l ⊓ floorGroup j) :
    F.partialCorrelation l k (s * g) (s * y) = F.partialCorrelation l k g y := by
  -- Descending induction on the floor `l`.
  induction h_floor : 𝔰.ϱ + 2 - l generalizing l s g y with
  | zero =>
    -- Here no averaging is left; `s` lies in `T.besselU = unipotentBelow 𝔰.n` and commutes with
    -- `d`, so the character in `hk.equivariance` is `1`.
    obtain ⟨hs_unitri, hs_floor⟩ : s ∈ partialUnitriangularGroup l ∧ s ∈ floorGroup j :=
      Subgroup.mem_inf.1 hs
    have hs_U : s ∈ T.besselU := partialUnitriangularGroup_add_two_eq_besselU.le
      (partialUnitriangularGroup_anti (by lia) hs_unitri)
    have hs_N : s ∈ unipotentBelow 𝔰.n := by rwa [unipotentBelow_eq_besselU 𝔰.ϱ.le_succ]
    have h_law : F.partialCorrelation (𝔰.n + 1) k (s * g) (s * y) = F.partialCorrelation (𝔰.n + 1) k
      g y := by
      simpa [hk.conj_eq_self s hs_floor] using hk.equivariance hs_N hs_N g y
    -- from floor `l` on, as from floor `𝔰.n + 1 = 𝔰.ϱ + 2` on, the measure is the unit mass at `1`
    simpa [partialCorrelation, descConv, h_floor] using h_law
  | succ i ih =>
    -- `F.partialCorrelation l` is the integral of `Φ`, which is invariant by induction, so by
    -- `lintegral_floorMeasure_mul_right` the translate of `Φ` by `s` has the law of `Φ`.
    let Φ (σ : T.G) : ℂ := F.partialCorrelation (l + 1) k (σ * g) (σ * y)
    have h_inv : ∀ u ∈ partialUnitriangularGroup (l + 1) ⊓ floorGroup j, ∀ σ : T.G,
      Φ (u * σ) = Φ σ := by
      intro u hu σ
      simp only [Φ, mul_assoc]
      exact ih (hl.trans l.le_succ) hu (by lia)
    have h_law : IdentDistrib (fun σ ↦ Φ (σ * s)) Φ (F.floorMeasure l) (F.floorMeasure l) := by
      refine ⟨by fun_prop, by fun_prop, ext_of_lintegral _ fun φ hφ ↦ ?_⟩
      rw [lintegral_map hφ (by fun_prop), lintegral_map hφ (by fun_prop)]
      exact lintegral_floorMeasure_mul_right (f := fun σ ↦ φ (Φ σ)) (floorGroup_anti hl)
        (fun u hu σ ↦ congrArg φ (h_inv u hu σ)) hs
    simpa [hk.partialCorrelation_eq_integral_floorMeasure (l := l), Φ, mul_assoc] using
      h_law.integral_eq

end IsPairingKernel

end PoincareMap.Floors.PlaceData

end
