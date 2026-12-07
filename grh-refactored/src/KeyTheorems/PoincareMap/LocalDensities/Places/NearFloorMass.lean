module

public import KeyTheorems.PoincareMap.LocalDensities.Places.PlaceData
public import KeyTheorems.PoincareMap.DiscreteSeries.Bruhat.FloorConvolutions
public import KeyTheorems.PoincareMap.DiscreteSeries.Bruhat.FloorGroups
public import KeyTheorems.PoincareMap.DiscreteSeries.Bruhat.FloorMeasures

/-!
# Mass bounds for points near the box on the floors

A point is near on floor `j` when a partial unitriangular element
moves it into the box. The mass estimates on the separate floors give
a bound for the convolution of the floor measures.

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

/-- For every g, the integral of c(σ g) for the measure of floor j, over the σ with σ g near at
j + 1 (`IsNear`), is at most the bound `K` (a number, not the compact set `F.boxSet`). -/
def FloorMassLe (c : T.G → ℝ≥0∞) : Prop :=
  ∀ g : T.G,
    ∫⁻ σ : T.G in {σ : T.G | F.IsNear (j + 1) (σ * g)}, c (σ * g) ∂F.floorMeasure j ≤ K

end PlaceData

end LevelGauge

end PoincareMap.Floors

end

section

namespace PoincareMap.Floors
open MatrixAlgebra.Floors

open Matrix MeasureTheory Measure ENNReal Sum Set Function FloorGroups Size Place TraceOne PlaceData
  HyperbolicBasis Finset

variable {A ι : Type} {𝔰 : Shape} [CommRing A] [StarRing A] [TopologicalSpace A] [MeasureSpace A]
  [Place A] [Fintype ι] [DecidableEq ι] {m i j : ℕ} {a : Fin 𝔰.ϱ} {T : 𝔰.Form A}
  [IsHermitianUnit T.splitGram] {F : PlaceData ι T m} {b : Fin 𝔰.n} {g x σ ξ : T.G}

namespace PlaceData

/-- Being near at j (some element of R^(j) = `partialUnitriangularGroup j` moves the point into
`F.boxSet`) does not change under left multiplication by an element ξ of R^(j). -/
@[simp]
lemma isNear_mul_iff (hξ : ξ ∈ partialUnitriangularGroup j) :
    F.IsNear j (ξ * g) ↔ F.IsNear j g := by
  constructor
  · rintro ⟨η, hη, h_box⟩
    refine ⟨η * ξ, mul_mem hη hξ, ?_⟩
    rwa [mul_assoc]
  · rintro ⟨η, hη, h_box⟩
    refine ⟨η * ξ⁻¹, mul_mem hη (inv_mem hξ), ?_⟩
    rwa [mul_assoc, inv_mul_cancel_left]

/-- If g is near at i (an element of `partialUnitriangularGroup i` moves it into `F.boxSet`), it is
near at every j ≤ i, since these groups decrease with i. -/
lemma IsNear.anti (h_near : F.IsNear i g) (hji : j ≤ i) : F.IsNear j g := by
  obtain ⟨ξ, hξ, h_box⟩ : ∃ ξ ∈ partialUnitriangularGroup i, ξ * g ∈ F.boxSet := h_near
  exact ⟨ξ, partialUnitriangularGroup_anti hji hξ, h_box⟩

/-- If x lies in G^(j) = `floorGroup j` and x g is near at some i ≥ j (an element of
`partialUnitriangularGroup i` moves it into `F.boxSet`), then g is near at j. -/
lemma IsNear.of_floorGroup_mul (h_near : F.IsNear i (x * g)) (hx : x ∈ floorGroup j)
    (hji : j ≤ i := by first | rfl | lia) :
    F.IsNear j g :=
  (isNear_mul_iff (mem_partialUnitriangularGroup_of_mem_floorGroup hx)).mp (h_near.anti hji)

open Pointwise in
/-- The set of points of the unitary group that are near at `j` for the place datum `F` (some
element of `partialUnitriangularGroup j` moves them into the compact set `F.boxSet`) is
measurable. -/
lemma measurableSet_isNear : MeasurableSet {g : T.G | F.IsNear j g} := by
  -- It is the product of the closed subgroup `partialUnitriangularGroup j` with the compact box, so
  -- closed.
  have h_closed : IsClosed (T.partialUnitriangularGroup j : Set T.G) :=
    isClosed_of_entries_eq_one (H := partialUnitriangularGroup j) .rfl
  have h_box : IsCompact F.boxSet := F.isCompact_boxSet_and_measurableSet_positions.1
  have h_eq : (T.partialUnitriangularGroup j : Set T.G) * F.boxSet = {g : T.G | F.IsNear j g} := by
    ext g
    constructor
    · rintro ⟨ξ, hξ, x, hx, rfl⟩
      refine ⟨ξ⁻¹, inv_mem hξ, ?_⟩
      rwa [inv_mul_cancel_left]
    · rintro ⟨ξ, hξ, hξ_box⟩
      exact ⟨ξ⁻¹, inv_mem hξ, ξ * g, hξ_box, inv_mul_cancel_left ξ g⟩
  rw [← h_eq]
  exact (h_closed.mul_right_of_isCompact h_box).measurableSet

/-- Suppose that on each floor a < n the σ with σ g near at a + 1 (`IsNear`) have mass at most V for
`F.floorMeasure a`, whatever g is. Then for every c the g with g c near at ϱ + 2 have mass at most
V^(n-l) for the measure `F.quotientMeasureFrom l` of the floors from l on. Here n = `𝔰.n` = ϱ + 1,
and ϱ is the number of hyperbolic pairs of the shape `𝔰`. -/
lemma quotientMeasureFrom_isNear_le {V : ℝ≥0∞} (hV : ∀ a : Fin 𝔰.n, F.FloorMassLe a V 1) (l : ℕ)
    (c : T.G) :
    F.quotientMeasureFrom l {g : T.G | F.IsNear (𝔰.ϱ + 2) (g * c)} ≤ V ^ (𝔰.n - l) := by
  -- Induction on the number of floors: peel off the lowest floor `l`, which has mass `≤ V`.
  induction hi : 𝔰.n - l generalizing l c with
  | zero =>
    -- only `F.measureH` is left, where the mass is at most 1, or `F.quotientMeasureFrom l` is a
    -- unit mass
    obtain rfl | hl : l = 𝔰.ϱ + 1 ∨ 𝔰.ϱ + 2 - l = 0 := by lia
    · simp [descConv, IsNear, measureH_setOf_mul_mem_boxSet_le_one, -Subtype.exists]
    · simp [hl, descConv, indicator_apply_le']
  | succ i ih =>
    have hl : l < 𝔰.n := by lia
    have h_meas : MeasurableSet {g : T.G | F.IsNear (𝔰.ϱ + 2) (g * c)} :=
      measurable_mul_const c measurableSet_isNear
    let mass (σ : T.G) : ℝ≥0∞ :=
      F.quotientMeasureFrom (l + 1) {x : T.G | F.IsNear (𝔰.ϱ + 2) (x * (σ * c))}
    let N : Set T.G := {σ : T.G | F.IsNear (l + 1) (σ * c)}
    have h_floor : F.floorMeasure l N ≤ V := by simpa using hV ⟨l, hl⟩ c
    -- if `σ * c` is not near at `l + 1`, no point `x * σ * c` with `x` on the higher floors is near
    have h_support : support mass ⊆ N := by
      have h_ae : ∀ᵐ x : T.G ∂F.quotientMeasureFrom (l + 1), x ∈ floorGroup (l + 1) :=
        ae_descConv_mem ae_floorMeasure_mem
      refine support_subset_iff'.2 fun σ hσ ↦ measure_eq_zero_iff_ae_notMem.2 ?_
      filter_upwards [h_ae] with x hx_floor hx
      exact hσ (IsNear.of_floorGroup_mul hx hx_floor)
    calc F.quotientMeasureFrom l {g : T.G | F.IsNear (𝔰.ϱ + 2) (g * c)}
      _ = ∫⁻ σ : T.G, mass σ ∂F.floorMeasure l := by
        rw [quotientMeasureFrom_eq_succ_mconv, mconv_apply_eq_lintegral h_meas]
        simp only [mass, mem_ofPred_eq, mul_assoc]
      _ = ∫⁻ σ : T.G in N, mass σ ∂F.floorMeasure l :=
        (setLIntegral_eq_of_support_subset h_support).symm
      _ ≤ ∫⁻ _ : T.G in N, V ^ i ∂F.floorMeasure l :=
        lintegral_mono fun σ ↦ ih (l + 1) (σ * c) (by lia)
      _ ≤ V ^ (i + 1) := by grw [setLIntegral_const, h_floor, pow_succ]

end PlaceData

end PoincareMap.Floors

end
