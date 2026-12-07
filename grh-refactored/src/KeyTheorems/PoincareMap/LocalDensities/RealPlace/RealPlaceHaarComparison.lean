module

public import KeyTheorems.PoincareMap.DiscreteSeries.Bessel.FrameFibre
public import KeyTheorems.PoincareMap.DiscreteSeries.ArchimedeanCells.FloorFibre
public import KeyTheorems.PoincareMap.DiscreteSeries.ArchimedeanCells.SphereFibres -- shake: keep
public import KeyTheorems.PoincareMap.DiscreteSeries.Bruhat.FloorGroups
public import KeyTheorems.PoincareMap.DiscreteSeries.Bruhat.FloorMeasures
public import KeyTheorems.PoincareMap.DiscreteSeries.Bruhat.FloorConvolutions
public import KeyTheorems.PoincareMap.LocalDensities.Places.LocalPlaceData
public import KeyTheorems.PoincareMap.LocalDensities.Places.PlaceData
public import KeyTheorems.PoincareMap.LocalDensities.Places.FloorOrbitCoordinates
public import KeyTheorems.PoincareMap.LocalDensities.RealPlace.HeisenbergHaar

/-!
# Haar comparison for the place datum at the complex place

The floor measures give the complex place datum. A comparison of Gram fibre measures
bounds the Haar ratio by a ratio of volumes of compact unitary groups.

## Relation to the literature

Source: new. These estimates are used for the Poincaré map at the complex place.
-/

open Analysis DiscreteSeries MatrixAlgebra UnitaryGroups

@[expose] public section

noncomputable section

section RealPlaceGauge

namespace PoincareMap
namespace Floors
open MatrixAlgebra.Floors

open MeasureTheory Measure Matrix Real Metric Fintype ENNReal RealPlace Sum Norms.L2Operator
  FloorGroups WithLp

variable (𝔰 : Shape) (ρ : ℝ)

/-- The numerical hypotheses at a real place on the shape `𝔰`, a box radius `ρ`, an exponent `s` and
a base `b`. Here ϱ is the number of hyperbolic planes, n = ϱ + 1, k = |κ| is the rank of the
positive summand X₀ and r the rank of the whole space: ρ = b^(6n+2) ≥ 8r with b ≥ 2,
k = s + 3n + 6 ≥ n⁷, s > 10⁹n³ and ϱ ≥ 10⁸. -/
structure RealPlaceSizes (s : ℕ) (b : ℝ) where
  /-- The box radius is ρ = b^(6n+2). -/
  rho_eq : ρ = b ^ (6 * 𝔰.n + 2)
  /-- The box radius ρ is at least eight times the rank r. -/
  eight_mul_r_le_rho : 8 * 𝔰.r ≤ ρ
  /-- The rank of X₀ is s + 3n + 6. -/
  k_eq : 𝔰.k = s + 3 * 𝔰.n + 6
  /-- The exponent s exceeds 10⁹ n³. -/
  mul_cube_lt_s : 10 ^ 9 * 𝔰.n ^ 3 < s
  /-- The rank of X₀ is at least n⁷. -/
  pow_seven_le_k : 𝔰.n ^ 7 ≤ 𝔰.k
  /-- The number ϱ is at least 10⁸. -/
  ten_pow_le_varrho : 10 ^ 8 ≤ 𝔰.ϱ
  /-- The base b is at least 2. -/
  two_le_b : 2 ≤ b

/-- The standard box radius and cutoff exponent satisfy the real-place hypotheses
when the ranks, the number of hyperbolic planes and the base satisfy the stated bounds. -/
lemma RealPlaceSizes.of_rank_bounds {b : ℝ}
    (h_eight : (8 * 𝔰.r : ℝ) ≤ b)
    (h_room : 10 ^ 9 * 𝔰.n ^ 3 + (3 * 𝔰.n + 6) < 𝔰.k)
    (h_seven : 𝔰.n ^ 7 ≤ 𝔰.k) (h_planes : 10 ^ 8 ≤ 𝔰.ϱ) (hb : 2 ≤ b) :
    RealPlaceSizes 𝔰 (b ^ (6 * 𝔰.n + 2)) (𝔰.k - (3 * 𝔰.n + 6)) b := by
  have hb_one : 1 ≤ b := le_trans (by norm_num) hb
  exact {
    rho_eq := rfl
    eight_mul_r_le_rho := h_eight.trans (le_self_pow₀ hb_one (by omega))
    k_eq := by omega
    mul_cube_lt_s := by omega
    pow_seven_le_k := h_seven
    ten_pow_le_varrho := h_planes
    two_le_b := hb }

variable {𝔰 : Shape} {ρ : ℝ} {s : ℕ} {b : ℝ} {L : ℝ} (hF : RealPlaceSizes 𝔰 ρ s b)

/-- If the squared Euclidean lengths of two vectors add up to less than `1`, all their entries have
modulus at most `1`. -/
lemma norm_apply_le_one_of_sq_add_sq_lt_one {ι : Type} [Fintype ι] {u v : ι → ℂ}
    (h : ‖toLp 2 u‖ ^ 2 + ‖toLp 2 v‖ ^ 2 < 1) (i : ι) : ‖u i‖ ≤ 1 ∧ ‖v i‖ ≤ 1 := by
  have hu : ‖toLp 2 u‖ ≤ 1 := by nlinarith [sq_nonneg ‖toLp 2 v‖]
  have hv : ‖toLp 2 v‖ ≤ 1 := by nlinarith [sq_nonneg ‖toLp 2 u‖]
  exact ⟨(PiLp.norm_apply_le (toLp 2 u) i).trans hu, (PiLp.norm_apply_le (toLp 2 v) i).trans hv⟩

/-- The Haar measure of the compact group `U(κ)`, carried into `𝔰.G₁` by `embedH`, is invariant
under right translation by the image of an element `u` of `U(κ)`. -/
lemma map_embedH_mconv_dirac (u : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ)) :
    volume.map (embedH (𝔰 := 𝔰)) ∗ₘ dirac (embedH u) = volume.map embedH := by
  -- `embedH` abbreviates the homomorphism `toBesselH 𝔰 1`.
  change volume.map (toBesselH 𝔰 1) ∗ₘ dirac (toBesselH 𝔰 1 u) = volume.map (toBesselH 𝔰 1)
  rw [← map_dirac, ← map_mconv_monoidHom (toBesselH 𝔰 1) (by fun_prop), mconv_dirac,
    map_mul_right_eq_self]

/-- The place datum at `ℂ`: the unit `levelUnit = 1`, the close pairs `(ω₁, ω₂)` with
`|ω₁|² + |ω₂|² < 1` for the Euclidean length, the box `‖x‖ ≤ ρ` in operator norm, all positions
allowed, `measureH` the Haar measure of the compact group `U(κ)` carried into `𝔰.G₁`, and
`topFloorMeasure` the law `cellLaw ϱ` of floor `ϱ` convolved with `measureH`. -/
@[simps toHyperbolicBasis measureH levelUnit closePairs boxSet]
def RealPlaceSizes.complexData : PlaceData {i // i ≠ 𝔰.k₀} (𝔰.middleGram (1 : ℂ)) 0 where
  toHyperbolicBasis := complexBasis 𝔰
  topFloorMeasure := cellLaw 𝔰.ϱ ∗ₘ volume.map embedH
  measureH := volume.map embedH
  levelUnit := 1
  closePairs := {u : (𝔰.BesselIndex → ℂ) × (𝔰.BesselIndex → ℂ) |
    ‖toLp 2 u.1‖ ^ 2 + ‖toLp 2 u.2‖ ^ 2 < 1}
  boxSet := {x : (𝔰.middleGram (1 : ℂ)).G | ‖x.val.val‖ ≤ ρ}
  positions := Set.univ
  topFloorMeasure_mem_and_map_eq := by
                        refine ⟨ae_mem_mconv ?_ ?_ measurableSet_floorGroup,
                          map_orbitPoint_cellLaw_top (by simp [hF.k_eq])⟩
                        · exact (ae_map_iff (by fun_prop) measurableSet_floorGroup).2
                            (.of_forall fun _ ↦ inv_mem cellChart_mem_floorGroup)
                        · exact (ae_map_iff (by fun_prop) measurableSet_floorGroup).2
                            (.of_forall embedH_mem_floorGroup)
  measureH_mem_and_invariant_and_le_one := by
                            refine ⟨?_, fun s hs ↦ ?_, fun _ ↦ prob_le_one⟩
                            · exact (ae_map_iff (by fun_prop) measurableSet_floorGroup).2
                                (.of_forall toBesselH_mem)
                            · rw [eq_toBesselHFactor hs isUnit_one]
                              exact map_embedH_mconv_dirac (besselHFactor hs isUnit_one)
  star_levelUnit := by simp
  isOpen_closePairs_and_zero_mem_and_isCompact_closure := by
                                         refine ⟨isOpen_lt (by fun_prop) continuous_const, by simp,
                                           ((isBounded_closedBall (x := 0) (r := 1)).subset fun u
                                             hu ↦ ?_).isCompact_closure⟩
                                         simpa [Prod.norm_def, pi_norm_le_iff_of_nonneg, forall_and]
                                           using
                                           norm_apply_le_one_of_sq_add_sq_lt_one hu
  isCompact_boxSet_and_measurableSet_positions := ⟨isCompact_U_norm_le ρ, MeasurableSet.univ⟩

/-- The ratio `groupMeasure B / volume B` on the ball `B = {g | ‖g‖ ≤ 2}` gives the
factor relating the product of the complex floor measures to Haar measure on `G₁`. -/
def RealPlaceSizes.haarRatio : ℝ≥0∞ :=
  let B : Set 𝔰.G₁ := {g | ‖(g : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ)‖ ≤ 2}
  hF.complexData.groupMeasure B / volume B

/-- Assume the numerical hypotheses `hF` on the ranks and the box radius, and let
`θ_l = floorMeasure l` be the measure of floor `l` of the place datum `complexData` at `ℂ`. Let `E`
be the tuple of the basis vectors of the floors below `l`, and `E'` the same tuple with the frame
vector `besselFrame l` of floor `l` added; `q` is its set of indices. If the image of `m` under
`g ↦ g E` is at most the fibre measure of the Gram map over the Gram matrix of `E` (`LeGramFibre`),
then the same holds for `E'` and the image of the product of `m` and `θ_l / 2` under
`(g, σ) ↦ g σ⁻¹ E'`. -/
lemma RealPlaceSizes.leGramFibre_mconv_floorMeasure (hF : RealPlaceSizes 𝔰 ρ s b) (l : Fin 𝔰.n)
    {m : Measure 𝔰.G₁} [SFinite m] {q : 𝔰.BesselIndex → Prop} [DecidablePred q]
    (hq : ∀ i : 𝔰.BesselIndex, q i ↔ floorOf i < l ∨ i = 𝔰.besselFrame l)
    (hm : LeGramFibre 𝔰.J₁
      (inclMatrix ℂ (Subtype.val : {i : 𝔰.BesselIndex // floorOf i < l} → 𝔰.BesselIndex)) m) :
    LeGramFibre 𝔰.J₁ (inclMatrix ℂ (Subtype.val : Subtype q → 𝔰.BesselIndex))
      (m ∗ₘ ((2⁻¹ : ℝ≥0∞) • (hF.complexData.floorMeasure l).inv)) := by
  have h_law : (hF.complexData.floorMeasure l).inv.map
      (fun g : 𝔰.G₁ ↦ g *ᵥ Pi.single (𝔰.besselFrame l) (1 : ℂ)) =
        (complexBasis 𝔰).floorQuadricMeasure l := by
    rw [Measure.inv, Measure.map_map (by fun_prop) measurable_inv]
    exact (hF.complexData.measurePreserving_orbitPoint l).map_eq
  have h_mem : ∀ᵐ g : 𝔰.G₁ ∂(hF.complexData.floorMeasure l).inv, g ∈ floorGroup l :=
    (ae_map_iff measurable_inv.aemeasurable measurableSet_floorGroup).2
      (hF.complexData.ae_floorMeasure_mem.mono fun _ ↦ inv_mem)
  refine hm.insert (by simp [floorOf_besselFrame]) hq ?_ (ae_smul_measure h_mem _)
  simp (disch := fun_prop) only [Measure.map_smul, h_law]
  exact leFibreMeasure_frameVector l

/-- An element `g` of the Heisenberg group `floorUnipotent a` of floor `a` fixes `e_a` and the basis
vectors of lower floors: in these columns `k` it agrees with the identity matrix. -/
lemma apply_of_mem_floorUnipotent {a : Fin 𝔰.ϱ} {g : 𝔰.G₁} (hg : g ∈ floorUnipotent a)
    (i k : 𝔰.BesselIndex) (hk : floorOf k < a ∨ k = .inl a) :
    g.val.val i k = (1 : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ) i k := by
  obtain ⟨h_floor, h_unip⟩ : g ∈ floorGroup a ∧ g ∈ unipotentBelow (a + 1) := hg
  obtain hk | rfl := hk
  · exact mem_floorGroup.1 h_floor i k hk
  by_cases hi : floorOf i < a
  · exact apply_eq_one_apply_of_mem_floorGroup h_floor i _ (.inl ⟨hi, hi.trans a.is_lt⟩)
  · -- `g` is unitriangular for `BesselIndex.level`, and `i` has level at least that of `e_a`.
    have h_level : BesselIndex.level (.inl a : 𝔰.BesselIndex) = a := rfl
    have h_le : BesselIndex.level (.inl a : 𝔰.BesselIndex) ≤ BesselIndex.level i := by
      grind [floorOf_level_cases i]
    have h_mem : g ∈ partialUnitriangularGroup (a + 1) :=
      unipotentBelow_le_partialUnitriangularGroup h_unip
    exact mem_partialUnitriangularGroup.1 h_mem i _ h_le (by simp [h_level])

/-- Assume the numerical hypotheses `hF` on the ranks and the box radius, and let `l ≤ ϱ`. For the
place datum `complexData` at `ℂ`, the measure `partialGroupMeasure 0 l` is the product
`(η_(l-1) ∗ θ_(l-1)) ∗ ⋯ ∗ (η_0 ∗ θ_0)`, where `η_a` is the measure of the Heisenberg group of floor
`a` and `θ_a` the measure of floor `a`. Its image under `g ↦ g⁻¹ (e_0, e*_0, …, e_(l-1), e*_(l-1))`,
divided by `2 ^ (2 l)`, is at most the fibre measure of the Gram map on the tuples with the Gram
matrix of the first `l` hyperbolic pairs. -/
lemma RealPlaceSizes.leGramFibre_partialGroupMeasure (hF : RealPlaceSizes 𝔰 ρ s b) {l : ℕ}
    (hl : l ≤ 𝔰.ϱ) :
    LeGramFibre 𝔰.J₁
      (inclMatrix ℂ (Subtype.val : {i : 𝔰.BesselIndex // floorOf i < l} → 𝔰.BesselIndex))
      ((2⁻¹ : ℝ≥0∞) ^ (2 * l) • (hF.complexData.partialGroupMeasure 0 l).inv) := by
  -- Choose the vectors of the tuple in turn.
  induction l with
  | zero =>
    have : IsEmpty {i : 𝔰.BesselIndex // floorOf i < 0} := ⟨fun i ↦ Nat.not_lt_zero _ i.2⟩
    simpa [descConv, Measure.inv] using leGramFibre_dirac _
  | succ a ih =>
    lift a to Fin 𝔰.ϱ using hl
    have h_split : (2⁻¹ : ℝ≥0∞) ^ (2 * (a.val + 1)) •
      (hF.complexData.partialGroupMeasure 0 (a + 1)).inv =
        (((2⁻¹ : ℝ≥0∞) ^ (2 * a.val) • (hF.complexData.partialGroupMeasure 0 a).inv) ∗ₘ
          ((2⁻¹ : ℝ≥0∞) • (hF.complexData.floorMeasure a).inv)) ∗ₘ
            ((2⁻¹ : ℝ≥0∞) • complexPlace.heisenbergMeasure a) := by
      simp only [descConv_succ, inv_mconv, Measure.inv_eq_self, mconv_smul_left, mconv_smul_right,
        smul_smul, mconv_assoc]
      ring_nf
    have h_index (i : 𝔰.BesselIndex) :
        floorOf i < a + 1 ↔ (floorOf i < a ∨ i = .inl a) ∨ i = eStar a := by
      obtain i | (i | i) | i := i <;> simp <;> lia
    -- Add the frame vector `e_a`, then the dual vector `e*_a`.
    have h_frame : LeGramFibre 𝔰.J₁
        (inclMatrix ℂ
          (Subtype.val : {i : 𝔰.BesselIndex // floorOf i < a ∨ i = .inl a} → 𝔰.BesselIndex))
        (((2⁻¹ : ℝ≥0∞) ^ (2 * a.val) • (hF.complexData.partialGroupMeasure 0 a).inv) ∗ₘ
          ((2⁻¹ : ℝ≥0∞) • (hF.complexData.floorMeasure a).inv)) :=
      hF.leGramFibre_mconv_floorMeasure a.castSucc (by simp) (ih a.2.le)
    rw [h_split]
    refine h_frame.insert (j := eStar a) (by simp) h_index ?_ ?_
    · have h_zero : (𝔰.J₁ (eStar a) (eStar a)).re = 0 := by simp
      simp (disch := fun_prop) only [Measure.map_smul, h_zero]
      exact leFibreMeasure_dualVector a
    · exact ae_smul_measure (ae_mem_floorUnipotent.mono fun _ ↦ apply_of_mem_floorUnipotent) _

/-- Assume the numerical hypotheses `hF` on the ranks and the box radius. Let `groupMeasure` be the
product of the Heisenberg and floor measures of all floors of the place datum `complexData` at `ℂ`.
Its image under inversion is at most `volU r / volU k` times the Haar measure `volume` of `G₁`. -/
lemma RealPlaceSizes.inv_groupMeasure_le (hF : RealPlaceSizes 𝔰 ρ s b) :
    hF.complexData.groupMeasure.inv ≤ ENNReal.ofReal (volU 𝔰.r / volU 𝔰.k) • volume := by
  -- Add `z` to the hyperbolic pairs. The complement `X₀` of this tuple is definite, and the
  -- measure of floor `ϱ + 1` is the Haar measure of `U(X₀)`.
  have h_disjoint (i : {i : 𝔰.BesselIndex // floorOf i < 𝔰.n}) (j : 𝔰.κ) :
      i.val ≠ 𝔰.indexX₀ j := fun h ↦ by simpa [h] using i.2
  have h_bij : Function.Bijective (Sum.elim Subtype.val 𝔰.indexX₀ :
      {i : 𝔰.BesselIndex // floorOf i < 𝔰.n} ⊕ 𝔰.κ → 𝔰.BesselIndex) :=
    ⟨Subtype.val_injective.sumElim (fun _ _ h ↦ by simpa using h) h_disjoint,
      by rintro (i | (i | i) | i) <;> simp⟩
  let e : {i : 𝔰.BesselIndex // floorOf i < 𝔰.n} ⊕ 𝔰.κ ≃ 𝔰.BesselIndex := .ofBijective _ h_bij
  have h_index (i : 𝔰.BesselIndex) :
      floorOf i < 𝔰.n ↔ floorOf i < 𝔰.top ∨ i = 𝔰.besselFrame 𝔰.top := by
    obtain i | (i | i) | i := i <;> simp
  let m : Measure 𝔰.G₁ := ((2⁻¹ : ℝ≥0∞) ^ (2 * 𝔰.ϱ) •
    (hF.complexData.partialGroupMeasure 0 𝔰.ϱ).inv) ∗ₘ
    ((2⁻¹ : ℝ≥0∞) • (hF.complexData.floorMeasure 𝔰.ϱ).inv)
  have h_tuple : LeGramFibre 𝔰.J₁ (inclMatrix ℂ (e ∘ inl)) m :=
    hF.leGramFibre_mconv_floorMeasure 𝔰.top h_index (hF.leGramFibre_partialGroupMeasure le_rfl)
  calc hF.complexData.groupMeasure.inv
      = (hF.complexData.partialGroupMeasure 0 𝔰.ϱ).inv ∗ₘ (hF.complexData.floorMeasure 𝔰.ϱ).inv ∗ₘ
          volume.map embedH := by simp [descConv_succ, inv_mconv, mconv_assoc]
    _ = (2 : ℝ≥0∞) ^ (2 * 𝔰.ϱ + 1) • (m ∗ₘ volume.map embedH) := by
        simp only [m, mconv_smul_left, mconv_smul_right, smul_smul, mconv_assoc, ← pow_succ',
          ← mul_pow, ENNReal.mul_inv_cancel two_ne_zero ofNat_ne_top, one_pow, one_smul]
    _ ≤ (2 : ℝ≥0∞) ^ (2 * 𝔰.ϱ + 1) •
          ENNReal.ofReal (volU 𝔰.r / volU 𝔰.k / 2 ^ (2 * 𝔰.ϱ + 1)) • volume := by
        gcongr
        exact h_tuple.mconv_embedH_le e fun _ ↦ rfl
    _ = ENNReal.ofReal (volU 𝔰.r / volU 𝔰.k) • volume := by
        rw [smul_smul, ← ofReal_ofNat, ← ofReal_pow zero_le_two, ← ofReal_mul (by positivity),
          mul_div_cancel₀ _ (by positivity)]

/-- The convolution `groupMeasure` of the Heisenberg and floor measures of all floors of the place
datum at `ℂ` is `haarRatio` times the Haar measure of `G₁`. -/
lemma RealPlaceSizes.groupMeasure_eq_haarRatio_smul (hF : RealPlaceSizes 𝔰 ρ s b) :
    hF.complexData.groupMeasure = hF.haarRatio • volume := by
  let c := rightHaarScale volume hF.complexData.groupMeasure
  have hc : hF.complexData.groupMeasure = c • volume :=
    rightHaarScale_spec volume hF.complexData.isMulRightInvariant_groupMeasure
  let B : Set 𝔰.G₁ := {g | ‖(g : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ)‖ ≤ 2}
  have hB₀ : volume B ≠ 0 := measure_sublevel_ne_zero volume
  have hB_top : volume B ≠ ∞ := (isCompact_U_norm_le (J := 𝔰.J₁) 2).measure_ne_top
  suffices h : hF.haarRatio = c by rwa [h]
  change hF.complexData.groupMeasure B / volume B = c
  rw [hc]
  change c * volume B / volume B = c
  rw [div_eq_mul_inv, mul_assoc, ENNReal.mul_inv_cancel hB₀ hB_top, mul_one]

/-- Assume the numerical hypotheses `hF`. The constant `haarRatio`, the ratio of the measure
`groupMeasure` of the place datum at ℂ to the Haar measure of `G₁`, is at most `volU r / volU k`, a
ratio of volumes of unitary groups. -/
lemma RealPlaceSizes.haarRatio_le (hF : RealPlaceSizes 𝔰 ρ s b) :
    hF.haarRatio ≤ ENNReal.ofReal (volU 𝔰.r / volU 𝔰.k) := by
  -- Haar measure is invariant under inversion. Compare the measures of a ball.
  have h_inv : hF.complexData.groupMeasure.inv = hF.haarRatio • volume := by
    simp [hF.groupMeasure_eq_haarRatio_smul, Measure.inv, Measure.map_smul,
      measurable_inv.aemeasurable]
  have h_smul_le : hF.haarRatio • (volume : Measure 𝔰.G₁) ≤
      ENNReal.ofReal (volU 𝔰.r / volU 𝔰.k) • volume :=
    h_inv.symm.trans_le hF.inv_groupMeasure_le
  let B : Set 𝔰.G₁ := {g | ‖(g : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ)‖ ≤ 2}
  have hB_ne_zero : volume B ≠ 0 := measure_sublevel_ne_zero volume
  have hB_ne_top : volume B ≠ ∞ := (isCompact_U_norm_le (J := 𝔰.J₁) 2).measure_ne_top
  have h_le : hF.haarRatio * volume B ≤ ENNReal.ofReal (volU 𝔰.r / volU 𝔰.k) * volume B :=
    h_smul_le B
  exact (ENNReal.mul_le_mul_iff_left hB_ne_zero hB_ne_top).1 h_le

open PlaceData Shape in
/-- Assume the numerical hypotheses `hF`. Let `f` be a measurable function on `G₁` that is invariant
on the left under the unipotent group 𝖴 = `besselU`. Its integral against the convolution
`quotientMeasureFrom 0` of the floor measures of the place datum `complexData` at `ℂ` is `haarRatio`
times its integral against `besselQuotMeasure`, which integrates over `𝖴 \ G₁`. -/
lemma RealPlaceSizes.lintegral_quotientMeasureFrom_eq_haarRatio_mul (hF : RealPlaceSizes 𝔰 ρ s b)
    {f : 𝔰.G₁ → ℝ≥0∞} (hf : Measurable f) (h_inv : besselU.FixesLeft f) :
    ∫⁻ g : 𝔰.G₁, f g ∂hF.complexData.quotientMeasureFrom 0 =
      hF.haarRatio * ∫⁻ g : 𝔰.G₁, f g ∂besselQuotMeasure := by
  -- `groupMeasure` is `du ∗ θ`, with `θ` the convolution of the measures of the floors. So
  -- `(g, u) ↦ u g` carries `θ × du` to `haarRatio` times Haar measure, and `θ` represents the
  -- quotient of that measure by 𝖴.
  set θ : Measure 𝔰.G₁ := hF.complexData.quotientMeasureFrom 0 with hθ
  have h_conv : 𝔰.besselHaar.map .val ∗ₘ θ = hF.haarRatio • volume := by
    simpa [hθ, partialGroupMeasure_zero_eq, ascConv, ascConv_heisenbergMeasure_eq_besselHaar] using
      hF.groupMeasure_eq_haarRatio_smul
  have h_incl : MeasurePreserving (fun p : 𝔰.G₁ × besselU ↦ ((p.2 : 𝔰.G₁), p.1))
      (θ.prod 𝔰.besselHaar) ((𝔰.besselHaar.map .val).prod θ) := by
    have h_val : MeasurePreserving Subtype.val 𝔰.besselHaar (𝔰.besselHaar.map .val) :=
      measurable_subtype_coe.measurePreserving _
    exact (h_val.prod (.id θ)).comp measurePreserving_swap
  have h_mul : MeasurePreserving (fun p : 𝔰.G₁ × 𝔰.G₁ ↦ p.1 * p.2)
      ((𝔰.besselHaar.map .val).prod θ) (hF.haarRatio • volume) := ⟨measurable_mul, h_conv⟩
  have h_unfold : MeasurePreserving (fun p : 𝔰.G₁ × besselU ↦ p.2 • p.1) (θ.prod 𝔰.besselHaar)
      (hF.haarRatio • volume) := h_mul.comp h_incl
  have h_law : ProbabilityTheory.IdentDistrib f f
      (orbitMeasure 𝔰.besselHaar (hF.haarRatio • volume)) θ :=
    identDistrib_orbitMeasure_of_unfold (.id _) h_unfold hf measurable_id fun u ↦ h_inv u u.2
  calc ∫⁻ g : 𝔰.G₁, f g ∂θ
      = ∫⁻ g : 𝔰.G₁, f g ∂orbitMeasure 𝔰.besselHaar (hF.haarRatio • volume) :=
        h_law.lintegral_eq.symm
    _ = hF.haarRatio * ∫⁻ g : 𝔰.G₁, f g ∂besselQuotMeasure := by
        simp [withDensity_smul_measure]

open PlaceData Shape in
/-- Assume the numerical hypotheses `hF` on the ranks and the box radius. The measure `groupMeasure`
of the place datum `complexData` at `ℂ` is a number `haarRatio`, neither `0` nor `∞`, times the Haar
measure `volume` of `G₁`. For measurable `f` invariant on the left under 𝖴, the integral of `f`
against `quotientMeasureFrom 0 = θ_(ϱ+1) ∗ ⋯ ∗ θ_0`, the product of the measures of the floors, is
`haarRatio` times its integral against `besselQuotMeasure`, the Haar measure weighted by a cutoff
for 𝖴. Moreover `haarRatio` is at most `volU r / volU k`, a ratio of volumes of unitary groups. -/
lemma RealPlaceSizes.haarRatio_ne_zero_and_groupMeasure_eq_smul (hF : RealPlaceSizes 𝔰 ρ s b) :
    (hF.haarRatio ≠ 0 ∧ hF.haarRatio ≠ ∞) ∧
    hF.complexData.groupMeasure = hF.haarRatio • volume ∧
    (∀ f : 𝔰.G₁ → ℝ≥0∞, Measurable f → besselU.FixesLeft f →
      ∫⁻ g : (𝔰.middleGram (1 : ℂ)).G, f g ∂hF.complexData.quotientMeasureFrom 0 =
        hF.haarRatio * ∫⁻ g : 𝔰.G₁, f g ∂besselQuotMeasure) ∧
    ENNReal.ofReal (volU 𝔰.k / volU 𝔰.r) * hF.haarRatio ≤ 1 := by
  have h_smul : hF.complexData.groupMeasure = hF.haarRatio • volume :=
    hF.groupMeasure_eq_haarRatio_smul
  have h_ne_zero : hF.haarRatio ≠ 0 := fun h_zero ↦ by
    simp [h_zero, partialGroupMeasure_ne_zero] at h_smul
  refine ⟨⟨h_ne_zero, (hF.haarRatio_le.trans_lt ofReal_lt_top).ne⟩, h_smul,
    fun f ↦ hF.lintegral_quotientMeasureFrom_eq_haarRatio_mul, ?_⟩
  have hk : 0 < volU 𝔰.k := volU_pos 𝔰.k
  have hr : 0 < volU 𝔰.r := volU_pos 𝔰.r
  calc ENNReal.ofReal (volU 𝔰.k / volU 𝔰.r) * hF.haarRatio
      ≤ ENNReal.ofReal (volU 𝔰.k / volU 𝔰.r) * ENNReal.ofReal (volU 𝔰.r / volU 𝔰.k) := by
        grw [hF.haarRatio_le]
    _ = 1 := by
        rw [← ofReal_mul (div_pos hk hr).le, div_mul_div_cancel₀ hr.ne', div_self hk.ne',
          ofReal_one]

/-- The measure `groupMeasure` of the place datum at `ℂ` is a Haar measure on `G₁`. -/
instance : hF.complexData.groupMeasure.IsHaarMeasure := by
  simp [hF.haarRatio_ne_zero_and_groupMeasure_eq_smul, IsHaarMeasure.smul]

@[local simp]
lemma ofReal_pow_to_ofReal {r : ℝ} (hr : 0 ≤ r) (n : ℕ) :
    ENNReal.ofReal r ^ n = ENNReal.ofReal (r ^ n) := (ENNReal.ofReal_pow hr n).symm

@[local simp]
lemma ofReal_mul_to_ofReal {r t : ℝ} (hr : 0 ≤ r) :
    ENNReal.ofReal r * ENNReal.ofReal t = ENNReal.ofReal (r * t) := (ENNReal.ofReal_mul hr).symm

end Floors
end PoincareMap

end RealPlaceGauge

end
