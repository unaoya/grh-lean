module

public import KeyTheorems.PoincareMap.LocalDensities.Places.FloorOrbitCoordinates
public import KeyTheorems.PoincareMap.DiscreteSeries.Bruhat.FloorConvolutions
public import KeyTheorems.PoincareMap.DiscreteSeries.Bruhat.FloorGroupConjugation
public import KeyTheorems.PoincareMap.DiscreteSeries.Bruhat.FloorGroups
public import KeyTheorems.PoincareMap.DiscreteSeries.Bruhat.FloorHeisenbergMeasures
public import KeyTheorems.PoincareMap.DiscreteSeries.Bruhat.FloorMeasures

/-!
# Place data, floor measures and depth

A place datum `F` fixes a unit M, a compact set K and a basis adapted to the frame. The group
measure is built floor by floor: floor `l ≤ ϱ` chooses the frame vector f_l on its quadric and an
element of the Heisenberg group along it, and floor ϱ + 1 carries the measure of H. The letters
Y^(l), K and M are those of the head of `KeyTheorems.PoincareMap.LocalDensities.Places.Lengths`.

Notions from other files:
* G = `T.G` is the unitary group of `T.splitGram`, a hermitian form with ϱ = `𝔰.ϱ` hyperbolic pairs
  e_a, e*_a; its basis vectors are indexed by `𝔰.BesselIndex`, and n = `𝔰.n` is ϱ + 1.
* G^(l) = `floorGroup l` is the group of isometries that fix the basis vectors of floor below l;
  H = `besselH` is G^(ϱ+1).
* R^(l) = `partialUnitriangularGroup l` is the group of isometries that are unitriangular on the
  first l frame vectors, and U = `besselU` is the Bessel unipotent group.
* `orbitPoint b g` is the vector g⁻¹ f_b, where f_b is the frame vector of floor b, and
  `F.floorQuadricMeasure b` is the measure on the quadric through f_b.
* η_l = `heisenbergMeasure l` is the measure of the Heisenberg group of floor l, and `weylLaw l` is
  a measure carried by the inverse Weyl elements of floor l.

## Main definitions and results

* `PoincareMap.Floors.PlaceData`, `PoincareMap.Floors.PlaceData.floorMeasure`, `PoincareMap.Floors.PlaceData.groupMeasure`:
  the data and the measures.
* `PoincareMap.Floors.PlaceData.IsNear`, `PoincareMap.Floors.PlaceData.IsStable`,
  `PoincareMap.Floors.PlaceData.stableProducts`, `PoincareMap.Floors.PlaceData.invStableProductVolume`,
  `PoincareMap.Floors.PlaceData.depthWeight`: points near K, stable vectors, their products with e_a, depth
  and the weight.
* `PoincareMap.Floors.PlaceData.measurePreserving_orbitPoint`: a floor measure maps to the measure of the
  quadric.
* `PoincareMap.Floors.PlaceData.partialGroupMeasure_mconv_dirac`,
  `PoincareMap.Floors.PlaceData.lintegral_partialGroupMeasure_weylElem_inv_mul`: invariance on the right,
  and invariance under a Weyl element on the left for the lower floors, for integrals of functions
  fixed on the left by G^(j), when the group measure is Haar.

## Relation to the literature

Source: new. Part of the proof of the Poincaré map estimate, shown for this proof.

See `KeyTheorems.PoincareMap.MainTerm.OpenCellMoment` for the global estimate.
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
  (ι : Type) [Fintype ι] [DecidableEq ι] {𝔰 : Shape} (T : 𝔰.Form A) (m : ℕ)
  [IsHermitianUnit T.splitGram] {l i j : ℕ}

variable {ι T m} {ν ρ : Measure T.G} [SFinite ν] [SFinite ρ]
  {s : T.G} {S : Subgroup T.G} {f Φ : T.G → ℝ≥0∞} (F : PlaceData ι T m) (b : Fin 𝔰.n)

namespace PlaceData

variable {F}

/-- The measure θ_l = `F.floorMeasure l` of floor l is concentrated on the group
G^(l) = `floorGroup l`: almost every `x` lies in `floorGroup l`. -/
lemma ae_floorMeasure_mem : ∀ᵐ x : T.G ∂F.floorMeasure l, x ∈ floorGroup l := by
  fun_cases floorMeasure
  · -- below floor ϱ, both factors are carried by G^(l)
    have h_heisenberg : ∀ᵐ x : T.G ∂heisenbergMeasure l, x ∈ floorGroup l :=
      ae_mem_floorUnipotent.mono fun x hx ↦ hx.1
    have h_weyl : ∀ᵐ x : T.G ∂weylLaw l, x ∈ floorGroup l := by
      simp [ae_map_iff measurable_floorWeyl.fun_inv.aemeasurable, measurableSet_floorGroup]
    exact ae_mem_mconv h_weyl h_heisenberg measurableSet_floorGroup
  -- floors ϱ and ϱ + 1 carry `F.topFloorMeasure` and `F.measureH`, the higher ones the Dirac
  -- measure at 1
  case case2 h_floor => simp [ae_topFloorMeasure_mem_floorGroup, h_floor]
  case case3 h_floor => simp [ae_measureH_mem_besselH, h_floor]
  case case4 => simp

/-- Congruence rule for integrals over floor `l`: since `F.floorMeasure l` is carried by the group
G^(l) = `floorGroup l`, the integrand may be changed outside G^(l). -/
@[congr]
lemma lintegral_floorMeasure_congr {μ : Measure T.G} (hμ : F.floorMeasure l = μ)
    (h_eq : ∀ σ ∈ floorGroup l, f σ = Φ σ) :
    lintegral (F.floorMeasure l) f = lintegral μ Φ := by
  rw [← hμ]
  exact lintegral_congr_of_ae_imp ae_floorMeasure_mem h_eq

/-- The measure of floor `𝔰.n = ϱ + 1` is the measure of H. -/
@[simp]
lemma floorMeasure_top : F.floorMeasure 𝔰.n = F.measureH := by simp [floorMeasure]

/-- The convolution θ_{ϱ+1} ∗ ⋯ ∗ θ_l of the floor measures from floor `l` on is the convolution
from floor `l + 1` on, convolved with θ_l = `F.floorMeasure l`. -/
lemma quotientMeasureFrom_eq_succ_mconv :
    F.quotientMeasureFrom l = F.quotientMeasureFrom (l + 1) ∗ₘ F.floorMeasure l := by
  obtain hl | hl : l < 𝔰.ϱ + 2 ∨ 𝔰.ϱ + 2 ≤ l := lt_or_ge l (𝔰.ϱ + 2)
  · rw [quotientMeasureFrom, show 𝔰.ϱ + 2 - l = 𝔰.ϱ + 2 - (l + 1) + 1 by lia, descConv]
  · -- all three measures are the Dirac measure at 1
    have h_dirac : F.floorMeasure l = dirac 1 := by grind [floorMeasure]
    rw [h_dirac, mconv_dirac_one, quotientMeasureFrom, quotientMeasureFrom,
      Nat.sub_eq_zero_of_le hl,
      Nat.sub_eq_zero_of_le (hl.trans l.le_succ), descConv, descConv]

/-- Let l < ϱ = `𝔰.ϱ`, the number of hyperbolic pairs, and let θ_a = `F.floorMeasure a`. Then
θ_{l+i} ∗ ⋯ ∗ θ_l equals `weylLaw l` ∗ (θ_{l+i} ∗ ⋯ ∗ θ_{l+1}) ∗ η_l. Here `weylLaw l` is carried by
the inverses of the elements `floorWeyl l c` that swap the lines of e_l and e*_l, and
η_l = `heisenbergMeasure l` is the Haar measure of the Heisenberg group attached to e_l. -/
lemma descConv_floorMeasure_succ {F : PlaceData ι T m} (h : l < 𝔰.ϱ) :
    descConv F.floorMeasure l (i + 1) =
      (weylLaw l ∗ₘ descConv F.floorMeasure (l + 1) i) ∗ₘ heisenbergMeasure l := by
  -- `weylLaw l` commutes with the higher floors, which are carried by `G^(l+1)`
  have h_comm :
      descConv F.floorMeasure (l + 1) i ∗ₘ weylLaw l =
        weylLaw l ∗ₘ descConv F.floorMeasure (l + 1) i := by
    refine mconv_comm_of_ae ((ae_descConv_mem ae_floorMeasure_mem).mono fun s hs ↦ ?_)
    have h_commute (c : A) : (floorWeyl l c : T.G)⁻¹ * s = s * (floorWeyl l c)⁻¹ :=
      (commute_weylOn (by lia) hs).inv_left.eq
    simp (disch := fun_prop) [dirac_mconv, mconv_dirac, Measure.map_map, comp_def, h_commute]
  rw [descConv, floorMeasure, ite_eq_left h, ← mconv_assoc, h_comm]

omit [TopologicalSpace A] [MeasureSpace A] [Place A] [IsHermitianUnit T.splitGram] in
/-- Let j < ϱ and let w_j(c) = `floorWeyl j c` be the Weyl element of floor j with unit parameter
c. The diagonal elements `weylRatio (j + 1) p q` and `weylRatio j p q`, with entries p_a / q_a at
the e_a, differ by a factor that takes w_j((p_j / q_j) c)⁻¹ to w_j(c)⁻¹. -/
lemma weylRatio_succ_mul_floorWeyl_inv (hj : j < 𝔰.ϱ) (p q : ℕ → Aˣ) (c : Aˣ) :
    weylRatio (j + 1) p q * (floorWeyl j ((p j / q j).val * c : A))⁻¹ =
      (weylRatio j p q * (floorWeyl j (c : A))⁻¹ : T.G) := by
  -- Compare the entries: both sides are a diagonal matrix times a monomial matrix. The `simp` call
  -- writes the entries as case distinctions on the floor and level of the two indices.
  ext a b
  simp [coe_weylRatio, floorWeyl, weylOn, division_def, Ring.mul_inverse_rev]
  grind [Units.inv_mul, =_ star_mul, oppositeIndex_involutive_and_floorOf_level]

/-- Let j ≤ ϱ = `𝔰.ϱ`, the number of hyperbolic pairs e_a, e*_a, and let `weylRatio j p q` be the
diagonal isometry that scales e_a by p_a / q_a for a < j. Left translation by it multiplies the
integral of a measurable Φ ≥ 0 for `F.quotientMeasureFrom 0`, the convolution of all the measures
`F.floorMeasure a`, by the product over a < j of |p_a / q_a| ^ (k + 2 (ϱ - a)). Here k = `𝔰.k` and
|·| is the `modulus` of the ring `A`, the factor by which a unit scales its volume. -/
lemma lintegral_weylRatio_mul {Φ : T.G → ℝ≥0∞} {F : PlaceData ι T m} {p q : ℕ → Aˣ} (hj : j ≤ 𝔰.ϱ)
    (hΦ : Measurable Φ) :
    ∫⁻ x : T.G, Φ (weylRatio j p q * x) ∂F.quotientMeasureFrom 0 =
      (∏ a ∈ Finset.range j, modulus (p a / q a).val ^ (𝔰.k + 2 * (𝔰.ϱ - a))) *
        ∫⁻ x : T.G, Φ x ∂F.quotientMeasureFrom 0 := by
  induction j with
  | zero => simp [weylRatio]
  | succ j ih =>
    -- split off the Weyl element of floor `j`; `μ` is the rest of the convolution
    let μ : Measure T.G :=
      descConv F.floorMeasure (j + 1) (𝔰.ϱ - j + 1) ∗ₘ heisenbergMeasure j ∗ₘ
        descConv F.floorMeasure 0 j
    have hμ : F.quotientMeasureFrom 0 = weylLaw j ∗ₘ μ := by
      rw [quotientMeasureFrom, show 𝔰.ϱ + 2 - 0 = j + (𝔰.ϱ - j + 1 + 1) by lia,
        descConv_add, zero_add, descConv_floorMeasure_succ hj, mconv_assoc, mconv_assoc]
    -- integrate first over the parameter `c` of that Weyl element
    have h_split (Ψ : T.G → ℝ≥0∞) (hΨ : Measurable Ψ) :
        ∫⁻ x : T.G, Ψ x ∂F.quotientMeasureFrom 0 =
          ∫⁻ c : A, P.modulus c ^ (𝔰.k + 1 + 2 * (𝔰.ϱ - (j + 1))) *
            ∫⁻ y : T.G, Ψ ((floorWeyl j c)⁻¹ * y) ∂μ := by
      rw [hμ, lintegral_mconv hΨ, lintegral_map (by fun_prop) (by fun_prop),
        lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (by fun_prop)]
      simp only [Pi.mul_apply]
    -- rescaling the parameter of the Weyl element by `r` absorbs the new factor
    set r : Aˣ := p j / q j with hr
    have h_shift (c : Aˣ) :
        weylRatio (j + 1) p q * (floorWeyl j (r * c : A))⁻¹ =
          (weylRatio j p q * (floorWeyl j (c : A))⁻¹ : T.G) :=
      weylRatio_succ_mul_floorWeyl_inv hj p q c
    have h_exp : 𝔰.k + 2 * (𝔰.ϱ - j) = 𝔰.k + 1 + 2 * (𝔰.ϱ - (j + 1)) + 1 := by lia
    have hΦ_shift (n : ℕ) : Measurable fun x : T.G ↦ Φ (weylRatio n p q * x) := by fun_prop
    -- by induction it suffices to compare the translations by the elements of length `j + 1`, `j`
    rw [Finset.prod_range_succ_comm, ← hr, mul_assoc, ← ih (by lia), h_split _ (hΦ_shift (j + 1)),
      h_split _ (hΦ_shift j)]
    -- substitute `r * c` for `c` on the left, which costs the factor `modulus r`
    rw [lintegral_eq_mul_lintegral_map (map_mul_volume r) (modulus_ne_zero r) (modulus_ne_top r),
      lintegral_map (by fun_prop) (by fun_prop), ← lintegral_const_mul _ (by fun_prop),
      ← lintegral_const_mul _ (by fun_prop)]
    -- almost every parameter is a unit, where `h_shift` applies
    refine lintegral_congr_ae (ae_isUnit.mono ?_)
    rintro _ ⟨c, rfl⟩
    simp [h_exp, h_shift, mul_pow, ← mul_assoc, pow_succ']

/-- Let S be a subgroup that contains G^(l) = `floorGroup l`, the isometries fixing the basis
vectors of floor below l, and let R^(l) = `partialUnitriangularGroup l` be the group of the
isometries unitriangular on the first l frame vectors. If f ≥ 0 is measurable and left invariant
under R^(l+1) ∩ S, its integral for the measure `F.floorMeasure l` on G^(l) does not change under
right translation by an element s of R^(l) ∩ S. -/
lemma lintegral_floorMeasure_mul_right {s : T.G} {S : Subgroup T.G} {f : T.G → ℝ≥0∞}
    {F : PlaceData ι T m} (hS : floorGroup l ≤ S)
    (hf_inv : (partialUnitriangularGroup (l + 1) ⊓ S).FixesLeft f)
    (hs : s ∈ partialUnitriangularGroup l ⊓ S) (hf : Measurable f := by fun_prop) :
    ∫⁻ x : T.G, f (x * s) ∂F.floorMeasure l = ∫⁻ x : T.G, f x ∂F.floorMeasure l := by
  obtain ⟨hs_unitri, hsS⟩ : s ∈ partialUnitriangularGroup l ∧ s ∈ S := Subgroup.mem_inf.mp hs
  obtain ⟨γ, hγ, ν, hν, rfl⟩ : ∃ γ ∈ floorGroup l, ∃ ν ∈ unipotentBelow l, s = γ * ν :=
    exists_floorGroup_mul_unipotentBelow hs_unitri
  -- The factor ν drops out: x γ ν = ((x γ) ν (x γ)⁻¹) x γ, and f is invariant under the conjugate.
  have h_drop (x : T.G) (hx : x ∈ floorGroup l) : f (x * (γ * ν)) = f (x * γ) := by
    have h_unitri : x * γ * ν * (x * γ)⁻¹ ∈ partialUnitriangularGroup (l + 1) :=
      unipotentBelow_le_partialUnitriangularGroup (conj_mem_unipotentBelow (mul_mem hx hγ) hν)
    have h_mem : x * γ * ν * (x * γ)⁻¹ ∈ S := by
      rw [mul_assoc x γ]
      exact mul_mem (mul_mem (hS hx) hsS) (inv_mem (hS (mul_mem hx hγ)))
    calc f (x * (γ * ν)) = f (x * γ * ν * (x * γ)⁻¹ * (x * γ)) := by
          rw [inv_mul_cancel_right, mul_assoc]
      _ = f (x * γ) := hf_inv _ ⟨h_unitri, h_mem⟩ (x * γ)
  rw [lintegral_floorMeasure_congr rfl h_drop]
  obtain h | rfl | h := lt_trichotomy l 𝔰.n
  · -- On G^(l), `f = f₀ ∘ orbitPoint b`; the points of `x` and of `x γ` differ by the action of
    -- `γ⁻¹`, and both maps carry the floor measure to the same quadric measure.
    let b : Fin 𝔰.n := ⟨l, h⟩
    obtain ⟨f₀, hf₀, hf_eq⟩ : ∃ f₀ : (𝔰.BesselIndex → A) → ℝ≥0∞,
        Measurable f₀ ∧ ∀ x ∈ floorGroup l, f x = f₀ (orbitPoint b x) :=
      exists_factor_orbitPoint b hf fun t ⟨ht_unitri, ht⟩ ↦ hf_inv t ⟨ht_unitri, hS ht⟩
    calc ∫⁻ x : T.G, f (x * γ) ∂F.floorMeasure l
        = ∫⁻ x : T.G, f₀ ((γ⁻¹ : T.G) *ᵥ orbitPoint b x) ∂F.floorMeasure l := by
          refine lintegral_floorMeasure_congr rfl fun x hx ↦ ?_
          rw [hf_eq _ (mul_mem hx hγ), orbitPoint, orbitPoint, mulVec_mulVec, _root_.mul_inv_rev,
            Subgroup.coe_mul, Units.val_mul]
      _ = ∫⁻ v : 𝔰.BesselIndex → A, f₀ v ∂F.floorQuadricMeasure b :=
          (measurePreserving_mulVec_orbitPoint b (inv_mem hγ)).lintegral_comp hf₀
      _ = ∫⁻ x : T.G, f₀ (orbitPoint b x) ∂F.floorMeasure l :=
          ((measurePreserving_orbitPoint b).lintegral_comp hf₀).symm
      _ = ∫⁻ x : T.G, f x ∂F.floorMeasure l := (lintegral_floorMeasure_congr rfl hf_eq).symm
  · -- on the last floor G^(l) is H, under which `F.measureH` is right invariant
    rw [floorMeasure_top, ← lintegral_mconv_dirac, F.measureH_mconv_dirac (by simpa using hγ)]
  · -- above the last floor the group G^(l) is trivial
    have hγ_one : γ = 1 := by simpa [floorGroup_eq_bot h] using hγ
    simp [hγ_one]

/-- The convolution `F.partialGroupMeasure l i` of the Heisenberg and floor measures of the `i`
floors from `l` on is carried by G^(l) = `floorGroup l`, the isometries fixing the basis vectors of
floor below `l`. -/
lemma ae_partialGroupMeasure_mem {F : PlaceData ι T m} :
    ∀ᵐ x : T.G ∂F.partialGroupMeasure l i, x ∈ floorGroup l := by
  have h_heisenberg {a : ℕ} : ∀ᵐ x : T.G ∂heisenbergMeasure a, x ∈ floorGroup a :=
    ae_mem_floorUnipotent.mono fun x hx ↦ hx.1
  exact ae_descConv_mem (ae_mem_mconv h_heisenberg ae_floorMeasure_mem)

/-- Let η_a = `heisenbergMeasure a` and θ_a = `F.floorMeasure a`. If l + i = ϱ + 2, the convolution
(η_{ϱ+1}∗θ_{ϱ+1}) ∗ ⋯ ∗ (η_l∗θ_l) of i factors is invariant under right translation by every s in
G^(l) = `floorGroup l`. -/
lemma partialGroupMeasure_mconv_dirac {s : T.G} {F : PlaceData ι T m} (h : l + i = 𝔰.ϱ + 2)
    (hs : s ∈ floorGroup l) :
    F.partialGroupMeasure l i ∗ₘ dirac s = F.partialGroupMeasure l i := by
  induction i generalizing l s with
  | zero =>
    have hl : 𝔰.ϱ + 2 ≤ l := by lia
    have hs_one : s = 1 := by simpa [floorGroup_eq_bot hl] using hs
    rw [hs_one, mconv_dirac_one]
  | succ i ih =>
    -- Write the measure as `ρ ∗ₘ F.floorMeasure l` and apply `lintegral_floorMeasure_mul_right` to
    -- the `ρ`-average of a test function.
    let ρ : Measure T.G := F.partialGroupMeasure (l + 1) i ∗ₘ heisenbergMeasure l
    have h_split : F.partialGroupMeasure l (i + 1) = ρ ∗ₘ F.floorMeasure l := by
      rw [partialGroupMeasure, descConv, mconv_assoc]
    -- An element `t` of `R^(l+1) ∩ G^(l)` is `u * n` with `u` in `G^(l+1)`, absorbed by induction,
    -- and `n` in the Heisenberg group of floor `l`, absorbed by `heisenbergMeasure l`.
    have hρ_right (t : T.G) (ht : t ∈ partialUnitriangularGroup (l + 1) ⊓ floorGroup l) :
        ρ ∗ₘ dirac t = ρ := by
      obtain ⟨u, hu, n, hn, rfl⟩ :
          ∃ u ∈ floorGroup (l + 1), ∃ n ∈ floorUnipotent l, t = u * n :=
        exists_floorGroup_mul_floorUnipotent ht
      obtain ⟨hn_right, -⟩ := heisenbergMeasure_mconv_dirac hn
      have hu_right : F.partialGroupMeasure (l + 1) i ∗ₘ dirac u = F.partialGroupMeasure (l + 1)
        i :=
        ih (by lia) hu
      calc ρ ∗ₘ dirac (u * n)
          = F.partialGroupMeasure (l + 1) i ∗ₘ (heisenbergMeasure l ∗ₘ dirac u) ∗ₘ dirac n := by
            simp only [ρ, ← dirac_mconv_dirac, mconv_assoc]
        _ = (F.partialGroupMeasure (l + 1) i ∗ₘ dirac u) ∗ₘ (heisenbergMeasure l ∗ₘ dirac n) := by
            simp only [← dirac_mconv_heisenbergMeasure_comm hu, mconv_assoc]
        _ = ρ := by rw [hu_right, hn_right]
    refine ext_of_lintegral _ fun f hf ↦ ?_
    let avg (y : T.G) : ℝ≥0∞ := ∫⁻ x : T.G, f (x * y) ∂ρ
    have h_inv : (partialUnitriangularGroup (l + 1) ⊓ floorGroup l).FixesLeft avg := by
      intro t ht g
      simp only [avg, ← lintegral_mconv_dirac, ← dirac_mconv_dirac, ← mconv_assoc, hρ_right t ht]
    calc ∫⁻ x : T.G, f x ∂(F.partialGroupMeasure l (i + 1) ∗ₘ dirac s)
        = ∫⁻ y : T.G, avg (y * s) ∂F.floorMeasure l := by
          rw [lintegral_mconv_dirac, h_split, lintegral_mconv_symm (by fun_prop)]
          simp only [avg, mul_assoc]
      _ = ∫⁻ y : T.G, avg y ∂F.floorMeasure l :=
          lintegral_floorMeasure_mul_right le_rfl h_inv
            ⟨mem_partialUnitriangularGroup_of_mem_floorGroup hs, hs⟩
      _ = ∫⁻ x : T.G, f x ∂F.partialGroupMeasure l (i + 1) := by
        rw [h_split, lintegral_mconv_symm hf]

/-- The group measure, the convolution over all floors, is right invariant. -/
instance isMulRightInvariant_groupMeasure : F.groupMeasure.IsMulRightInvariant where
  map_mul_right_eq_self g := by
    -- G^(0) is the whole group
    have hg : g ∈ floorGroup 0 := by simp
    rw [← mconv_dirac, groupMeasure, partialGroupMeasure_mconv_dirac (zero_add (𝔰.ϱ + 2)) hg]

/-- Let η_a = `heisenbergMeasure a` and θ_a = `F.floorMeasure a`. The measure
`F.partialGroupMeasure 0 j` = (η_{j−1}∗θ_{j−1}) ∗ ⋯ ∗ (η₀∗θ₀) equals the ascending convolution η₀ ∗
⋯ ∗ η_{j−1} convolved with the descending convolution θ_{j−1} ∗ ⋯ ∗ θ₀. -/
lemma partialGroupMeasure_zero_eq {F : PlaceData ι T m} :
    F.partialGroupMeasure 0 j = ascConv heisenbergMeasure j ∗ₘ descConv F.floorMeasure 0 j := by
  induction j with
  | zero => simp [descConv, ascConv]
  | succ j ih =>
    -- `F.floorMeasure j` is carried by `floorGroup j`, so it commutes with the lower
    -- `heisenbergMeasure`.
    have h_comm :
        F.floorMeasure j ∗ₘ ascConv heisenbergMeasure j =
          ascConv heisenbergMeasure j ∗ₘ F.floorMeasure j :=
      mconv_comm_of_ae (F.ae_floorMeasure_mem.mono ascConv_heisenbergMeasure_dirac_comm)
    calc F.partialGroupMeasure 0 (j + 1)
        = (heisenbergMeasure j ∗ₘ F.floorMeasure j) ∗ₘ F.partialGroupMeasure 0 j := by
          simp only [partialGroupMeasure, descConv_succ]
      _ = heisenbergMeasure j ∗ₘ ((F.floorMeasure j ∗ₘ ascConv heisenbergMeasure j) ∗ₘ
            descConv F.floorMeasure 0 j) := by
          simp only [ih, mconv_assoc]
      _ = ascConv heisenbergMeasure (j + 1) ∗ₘ descConv F.floorMeasure 0 (j + 1) := by
          simp only [h_comm, descConv_succ, ascConv_heisenbergMeasure_succ, mconv_assoc]

/-- The measure θ_l = `F.floorMeasure l` of every floor of the place datum `F` is non-zero. -/
lemma floorMeasure_ne_zero {F : PlaceData ι T m} (l : ℕ) : F.floorMeasure l ≠ 0 := by
  obtain hl | rfl | hl : l < 𝔰.n ∨ l = 𝔰.n ∨ 𝔰.n < l := lt_trichotomy l 𝔰.n
  · -- the measure maps onto a non-zero quadric measure
    have h_map : (F.floorMeasure l).map (orbitPoint ⟨l, hl⟩) = F.floorQuadricMeasure ⟨l, hl⟩ :=
      (measurePreserving_orbitPoint ⟨l, hl⟩).map_eq
    have h_quadric : F.floorQuadricMeasure ⟨l, hl⟩ ≠ 0 := by
      simp (disch := fun_prop) [NeZero.ne]
    intro h_zero
    rw [h_zero, Measure.map_zero] at h_map
    exact h_quadric h_map.symm
  · rw [floorMeasure_top]
    exact NeZero.ne F.measureH
  · have h_dirac : F.floorMeasure l = dirac 1 := by grind [floorMeasure]
    rw [h_dirac]
    exact dirac_ne_zero

/-- The measure `F.partialGroupMeasure l i` of the place data `F` is non-zero. It is the convolution
of the measures `heisenbergMeasure a` and `F.floorMeasure a` over the `i` floors l ≤ a < l + i.
Floor a < ϱ is the hyperbolic pair e_a, e*_a, floor ϱ is z, and floor ϱ + 1 holds the other middle
vectors. -/
lemma partialGroupMeasure_ne_zero {F : PlaceData ι T m} : F.partialGroupMeasure l i ≠ 0 := by
  have h_heis (a : ℕ) : (heisenbergMeasure a : Measure T.G) ≠ 0 := by
    obtain ha | ha : a < 𝔰.ϱ ∨ 𝔰.ϱ ≤ a := lt_or_ge a 𝔰.ϱ
    · -- it is a factor of `F.floorMeasure a`
      intro h_zero
      apply F.floorMeasure_ne_zero a
      rw [floorMeasure, ite_eq_left ha, h_zero, mconv_zero]
    · rw [heisenbergMeasure_eq_dirac_one ha]
      exact dirac_ne_zero
  -- the total mass of a convolution is the product of the total masses
  have h_univ (μ μ' : Measure T.G) [SFinite μ] [SFinite μ'] :
      (μ ∗ₘ μ') Set.univ = μ Set.univ * μ' Set.univ := by
    simp [mconv_apply_eq_lintegral .univ]
  rw [← measure_univ_ne_zero]
  induction i generalizing l with
  | zero => simp [descConv]
  | succ i ih =>
    have h_mass : F.partialGroupMeasure l (i + 1) Set.univ = F.partialGroupMeasure (l + 1) i
      Set.univ *
        (heisenbergMeasure (T := T) l Set.univ * F.floorMeasure l Set.univ) := by
      rw [partialGroupMeasure, descConv, h_univ, h_univ]
    rw [h_mass]
    refine mul_ne_zero ih ?_
    simp [h_heis, floorMeasure_ne_zero]

/-- Let the measure `F.groupMeasure` on the unitary group, the convolution over all floors, be a
Haar measure and equal `ρ ∗ ν`, with `ρ` carried by the subgroup `S`, right invariant under `S` and
commuting with the unit mass at `s`. Then left translation by `s` does not change the `ν`-integral
of a measurable `Φ ≥ 0` that is invariant under left translation by `S` (`S.FixesLeft Φ`). -/
lemma lintegral_mul_left_eq_of_factor {ν ρ : Measure T.G} [SFinite ν] [SFinite ρ] {s : T.G}
    {S : Subgroup T.G} {Φ : T.G → ℝ≥0∞} {F : PlaceData ι T m} [F.groupMeasure.IsHaarMeasure]
    (h_factor : F.groupMeasure = ρ ∗ₘ ν) (hρ_mem : ∀ᵐ y : T.G ∂ρ, y ∈ S)
    (hρ_right : ∀ t ∈ S, ρ ∗ₘ dirac t = ρ) (hs : dirac s ∗ₘ ρ = ρ ∗ₘ dirac s) (hΦ : Measurable Φ)
    (hΦ_inv : S.FixesLeft Φ) :
    ∫⁻ g : T.G, Φ (s * g) ∂ν = lintegral ν Φ := by
  -- Take `f > 0` integrable for `F.groupMeasure`. For any `μ` with `F.groupMeasure = ρ ∗ₘ μ`, the
  -- integral of `Φ` for `μ` is the integral for `F.groupMeasure` of `Φ * f` divided by the
  -- `ρ`-average of `f`, an expression that does not mention `μ`.
  obtain ⟨f, hf_pos, hf, hf_int⟩ : ∃ f : T.G → NNReal,
      (∀ x : T.G, 0 < f x) ∧ Measurable f ∧ ∫⁻ x : T.G, f x ∂F.groupMeasure < ∞ :=
    exists_pos_lintegral_lt_of_sigmaFinite F.groupMeasure top_ne_zero
  let avg (g : T.G) : ℝ≥0∞ := ∫⁻ y : T.G, f (y * g) ∂ρ
  have h_avg (y : T.G) (hy : y ∈ S) (g : T.G) : avg (y * g) = avg g :=
    calc ∫⁻ x : T.G, f (x * (y * g)) ∂ρ
        = ∫⁻ x : T.G, f (x * g) ∂(ρ ∗ₘ dirac y) := by
          rw [lintegral_mconv_dirac]
          simp only [mul_assoc]
      _ = avg g := by rw [hρ_right y hy]
  have hρ : ρ ≠ 0 := by
    rintro rfl
    exact F.partialGroupMeasure_ne_zero (h_factor.trans (zero_mconv ν))
  have h_avg_ne (g : T.G) : avg g ≠ 0 := by
    have hf_ne (x : T.G) : f x ≠ 0 := (hf_pos x).ne'
    simpa (disch := fun_prop) [avg, EventuallyEq, hf_ne] using hρ
  have h_formula (μ : Measure T.G) [SFinite μ] (hμ : F.groupMeasure = ρ ∗ₘ μ) :
      ∫⁻ x : T.G, Φ x / avg x * f x ∂F.groupMeasure = lintegral μ Φ := by
    rw [hμ, lintegral_mconv_symm (by fun_prop)] at hf_int ⊢
    have h_avg_lt : ∀ᵐ g : T.G ∂μ, avg g < ∞ := ae_lt_top (by fun_prop) hf_int.ne
    refine lintegral_congr_ae (h_avg_lt.mono fun g hg ↦ ?_)
    calc ∫⁻ y : T.G, Φ (y * g) / avg (y * g) * f (y * g) ∂ρ
        = ∫⁻ y : T.G, Φ g / avg g * f (y * g) ∂ρ :=
          lintegral_congr_ae (hρ_mem.mono fun y hy ↦ by simp only [hΦ_inv y hy g, h_avg y hy])
      _ = Φ g / avg g * avg g := lintegral_const_mul _ (by fun_prop)
      _ = Φ g := ENNReal.div_mul_cancel (h_avg_ne g) hg.ne
  -- the translate of `ν` by `s` is such a measure too, as `F.groupMeasure` is left invariant
  have h_translate : F.groupMeasure = ρ ∗ₘ (dirac s ∗ₘ ν) := by
    rw [← mconv_assoc, ← hs, mconv_assoc, ← h_factor, dirac_mconv, map_mul_left_eq_self]
  rw [← lintegral_dirac_mconv, ← h_formula _ h_translate, h_formula ν h_factor]

/-- Let `F.groupMeasure`, the convolution of the measures `heisenbergMeasure a` and
`F.floorMeasure a` over all ϱ + 2 floors a (ϱ = `𝔰.ϱ`), be a Haar measure. Let j ≤ ϱ + 2 and let `p`
be a sequence of units. Let w be the inverse of the Weyl element `weylElem j p`, which sends e_a to
p_a e*_a and e*_a to e_a / p̄_a for a < j and fixes the other basis vectors. If Φ ≥ 0 is measurable
and left invariant under G^(j) = `floorGroup j`, the isometries fixing the basis vectors of floor
below j, then Φ(w g) and Φ(g) have the same integral for the convolution `F.partialGroupMeasure 0 j`
over the floors below j. -/
lemma lintegral_partialGroupMeasure_weylElem_inv_mul {Φ : T.G → ℝ≥0∞} {F : PlaceData ι T m}
    [F.groupMeasure.IsHaarMeasure] (p : ℕ → Aˣ) (hΦ : Measurable Φ)
    (hΦ_inv : (floorGroup j).FixesLeft Φ) (hj : j ≤ 𝔰.ϱ + 2 := by lia) :
    ∫⁻ g : T.G, Φ ((weylElem j p)⁻¹ * g) ∂F.partialGroupMeasure 0 j =
      ∫⁻ g : T.G, Φ g ∂F.partialGroupMeasure 0 j := by
  -- Apply `lintegral_mul_left_eq_of_factor` to the floors `j, …, ϱ + 1` of `F.groupMeasure`; they
  -- are carried by `floorGroup j`, which commutes with `weylElem j p`.
  obtain ⟨i, hij⟩ : ∃ i : ℕ, 𝔰.ϱ + 2 = j + i := Nat.exists_eq_add_of_le hj
  have hM : F.groupMeasure = F.partialGroupMeasure j i ∗ₘ F.partialGroupMeasure 0 j := by
    rw [groupMeasure, hij, partialGroupMeasure, descConv_add, zero_add]
  have h_comm : F.partialGroupMeasure j i ∗ₘ dirac (weylElem j p)⁻¹ =
      dirac (weylElem j p)⁻¹ ∗ₘ F.partialGroupMeasure j i := by
    refine mconv_comm_of_ae (ae_partialGroupMeasure_mem.mono fun s hs ↦ ?_)
    have h_commute : (weylElem j p : T.G)⁻¹ * s = s * (weylElem j p)⁻¹ :=
      (commute_weylElem hs).inv_left.eq
    rw [dirac_mconv_dirac, dirac_mconv_dirac, h_commute]
  have h_right (t : T.G) (ht : t ∈ floorGroup j) :
      F.partialGroupMeasure j i ∗ₘ dirac t = F.partialGroupMeasure j i :=
    partialGroupMeasure_mconv_dirac hij.symm ht
  exact lintegral_mul_left_eq_of_factor hM ae_partialGroupMeasure_mem h_right h_comm.symm hΦ hΦ_inv

end PlaceData

end LevelGauge

end PoincareMap.Floors

end
