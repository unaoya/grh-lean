module

public import KeyTheorems.PoincareMap.LocalDensities.Places.StableFrameWeights
public import KeyTheorems.PoincareMap.DiscreteSeries.Bruhat.FloorConvolutions
public import KeyTheorems.PoincareMap.DiscreteSeries.Bruhat.FloorGroupConjugation
public import KeyTheorems.PoincareMap.DiscreteSeries.Bruhat.FloorGroups
public import KeyTheorems.PoincareMap.DiscreteSeries.Bruhat.FloorHeisenbergMeasures
public import KeyTheorems.PoincareMap.DiscreteSeries.Bruhat.FloorMeasures

/-!
# Bounds on the inverse depth weight

If a frame vector is deep at two points, the corresponding locus has small measure.
The integral of the inverse depth weight over the first floors is bounded by the
product of the inverse floor moduli times the gauge constant.

## Main definitions and results

* `floorMassLe_invStableProductVolume_pow` bounds deep vectors using floor mass.
* `lintegral_invDepthWeight_le` bounds the integral over the initial floors.
* `lintegral_mul_invDepthWeight_le` incorporates a weight invariant under the floor group.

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

/-- A combination of the orthonormal vectors, the columns of `F.orthonormalPart`, is orthogonal to
the frame vectors e_b with b < l and b < ϱ. -/
lemma isOrthogonalBelow_orthonormalPart_mulVec {l : ℕ} (w : F.FreeIndex → A) :
    IsOrthogonalBelow l (F.orthonormalPart *ᵥ w) :=
  fun b _ ↦ by simp

/-- Deep vectors are rare. For x in the set `F.positions` and every g, take the s-th power of the
depth of e_a at σ g and σ g x. Integrate it for the measure `F.floorMeasure a` in σ, over the σ with
σ g near at a + 1. The integral is at most Λ^(10⁴ n) (`F.FloorMassLe`), where Λ = `Γ.loss` is the
constant of the gauge and n = `𝔰.n`. -/
lemma floorMassLe_invStableProductVolume_pow (hx : x ∈ F.positions) :
    F.FloorMassLe a (Γ.loss ^ (10 ^ 4 * 𝔰.n)) fun g : T.G ↦ F.invStableProductVolume a g x ^ F.volumeExponent := by
  -- For `g` in the box `F.boxSet` the depth at `σ * g` is at most `φ(y_X)`, where `y = σ⁻¹ e_a`.
  refine Γ.floorMassLe_of_chart (b := a.castSucc) (fun ξ hξ g ↦ ?_) fun g hg ↦ ?_
  · simp only [invStableProductVolume_mul_left hξ]
  obtain ⟨φ, hφ⟩ : ∃ φ : (F.FreeIndex → A) → ℝ≥0∞,
      F.IsCommonBound Γ.toSize Γ.loss (F.commonVectors g x 0) φ := Γ.exists_commonBound g hg x hx 0
  have hφ_meas : Measurable φ := hφ.measurable
  have h_depth (σ : T.G) (hσ : σ ∈ floorGroup a) :
      F.invStableProductVolume a (σ * g) x ≤ φ (F.orthonormalPartᴴ *ᵥ T.splitGram *ᵥ orbitPoint a.castSucc σ) :=
    hφ.invStableProductVolume_le fun w _ ↦ (isOrthogonalBelow_orthonormalPart_mulVec w).mulVec
      (mem_partialUnitriangularGroup_of_mem_floorGroup hσ) le_rfl
  let Ψ : (𝔰.BesselIndex → A) → ℝ≥0∞ :=
    fun v ↦ φ (F.orthonormalPartᴴ *ᵥ T.splitGram *ᵥ v) ^ F.volumeExponent
  -- The bound over size `7` on the quadric comes from the bound over size `7 + 4` on X', at the
  -- cost of a factor `Λ ^ (99 n (7 + 6))`.
  have h_free : ∫⁻ u in Γ.vecsOfSize 11, φ u ^ F.volumeExponent ≤ Γ.loss ^ (99 * 𝔰.n * 12) :=
    hφ.lintegral_le 11
  have h_quadric : ∫⁻ v in Γ.vecsOfSize 7, Ψ v ∂F.floorQuadricMeasure a.castSucc ≤
      Γ.loss ^ (10 ^ 4 * 𝔰.n) :=
    calc
      _ ≤ Γ.loss ^ (99 * 𝔰.n * 13) * Γ.loss ^ (99 * 𝔰.n * 12) :=
        setLIntegral_orthonormalPart_le (j := 7) (hρ := .inr rfl) h_free
      _ = Γ.loss ^ (99 * 𝔰.n * 13 + 99 * 𝔰.n * 12) := by rw [pow_add]
      _ ≤ Γ.loss ^ (10 ^ 4 * 𝔰.n) := pow_le_pow_right₀ Γ.one_le_loss (by lia)
  exact ⟨Ψ, h_quadric, by fun_prop, fun σ hσ ↦ pow_le_pow_left' (h_depth σ hσ) _⟩

/-- The bound Λ^(10⁶ n³) for the product of the gauge losses over the floors of a head:
at most n floors at Λ^(10⁶ n²) each, with n = `𝔰.n` and Λ = `Γ.loss`.
The name `floorsConst` referred to this uniform bound over all floors. -/
noncomputable def allFloorsLossBound : ℝ≥0∞ := Γ.loss ^ (10 ^ 6 * 𝔰.n ^ 3)

/-- For j floors, the product of the gauge losses is bounded by the uniform estimate. -/
lemma lossPow_le_allFloorsLossBound (hj : j ≤ 𝔰.n) :
    Γ.loss ^ (10 ^ 6 * (𝔰.n * (𝔰.n * j))) ≤ Γ.allFloorsLossBound := by
  simp only [allFloorsLossBound, pow_three]
  exact pow_le_pow_right₀ Γ.one_le_loss
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hj)))

omit [TopologicalSpace A] [MeasureSpace A] [Place A] [IsHermitianUnit T.splitGram] in
/-- An element g of `floorGroup l` does not change the coordinate of a vector at e_c for c < l. -/
lemma mulVec_apply_inl_of_mem_floorGroup {l : ℕ} {g : T.G} {c : Fin 𝔰.ϱ} (hg : g ∈ floorGroup l)
    (hc : c < l) (v : 𝔰.BesselIndex → A) :
    (g *ᵥ v : 𝔰.BesselIndex → A) (Sum.inl c) = v (Sum.inl c) := by
  have h_row (i : 𝔰.BesselIndex) :
      g.val (Sum.inl c) i = (1 : Matrix 𝔰.BesselIndex 𝔰.BesselIndex A) (Sum.inl c) i :=
    apply_eq_one_apply_of_mem_floorGroup hg (Sum.inl c) i (.inl ⟨hc, c.is_lt⟩)
  conv_rhs => rw [← one_mulVec v]
  exact sum_congr rfl fun i _ ↦ congrArg (· * v i) (h_row i)

/-- Let the head p of length a + 1 be adapted (`Γ.IsHead`), x in `F.positions`, y in the box
`F.boxSet` and ν in `unipotentBelow a`, and write w_p for the Weyl element `weylElem (a + 1) p`. The
integral of the s-th power of the depth `F.invStableProductVolume a z x`, the inverse volume of
`F.stableProducts a z x`, at z = w_p n ν y, over the n in the Heisenberg group of floor a with z
near at a + 1, is at most |p_a|^(-r-1/2) Λ^(10⁶ n²). Here Λ = `Γ.loss`, the first factor is
`F.floorModulus a (p a)⁻¹`, and r = k + 1 + 2 (ϱ - a - 1). -/
lemma lintegral_invStableProductVolume_pow_section_le {y ν : T.G} (hp : Γ.IsHead (a + 1) p) (hx : x ∈ F.positions)
    (hy : y ∈ F.boxSet) (hν : ν ∈ unipotentBelow a) :
    ∫⁻ n : T.G, {z : T.G | F.IsNear (a + 1) z}.indicator
        (fun z : T.G ↦ F.invStableProductVolume a z x ^ F.volumeExponent) (weylElem (a + 1) p * (n * ν) * y)
      ∂heisenbergMeasure a ≤ F.floorModulus a (p a)⁻¹ * Γ.loss ^ (10 ^ 6 * (𝔰.n * 𝔰.n)) := by
  -- The vector `(w_p n ν)⁻¹ e_a` is a lift of a point `z` of the section `⟨e_a, z⟩ = star (p a)`.
  -- Its depth is at most `φ(z_X)`, for the common vectors orthogonal to the earlier vectors
  -- `(w_p n ν)⁻¹ e_b`, which are multiples of the `ν⁻¹ e*_b`.
  let forms : Matrix (Fin 𝔰.ϱ) F.FreeIndex A := (ν.val.val * F.orthonormalPart).toRows₁
  obtain ⟨φ, hφ⟩ : ∃ φ : (F.FreeIndex → A) → ℝ≥0∞,
      F.IsCommonBound Γ.toSize Γ.loss (F.commonVectors y x forms) φ :=
        Γ.exists_commonBound y hy x hx forms
  have hφ_meas : Measurable φ := hφ.measurable
  let c : Aˣ := star (p a)
  have h_depth (n : T.G) (hn : n ∈ floorUnipotent a) :
      F.invStableProductVolume a (weylElem (a + 1) p * (n * ν) * y) x ≤
        φ (F.orthonormalPartᴴ *ᵥ T.splitGram *ᵥ sectionPoint a c.val n) := by
    have hn_floor : n ∈ floorGroup a := (Subgroup.mem_inf.1 hn).left
    have h_orth (w : F.FreeIndex → A) (hw : w ∈ F.commonVectors y x forms) :
        IsOrthogonalBelow a ((weylElem (a + 1) p * (n * ν) : T.G) *ᵥ F.orthonormalPart *ᵥ w :
          𝔰.BesselIndex → A) := by
      intro b hb
      have hw_ker : forms *ᵥ w = 0 := hw.left
      have h_zero : (ν *ᵥ F.orthonormalPart *ᵥ w : 𝔰.BesselIndex → A) (Sum.inl b) = 0 := by
        rw [mulVec_mulVec]
        exact congrFun hw_ker b
      have h_assoc : (weylElem (a + 1) p * (n * ν)).val.val *ᵥ F.orthonormalPart *ᵥ w =
          (weylElem (a + 1) p : T.G).val.val *ᵥ n.val.val *ᵥ ν.val.val *ᵥ
            F.orthonormalPart *ᵥ w := by
        simp only [mulVec_mulVec, Subgroup.coe_mul, Units.val_mul, Matrix.mul_assoc]
      rw [h_assoc, weylElem_mulVec_eStar (hb.trans a.val.lt_succ_self),
        mulVec_apply_inl_of_mem_floorGroup hn_floor hb, h_zero, mul_zero]
    exact (hφ.invStableProductVolume_le h_orth).trans_eq (congrArg φ
      ((congrBelow_sectionPoint_orbitPoint hn_floor hν).orthonormalPart_conjTranspose_mulVec_eq
        a.is_lt.le))
  let Ψ : (𝔰.BesselIndex → A) → ℝ≥0∞ := (Γ.vecsOfSize (20 * 𝔰.n)).indicator fun z ↦
    φ (F.orthonormalPartᴴ *ᵥ T.splitGram *ᵥ z) ^ F.volumeExponent
  have hΨ : Measurable Ψ := .indicator (by fun_prop) measurableSet_vecsOfSize
  have h_point (n : T.G) (hn : n ∈ floorUnipotent a) :
      {z : T.G | F.IsNear (a + 1) z}.indicator (fun z : T.G ↦ F.invStableProductVolume a z x ^ F.volumeExponent)
        (weylElem (a + 1) p * (n * ν) * y) ≤ Ψ (sectionPoint a c.val n) := by
    refine indicator_apply_le' (fun h_near ↦ ?_) fun _ ↦ zero_le
    have h_size : sectionPoint a c.val n ∈ Γ.vecsOfSize (20 * 𝔰.n) :=
      sectionPoint_mem_vecsOfSize_of_isNear hp hy hn hν h_near
    simp only [Ψ, indicator_of_mem h_size]
    exact pow_le_pow_left' (h_depth n hn) _
  have h_section : ∫⁻ z, Ψ z ∂sectionMeasure T a c ≤
      modulus (p a)⁻¹.val ^ (2⁻¹ : ℝ) * Γ.loss ^ (10 ^ 6 * (𝔰.n * 𝔰.n)) := by
    have h_modulus : modulus c⁻¹.val = modulus (p a)⁻¹.val := by simp [c]
    have h_exp : 20 * 𝔰.n + 3 + (99 * 𝔰.n * (20 * 𝔰.n + 7) + 99 * 𝔰.n * (20 * 𝔰.n + 5 + 1)) ≤
        10 ^ 6 * (𝔰.n * 𝔰.n) := by
      nlinarith
    grw [lintegral_indicator measurableSet_vecsOfSize,
      setLIntegral_sectionMeasure_le c (hφ.lintegral_le (20 * 𝔰.n + 5)), ← pow_add, ← pow_add,
      h_modulus, pow_le_pow_right₀ Γ.one_le_loss h_exp]
  have h_heisenberg : ∫⁻ n, Ψ (sectionPoint a c.val n) ∂heisenbergMeasure (T := T) a =
      modulus (p a)⁻¹.val ^ (𝔰.k + 1 + 2 * (𝔰.ϱ - (a + 1))) * ∫⁻ z, Ψ z ∂sectionMeasure T a c := by
    simp [sectionMeasure, lintegral_map hΨ (measurable_sectionPoint _), c, ← mul_assoc, ← mul_pow,
      ENNReal.inv_mul_cancel]
  grw [lintegral_le_of_ae_imp ae_mem_floorUnipotent h_point, h_heisenberg, h_section, floorModulus,
    mul_assoc]

/-- For z near at j, `F.invDepthWeight j x z` is the product over the floors l < j of the s-th
powers, s = `F.volumeExponent`, of the depths of e_l at z and z x. Let the head p of length a + 1 be
adapted (`Γ.IsHead`), x in `F.positions`, y in the box `F.boxSet` and ν in `unipotentBelow a`. The
integral over the n in the Heisenberg group of floor a of the inverse weight of length a + 1 at
`weylElem (a + 1) p` n ν y is at most the inverse weight of length a at `weylElem a p` ν y, times
`F.floorModulus a (p a)⁻¹` and the power 10⁶ `𝔰.n`² of the constant `Γ.loss` of the gauge. -/
lemma lintegral_invDepthWeight_succ_le {y ν : T.G} (hp : Γ.IsHead (a + 1) p) (hx : x ∈ F.positions)
    (hy : y ∈ F.boxSet) (hν : ν ∈ unipotentBelow a) :
    ∫⁻ n : T.G, F.invDepthWeight (a + 1) x (weylElem (a + 1) p * (n * ν * y)) ∂heisenbergMeasure a ≤
      F.invDepthWeight a x (weylElem a p * (ν * y)) *
        (F.floorModulus a (p a)⁻¹ * Γ.loss ^ (10 ^ 6 * (𝔰.n * 𝔰.n))) := by
  have h_near_meas : MeasurableSet {z : T.G | F.IsNear (a + 1) z} := measurableSet_isNear
  have h_split (n : T.G) (hn : n ∈ floorUnipotent a) :
      F.invDepthWeight (a + 1) x (weylElem (a + 1) p * (n * ν * y)) ≤
        F.invDepthWeight a x (weylElem a p * (ν * y)) * {z : T.G | F.IsNear (a + 1) z}.indicator
          (fun z : T.G ↦ F.invStableProductVolume a z x ^ F.volumeExponent) (weylElem (a + 1) p * (n * ν) * y) := by
    rw [← mul_assoc]
    set z : T.G := weylElem (a + 1) p * (n * ν) * y with hz
    -- the weight of length `a` does not see the new Weyl and Heisenberg factors
    have h_lower : F.invDepthWeight a x z = F.invDepthWeight a x (weylElem a p * (ν * y)) := by
      simp [hz, weylElem_succ, weylElem_mul_left_comm, Subgroup.mem_inf.mp hn, mul_assoc]
    rw [← h_lower]
    obtain h_far | h_near := em' (F.IsNear (a + 1) z)
    · simp [invDepthWeight, h_far]
    · simp [invDepthWeight, h_near, h_near.anti a.val.le_succ, depthWeight_succ, ENNReal.mul_inv,
        ENNReal.inv_pow]
  grw [lintegral_le_of_ae_imp ae_mem_floorUnipotent h_split, lintegral_const_mul _ (by fun_prop),
    Γ.lintegral_invStableProductVolume_pow_section_le a hp hx hy hν]

/-- The integral of the inverse weight. Let the head p of length j ≤ ϱ be adapted (`Γ.IsHead`), x a
position and g near at j (ξ g lies in the box for some ξ in `partialUnitriangularGroup j`). Let
w_p = `weylElem j p`. The integral of the inverse weight `F.invDepthWeight j x` at w_p ν g, for the
convolution of the Heisenberg measures of the floors below j in the variable ν, is at most
`Γ.allFloorsLossBound` = Λ^(10⁶ n³) times the product over a < j of the
|p_a|^(-r_a-1/2) = `F.floorModulus a (p a)⁻¹`. -/
lemma lintegral_invDepthWeight_le {g : T.G} (hj : j ≤ 𝔰.ϱ) (hp : Γ.IsHead j p)
    (hx : x ∈ F.positions) (h_near : F.IsNear j g) :
    ∫⁻ ν : T.G, F.invDepthWeight j x (weylElem j p * (ν * g)) ∂ascConv heisenbergMeasure j ≤
      (∏ a ∈ Finset.range j, F.floorModulus a (p a)⁻¹) * Γ.allFloorsLossBound := by
  -- Move `g` into the box `F.boxSet`, then use induction on the length of the head.
  obtain ⟨ξ, hξ, h_box⟩ : ∃ ξ ∈ partialUnitriangularGroup j, ξ * g ∈ F.boxSet := h_near
  obtain ⟨γ, hγ, n, hn, rfl⟩ : ∃ γ ∈ floorGroup j, ∃ n ∈ unipotentBelow j, ξ = γ * n :=
    exists_floorGroup_mul_unipotentBelow hξ
  have h_floors (a : ℕ) (ha : a ≤ j) :
      ∫⁻ ν, F.invDepthWeight a x (weylElem a p * (ν * (γ * n * g))) ∂ascConv heisenbergMeasure a ≤
        (∏ l ∈ .range a, F.floorModulus l (p l)⁻¹) * Γ.loss ^ (10 ^ 6 * (𝔰.n * (𝔰.n * a))) := by
    induction a with
    | zero => simp [invDepthWeight, depthWeight, ascConv, indicator_apply_le']
    | succ a ih =>
      lift a to Fin 𝔰.ϱ using ha.trans hj
      have hp_succ : Γ.IsHead (a + 1) p := fun l hl ↦ hp l (hl.trans ha)
      calc
        _ = ∫⁻ ν, ∫⁻ u, F.invDepthWeight (a + 1) x (weylElem (a + 1) p * (u * ν * (γ * n * g)))
              ∂heisenbergMeasure a ∂ascConv heisenbergMeasure a := by
          rw [ascConv_heisenbergMeasure_succ, lintegral_mconv_symm (by fun_prop)]
        _ ≤ ∫⁻ ν, F.invDepthWeight a x (weylElem a p * (ν * (γ * n * g))) *
              (F.floorModulus a (p a)⁻¹ * Γ.loss ^ (10 ^ 6 * (𝔰.n * 𝔰.n)))
              ∂ascConv heisenbergMeasure a :=
          lintegral_le_of_ae_imp ae_ascConv_mem_unipotentBelow fun ν hν ↦
            Γ.lintegral_invDepthWeight_succ_le a hp_succ hx h_box hν
        _ ≤ _ := by
          grw [lintegral_mul_const _ (by fun_prop), ih (by lia), prod_range_succ]
          exact le_of_eq (by ring)
  have h_right_inv : ascConv heisenbergMeasure j ∗ₘ .dirac n = ascConv heisenbergMeasure j :=
    (ascConv_heisenbergMeasure_invariant hn).left
  calc ∫⁻ ν, F.invDepthWeight j x (weylElem j p * (ν * g)) ∂ascConv heisenbergMeasure j
    _ = ∫⁻ ν, F.invDepthWeight j x (weylElem j p * (γ⁻¹ * ν * γ * n * g))
          ∂ascConv heisenbergMeasure j := by
      -- the measure is invariant under `n` and under conjugation by `γ`
      conv_lhs => rw [← h_right_inv, lintegral_mconv_dirac,
        lintegral_eq_of_dirac_mconv_eq (ascConv_heisenbergMeasure_dirac_comm γ hγ)]
    _ = ∫⁻ ν, F.invDepthWeight j x (weylElem j p * (ν * (γ * n * g))) ∂ascConv heisenbergMeasure
      j := by
      -- `γ⁻¹` commutes with `weylElem j p` and does not change the weight
      simp [weylElem_mul_left_comm, hγ, mul_assoc]
    _ ≤ (∏ l ∈ .range j, F.floorModulus l (p l)⁻¹) * Γ.loss ^ (10 ^ 6 * (𝔰.n * (𝔰.n * j))) :=
      h_floors j le_rfl
    _ ≤ _ := mul_le_mul_right (Γ.lossPow_le_allFloorsLossBound hj.step) _

/-- Let the head p of length j ≤ ϱ be adapted, x a position and j ≤ b. Let Φ be measurable, left
invariant under `partialUnitriangularGroup b` and zero off the points near at b. Integrate Φ(g)
times the inverse weight at `weylElem j p * g` against the convolution of the Heisenberg measures of
the floors below j with a measure ρ. The result is at most the product over a < j of the
`F.floorModulus a (p a)⁻¹`, times `Γ.allFloorsLossBound`, times the integral of Φ against ρ. -/
lemma lintegral_mul_invDepthWeight_le {b : ℕ} {Φ : T.G → ℝ≥0∞} {ρ : Measure T.G} [SFinite ρ]
    (hj : j ≤ 𝔰.ϱ) (hp : Γ.IsHead j p) (hx : x ∈ F.positions) (hjb : j ≤ b)
    (hΦ : (partialUnitriangularGroup b).FixesLeft Φ ∧ ∀ g : T.G, ¬F.IsNear b g → Φ g = 0)
    (hΦ_meas : Measurable Φ) :
    ∫⁻ g : T.G, Φ g * F.invDepthWeight j x (weylElem j p * g) ∂ascConv heisenbergMeasure j ∗ₘ ρ ≤
      (∏ a ∈ Finset.range j, F.floorModulus a (p a)⁻¹) * Γ.allFloorsLossBound * ∫⁻ g : T.G, Φ g ∂ρ := by
  obtain ⟨hΦ_inv, hΦ_zero⟩ := hΦ
  rw [lintegral_mconv_symm (by fun_prop), mul_comm, ← lintegral_mul_const _ hΦ_meas]
  gcongr with y
  have h_pull (ν : T.G) (hν : ν ∈ unipotentBelow j) :
      Φ (ν * y) * F.invDepthWeight j x (weylElem j p * (ν * y)) =
        Φ y * F.invDepthWeight j x (weylElem j p * (ν * y)) := by
    rw [hΦ_inv ν (unipotentBelow_le_partialUnitriangularGroup hν)]
  rw [lintegral_congr_of_ae_imp ae_ascConv_mem_unipotentBelow h_pull,
    lintegral_const_mul _ (by fun_prop)]
  by_cases h_near : F.IsNear b y
  · grw [Γ.lintegral_invDepthWeight_le hj hp hx (h_near.anti hjb)]
  · simp [hΦ_zero y h_near]

end PoincareMap.Floors.Gauge
