module

public import KeyTheorems.PoincareMap.LocalDensities.Places.LocalPlaceData
public import KeyTheorems.PoincareMap.DiscreteSeries.Bruhat.FloorConvolutions
public import KeyTheorems.PoincareMap.DiscreteSeries.Bruhat.FloorGroupConjugation
public import KeyTheorems.PoincareMap.DiscreteSeries.Bruhat.FloorGroups
public import KeyTheorems.PoincareMap.DiscreteSeries.Bruhat.FloorHeisenbergMeasures
public import KeyTheorems.PoincareMap.DiscreteSeries.Bruhat.FloorMeasures

/-!
# Orbit coordinates on the quadrics of the floors

Enumerate the remaining frame vectors on a floor and use their Gram
matrix to compare the Heisenberg chart with the floor quadric. The orbit
map then pushes the floor measure to the measure on the quadric.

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
  (ι : Type) [Fintype ι] [DecidableEq ι] {𝔰 : Shape} (T : 𝔰.Form A) (m : ℕ)
  [IsHermitianUnit T.splitGram] {l i j : ℕ}

variable {ι T m} {ν ρ : Measure T.G} [SFinite ν] [SFinite ρ]
  {s : T.G} {S : Subgroup T.G} {f Φ : T.G → ℝ≥0∞} (F : PlaceData ι T m) (b : Fin 𝔰.n)

namespace PlaceData

variable {F}

/-- The enumeration of the basis of V_a, the span of the basis vectors of floor at least a: first
the hyperbolic pair e_a, e*_a, then the basis vectors of the higher floors. -/
def floorIndexEnum (a : Fin 𝔰.ϱ) :
    Fin 2 ⊕ {i : 𝔰.BesselIndex // a + 1 ≤ floorOf i} → 𝔰.BesselIndex :=
  ![.inl a, eStar a] ⊕ᵥ Subtype.val

/-- The Gram matrix of the basis vectors of floor at least l. -/
def upperGram (l : ℕ) :
    Matrix {i : 𝔰.BesselIndex // l ≤ floorOf i} {i : 𝔰.BesselIndex // l ≤ floorOf i} A :=
  T.splitGram.submatrix Subtype.val Subtype.val

/-- The enumeration `floorIndexEnum a` of the basis of V_a has no repetitions. -/
lemma floorIndexEnum_injective (a : Fin 𝔰.ϱ) : Injective (floorIndexEnum a) := by
  -- the only coincidences to exclude are those of `e_a`, `e*_a` with a higher pair
  suffices (∀ c : Fin 𝔰.ϱ, a < c → a ≠ c) ∧ ∀ c : Fin 𝔰.ϱ, a < c → c ≠ a by
    simpa [floorIndexEnum, Injective] using this
  exact ⟨fun c hc ↦ hc.ne, fun c hc ↦ hc.ne'⟩

/-- The enumeration `floorIndexEnum a` lists exactly the basis indices of floor at least a. -/
lemma mem_range_floorIndexEnum (a : Fin 𝔰.ϱ) (i : 𝔰.BesselIndex) :
    i ∈ Set.range (floorIndexEnum a) ↔ a.val ≤ floorOf i := by
  have h_le (c : Fin 𝔰.ϱ) : c = a ∨ a < c ↔ a ≤ c := by rw [le_iff_eq_or_lt, eq_comm]
  obtain c | (k | z) | c := i
  · -- `e_c` is listed if `c = a` or `a < c`
    simp [floorIndexEnum, h_le]
  · -- the middle indices other than `z` have floor `n`
    have ha : a.val ≤ 𝔰.n := by grind
    simp [floorIndexEnum, ha]
  · -- `z` has floor ϱ
    simp [floorIndexEnum]
  · -- `e*_c` is listed if `c = a` or `a < c`
    simp [floorIndexEnum, h_le]

omit [IsHermitianUnit T.splitGram] [TopologicalSpace A] [MeasureSpace A] [Place A] in
/-- In the basis `floorIndexEnum a` of V_a, the form `T.splitGram` is a hyperbolic plane plus the
form `upperGram (a + 1)` on the higher floors. -/
lemma gram_inclMatrix_floorIndexEnum (a : Fin 𝔰.ϱ) :
    (inclMatrix A (floorIndexEnum a))ᴴ * T.splitGram * inclMatrix A (floorIndexEnum a) =
      planeSumGram (upperGram (T := T) (a + 1)) := by
  rw [gram_inclMatrix]
  -- the pair of floor `a` is orthogonal to the higher pairs
  suffices (∀ c : Fin 𝔰.ϱ, a < c → a = c → (1 : A) = 0) ∧
      ∀ c : Fin 𝔰.ϱ, a < c → c = a → (1 : A) = 0 by
    simpa [floorIndexEnum, upperGram, ← ext_iff] using this
  exact ⟨fun c hc h ↦ absurd h hc.ne, fun c hc h ↦ absurd h hc.ne'⟩

/-- For a < ϱ, the measure `F.floorQuadricMeasure a.castSucc` on the quadric h(v, v) = 0 of V_a can
be computed in the basis `floorIndexEnum a`. It is the image, under extension by zero, of the
measure `quadricMeasure` with parameter 0 of a hyperbolic plane plus the form `upperGram (a + 1)` on
the higher floors. -/
lemma floorQuadricMeasure_castSucc_eq_map (a : Fin 𝔰.ϱ) :
    F.floorQuadricMeasure a.castSucc =
      (quadricMeasure (upperGram (T := T) (a + 1)) 0).map
        (inclMatrix A (floorIndexEnum a) *ᵥ ·) := by
  -- Disintegrations of `floorVolume a` along `h(v, v)` are unique, and both sides are the member
  -- at `h(e_a, e_a) = 0` of such a disintegration.
  let E : Matrix 𝔰.BesselIndex (Fin 2 ⊕ {i : 𝔰.BesselIndex // a + 1 ≤ floorOf i}) A :=
    inclMatrix A (floorIndexEnum a)
  have h_left : Eᴴ * E = 1 := by
    simpa [submatrix_one _ (floorIndexEnum_injective a)] using
      gram_inclMatrix (A := A) (floorIndexEnum a) 1
  have h_vol : volume.map (E *ᵥ ·) = floorVolume a.castSucc :=
    map_inclMatrix_eq_floorVolume _ (floorIndexEnum_injective a) (mem_range_floorIndexEnum a)
  have h_herm : (upperGram (T := T) (a + 1)).IsHermitian :=
    IsHermitian.submatrix IsHermitianUnit.conjTranspose_eq _
  have h_dis :
      IsDisintegration (volume.map (E *ᵥ ·)) T.splitGram fun β : skewAdjoint A ↦
        (quadricMeasure (upperGram (T := T) (a + 1)) β).map (E *ᵥ ·) :=
    (isDisintegration_quadricMeasure (T := upperGram (T := T) (a + 1)) h_herm).map
      (gram_inclMatrix_floorIndexEnum a) h_left
  have h_zero :
      skewUnitMul (T.splitGram (𝔰.besselFrame a.castSucc) (𝔰.besselFrame a.castSucc)) = 0 := by
    ext
    simp
  rw [← h_zero]
  exact (F.isDisintegration_floorVolume _ h_vol).unique h_dis

/-- Let a < ϱ, let t be a unit, u a vector on the floors above a and β skew. The point ((t, t u), β)
of the chart `flatChart` of the quadric h(v, v) = 0 for a hyperbolic plane plus `upperGram (a + 1)`
is sent by `inclMatrix A (floorIndexEnum a)` to the image of e_a under the product of the Heisenberg
element `heisenbergElem a (u, β)` and the Weyl element `floorWeyl a t`. -/
lemma inclMatrix_mulVec_flatChart_eq_heisenbergElem_mulVec (a : Fin 𝔰.ϱ) (t : Aˣ)
    (u : {i : 𝔰.BesselIndex // a + 1 ≤ floorOf i} → A) (β : skewAdjoint A) :
    inclMatrix A (floorIndexEnum a) *ᵥ
        flatChart (upperGram (T := T) (a + 1)) 0 ((t, t.val • u), β) =
      (heisenbergElem (T := T) a (u, β)).val.val *ᵥ
        (floorWeyl a t.val : T.G).val.val *ᵥ Pi.single (.inl a) 1 := by
  have h_weyl : (floorWeyl a t.val : T.G).val.val *ᵥ Pi.single (.inl a) 1 =
      Pi.single (eStar a) t.val := by
    ext i
    simp [floorWeyl, weylOn, level, ← Pi.single_apply, col_apply']
  -- `c = h(u, u)`, written with the Gram matrix of the higher floors or after extension by zero
  set c : A := star u ⬝ᵥ upperGram (T := T) (a + 1) *ᵥ u with hc
  have h_form : star (inclMatrix A Subtype.val *ᵥ u) ⬝ᵥ T.splitGram *ᵥ inclMatrix A Subtype.val *ᵥ u
      = c := by
    rw [hc, upperGram, ← gram_inclMatrix, star_mulVec_dotProduct, mulVec_mulVec, mulVec_mulVec]
  -- the coordinates of the chart point, where `h(t u, t u) = t̄ t c`
  have h_chart : flatChart (upperGram (T := T) (a + 1)) 0 ((t, t.val • u), β) =
      ![(β - element * c) * t, t] ⊕ᵥ t.val • u := by
    have h_cancel : Ring.inverse (star t.val) * star t.val = 1 :=
      Ring.inverse_mul_cancel _ t.isUnit.star
    have h_scale : star (t.val • u) ⬝ᵥ upperGram (T := T) (a + 1) *ᵥ t.val • u =
        star t.val * (t * c) := by
      simp [mulVec_smul, hc, mul_left_comm]
    rw [flatChart, h_scale]
    congr 2
    rw [ZeroMemClass.coe_zero]
    linear_combination (-element * t * c) * h_cancel
  have h_incl (x y : A) (w : {i : 𝔰.BesselIndex // a + 1 ≤ floorOf i} → A) :
      inclMatrix A (floorIndexEnum a) *ᵥ (![x, y] ⊕ᵥ w) =
        Pi.single (eStar a) y + inclMatrix A Subtype.val *ᵥ w + x • Pi.single (.inl a) 1 := by
    ext i
    simp [floorIndexEnum, mulVec_apply_eq_sum, Pi.single_apply, Matrix.one_apply,
      add_comm, add_assoc]
    -- the two sums differ only in their `Fintype` instances
    congr!
  rw [h_chart, h_incl, mulVec_smul, h_weyl, heisenbergElem_mulVec, h_form]
  simp [inclMatrix_val_mulVec, ↓splitGram_col]

/-- Let f be the b-th vector of the frame (e_0, …, e_{ϱ-1}, z) = `𝔰.besselFrame`. The map
`orbitPoint b`, σ ↦ σ⁻¹ f, carries the measure `F.floorMeasure b` on the isometries fixing the basis
vectors of floor below b to the measure `F.floorQuadricMeasure b` on the quadric h(v, v) = h(f, f)
in the span of the other basis vectors. -/
lemma measurePreserving_orbitPoint {F : PlaceData ι T m} (b : Fin 𝔰.n) :
    MeasurePreserving (orbitPoint b) (F.floorMeasure b) (F.floorQuadricMeasure b) := by
  refine ⟨by fun_prop, b.lastCases (by simp [floorMeasure, map_orbitPoint_topFloorMeasure]) fun a ↦
               ?_⟩
  -- Below floor ϱ, integrate a test function `Φ` in the flat chart `χ` of the quadric. A chart
  -- point is the value of `orbitPoint` at a point of the big cell, the inverse of `floorWeyl a t`
  -- times a Heisenberg element.
  refine ext_of_lintegral _ fun Φ hΦ ↦ ?_
  let V : Type := {i : 𝔰.BesselIndex // a + 1 ≤ floorOf i} → A
  let χ (t : A) (u : V) (β : skewAdjoint A) : 𝔰.BesselIndex → A :=
    inclMatrix A (floorIndexEnum a) *ᵥ flatChart (upperGram (T := T) (a + 1)) 0 ((t, u), β)
  set d : ℕ := 𝔰.k + 1 + 2 * (𝔰.ϱ - (a + 1)) with hd
  -- both integrals are iterated integrals over `t`, the higher floors and the skew elements
  have h_floor : ∫⁻ v, Φ v ∂(F.floorMeasure a.castSucc).map (orbitPoint a.castSucc) =
      ∫⁻ t : A, modulus t ^ d * ∫⁻ u : V, ∫⁻ β : skewAdjoint A,
        Φ (orbitPoint a.castSucc ((floorWeyl a t : T.G)⁻¹ * heisenbergElem a (u, β)))
          ∂P.skewMeasure := by
    -- `fun_prop` has to unfold the measurable space that `volume` carries
    simp (disch := with_unfolding_all fun_prop) [floorMeasure, heisenbergMeasure, lintegral_map,
      mconv, lintegral_prod, lintegral_withDensity_eq_lintegral_mul, hd, V]
  have h_quadric : ∫⁻ v, Φ v ∂F.floorQuadricMeasure a.castSucc =
      ∫⁻ t : A, ∫⁻ u : V, ∫⁻ β : skewAdjoint A, Φ (χ t u β) ∂P.skewMeasure := by
    rw [floorQuadricMeasure_castSucc_eq_map]
    simp (disch := with_unfolding_all fun_prop)
      [lintegral_map, lintegral_prod, volume_eq_prod, χ, V]
  rw [h_floor, h_quadric]
  refine lintegral_congr_of_ae_imp ae_isUnit ?_
  rintro _ ⟨t, rfl⟩
  calc _ = modulus t.val ^ d *
        ∫⁻ u : V, ∫⁻ β : skewAdjoint A, Φ (χ t (t.val • u) β) ∂P.skewMeasure := by
        -- `orbitPoint` inverts, and the inverse of `heisenbergElem a (u, β)` has parameters
        -- `(-u, c - β)` with `c` independent of `β`; both substitutions keep the measure
        rw [← lintegral_neg_eq_self]
        refine congrArg _ (lintegral_congr fun u ↦ ?_)
        let v : 𝔰.BesselIndex → A := inclMatrix A (↑) *ᵥ (-u)
        let c : skewAdjoint A := skewPart (element * star v ⬝ᵥ T.splitGram *ᵥ v)
        have h_point (β : skewAdjoint A) :
            orbitPoint a.castSucc ((floorWeyl a t.val : T.G)⁻¹ * heisenbergElem a (-u, β)) =
              χ t (t.val • u) (c - β) := by
          refine .trans ?_ (inclMatrix_mulVec_flatChart_eq_heisenbergElem_mulVec a t u (c - β)).symm
          rw [mulVec_mulVec]
          simp [orbitPoint, heisenbergElem_inv, c, v]
        simp only [h_point]
        exact lintegral_sub_left_eq_self (fun β : skewAdjoint A ↦ Φ (χ t (t.val • u) β)) c
    _ = ∫⁻ u : V, ∫⁻ β : skewAdjoint A, Φ (χ t u β) ∂P.skewMeasure := by
      -- scaling the higher floors by `t` has modulus `modulus t` to the power of their dimension
      have h_scale : (volume : Measure V).map (t.val • ·) = (modulus t.val ^ d)⁻¹ • volume := by
        simpa [↓card_subtype_succ_le_floorOf_eq, smul_mulVec] using
          map_mulVec_volume _ (t.val • (1 : Matrix {i : 𝔰.BesselIndex // a + 1 ≤ floorOf i} _ A))
            (by simp [t.isUnit.pow])
      rw [eq_comm, lintegral_eq_mul_lintegral_map h_scale (by simp) (by simp),
        lintegral_map (by fun_prop) (by fun_prop)]

/-- For a floor `b : Fin 𝔰.n`, that is b ≤ ϱ, and s in G^(b) = `floorGroup b`, the map σ ↦ s σ⁻¹ f,
with f the frame vector of floor b, carries the floor measure `F.floorMeasure b` to the quadric
measure `F.floorQuadricMeasure b`. -/
lemma measurePreserving_mulVec_orbitPoint {s : T.G} {F : PlaceData ι T m} (b : Fin 𝔰.n)
    (hs : s ∈ floorGroup b) :
    MeasurePreserving (s *ᵥ orbitPoint b ·) (F.floorMeasure b) (F.floorQuadricMeasure b) := by
  -- `s` preserves `floorVolume b` and the form, hence the disintegration along the form.
  let M : Matrix 𝔰.BesselIndex 𝔰.BesselIndex A := s
  have h_incl : MeasurePreserving
      (fun v : {i : 𝔰.BesselIndex // b ≤ floorOf i} → A ↦ inclMatrix A Subtype.val *ᵥ v)
      volume (floorVolume b) :=
    (by fun_prop : Measurable _).measurePreserving volume
  -- extension by zero intertwines `M` with its block on the floors from `b` on
  have h_vol : MeasurePreserving (M *ᵥ ·) (floorVolume b) (floorVolume b) :=
    h_incl.of_semiconj (measurePreserving_floor_block_mulVec hs)
      (inclMatrix_mulVec_floor_block b.is_le hs) (by fun_prop)
  have h_form : Mᴴ * T.splitGram * M = T.splitGram := s.prop
  have h_inv : s⁻¹.val.val * M = 1 := s.val.inv_mul
  have h_image : IsDisintegration ((floorVolume b).map (M *ᵥ ·)) T.splitGram
      fun β : skewAdjoint A ↦ (F.floorQuadricMeasure b β).map (M *ᵥ ·) :=
    (F.isDisintegration_floorVolume b rfl).map h_form h_inv
  have h_same : IsDisintegration ((floorVolume b).map (M *ᵥ ·)) T.splitGram
      fun β : skewAdjoint A ↦ F.floorQuadricMeasure b β :=
    F.isDisintegration_floorVolume b h_vol.map_eq
  have h_quadric :
      MeasurePreserving (M *ᵥ ·) (F.floorQuadricMeasure b) (F.floorQuadricMeasure b) :=
    { measurable := h_vol.measurable, map_eq := h_image.unique h_same }
  exact h_quadric.comp (measurePreserving_orbitPoint b)

end PlaceData

end LevelGauge

end PoincareMap.Floors

end
