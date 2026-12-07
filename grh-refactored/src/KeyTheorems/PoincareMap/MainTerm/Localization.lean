module

public import KeyTheorems.PoincareMap.LocalDensities.FinitePlaces.LastEntry.SemilocalModulus
public import KeyTheorems.PoincareMap.LocalDensities.FinitePlaces.LastEntry.ScaledOrbitalIntegrals
public import KeyTheorems.PoincareMap.MainTerm.BigCell
public import KeyTheorems.PoincareMap.MainTerm.FillingLevel.FillingLevelData
public import NumberTheory.NumberFields.Adelic.Adeles.AdelicPairSplit
public import KeyTheorems.PoincareMap.LocalDensities.FinitePlaces.StandardLevel.FramesStandardLevel
public import KeyTheorems.PoincareMap.MainTerm.FillingLevel.FillingLocalCharacter
public import KeyTheorems.PoincareMap.MainTerm.GlobalSieve
public import NumberTheory.NumberFields.NumberTheory.General.FrequencySums
public import KeyTheorems.PoincareMap.BesselSeriesData.Box.BoxMeasurability
public import KeyTheorems.PoincareMap.LocalDensities.FinitePlaces.FiniteDepth.BesselFiniteDepth
public import KeyTheorems.PoincareMap.RealPlace.Basic.FrameLattice
public import KeyTheorems.PoincareMap.BesselSeriesData.BesselLevelStructure
public import NumberTheory.NumberFields.Adelic.SemilocalAnalysis.LocalFactors
public import GaloisRepresentations.Existence.Shimura.HeckeTower.HeckeData
public import KeyTheorems.PoincareMap.BesselSeriesData.FillingDataAndTerms
public import NumberTheory.NumberFields.NumberTheory.General.AdelicRepresentatives
public import KeyTheorems.PoincareMap.LocalDensities.FinitePlaces.LastEntry.KloostermanSum
public import KeyTheorems.PoincareMap.Terms.Cutoffs.AmplitudeSums
public import KeyTheorems.PoincareMap.MainTerm.FillingLevel.FillingLevelComparison
public import KeyTheorems.PoincareMap.DiscreteSeries.Bruhat.FloorGroups

/-!
# Localization of the coset amplitudes

The coset amplitude factors into a Kloosterman sum at the selected places and an orbital
integral at the infinite places.

## Relation to the literature

Source: new. Factorization of the coset amplitudes into local factors, part of the main-term bound,
shown for this proof.
-/

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields ThetaFunction UnitaryGroups Weil

@[expose] public section

open PoincareMap

namespace PoincareMap.BesselSeriesData

open PoincareMap.Filling MatrixAlgebra.Filling NumberFields.Filling UnitaryGroups.Filling

open NumberField MeasureTheory Matrix ENNReal Fintype Floors FloorGroups Function
  ComplexOrder SemilocalField Measure Filter Complex Set

variable {E : Type} [Field E] [CMType E] {𝔰 : Shape}

variable {S : BesselSeriesData E 𝔰} {T : Finset (FinPlace E)} [T.StarStable] {x : S.GFin}

/-! ### Global against local: levels, moduli and characters -/

/-- For a finite adele `t` and a tuple `x` of finite adeles, the vector `vectorOfLastEntry` of their
projections to `T`, formed with the projection of `S.piN`, is the projection of their vector
`vectorOfLastEntry`. -/
theorem vectorOfLastEntry_evalPlaces (t : 𝔸f E) (x : 𝔰.κ → 𝔸f E) :
    vectorOfLastEntry (S.piN.map (evalPlaces T)) (evalPlaces T t) (evalPlaces T ∘ x) =
      evalPlaces T ∘ vectorOfLastEntry S.piN t x := by
  -- Coordinate by coordinate: `evalPlaces T` is a ring homomorphism that commutes with `star`.
  apply funext
  simp [Sum.forall, vectorOfLastEntry, besselLatticeBasis, middleInclusionMatrix, mulVec,
    dotProduct,
    Matrix.diagonal, apply_ite (evalPlaces T), ← star_evalPlaces, -Units.val_inv_eq_inv_val]

/-- The projection to `T` of h_c⁻¹ w_p σ h_c' is w_p times the projection of h_c⁻¹ σ h_c'. -/
lemma toPlaces_translateByClassReps_weylElem_mul {σ : (S.ratMiddle E).G} {p : ℕ → Eˣ}
    (c c' : S.Classes) :
    S.toPlaces T (S.translateByClassReps c c' (weylElem 𝔰.ϱ p * σ)) =
      weylElem 𝔰.ϱ (Units.map (ratToPlaces T) ∘ p) *
        S.toPlaces T (S.translateByClassReps c c' σ) := by
  -- Move the adelic Weyl element to the left and project it entry by entry.
  set q : ℕ → (LocProd T)ˣ := Units.map (ratToPlaces T) ∘ p
  rw [translateByClassReps_weylElem_mul, map_mul]
  congr 1
  -- The name `q` keeps `simp` from unfolding the units on the right.
  ext : 3
  simp [toPlaces, weylElem, weylOn, apply_ite (evalPlaces T), -star_algebraMap_finAdele,
    -Units.val_inv_eq_inv_val]
  rfl

variable [P : IntegralPlace (LocProd T)]
  {F : PlaceData (FinitePlaceOrthonormalIndex 𝔰) (S.latticeMiddle (LocProd T))
    (finitePlaceHyperbolicPairs 𝔰)}

/-- Let `F` be a filling datum at `T` (`hF`): a large lattice datum on the completions at `T` whose
modulus `F.levelUnit` is the component of `M = p₀p₁ = S.ideleM`. Let `M⁻¹` be integral off `T`
(`hM_inv`). Then `P.modulus F.levelUnit` is `(M ^ f)⁻¹ ^ 2`, with `M` read as the natural number
`S.M` and `f` the number of infinite places of `E`. -/
theorem IsFillingData.modulus_levelUnit [hF : S.IsFillingData T F]
    [hM_inv : Fact (S.ideleM⁻¹.val ∈ integralOff T)] :
    P.modulus F.levelUnit = (S.M ^ numInfPlaces E : ℝ≥0∞)⁻¹ ^ 2 := by
  -- The product formula for `S.ideleM`, which is a unit off `T`, squared.
  have h_rat : P.modulus F.levelUnit ^ (2⁻¹ : ℝ) = (S.M ^ numInfPlaces E : ℝ≥0∞)⁻¹ := by
    simpa [hF.levelUnit_eq, ideleM_val, ← ofReal_norm] using
      P.modulus_evalPlaces_rpow_half ⟨((mem_Ô_iff T).1 S.ideleM_mem).2, hM_inv.out⟩
  rw [← h_rat, ← rpow_natCast, Nat.cast_ofNat, rpow_inv_rpow two_ne_zero]

/-- Let `F` be a filling datum at `T` (`hF`): a large lattice datum on the completions at `T` whose
modulus `F.levelUnit` is the component of `M = p₀p₁ = S.ideleM`. Let `M⁻¹` be integral off `T`
(`hM_inv`). Let 𝖴 = `besselU` be the group of block upper unitriangular isometries. The order
`S.unipotentOrder` of the reduction modulo `M` of the integral points of 𝖴, times the measure
`F.unipotentMass` of 𝖴 ∩ K(M) at `T`, is one. Here `K(M) = F.congruenceSubgroup` consists of the
integral points congruent to `1` modulo `M`. -/
theorem IsFillingData.unipotentOrder_mul_unipotentMass_eq_one [hF : S.IsFillingData T F]
    [hM_inv : Fact (S.ideleM⁻¹.val ∈ integralOff T)] :
    S.unipotentOrder * F.unipotentMass = 1 := by
  -- By `modulus_levelUnit` the floor `l` has volume `(M ^ f)⁻¹ ^ (2 d + 1)`, with
  -- `f = numInfPlaces E` and `d = k + 1 + 2 (ϱ - (l + 1))`; sum the exponents.
  have h_sum (n : ℕ) :
      ∑ l ∈ .range n, (2 * (𝔰.k + 1 + 2 * (n - (l + 1))) + 1) = n * (2 * 𝔰.k + 2 * n + 1) := by
    induction n with
    | zero => simp
    | succ n ih => grind [Finset.sum_range_succ']
  simp [-Nat.cast_mul, PlaceData.unipotentMass, PlaceData.floorModulus, hF.modulus_levelUnit,
    ← rpow_natCast_mul, ← pow_mul _ 2, ← pow_succ, Finset.prod_pow_eq_pow_sum]
  rw [pow_mul, h_sum, ← mul_pow]
  simp [ENNReal.mul_inv_cancel, Nat.Prime.ne_zero, -Nat.cast_mul]

/-! ### Counting images modulo `M` by measures -/

/-- Let `F` be a filling datum at `T` (`hF`): a large lattice datum on the completions at `T` whose
modulus `F.levelUnit` is the component of `M = p₀p₁ = S.ideleM`. Let `M⁻¹` be integral off `T`
(`hM_inv`). Let `B` be a subgroup of the finite adelic unitary group and `μ` an s-finite measure on
the unitary group over the product `LocProd T` of the completions at `T`. Suppose that almost every
point for `μ` is the projection (`toPlaces`) of an element of `B` integral off `T`, and that `μ` is
invariant under right translation by the projections of the elements of `B`. Then the order of the
image `S.reducedImage B` modulo `M` of the integral points of `B`, times the measure of the
principal congruence subgroup `K(M) = F.congruenceSubgroup`, is the measure of the group
`unitaryLevel P.integers 1 _` of integral points at `T`. -/
theorem IsFillingData.card_reducedImage_mul_measure_congruenceSubgroup_eq [hF : S.IsFillingData T F]
    [hM_inv : Fact (S.ideleM⁻¹.val ∈ integralOff T)] {B : Subgroup S.GFin}
    {μ : Measure (U (S.latticeMiddle (LocProd T)).splitGram)} [SFinite μ]
    (h_supp : ∀ᵐ z : U (S.latticeMiddle (LocProd T)).splitGram ∂μ,
      ∃ x ∈ B, S.toPlaces T x = z ∧ S.IsIntegralOff T x)
    (h_inv : ∀ x ∈ B, μ ∗ₘ Measure.dirac (S.toPlaces T x) = μ) :
    Nat.card (S.reducedImage B) * μ F.congruenceSubgroup =
      μ (unitaryLevel P.integers 1 (S.latticeMiddle (LocProd T)).splitGram) := by
  classical
  -- Index the measurable pieces by reductions and use any lift only to compute one piece.
  let C (s : S.reducedImage B) : Set (U (S.latticeMiddle (LocProd T)).splitGram) :=
    {z | ∃ k : S.latticeStabilizer, k.val ∈ B ∧ S.reduction k = s ∧
      z * S.toPlaces T k ∈ F.congruenceSubgroup}
  have h_piece (s : S.reducedImage B) (k : S.latticeStabilizer)
      (hk : k.val ∈ B) (h_red : S.reduction k = s) :
      C s = (· * S.toPlaces T k) ⁻¹' F.congruenceSubgroup := by
    ext z
    constructor
    · rintro ⟨l, -, hl_red, hl⟩
      have h_same := (hF.reduction_eq_iff l k).1 (hl_red.trans h_red.symm)
      simpa [mul_assoc] using mul_mem hl h_same
    · exact fun hz ↦ ⟨k, hk, h_red, hz⟩
  have h_meas_vol (s : S.reducedImage B) : MeasurableSet (C s) ∧
      μ (C s) = μ F.congruenceSubgroup := by
    obtain ⟨k, hk, h_red⟩ := s.prop
    rw [h_piece s k hk h_red]
    refine ⟨measurable_mul_const _ P.measurableSet_unitaryLevel, ?_⟩
    nth_rw 2 [← h_inv _ hk]
    rw [μ.mconv_dirac, μ.map_apply (by fun_prop) P.measurableSet_unitaryLevel]
    rfl
  have hC_disj : Pairwise (onFun Disjoint C) := by
    refine fun s t hst ↦ disjoint_left.2 fun z hz hz' ↦ hst (Subtype.ext ?_)
    obtain ⟨k, -, hk_red, hk⟩ := hz
    obtain ⟨l, -, hl_red, hl⟩ := hz'
    rw [← hk_red, ← hl_red, hF.reduction_eq_iff]
    simpa using mul_mem (inv_mem hk) hl
  have h_cover : ⋃ s, C s =ᵐ[μ]
      (unitaryLevel P.integers 1 (S.latticeMiddle (LocProd T)).splitGram : Set _) := by
    refine eventuallyEqSet_iff.2 (h_supp.mono ?_)
    rintro _ ⟨x, hx, rfl, hx_off⟩
    refine mem_iUnion.trans ⟨fun ⟨s, hs⟩ ↦ ?_, fun hxK ↦ ?_⟩
    · obtain ⟨k, -, -, hk⟩ := hs
      exact (mul_mem_cancel_right (mem_latticeStabilizer_iff.1 k.prop).2).1
        (P.unitaryLevel_le_unitaryLevel_one hk)
    · lift x to S.latticeStabilizer using mem_latticeStabilizer_iff.2 ⟨hx_off, hxK⟩
      refine ⟨⟨S.reduction x⁻¹, x⁻¹, inv_mem hx, rfl⟩, x⁻¹, inv_mem hx, rfl, ?_⟩
      simpa only [Subgroup.coe_inv, map_inv, mul_inv_cancel] using (one_mem F.congruenceSubgroup)
  rw [← measure_congr h_cover, measure_iUnion hC_disj (fun s ↦ (h_meas_vol s).1)]
  simp [(h_meas_vol _).2, Nat.card_eq_fintype_card]

/-! ### Double cosets and the Kloosterman sum -/

omit P in
/-- Let `γ = w_p σ` with `σ` fixing the `ϱ` hyperbolic pairs of the basis. Let 𝖴 = `besselU` be the
unipotent group and `𝖴_c(M) = S.classUnipotent c` the group of its rational points `u` with
`h_c⁻¹ u h_c ≡ 1` modulo `M`. Let `r` and `r'` list rational points of 𝖴 without repetition, with
exactly one in each of the cosets `u 𝖴_c(M)` and `u' 𝖴_c'(M)` for which `u⁻¹ γ u'` is a term. Let
`W = S.besselFn side` be the full or the cut Bessel function on the points at infinity. Then the sum
`cosetAmplitude` of the amplitudes of the terms `u γ u'⁻¹` is the sum, over the pairs of
representatives that give a term `δ`, of the orbital integrals `∫ W(y) ⊗ W(δ⁻¹ y)^* dy`. -/
lemma hasSum_leftTranslateCorrelation_cosetAmplitude [WeilData E]
    [S.HasLevelAndSizeBounds] {side : FullOrCut} {σ : S.G E}
    (hσ : σ ∈ floorGroup 𝔰.ϱ) (p : ℕ → Eˣ) {c c' : S.Classes} {s : S.ResidueGL} {ι ι' : Type}
    {r : ι → S.G E} {r' : ι' → S.G E} (hr : ∀ w : ι, r w ∈ besselU) (hr' : ∀ w : ι', r' w ∈ besselU)
    (r_inj : Injective r) (r'_inj : Injective r')
    (h_rep : ∀ u ∈ besselU, ∀ u' ∈ besselU,
      u⁻¹ * (weylElem 𝔰.ϱ p * σ) * u' ∈ S.termsOver c s c' →
        (∃! v : S.classUnipotent c, u * v.val⁻¹ ∈ range r) ∧
        ∃! v' : S.classUnipotent c', u' * v'.val⁻¹ ∈ range r') :
    HasSum
      (fun w : ι × ι' ↦ (S.termsOver c s c').indicator
        (fun δ : S.G E ↦ leftTranslateCorrelation volume
          (fun y : InfinitePlace E → 𝔰.G₁ ↦ WithLp.toLp 2 (S.besselFn side y)) (S.ratToInf δ))
        ((r w.1)⁻¹ * (weylElem 𝔰.ϱ p * σ) * r' w.2))
      (S.cosetAmplitude side c s c' (weylElem 𝔰.ϱ p * σ)) := by
  -- The group `𝖴_c(M) × 𝖴_c'(M)` acts freely on the terms in `X = 𝖴 γ 𝖴`, and each orbit contains
  -- one `δ w`. So the cutoffs may be replaced by the indicator of the set of the `δ w`.
  set γ : S.G E := weylElem 𝔰.ϱ p * σ
  let f (x : (S.ratMiddle E).besselU × (S.ratMiddle E).besselU) : S.G E := x.1.val * γ * x.2.val⁻¹
  have f_inj : Injective f := fun _ _ h ↦ (big_cell_unique hσ h).2
  have f_move (u u' : (S.ratMiddle E).besselU)
      (x : (S.ratMiddle E).besselU × (S.ratMiddle E).besselU) :
      f (u * x.1, u' * x.2) = u * f x * u'.val⁻¹ := by simp [f, mul_assoc]
  let X : Set (S.G E) := range f
  have hX : S.IsStable X := fun u hu u' hu' δ ↦
    ⟨fun ⟨x, hx⟩ ↦ ⟨_, (f_move ⟨u, hu⟩ ⟨u', hu'⟩ x).trans (by simp [hx, mul_assoc])⟩,
      fun ⟨x, hx⟩ ↦ ⟨_, (f_move ⟨u, hu⟩⁻¹ ⟨u', hu'⟩⁻¹ x).trans (by simp [hx])⟩⟩
  have h_block : S.amplitudeSum side X c s c' = S.cosetAmplitude side c s c' γ := by
    rw [amplitudeSum, tsum_subtype _ (S.amplitude side c c'),
      ← f_inj.tsum_eq (support_indicator_subset.trans inter_subset_left), ← indicator_indicator]
    exact tsum_congr fun x ↦ indicator_of_mem (mem_range_self x) _
  let δ (w : ι × ι') : S.G E := (r w.1)⁻¹ * γ * r' w.2
  have δ_eq (w : ι × ι') : δ w = f (⟨r w.1, hr w.1⟩⁻¹, ⟨r' w.2, hr' w.2⟩⁻¹) := by simp [δ, f]
  have δ_inj : Injective δ := fun w w' h ↦ by
    simpa [δ_eq, f_inj.eq_iff, Prod.ext_iff, r_inj.eq_iff, r'_inj.eq_iff] using h
  have h_one (x : S.G E) (hx : x ∈ X ∩ S.termsOver c s c') :
      ∑' v : S.classUnipotent c × S.classUnipotent c',
        (range δ).indicator (1 : S.G E → ℝ≥0∞) (v.1 * x * v.2⁻¹) = 1 := by
    obtain ⟨⟨⟨u, u'⟩, rfl⟩, h_over⟩ := hx
    have h_iff (v : S.classUnipotent c × S.classUnipotent c') : v.1 * f (u, u') * v.2⁻¹ ∈ range δ ↔
        u.val⁻¹ * v.1.val⁻¹ ∈ range r ∧ u'.val⁻¹ * v.2.val⁻¹ ∈ range r' := by
      have h_move : v.1 * f (u, u') * v.2⁻¹ = f (⟨v.1, v.1.prop.1⟩ * u, ⟨v.2, v.2.prop.1⟩ * u') :=
        (f_move ⟨v.1, v.1.prop.1⟩ ⟨v.2, v.2.prop.1⟩ (u, u')).symm
      rw [h_move]
      simp only [mem_range, δ_eq, f_inj.eq_iff, Prod.exists, Prod.mk.injEq, inv_eq_iff_eq_inv,
        Subtype.ext_iff, exists_and_left, exists_and_right]
      simp
    obtain ⟨⟨v, hv, v_unique⟩, v', hv', v'_unique⟩ :=
      h_rep _ (inv_mem u.2) _ (inv_mem u'.2) (by simpa [f] using h_over)
    rw [tsum_eq_single (v, v'), indicator_of_mem ((h_iff (v, v')).2 ⟨hv, hv'⟩), Pi.one_apply]
    refine fun z hz ↦ indicator_of_notMem (fun h_mem ↦ hz ?_) _
    exact Prod.ext (v_unique _ ((h_iff z).1 h_mem).1) (v'_unique _ ((h_iff z).1 h_mem).2)
  obtain ⟨h_sum, h_int, -⟩ := hasSum_amplitudeSum_of_cutoff (side := side) hX c s c'
    (fun x _ ↦ (range δ).indicator 1 x) (fun x hx _ ↦ h_one x hx) fun _ ↦ measurable_const
  -- Only the `δ w` contribute, each with one integral over the infinite points.
  let g (x : S.G E) : EuclideanSpace ℂ (S.BesselCoord × S.BesselCoord) :=
    ∫ y, ((range δ).indicator (1 : S.G E → ℝ≥0∞) x).toReal • S.besselKernel side x y
  have h_zero (x : S.G E) (hx : x ∉ range δ) : (X ∩ S.termsOver c s c').indicator g x = 0 :=
    indicator_apply_eq_zero.2 fun _ ↦ by simp [g, indicator_of_notMem hx]
  rw [← h_block]
  refine ((δ_inj.hasSum_iff h_zero).2 (hasSum_subtype_iff_indicator.1 h_sum)).congr_fun fun w ↦ ?_
  by_cases hw : δ w ∈ S.termsOver c s c'
  · have h_mem : δ w ∈ X ∩ S.termsOver c s c' := ⟨⟨_, (δ_eq w).symm⟩, hw⟩
    rw [indicator_of_mem hw, Function.comp_apply, indicator_of_mem h_mem]
    ext i
    rw [eval_integral_piLp (h_int ⟨δ w, h_mem⟩).eval_piLp i]
    simp [leftTranslateCorrelation, besselKernel]
  · rw [indicator_of_notMem hw, Function.comp_apply, indicator_of_notMem fun h ↦ hw h.2]

/-- Let `F` be a filling datum at `T` (`hF`), that is, a large lattice datum on the completions at
`T` whose modulus `F.levelUnit` is the component of `M = p₀p₁ = S.ideleM`. Let `M⁻¹` be integral off
`T` (`hM_inv`). Let `k` be a point of `S.latticeStabilizer`, with reduction `S.reduction k` modulo
`M`. Let `γ` be a rational element whose translate `S.translateByClassReps c c' γ = h_c⁻¹ γ h_c'` is
integral off `T` (`h_off`). Then `γ` lies in `S.termsOver c (S.reduction k) c'` exactly when the
projection of its translate to `T` lies in `S.toPlaces T k · K(M)`, with
`K(M) = F.congruenceSubgroup`. Lying in `S.termsOver` means the translate is integral with reduction
`S.reduction k`. -/
lemma IsFillingData.mem_termsOver_iff [hF : S.IsFillingData T F]
    [hM_inv : Fact (S.ideleM⁻¹.val ∈ integralOff T)]
    {c c' : S.Classes} {γ : S.G E} (k : S.latticeStabilizer)
    (h_off : S.IsIntegralOff T (S.translateByClassReps c c' γ)) :
    γ ∈ S.termsOver c (S.reduction k) c' ↔
      (S.toPlaces T k)⁻¹ * S.toPlaces T (S.translateByClassReps c c' γ) ∈ F.congruenceSubgroup := by
  constructor
  · rintro ⟨l, h_red, hl⟩
    rw [← hl, ← hF.reduction_eq_iff, h_red]
  · intro h
    have h_int : S.translateByClassReps c c' γ ∈ S.latticeStabilizer :=
      mem_latticeStabilizer_iff.2 ⟨h_off, (mul_mem_cancel_left
        (inv_mem (mem_latticeStabilizer_iff.1 k.2).2)).1 (P.unitaryLevel_le_unitaryLevel_one h)⟩
    exact ⟨⟨_, h_int⟩, ((hF.reduction_eq_iff k ⟨_, h_int⟩).2 h).symm, rfl⟩

/-- Lift the local coset using the finite adelic congruence approximation. -/
noncomputable def IsFillingData.integralOffCosetRepresentative {k : ℕ}
    (basis : Module.Basis (Fin k) ℤ (𝓞 E)) (c : S.Classes) (w : F.UnipotentCosets) : S.G E :=
  classUnipotentApprox basis c ((S.integralOffLift_spec w.out.val).2.2.1 w.out.2)

/-- Let `F` be a filling datum at `T` (`hF`): a large lattice datum on the completions at `T` whose
modulus `F.levelUnit` is the component of `M = p₀p₁ = S.ideleM`. Let `M⁻¹` be integral off `T`
(`hM_inv`). Let `S` satisfy the standing hypotheses `PoincareMap.BesselSeriesData.HasLevelAndSizeBounds`, let 𝖴 = `besselU` be
the group of block upper unitriangular isometries, and put `K(M) = F.congruenceSubgroup` and
`𝖴_c(M) = S.classUnipotent c`. The translate `S.translateByClassReps c c u = h_c⁻¹ u h_c`, read at
`T`, matches the cosets `u 𝖴_c(M)` of the points `u` of 𝖴 over `E` whose translate is integral off
`T` with the cosets of `𝖴 ∩ K(M)` in 𝖴 at `T`. This is stated by a list `r` of rational
representatives, one for each coset at `T`. -/
lemma IsFillingData.integralOffCosetRepresentative_spec [hF : S.IsFillingData T F]
    [hM_inv : Fact (S.ideleM⁻¹.val ∈ integralOff T)] [S.HasLevelAndSizeBounds] {k : ℕ}
    (basis : Module.Basis (Fin k) ℤ (𝓞 E)) (c : S.Classes) :
    let r := IsFillingData.integralOffCosetRepresentative basis c (F := F)
    Injective r ∧
    (∀ w : F.UnipotentCosets, r w ∈ besselU) ∧
    (∀ w : F.UnipotentCosets, S.IsIntegralOff T (S.translateByClassReps c c (r w))) ∧
    (∀ w : F.UnipotentCosets,
      w.out.val⁻¹ * S.toPlaces T (S.translateByClassReps c c (r w)) ∈ F.congruenceSubgroup) ∧
    ∀ u ∈ besselU, S.IsIntegralOff T (S.translateByClassReps c c u) →
      ∃! v : S.classUnipotent c, u * v.val⁻¹ ∈ range r := by
  intro r
  let pos (u : S.G E) : S.GFin := S.translateByClassReps c c u
  have h_rep (w : F.UnipotentCosets) : r w ∈ besselU ∧
      S.IsIntegralOff T (pos (r w)) ∧
      w.out.val⁻¹ * S.toPlaces T (pos (r w)) ∈ F.congruenceSubgroup := by
    have spec := S.integralOffLift_spec w.out.val
    dsimp only at spec
    set x := S.integralOffLift w.out.val
    obtain ⟨hx, hx_off, hx_unip, -⟩ := spec
    obtain ⟨hu, hux, -⟩ := classUnipotentApprox_spec basis c (hx_unip w.out.2)
    change x⁻¹ * pos (r w) ∈ S.principalLevel at hux
    obtain ⟨h_off, h_level⟩ := hF.mem_principalLevel_iff.1 hux
    exact ⟨hu, (mul_mem_cancel_left (inv_mem hx_off)).1 h_off, by simpa [hx] using h_level⟩
  have hr (w : F.UnipotentCosets) := (h_rep w).1
  have r_off (w : F.UnipotentCosets) := (h_rep w).2.1
  have r_level (w : F.UnipotentCosets) := (h_rep w).2.2
  refine ⟨fun w w' h ↦ PlaceData.unipotentCosets_eq_of_inv_mul_mem ?_, hr, r_off, r_level,
    fun u hu h_off ↦ ?_⟩
  · simpa [h] using mul_mem (r_level w) (inv_mem (r_level w'))
  -- The point `u` lies in `r w 𝖴_c(M)` exactly when `w` is the coset of its translate at `T`.
  let u₀ : (S.latticeMiddle (LocProd T)).besselU :=
    ⟨S.toPlaces T (pos u), (hu.translateByClassReps_mem_besselU c).map_mem_agreeWithOneOn _⟩
  let w₀ : F.UnipotentCosets := u₀
  have hw₀ : (S.toPlaces T (pos u))⁻¹ * w₀.out.val ∈ F.congruenceSubgroup :=
    PlaceData.inv_mul_out_mem (F := F) u₀
  have h_coset (w : F.UnipotentCosets) : (r w)⁻¹ * u ∈ S.classUnipotent c ↔ w = w₀ := by
    have h_unip : (r w)⁻¹ * u ∈ S.classUnipotent c ↔ (pos (r w))⁻¹ * pos u ∈ S.principalLevel := by
      simp [pos, classUnipotent, translateByClassReps, mul_assoc, mul_mem (inv_mem (hr w)) hu]
    have h_int : S.IsIntegralOff T ((pos (r w))⁻¹ * pos u) := mul_mem (inv_mem (r_off w)) h_off
    rw [h_unip, hF.mem_principalLevel_iff, and_iff_right h_int, map_mul, map_inv]
    refine ⟨fun h ↦ PlaceData.unipotentCosets_eq_of_inv_mul_mem ?_, ?_⟩
    · simpa [mul_assoc] using mul_mem (mul_mem (r_level w) h) hw₀
    · rintro rfl
      simpa [mul_assoc] using inv_mem (mul_mem hw₀ (r_level w₀))
  refine ⟨⟨(r w₀)⁻¹ * u, (h_coset w₀).2 rfl⟩, ⟨w₀, by simp⟩, ?_⟩
  rintro ⟨v, hv⟩ ⟨w, hw⟩
  obtain rfl : v = (r w)⁻¹ * u := by simp [hw]
  simp only [(h_coset w).1 hv]

/-- Let `F` be a filling datum at `T` (`hF`): a large lattice datum on the completions at `T` whose
modulus `F.levelUnit` is the component of `M = p₀p₁ = S.ideleM`. Let `M⁻¹` be integral off `T`
(`hM_inv`). For a rational point `u` of 𝖴 = `besselU` whose translate `h_c⁻¹ u h_c` is integral off
`T`, the finite Bessel function `P.extendedBesselChar F.levelUnit` at the projection of the
translate is the character `S.unipotentChar` at the finite part of `u`. -/
lemma IsFillingData.extendedBesselChar_toPlaces_translateByClassReps [hF : S.IsFillingData T F]
    [hM_inv : Fact (S.ideleM⁻¹.val ∈ integralOff T)]
    {c : S.Classes} {u : S.G E} (hu : u ∈ besselU)
    (h_off : S.IsIntegralOff T (S.translateByClassReps c c u)) :
    P.extendedBesselChar F.levelUnit (S.toPlaces T (S.translateByClassReps c c u)) = S.unipotentChar
      (S.ratToFin u) := by
  have hu' : S.translateByClassReps c c u ∈ besselU := hu.translateByClassReps_mem_besselU c
  -- The character is trivial on the integral points off `T`, and conjugation by `h_c` keeps it.
  rw [P.extendedBesselChar_eq (u := S.toPlaces T (S.translateByClassReps c c u))
    (hu'.map_mem_agreeWithOneOn _)
      (by simp),
    hF.psi_simpleRootSum_eq_unipotentChar h_off,
    unipotentChar_eq_of_mem_principalLevel hu' (ratToFin_mem_besselU_iff.mpr hu) c.out
      (by simp [translateByClassReps, mul_assoc])]

omit P in
/-- Phases at the infinite places. Let `W = S.besselFn side` be the full or the cut Bessel function
at infinity (`side : FullOrCut`), and `J(γ) = ∫ W(y) ⊗ W(γ⁻¹ y)^* dy` the orbital integral
`leftTranslateCorrelation`. Let `u`, `u'` be rational points of the group 𝖴 = `besselU` of block upper
unitriangular isometries, and let `γ` be rational. Then `J(S.ratToInf (u⁻¹ γ u')) = ψ(u) conj ψ(u')
J(S.ratToInf γ)`, where `ψ(u) = S.unipotentChar (S.ratToFin u)` is the character of 𝖴 at the image
of `u` at the finite places. -/
lemma leftTranslateCorrelation_ratToInf_besselU_mul {side : FullOrCut} {u u' : S.G E}
    (hu : u ∈ besselU) (hu' : u' ∈ besselU) (γ : S.G E) :
    leftTranslateCorrelation volume (fun y : InfinitePlace E → 𝔰.G₁ ↦
      WithLp.toLp 2 (S.besselFn side y))
        (S.ratToInf (u⁻¹ * γ * u')) =
      (S.unipotentChar (S.ratToFin u) * star (S.unipotentChar (S.ratToFin u'))) •
        leftTranslateCorrelation volume
          (fun y : InfinitePlace E → 𝔰.G₁ ↦ WithLp.toLp 2 (S.besselFn side y)) (S.ratToInf γ) := by
  let χ : ℂ := S.unipotentChar (S.ratToFin u) * star (S.unipotentChar (S.ratToFin u'))
  have h_norm (x : S.GFin) : ‖S.unipotentChar x‖ = 1 := norm_selfDualChar
  have h_ne (x : S.GFin) : S.unipotentChar x ≠ 0 := norm_ne_zero_iff.1 (by simp [h_norm])
  have h_kernel (y : InfinitePlace E → 𝔰.G₁) :
      S.besselKernel side (u⁻¹ * γ * u') y = χ • S.besselKernel side γ (S.ratToInf u * y) := by
    have h_move := besselKernel_besselU_mul (side := side) hu hu' (u⁻¹ * γ * u') y
    rw [show u * (u⁻¹ * γ * u') * u'⁻¹ = γ by group] at h_move
    simp only [χ]
    rw [h_move, smul_smul, Complex.star_def, ← Complex.inv_eq_conj (h_norm _), mul_mul_mul_comm,
      mul_inv_cancel₀ (h_ne _), inv_mul_cancel₀ (h_ne _), one_mul, one_smul]
  ext i
  calc
    _ = ∫ y, S.besselKernel side (u⁻¹ * γ * u') y i := rfl
    _ = χ * ∫ y, S.besselKernel side γ (S.ratToInf u * y) i := by
      simp only [h_kernel, PiLp.smul_apply, smul_eq_mul, integral_const_mul]
    _ = χ * ∫ y, S.besselKernel side γ y i := by
      rw [integral_mul_left_eq_self (S.besselKernel side γ · i)]

variable [WeilData E]

/-- Let `F` be a filling datum at `T` (`hF`): a large lattice datum on the completions at `T` whose
modulus `F.levelUnit` is the component of `M = p₀p₁ = S.ideleM`. Let `M⁻¹` be integral off `T`
(`hM_inv`). Let `γ = w_p σ`, with the inverses of the entries `p a`, `a < ϱ`, integral off `T`, `σ`
fixing the `ϱ` hyperbolic pairs and `h_c⁻¹ γ h_c'` integral off `T`. Let `x` and `s` be the
projections to `T` of `h_c⁻¹ γ h_c'` and of the integral point `k`, and `k̄` the reduction of `k`.
The Kloosterman sum `F.kloostermanSum x s` is the sum of `χ(u) conj χ(u')` over the cosets `u`, `u'`
in `𝖴 / (𝖴 ∩ K(M))` at `T` with `u⁻¹ x u' ∈ s K(M)`, where `χ` is the character of 𝖴 = `besselU`.
Then the orbit sum `PoincareMap.BesselSeriesData.cosetAmplitude` of `γ` over `(c, k̄, c')` is this sum times the
orbital integral of `γ` at the infinite places, for the full or the cut Bessel function
`S.besselFn side`. -/
theorem IsFillingData.cosetAmplitude_eq_kloostermanSum_smul [hF : S.IsFillingData T F]
    [hM_inv : Fact (S.ideleM⁻¹.val ∈ integralOff T)] [S.HasLevelAndSizeBounds] {side : FullOrCut}
    {σ : S.G E} {p : ℕ → Eˣ} {c c' : S.Classes} (k : S.latticeStabilizer) (hσ : σ ∈ floorGroup 𝔰.ϱ)
    (hp : ∀ a : Fin 𝔰.ϱ, (p a)⁻¹.val ∈ ratIntegralOff T)
    (h_off : S.IsIntegralOff T (S.translateByClassReps c c' (weylElem 𝔰.ϱ p * σ))) :
    S.cosetAmplitude side c (S.reduction k) c' (weylElem 𝔰.ϱ p * σ) =
      F.kloostermanSum (S.toPlaces T (S.translateByClassReps c c' (weylElem 𝔰.ϱ p * σ)))
        (S.toPlaces T k) •
        leftTranslateCorrelation volume
          (fun y : InfinitePlace E → 𝔰.G₁ ↦ WithLp.toLp 2 (S.besselFn side y))
          (S.ratToInf (weylElem 𝔰.ϱ p * σ)) := by
  classical
  set γ : S.G E := weylElem 𝔰.ϱ p * σ
  refine withNumberedIntegralBasis (E := E) fun _ basis ↦ ?_
  let r := IsFillingData.integralOffCosetRepresentative basis c (F := F)
  let r' := IsFillingData.integralOffCosetRepresentative basis c' (F := F)
  obtain ⟨r_inj, hr, r_off, r_level, r_rep⟩ := hF.integralOffCosetRepresentative_spec basis c
  obtain ⟨r'_inj, hr', r'_off, r'_level, r'_rep⟩ := hF.integralOffCosetRepresentative_spec basis c'
  -- In a term `u⁻¹ γ u'` over `(c, k̄, c')`, `u` and `u'` have translates integral off `T`.
  have h_int (u : S.G E) (hu : u ∈ besselU) (u' : S.G E) (hu' : u' ∈ besselU)
      (h_over : u⁻¹ * γ * u' ∈ S.termsOver c (S.reduction k) c') :
      S.IsIntegralOff T (S.translateByClassReps c c u) ∧
        S.IsIntegralOff T (S.translateByClassReps c' c' u') := by
    obtain ⟨h_left, -⟩ := isIntegralOff_of_mem_termsOver hu hu' hσ hp h_over
    obtain ⟨l, -, hl⟩ := h_over
    have h_all : S.IsIntegralOff T l.val := (mem_latticeStabilizer_iff.1 l.2).1
    rw [hl, translateByClassReps_inv_mul_mul] at h_all
    exact ⟨h_left, (mul_mem_cancel_left (mul_mem (inv_mem h_left) h_off)).1 h_all⟩
  -- Unfolding: each double coset gives one orbital integral at the infinite places.
  have h_sum := hasSum_leftTranslateCorrelation_cosetAmplitude (side := side) hσ p hr hr' r_inj r'_inj
    fun u hu u' hu' h_over ↦ (h_int u hu u' hu' h_over).imp (r_rep u hu) (r'_rep u' hu')
  -- Rational and local pairs: `(r w)⁻¹ γ (r' w')` is a term over `(c, k̄, c')` exactly when
  -- `(w, w')` is a pair in the sum at `T`.
  let x : (S.latticeMiddle (LocProd T)).G := S.toPlaces T (S.translateByClassReps c c' γ)
  let s : (S.latticeMiddle (LocProd T)).G := S.toPlaces T k
  have h_pair (w w' : F.UnipotentCosets) :
      (r w)⁻¹ * γ * r' w' ∈ S.termsOver c (S.reduction k) c' ↔
        s⁻¹ * (w.out.val⁻¹ * x * w'.out.val) ∈ F.congruenceSubgroup := by
    have h_term : S.IsIntegralOff T (S.translateByClassReps c c' ((r w)⁻¹ * γ * r' w')) := by
      rw [translateByClassReps_inv_mul_mul]
      exact mul_mem (mul_mem (inv_mem (r_off w)) h_off) (r'_off w')
    have h_conj : s⁻¹ * (w.out.val⁻¹ * S.toPlaces T (S.translateByClassReps c c (r w))) * s⁻¹⁻¹ ∈
        F.congruenceSubgroup :=
      conj_mem_unitaryLevel (inv_mem (mem_latticeStabilizer_iff.1 k.2).2) (r_level w)
    have h_right : w'.out.val⁻¹ * S.toPlaces T (S.translateByClassReps c' c' (r' w')) ∈
        F.congruenceSubgroup := r'_level w'
    rw [hF.mem_termsOver_iff k h_term, ← mul_mem_cancel_left h_conj,
      ← mul_mem_cancel_right (inv_mem h_right), translateByClassReps_inv_mul_mul]
    simp [x, s, mul_assoc]
  -- Phases: the factor of a pair is the term of the Kloosterman sum.
  have h_phase {d : S.Classes} {u : S.G E} {w : F.UnipotentCosets} (hu : u ∈ besselU)
      (hu_off : S.IsIntegralOff T (S.translateByClassReps d d u))
      (hw : w.out.val⁻¹ * S.toPlaces T (S.translateByClassReps d d u) ∈ F.congruenceSubgroup) :
      S.unipotentChar (S.ratToFin u) = P.extendedBesselChar F.levelUnit w.out.val := by
    rw [← hF.extendedBesselChar_toPlaces_translateByClassReps hu hu_off,
      P.extendedBesselChar_eq_of_inv_mul_mem hw]
  ext i
  rw [PiLp.smul_apply, smul_eq_mul, PlaceData.kloostermanSum, ← tsum_mul_right]
  refine ((EuclideanSpace.proj i).hasSum h_sum).tsum_eq.symm.trans (tsum_congr fun w ↦ ?_)
  by_cases hw : (r w.1)⁻¹ * γ * r' w.2 ∈ S.termsOver c (S.reduction k) c'
  · rw [indicator_of_mem hw, ite_eq_left ((h_pair w.1 w.2).1 hw),
      leftTranslateCorrelation_ratToInf_besselU_mul (hr _) (hr' _),
      h_phase (hr _) (r_off _) (r_level _), h_phase (hr' _) (r'_off _) (r'_level _)]
    rfl
  · rw [indicator_of_notMem hw, ite_eq_right (mt (h_pair w.1 w.2).2 hw), map_zero, zero_mul]

/-- Unfolding, for either of the Bessel functions at infinity. Let `S` be admissible, and let `F` be
a filling datum at `T` (`hF`): a large lattice datum on the completions at `T` whose modulus
`F.levelUnit` is the component of `M = p₀p₁ = S.ideleM`. Let `M⁻¹` be integral off `T` (`hM_inv`).
Put `K(M) = F.congruenceSubgroup`. Let `γ = w_p σ`, with `w_p = weylElem 𝔰.ϱ p`. Suppose the
inverses of the entries `p i`, `i < ϱ`, are integral off `T`, `σ` fixes the `ϱ` hyperbolic pairs,
and `h_c⁻¹ γ h_c'` is integral off `T`, for class representatives `h_c`, `h_c'` of `c`, `c'`. Let
`Z` be a group between `K(M)` and the integral points at `T`. Let `k ∈ S.latticeStabilizer`, and let
the cosets `a`, `b` of `Z.Cosets` satisfy `k⁻¹ a b⁻¹ ∈ K(M)`. Let `q` and `l` be the projections to
`T` of `p` and of `h_c⁻¹ σ h_c'`, and let `κ = F.headDensity 𝔰.ϱ q 1` be the density, a product of
powers of the `P.modulus (q i)`, `i < ϱ`. Then `F.scaledOrbitalIntegral Z q l⁻¹` is `κ` times the
orbital integral of the finite Bessel vector of `Z` at `w_q l`. Its entry `(a, b)` times the
integral `PoincareMap.leftTranslateCorrelation` of `γ` at the infinite places is `κ` times the measure of
`K(M)` times the orbit sum `PoincareMap.BesselSeriesData.cosetAmplitude` of `γ` over `(c, k̄, c')`, with `k̄` the
reduction of `k`. -/
theorem IsFillingData.scaledOrbitalIntegral_smul_eq_cosetAmplitude [hF : S.IsFillingData T F]
    [hM_inv : Fact (S.ideleM⁻¹.val ∈ integralOff T)] [S.HasLevelAndSizeBounds] {side : FullOrCut}
    {σ : S.G E} {p : ℕ → Eˣ} {c c' : S.Classes} {Z : F.IntermediateGroup} {k : S.latticeStabilizer}
    (hσ : σ ∈ floorGroup 𝔰.ϱ) (hp : ∀ a : Fin 𝔰.ϱ, (p a)⁻¹.val ∈ ratIntegralOff T)
    (h_off : S.IsIntegralOff T (S.translateByClassReps c c' (weylElem 𝔰.ϱ p * σ))) {a b : Z.Cosets}
    (hab : (S.toPlaces T k)⁻¹ * a.out.val * b.out.val⁻¹ ∈ F.congruenceSubgroup) :
    let q : ℕ → (LocProd T)ˣ := Units.map (ratToPlaces T) ∘ p
    let γ : S.G E := weylElem 𝔰.ϱ p * σ
    F.scaledOrbitalIntegral Z q (S.toPlaces T (S.translateByClassReps c c' σ))⁻¹ (a, b) •
        leftTranslateCorrelation volume (fun y : InfinitePlace E → 𝔰.G₁ ↦
          WithLp.toLp 2 (S.besselFn side y)) (S.ratToInf γ) =
      (F.headDensity 𝔰.ϱ q 1).toReal • F.groupMeasure.real F.congruenceSubgroup •
        S.cosetAmplitude side c (S.reduction k) c' γ := by
  -- Both the entry at `T` and the orbit sum contain the Kloosterman sum.
  intro q γ
  rw [PlaceData.scaledOrbitalIntegral, inv_inv, ← toPlaces_translateByClassReps_weylElem_mul,
    PiLp.smul_apply, smul_assoc,
    IntegralPlace.IsLargeLatticeData.leftTranslateCorrelation_besselVector_apply Z _ hab, smul_assoc,
    hF.cosetAmplitude_eq_kloostermanSum_smul k hσ hp h_off]

end PoincareMap.BesselSeriesData
