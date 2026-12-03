module

public import KeyTheorems.PoincareMap.AmplitudeBlocks.Moments
public import KeyTheorems.PoincareMap.Abstract.CentralProjections

/-!
# The Bessel trace at a level prime

The Bessel character on the reduced subgroup bounds the trace against each
central projection in one factor of the residue group.

## Relation to the literature

Source: new. Part of the proof of the Poincaré map estimate, shown for this proof.
-/

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields SchurModule ThetaFunction UnitaryGroups Weil

@[expose] public section

open PoincareMap

namespace PoincareMap.BesselSeriesData

open PoincareMap.Filling MatrixAlgebra.Filling NumberFields.Filling UnitaryGroups.Filling

section BesselTrace

open NumberField Pi MeasureTheory Floors IntegralPlace Finset ENNReal Complex
open scoped Classical

open scoped BigOperators

variable {E : Type} [Field E] [CMType E] [WeilData E] {𝔰 : Shape}
  (S : BesselSeriesData E 𝔰) [ok : S.HasLevelAndSizeBounds]

/-- Let `S` be admissible filling data over a CM field `E` with Weil data. Let `γ` be in the Bessel
subgroup and `k = translateByClassReps c c γ`, that is `h_c⁻¹ γ h_c` for the representative `h_c` of
the class `c`. If `k` lies in the stabilizer `latticeStabilizer` of the lattice and reduces to `1`
at the chosen places above the level prime `p_j`, then `k` lies in the unipotent subgroup
`besselU`. -/
lemma mem_besselU_of_reduction_eq_one {c : S.Classes} {γ : S.G E} {j : Fin 2}
    {k : S.latticeStabilizer}
    (hγ : γ ∈ (S.ratMiddle E).besselS) (hk : k.val = S.translateByClassReps c c γ)
    (hk_red : S.reduction k j = 1) :
    k.val ∈ (S.latticeMiddle (𝔸f E)).besselU := by
  -- Write `γ = u δ` with `u` unipotent and `δ` in `U(X₀)`; then `k = u' y` with `y = h_c⁻¹ δ h_c`
  -- and `u'` unipotent. It remains to see that `δ = 1`.
  obtain ⟨u, hu, δ, rfl⟩ : ∃ u ∈ besselU, ∃ g : U 1, γ = u * toBesselH 𝔰 (S.N : E) g :=
    exists_besselU_mul_toBesselH hγ S.isUnit_natCast_N
  let y : Gf E 𝔰.κ := c.out⁻¹ * stdEmbFin δ * c.out
  have hy : k * (S.inclHFin y)⁻¹ ∈ besselU := by
    simpa [y, hk, translateByClassReps, ratToFin_toBesselH, mul_assoc] using
      hu.translateByClassReps_mem_besselU c
  -- The `H`-part of an integral element of `𝖴 H` is integral.
  have hyK : S.inclHFin y ∈ S.latticeStabilizer :=
    (mem_unitaryLevel_of_besselU_mul hy (inclHFin_mem_besselH y)
      (unitaryLevel_one.ge (by simpa [latticeStabilizer] using k.prop))).1
  -- Each entry of `y` is the entry of `k` or of `1`, so `y` reduces to `1` where `k` does.
  have h_red (w : S.chosenPlaces j) : S.reduction ⟨S.inclHFin y, hyK⟩ j w = 1 := by
    ext a b
    rcases besselH_apply_eq_or hy (inclHFin_mem_besselH y) a b with h_entry | h_entry
    · rw [reduction_apply_congr k j w (by simpa using h_entry), hk_red, one_apply]
    · rw [reduction_apply_congr 1 j w h_entry, map_one, one_apply, one_apply]
  -- Freeness: a rational `δ` whose conjugate `y` is integral and reduces to `1` is `1`.
  obtain rfl := eq_one_of_reduceAt_eq_one le_rfl j _ fun w ↦
    (S.reduction_inclHFin_eq_one_iff hyK j w).mp (h_red w)
  -- Now `δ = 1`, hence `y = 1` and `k = k y⁻¹`.
  simpa [y] using hy

/-- The character `ψ_U` on the image `Ū₀` of the integral unipotent elements in the finite group
`S.ResidueGL`, extended by `0`. At `s` it is the sum of the distinct values `S.unipotentChar k`
for integral unipotent lifts `k` of `s`. By the principal-level congruence the set of values
is empty or a singleton. -/
noncomputable def reducedChar (s : S.ResidueGL) : ℂ :=
  ∑ᶠ z ∈ {z : ℂ | ∃ k : S.latticeStabilizer, k.val ∈ (S.latticeMiddle (𝔸f E)).besselU ∧
    S.reduction k = s ∧ S.unipotentChar k = z}, z

omit ok [WeilData E] in
/-- For an integral unipotent lift `k`, `S.reducedChar (S.reduction k) = S.unipotentChar k`. -/
lemma reducedChar_of_lift (k : S.latticeStabilizer) (hk : k.val ∈ (S.latticeMiddle (𝔸f E)).besselU) :
    S.reducedChar (S.reduction k) = S.unipotentChar k := by
  unfold reducedChar
  have hset : {z : ℂ | ∃ l : S.latticeStabilizer, l.val ∈ (S.latticeMiddle (𝔸f E)).besselU ∧
      S.reduction l = S.reduction k ∧ S.unipotentChar l = z} = {S.unipotentChar k} := by
    ext z
    constructor
    · rintro ⟨l, hl, he, rfl⟩
      apply S.unipotentChar_eq_of_mem_principalLevel hk hl 1
      simpa using S.coe_mem_principalLevel_iff_reduction_eq_one.2
        (show S.reduction (k⁻¹ * l) = 1 by simp [he])
    · rintro rfl
      exact ⟨k, hk, rfl, rfl⟩
  rw [hset]
  simp

omit ok [WeilData E] in
/-- If `s` has no integral unipotent lift, then `S.reducedChar s = 0`. -/
lemma reducedChar_of_no_lift {s : S.ResidueGL} (h : ¬∃ k : S.latticeStabilizer,
    k.val ∈ (S.latticeMiddle (𝔸f E)).besselU ∧ S.reduction k = s) : S.reducedChar s = 0 := by
  unfold reducedChar
  have hset : {z : ℂ | ∃ l : S.latticeStabilizer, l.val ∈ (S.latticeMiddle (𝔸f E)).besselU ∧
      S.reduction l = s ∧ S.unipotentChar l = z} = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨l, hl, he, _⟩ ↦ h ⟨l, hl, he⟩
  rw [hset]
  simp

/-- The mean `ψ_U^♮(s)` of `ψ_U = reducedChar`, extended by `0`, over the conjugates of `s` in the
finite group `S.ResidueGL`. -/
noncomputable def reducedCharMean (s : S.ResidueGL) : ℂ := 𝔼 g : S.ResidueGL,
  S.reducedChar (g * s * g⁻¹)

/-- Let `S` be admissible filling data over a CM field `E` with Weil data, and let `s` in
`S.ResidueGL` be `1` above the level prime `p_j`. The trace of `r_ψ(s) = S.besselTranslate s`, the
translation of the source by `s` twisted by the Bessel character, is `D_X ψ_U(s)`. Here
`D_X = S.sourceDim` and `ψ_U = S.reducedChar` is the character of the integral unipotent group, read
on reductions and extended by `0` off its image. -/
lemma trace_besselTranslate_eq_mul_reducedChar {j : Fin 2} {s : S.ResidueGL} (hs : s j = 1) :
    LinearMap.trace ℂ (EuclideanSpace ℂ (S.Classes × S.BesselCoord)) (S.besselTranslate s) =
      S.sourceDim * S.reducedChar s := by
  rw [trace_besselTranslate]
  by_cases h : ∃ k : S.latticeStabilizer, k.val ∈ (S.latticeMiddle (𝔸f E)).besselU ∧ S.reduction k = s
  · -- If `s` is the reduction of a unipotent `k`, the block at `s⁻¹` is `ψ_U(k)` times the block at
    -- `1`, which is the covolume times the identity.
    obtain ⟨k, hk_unip, hk_red⟩ := h
    rw [← hk_red, S.reducedChar_of_lift k hk_unip, hk_red]
    have h_move (c : S.Classes) :
        S.amplitudeSum .full (S.ratMiddle E).besselS c s⁻¹ c =
          S.unipotentChar k • S.amplitudeSum .full (S.ratMiddle E).besselS c 1 c := by
      simpa [hk_red] using
        amplitudeSum_besselU_mul isStable_besselS (u := 1) (one_mem _) hk_unip c 1 c
    simp [h_move, amplitudeSum_besselS_one_eq_ite, S.unipotentCovolume_pos.ne', sourceDim]
  · -- Otherwise there is no term: its translate `k` by the class representatives would be unipotent
    -- with the reduction `s⁻¹`.
    have h_empty (c : S.Classes) :
        IsEmpty ↥(↑(S.ratMiddle E).besselS ∩ S.termsOver c s⁻¹ c) := by
      refine ⟨fun ⟨γ, hγ, k, hk_red, hk⟩ ↦ ?_⟩
      have hk_unip : k.val ∈ (S.latticeMiddle (𝔸f E)).besselU :=
        S.mem_besselU_of_reduction_eq_one (j := j) hγ hk (by simp [hk_red, hs])
      exact h ⟨k⁻¹, inv_mem hk_unip, by simp [hk_red]⟩
    simp [amplitudeSum, tsum_empty, S.reducedChar_of_no_lift h]

omit ok [WeilData E] in
/-- Let `S` be filling data for a unitary group `G` over the CM field `E`, with level primes `p₀`,
`p₁`, and let `Ḡ = S.ResidueGL` be the product of the general linear groups over the residue fields
at the chosen places above them. Let `M = p₀ p₁`, and let `T` be a finite conjugation-stable set of
finite places off which `M⁻¹` is integral, so that `T` contains the places above `M`. Over the
product `LocProd T` of the completions at `T`, let `K` be the group of integral points of `G` and
`K(M)` its principal congruence subgroup of level `M`. Let `F` be a filling datum (`IsFillingData`):
a large lattice datum with `3ϱ + 6` hyperbolic pairs and `k - (6ϱ + 13)` orthonormal vectors, for
the ranks `ϱ = 𝔰.ϱ` and `k = 𝔰.k` of the shape, with modulus `F.levelUnit = M` and local character
`ψ(x) = ψ_f(-x / ϖ)`, where `ϖ` generates the different. The function
`χ_M = extendedBesselChar F.levelUnit` is `ψ(σ(u) / M)` on `u K(M)` for `u` in the block
unitriangular group `𝖴 = besselU`, with `σ(u)` the sum of the entries at the simple roots, and `0`
off `𝖴 K(M)`. Then for `l` in the stabilizer of the lattice, `χ_M` at the component of `l` at `T` is
`ψ_U` at the reduction of `l`, where `ψ_U = S.reducedChar` is the character `u ↦ ψ_f(-σ(u) / (M ϖ))`
of the integral points of `𝖴`, read on their reductions in `Ḡ` and extended by `0`. -/
lemma extendedBesselChar_toPlaces_eq_reducedChar {T : Finset (FinPlace E)} [T.StarStable]
    [Fact (S.ideleM⁻¹.val ∈ integralOff T)] [hInt : IntegralPlace (LocProd T)]
    {F : PlaceData (FinitePlaceOrthonormalIndex 𝔰) (S.latticeMiddle (LocProd T))
      (finitePlaceHyperbolicPairs 𝔰)}
    (hF : S.IsFillingData T F) (l : S.latticeStabilizer) :
    extendedBesselChar F.levelUnit (S.toPlaces T l) = S.reducedChar (S.reduction l) := by
  by_cases h : ∃ k : S.latticeStabilizer, k.val ∈ (S.latticeMiddle (𝔸f E)).besselU ∧
      S.reduction k = S.reduction l
  · obtain ⟨k, hk_unip, hk_red⟩ := h
    rw [← hk_red, S.reducedChar_of_lift k hk_unip]
    have h_local : S.toPlaces T k ∈ (S.latticeMiddle (LocProd T)).besselU :=
      hk_unip.map_mem_agreeWithOneOn _
    have h_cong : (S.toPlaces T k)⁻¹ * S.toPlaces T l ∈
        unitaryLevel hInt.integers F.levelUnit (S.latticeMiddle (LocProd T)).splitGram :=
      (hF.reduction_eq_iff _ l).mp hk_red
    rw [extendedBesselChar_eq h_local h_cong,
      hF.psi_simpleRootSum_eq_unipotentChar (mem_latticeStabilizer_iff.mp k.prop).1]
  · -- If `l ∈ u K(M)` at `T` with `u` unipotent, lift `u` to an integral unipotent element.
    rw [S.reducedChar_of_no_lift h]
    by_contra h_ne
    obtain ⟨u, hu, hul⟩ : ∃ u ∈ (S.latticeMiddle (LocProd T)).besselU,
        u⁻¹ * S.toPlaces T l ∈ unitaryLevel hInt.integers F.levelUnit
          (S.latticeMiddle (LocProd T)).splitGram :=
      exists_besselU_of_extendedBesselChar_ne_zero h_ne
    have spec := S.integralOffLift_spec u
    dsimp only at spec
    generalize S.integralOffLift u = k at spec
    obtain ⟨rfl, hk_off, hk_unip, -⟩ := spec
    have hk_int : k ∈ S.latticeStabilizer := by
      refine mem_latticeStabilizer_iff.mpr ⟨hk_off, ?_⟩
      -- `k = l (k⁻¹ l)⁻¹`, and both factors are integral at `T`.
      simpa using
        div_mem (mem_latticeStabilizer_iff.mp l.prop).2 (unitaryLevel_le_unitaryLevel_one hul)
    exact h ⟨⟨k, hk_int⟩, hk_unip hu, (hF.reduction_eq_iff ⟨k, hk_int⟩ l).mpr hul⟩

section ReductionFibers

variable {T : Finset (FinPlace E)} [T.StarStable] [hInt : IntegralPlace (LocProd T)]

/-- The local integral points with prescribed reduction. -/
private noncomputable def localReductionFiber (g : S.ResidueGL) : Set (S.latticeMiddle (LocProd T)).G :=
  {y | ∃ k : S.latticeStabilizer, S.reduction k = g ∧ S.toPlaces T k = y}

omit ok [WeilData E] in
private lemma localReductionFiber_subset (g : S.ResidueGL) :
    S.localReductionFiber (T := T) g ⊆
      unitaryLevel hInt.integers 1 (S.latticeMiddle (LocProd T)).splitGram := by
  rintro _ ⟨k, -, rfl⟩
  exact (mem_latticeStabilizer_iff.mp k.prop).2

omit ok [WeilData E] in
private lemma iUnion_localReductionFiber :
    (⋃ g, S.localReductionFiber (T := T) g) =
      unitaryLevel hInt.integers 1 (S.latticeMiddle (LocProd T)).splitGram := by
  apply Set.Subset.antisymm
  · exact Set.iUnion_subset (S.localReductionFiber_subset (T := T))
  · intro y hy
    have spec := S.integralOffLift_spec y
    dsimp only at spec
    let k : S.latticeStabilizer :=
      ⟨integralOffLift y, mem_latticeStabilizer_iff.2 ⟨spec.2.1, spec.1.symm ▸ hy⟩⟩
    exact Set.mem_iUnion.2 ⟨S.reduction k, k, rfl, spec.1⟩

variable [Fact (S.ideleM⁻¹.val ∈ integralOff T)]
  {F : PlaceData (FinitePlaceOrthonormalIndex 𝔰) (S.latticeMiddle (LocProd T))
    (finitePlaceHyperbolicPairs 𝔰)}

omit ok [WeilData E] in
private lemma localReductionFiber_eq_coset (hF : S.IsFillingData T F) (k : S.latticeStabilizer) :
    S.localReductionFiber (T := T) (S.reduction k) =
      ((S.toPlaces T k)⁻¹ * ·) ⁻¹' F.congruenceSubgroup := by
  ext y
  constructor
  · rintro ⟨l, h_eq, rfl⟩
    exact (hF.reduction_eq_iff k l).1 h_eq.symm
  · intro hy
    have h_y : y ∈ unitaryLevel hInt.integers 1 (S.latticeMiddle (LocProd T)).splitGram := by
      simpa using mul_mem (mem_latticeStabilizer_iff.mp k.prop).2
        (unitaryLevel_le_unitaryLevel_one (show (S.toPlaces T k)⁻¹ * y ∈ F.congruenceSubgroup from hy))
    have h_union : y ∈ ⋃ g, S.localReductionFiber (T := T) g := by
      rwa [S.iUnion_localReductionFiber]
    obtain ⟨g, l, -, h_l⟩ := Set.mem_iUnion.1 h_union
    exact ⟨l, ((hF.reduction_eq_iff k l).2 (by rw [h_l]; exact hy)).symm, h_l⟩

omit ok [WeilData E] in
private lemma localReductionFiber_pairwise (hF : S.IsFillingData T F) :
    Pairwise (Function.onFun Disjoint (S.localReductionFiber (T := T))) := by
  intro g g' hne
  refine Set.disjoint_left.mpr ?_
  rintro y ⟨k, rfl, rfl⟩ ⟨l, rfl, h_eq⟩
  exact hne ((hF.reduction_eq_iff k l).2 (by rw [h_eq, inv_mul_cancel]; exact one_mem _))

omit [WeilData E] in
private lemma localReductionFiber_measurable_measure (hF : S.IsFillingData T F)
    (g : S.ResidueGL) :
    MeasurableSet (S.localReductionFiber (T := T) g) ∧
      F.groupMeasure (S.localReductionFiber (T := T) g) = F.groupMeasure F.congruenceSubgroup := by
  obtain ⟨k, rfl⟩ := ok.reduction_surjective g
  rw [S.localReductionFiber_eq_coset hF k]
  exact ⟨measurable_const_mul _ measurableSet_unitaryLevel, by simp⟩

end ReductionFibers

omit [WeilData E] in
/-- Let `S` be admissible filling data for a unitary group `G` over the CM field `E`, and let
`Ḡ = S.ResidueGL` be the product of the general linear groups over the residue fields at the chosen
places above the two level primes `p₀`, `p₁`. Let `M = p₀ p₁`, and let `T` be a finite
conjugation-stable set of finite places off which `M⁻¹` is integral, so that `T` contains the places
above `M`. Over the product `LocProd T` of the completions at `T`, let `K` be the group of integral
points of `G` and `K(M)` its principal congruence subgroup of level `M`. Let `F` be a filling datum
(`IsFillingData`): a large lattice datum with `3ϱ + 6` hyperbolic pairs and `k - (6ϱ + 13)`
orthonormal vectors, for the ranks `ϱ = 𝔰.ϱ` and `k = 𝔰.k` of the shape, with modulus
`F.levelUnit = M` and local character `ψ(x) = ψ_f(-x / ϖ)`, where `ϖ` generates the different. The
function `χ_M = extendedBesselChar F.levelUnit` is `ψ(σ(u) / M)` on `u K(M)` for `u` in the block
unitriangular group `𝖴 = besselU`, with `σ(u)` the sum of the entries at the simple roots, and `0`
off `𝖴 K(M)`. Then for `l` in the stabilizer of the lattice, `∫_K χ_M(y l y⁻¹) dy` for the measure
`dy = F.groupMeasure` is `vol(K)` times the value at the reduction of `l` of `S.reducedCharMean`,
the mean of `ψ_U` over conjugates. Here `ψ_U = S.reducedChar` is the character
`u ↦ ψ_f(-σ(u) / (M ϖ))` of the integral points of `𝖴`, read on their reductions in `Ḡ` and extended
by `0`. -/
lemma integral_extendedBesselChar_conj_eq {T : Finset (FinPlace E)} [T.StarStable]
    [Fact (S.ideleM⁻¹.val ∈ integralOff T)] [hInt : IntegralPlace (LocProd T)]
    {F : PlaceData (FinitePlaceOrthonormalIndex 𝔰) (S.latticeMiddle (LocProd T))
      (finitePlaceHyperbolicPairs 𝔰)}
    (hF : S.IsFillingData T F) (l : S.latticeStabilizer) :
    ∫ y : (S.latticeMiddle (LocProd T)).G
        in unitaryLevel hInt.integers 1 (S.latticeMiddle (LocProd T)).splitGram,
        extendedBesselChar F.levelUnit (y * S.toPlaces T l * y⁻¹) ∂F.groupMeasure =
      F.groupMeasure.real (unitaryLevel hInt.integers 1 (S.latticeMiddle (LocProd T)).splitGram) •
        S.reducedCharMean (S.reduction l) := by
  set K : Subgroup (U (S.latticeMiddle (LocProd T)).splitGram) :=
    unitaryLevel hInt.integers 1 (S.latticeMiddle (LocProd T)).splitGram
  let φ (y : (S.latticeMiddle (LocProd T)).G) : ℂ :=
    extendedBesselChar F.levelUnit (y * S.toPlaces T l * y⁻¹)
  let C := S.localReductionFiber (T := T)
  let χ (g : S.ResidueGL) : ℂ := S.reducedChar (g * S.reduction l * g⁻¹)
  have h_cover : (⋃ g, C g) = K := S.iUnion_localReductionFiber
  have h_meas (g : S.ResidueGL) : MeasurableSet (C g) :=
    (S.localReductionFiber_measurable_measure hF g).1
  have h_mass (g : S.ResidueGL) :
      F.groupMeasure.real (C g) = F.groupMeasure.real F.congruenceSubgroup :=
    congrArg ENNReal.toReal (S.localReductionFiber_measurable_measure hF g).2
  have h_const (g : S.ResidueGL) : ∀ y ∈ C g, φ y = χ g := by
    rintro _ ⟨k, rfl, rfl⟩
    simpa [φ, χ, mul_assoc] using S.extendedBesselChar_toPlaces_eq_reducedChar hF (k * l * k⁻¹)
  have h_integrable : IntegrableOn φ K F.groupMeasure :=
    ContinuousOn.integrableOn_compact unitaryLevel_open_compact.2 (by fun_prop)
  have h_volume : F.groupMeasure.real K =
      (Fintype.card S.ResidueGL : ℝ) * F.groupMeasure.real F.congruenceSubgroup := by
    have h_one : IntegrableOn (fun _ : (S.latticeMiddle (LocProd T)).G ↦ (1 : ℝ)) K F.groupMeasure :=
      ContinuousOn.integrableOn_compact unitaryLevel_open_compact.2 continuousOn_const
    simpa only [h_cover, setIntegral_const, smul_eq_mul, mul_one, h_mass, sum_const,
      card_univ, nsmul_eq_mul] using
      integral_iUnion_fintype h_meas (S.localReductionFiber_pairwise hF)
        (fun g ↦ h_one.mono_set (S.localReductionFiber_subset g))
  calc ∫ y in K, φ y ∂F.groupMeasure
      = ∑ g, ∫ y in C g, φ y ∂F.groupMeasure := by
        rw [← h_cover]
        exact integral_iUnion_fintype h_meas (S.localReductionFiber_pairwise hF)
          fun g ↦ h_integrable.mono_set (S.localReductionFiber_subset g)
    _ = F.groupMeasure.real F.congruenceSubgroup • ∑ g, χ g := by
      rw [Finset.smul_sum]
      exact sum_congr rfl fun g _ ↦ by
        rw [setIntegral_congr_fun (h_meas g) (h_const g), setIntegral_const, h_mass]
    _ = F.groupMeasure.real K • S.reducedCharMean (S.reduction l) := by
      rw [← Fintype.card_mul_expect χ]
      simp only [h_volume, Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_natCast,
        reducedCharMean, χ]
      ring

/-- The squared norm of the finite conjugate mean is bounded by the local mass integral,
using the reduction fibers of the integral subgroup. -/
private lemma sum_norm_reducedCharMean_sq_le_of_isFillingData {T : Finset (FinPlace E)} [T.StarStable]
    [Fact (S.ideleM⁻¹.val ∈ integralOff T)] (hT : T ⊆ S.chosenPlacesAndConj)
    [hInt : IntegralPlace (LocProd T)]
    {F : PlaceData (FinitePlaceOrthonormalIndex 𝔰) (S.latticeMiddle (LocProd T))
      (finitePlaceHyperbolicPairs 𝔰)}
    (hF : S.IsFillingData T F) :
    ∑ s : S.ResidueGL, ‖S.reducedCharMean s‖ ^ 2 ≤ 2 := by
  set K : Subgroup (U (S.latticeMiddle (LocProd T)).splitGram) :=
    unitaryLevel hInt.integers 1 (S.latticeMiddle (LocProd T)).splitGram
  let a (z : (S.latticeMiddle (LocProd T)).G) : ℂ := ∫ y in K,
    extendedBesselChar F.levelUnit (y * z * y⁻¹) ∂F.groupMeasure
  let C := S.localReductionFiber (T := T)
  let ν := F.groupMeasure K
  let μ := F.groupMeasure F.congruenceSubgroup
  have h_meas (g : S.ResidueGL) : MeasurableSet (C g) :=
    (S.localReductionFiber_measurable_measure hF g).1
  have h_const (g : S.ResidueGL) : ∀ z ∈ C g, a z = ν.toReal • S.reducedCharMean g := by
    rintro _ ⟨k, rfl, rfl⟩
    exact S.integral_extendedBesselChar_conj_eq hF k
  have h_coset (g : S.ResidueGL) : ∫⁻ z in C g, ‖a z‖ₑ ^ 2 ∂F.groupMeasure =
      ‖ν.toReal • S.reducedCharMean g‖ₑ ^ 2 * μ := by
    rw [setLIntegral_congr_fun (h_meas g) fun z hz ↦ by rw [h_const g z hz],
      setLIntegral_const, (S.localReductionFiber_measurable_measure hF g).2]
  have h_rank : 𝔰.n + 2 * 10 ^ 9 * 𝔰.n ^ 4 ≤ 𝔰.k := by
    grind [S.pow_chain, Nat.le_self_pow (n := 4) (by norm_num) 𝔰.n]
  have h_bound :
      (∑ g : S.ResidueGL, ‖ν.toReal • S.reducedCharMean g‖ₑ ^ 2) * μ ≤ 2 * ν ^ 2 * μ :=
    calc (∑ g : S.ResidueGL, ‖ν.toReal • S.reducedCharMean g‖ₑ ^ 2) * μ
        = ∑' g, ∫⁻ z in C g, ‖a z‖ₑ ^ 2 ∂F.groupMeasure := by
          simp only [h_coset, sum_mul, tsum_fintype]
      _ = ∫⁻ z in ⋃ g, C g, ‖a z‖ₑ ^ 2 ∂F.groupMeasure :=
        (lintegral_iUnion h_meas (S.localReductionFiber_pairwise hF) _).symm
      _ ≤ F.massIntegral K := setLIntegral_le_lintegral ..
      _ ≤ ν * μ * (ν + 2⁻¹ ^ 𝔰.n) :=
          hF.massIntegral_le_main_add_error ⟨_, unitaryLevel_le_unitaryLevel_one, le_rfl⟩ le_rfl
            IsLargeLatticeData.modulus_le_half h_rank (some (ValuationPairOps.locProd T))
      _ ≤ 2 * ν ^ 2 * μ := by
          grw [hF.inv_two_pow_le_groupMeasure (volume_integers_diff_intUnits_le hT)]
          exact le_of_eq (by ring)
  have hν_lt : ν ≠ ⊤ := hF.groupMeasure_ne_top le_rfl
  have hμ_lt : μ ≠ ⊤ := hF.groupMeasure_ne_top unitaryLevel_le_unitaryLevel_one
  have hμ_pos : 0 < μ.toReal :=
    toReal_pos ((unitaryLevel_open_compact.1 (g := F.levelUnit)).measure_ne_zero _ (by simp)) hμ_lt
  have hν_pos : 0 < ν.toReal :=
    toReal_pos ((unitaryLevel_open_compact.1 (g := 1)).measure_ne_zero _ (by simp)) hν_lt
  have h_real :
      (ν.toReal ^ 2 * ∑ g, ‖S.reducedCharMean g‖ ^ 2) * μ.toReal ≤
        (2 * ν.toReal ^ 2) * μ.toReal := by
    simpa [toReal_sum, norm_smul_of_nonneg toReal_nonneg, mul_pow, ← mul_sum] using
      toReal_mono (by simp [mul_eq_top, hν_lt, hμ_lt]) h_bound
  exact le_of_mul_le_mul_left
    (by simpa [mul_comm (2 : ℝ)] using le_of_mul_le_mul_right h_real hμ_pos)
    (pow_pos hν_pos 2)

/-- Let `S` be admissible filling data for a unitary group `G` over the CM field `E`, which carries
Weil data, and let `Ḡ = S.ResidueGL` be the product of the general linear groups over the residue
fields at the chosen places above the two level primes `p₀`, `p₁`. Let `M = p₀ p₁`, and let `T` be a
finite conjugation-stable set of finite places off which `M⁻¹` is integral, so that `T` contains the
places above `M`. Over the product `LocProd T` of the completions at `T`, let `K` be the group of
integral points of `G` and `K(M)` its principal congruence subgroup of level `M`. Let `F` be a
filling datum (`IsFillingData`): a large lattice datum with `3ϱ + 6` hyperbolic pairs and
`k - (6ϱ + 13)` orthonormal vectors, for the ranks `ϱ = 𝔰.ϱ` and `k = 𝔰.k` of the shape, with
modulus `F.levelUnit = M` and local character `ψ(x) = ψ_f(-x / ϖ)`, where `ϖ` generates the
different. The function `χ_M = extendedBesselChar F.levelUnit` is `ψ(τ(u) / M)` on `u K(M)` for `u`
in the block unitriangular group `𝖴 = besselU`, with `τ(u)` the sum of the entries at the simple
roots, and `0` off `𝖴 K(M)`. Suppose that `T` consists of chosen places and their conjugates, and
put `a z = ∫_K χ_M(y z y⁻¹) dy` for the measure `dy = F.groupMeasure`. For a finite family `σ` in
the stabilizer of the lattice whose members have different reductions in `Ḡ` we have
`∑ |a (σ s)|² ≤ 2 vol(K)²`, where `a` is evaluated at the component of `σ s` at `T`. -/
lemma sum_sq_norm_integral_extendedBesselChar_conjugate_le {T : Finset (FinPlace E)} [T.StarStable]
    [Fact (S.ideleM⁻¹.val ∈ integralOff T)] (hT : T ⊆ S.chosenPlacesAndConj)
    [hInt : IntegralPlace (LocProd T)]
    {F : PlaceData (FinitePlaceOrthonormalIndex 𝔰) (S.latticeMiddle (LocProd T))
      (finitePlaceHyperbolicPairs 𝔰)}
    (hF : S.IsFillingData T F) {ι : Type*} [Fintype ι] {σ : ι → S.latticeStabilizer}
    (hσ : Function.Injective fun s : ι ↦ S.reduction (σ s)) :
    ∑ s : ι,
        ‖∫ y : (S.latticeMiddle (LocProd T)).G
            in unitaryLevel hInt.integers 1 (S.latticeMiddle (LocProd T)).splitGram,
          extendedBesselChar F.levelUnit (y * S.toPlaces T (σ s) * y⁻¹) ∂F.groupMeasure‖ ^ 2 ≤
      2 * F.groupMeasure.real
        (unitaryLevel hInt.integers 1 (S.latticeMiddle (LocProd T)).splitGram) ^ 2 := by
  simp only [S.integral_extendedBesselChar_conj_eq hF, norm_smul_of_nonneg measureReal_nonneg,
    mul_pow, ← mul_sum]
  rw [mul_comm (2 : ℝ)]
  refine mul_le_mul_of_nonneg_left (le_trans ?_ (S.sum_norm_reducedCharMean_sq_le_of_isFillingData hT hF))
    (sq_nonneg _)
  exact sum_le_sum_of_injOn (fun s ↦ S.reduction (σ s)) hσ.injOn (subset_univ _)
    (fun _ _ ↦ le_rfl) (fun _ _ _ ↦ sq_nonneg _)

omit ok [WeilData E] in
/-- Let `S` be filling data over the CM field `E`, with level primes `p₀`, `p₁` and, for each `p_i`,
a chosen set `S.chosenPlaces i` of places of norm `p_i`, such that the chosen places and their
conjugates have product `M = p₀ p₁`. If a finite set `T` of finite places contains all of these,
then the inverse of the finite idele `S.ideleM` of `M` is integral off `T`. -/
lemma inv_ideleM_mem_integralOff {T : Finset (FinPlace E)}
    (hT_mem : ∀ (i : Fin 2) (w : S.chosenPlaces i), w.val ∈ T ∧ star w.val ∈ T) :
    S.ideleM⁻¹.val ∈ integralOff T := by
  -- `M` divides the idempotent of the places off `T`, as it vanishes at the places of `T`.
  let r : Ô E := ⟨idem (↑T : Set (FinPlace E))ᶜ, idem_mem_Ô _⟩
  have h_vanish (i : Fin 2) (w : S.chosenPlaces i) :
      reduceAt w.val r = 0 ∧ reduceAt w.val (star r) = 0 := by
    grind [reduceAt_idem, star_idem, coe_star_Ô]
  have h_idem : S.ideleM⁻¹ • idem Tᶜ ∈ Ô E := by
    refine (S.inv_ideleM_smul_mem_iff r).2 ?_
    rintro ⟨⟨i, w⟩, _ | _⟩
    · rw [reduceAboveM_false, (h_vanish i w).1]
    · rw [reduceAboveM_true, RingHom.comp_apply, starRingEnd_apply, (h_vanish i w).2]
  exact (mem_integralOff T).2 (idem_mul_mem_Ô.1 (by rwa [mul_comm]))

omit ok in
/-- **The induced character.** Let `S` be admissible filling data for a unitary group `G` over the
CM field `E`, which carries Weil data, and let `Ḡ = S.ResidueGL` be the product of the general
linear groups over the residue fields at the chosen places above the two level primes `p₀`, `p₁`.
Let `ψ_U = S.reducedChar` be the additive character (`unipotentChar`) of the integral block
unitriangular elements of `G`, read on their reductions in `Ḡ` and extended by `0`, and let
`ψ_U^♮(s) = S.reducedCharMean s` be its mean over the conjugates of `s`. Then `∑ |ψ_U^♮(s)|² ≤ 2`,
the sum being over all `s` in `Ḡ`. -/
theorem sum_norm_reducedCharMean_sq_le [ok : S.HasLevelAndSizeBounds] :
    ∑ s : S.ResidueGL, ‖S.reducedCharMean s‖ ^ 2 ≤ 2 := by
  -- Work at the set `T` of the chosen places and their conjugates.
  let T : Finset (FinPlace E) := S.chosenPlacesAndConj
  have : T.StarStable := by
    refine ⟨fun w hw ↦ ?_⟩
    obtain ⟨i, s, hs, rfl | rfl⟩ := mem_chosenPlacesAndConj.1 hw
    · exact mem_chosenPlacesAndConj.2 ⟨i, w, hs, .inr rfl⟩
    · exact mem_chosenPlacesAndConj.2 ⟨i, s, hs, .inl (star_star s)⟩
  have hT_mem (i : Fin 2) (w : S.chosenPlaces i) : w.val ∈ T ∧ star w.val ∈ T :=
    ⟨mem_chosenPlacesAndConj.2 ⟨i, w, w.prop, .inl rfl⟩,
      mem_chosenPlacesAndConj.2 ⟨i, w, w.prop, .inr rfl⟩⟩
  have : Fact (S.ideleM⁻¹.val ∈ integralOff T) := ⟨S.inv_ideleM_mem_integralOff hT_mem⟩
  -- The product of the completions at `T` has a large lattice datum `F` of modulus `M`.
  obtain ⟨hInt, F, hF⟩ := S.exists_isFillingData T
  exact S.sum_norm_reducedCharMean_sq_le_of_isFillingData subset_rfl hF

attribute [local instance low] Fintype.ofFinite in
/-- **The trace.** Let `S` be admissible filling data for a unitary group `G` over the CM field `E`,
which carries Weil data, and let `Ḡ = S.ResidueGL` be the product of the general linear groups over
the residue fields at the chosen places above the two level primes `p₀`, `p₁`. Let
`r_ψ(s) = S.besselTranslate s` be the operator on the source `ℂ^(classes × Bessel coordinates)`
whose blocks are the complex conjugates of the normalised amplitude sums of the rational elements of
the Bessel subgroup `besselS`. Let `x` be a central idempotent of the group algebra of the factor of
`Ḡ` above `p_i`, made of matrices indexed by the basis `𝔰.BesselIndex` of the hermitian space, with
`Re x(1) ≤ b⁻⁸ / 2`. Then the trace of `r_ψ(x) = ∑ x(s) r_ψ(s)` has real part at most `b⁻⁴ D_X`. -/
lemma re_sum_coeff_mul_trace_besselTranslate_le {i : Fin 2}
    {x : MonoidAlgebra ℂ (∀ w : S.chosenPlaces i, GL 𝔰.BesselIndex (ResField w.val))}
    (hx : IsCentralProj x) (hx_small : (x.coeff 1).re ≤ (S.b ^ 8)⁻¹ / 2) :
    (∑ s : ∀ w : S.chosenPlaces i, GL 𝔰.BesselIndex (ResField w.val), x.coeff s *
        LinearMap.trace ℂ (EuclideanSpace ℂ (S.Classes × S.BesselCoord))
          (S.besselTranslate (mulSingle i s))).re ≤
      (S.b ^ 4)⁻¹ * S.sourceDim := by
  -- The element `mulSingle i s` is `1` above the other prime, so the trace is `D_X ψ_U(s)`.
  have h_trace (s : ∀ w : S.chosenPlaces i, GL 𝔰.BesselIndex (ResField w.val)) :
      LinearMap.trace ℂ (EuclideanSpace ℂ (S.Classes × S.BesselCoord))
        (S.besselTranslate (mulSingle i s)) = S.sourceDim * S.reducedChar (mulSingle i s) :=
    S.trace_besselTranslate_eq_mul_reducedChar (j := i + 1) (by simp)
  -- As `x` is a class function, `ψ_U` may be replaced by its mean over conjugates.
  have h_mean : ∑ s, x.coeff s * S.reducedChar (mulSingle i s) =
      ∑ s, x.coeff s * S.reducedCharMean (mulSingle i s) := by
    have h_conj (g : S.ResidueGL) : ∑ s, x.coeff s * S.reducedChar (g * mulSingle i s * g⁻¹) =
        ∑ s, x.coeff s * S.reducedChar (mulSingle i s) := by
      refine Fintype.sum_equiv (MulAut.conj (g i)) _ _ fun s ↦ ?_
      have h_single : g * mulSingle i s * g⁻¹ = mulSingle i (g i * s * (g i)⁻¹) :=
        Function.eq_update_iff.2 (by simp +contextual)
      rw [h_single, EquivLike.coe_coe, MulAut.conj_apply, hx.2]
    simp only [reducedCharMean, mul_expect, ← expect_sum_comm, h_conj, Fintype.expect_const]
  have h_sq : ∑ s, ‖S.reducedCharMean (mulSingle i s)‖ ^ 2 ≤ 2 := by
    refine .trans ?_ S.sum_norm_reducedCharMean_sq_le
    rw [← sum_image (f := fun s ↦ ‖S.reducedCharMean s‖ ^ 2) (mulSingle_injective i).injOn]
    exact sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
  -- Cauchy–Schwarz, with `∑ |x s|² = Re x(1) ≤ b⁻⁸ / 2` and `∑ |ψ_U^♮|² ≤ 2`.
  have h_bound : ‖∑ s, x.coeff s * S.reducedCharMean (mulSingle i s)‖ ≤ (S.b ^ 4)⁻¹ := by
    refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
    calc ‖∑ s, x.coeff s * S.reducedCharMean (mulSingle i s)‖ ^ 2
        ≤ (∑ s, ‖x.coeff s‖ * ‖S.reducedCharMean (mulSingle i s)‖) ^ 2 := by
          grw [norm_sum_le, norm_mul_le]
      _ ≤ (S.b ^ 8)⁻¹ / 2 * 2 := by
          grw [sum_mul_sq_le_sq_mul_sq, sum_norm_sq_coeff_of_isCentralProj hx, hx_small, h_sq]
      _ = (S.b ^ 4)⁻¹ ^ 2 := by ring
  calc (∑ s, x.coeff s * LinearMap.trace ℂ _ (S.besselTranslate (mulSingle i s))).re
      = (S.sourceDim * ∑ s, x.coeff s * S.reducedCharMean (mulSingle i s)).re := by
        simp only [← h_mean, h_trace, mul_left_comm (x.coeff _), mul_sum]
    _ ≤ S.sourceDim * ‖∑ s, x.coeff s * S.reducedCharMean (mulSingle i s)‖ := by
        grw [re_le_norm, norm_mul, norm_natCast]
    _ ≤ (S.b ^ 4)⁻¹ * S.sourceDim := by
        grw [h_bound, mul_comm]

end BesselTrace

end PoincareMap.BesselSeriesData
