module

public import New.ThetaLift.Chain.LiftsAtLevelPrime
public import New.JetEstimates.Kernels.ThetaLiftGauge

/-!
# Gauge bounds for direct data at the level prime
-/

@[expose] public section

namespace New.Data

/-! ## The direct datum on the standard lattices -/

section DirectDatum

open NumberField Finset Parameters Seesaw Ideal Quotient Space Kernel QuadField Real Matrix
  IsSplitLevel

variable {P : Parameters} (D : Data P) (ϑ : D.TameChar) [PadicPlace D.N]

/-- Let `x = (x_j)` be a tuple of finite adelic matrices, and let `D.translateDatum x j` be the
Heisenberg translate by `x_j` of the integral vacuum of the hermitian space
`D.homX j = Hom (X_j, X_{j+1})`. Let `𝔪` be a modulus whose places are those of
`Σ_N = D.nonInducedPlaces`, one from each conjugate pair of places above `N`, so that `projOn` is
the projection on the vacuum at all places above `N`. For every integer `δ` of `K`, the projection
lies in `standardData`, the span over the `N`-integral complex numbers of the translates of the
integral vacuum by the points `z` with `δ z` integral above `N`. -/
lemma projOn_translateDatum_mem_standardData (x : D.Translations) (j : ℕ) (δ : 𝓞 P.K)
    {𝔪 : Modulus D.E} (h_places : 𝔪.places = Set.range ((↑) : D.nonInducedPlaces → FinPlace D.E)) :
    (D.homX j).projOn 𝔪.places (D.translateDatum x j).1 ∈
      Parameters.standardData (p := D.N) (D.homX j) δ := by
  -- A translate datum is a Heisenberg translate of the vacuum by definition, hence `erw`.
  erw [projOn_finHeisenbergOp _ (by simp [intVacuum]), boxIndicator_apply]
  split_ifs with h_box
  · rw [one_smul]
    refine Submodule.subset_span ⟨_, fun l w hw ↦ ?_, rfl⟩
    -- Every place above `N` is in the box on which `x j` is integral.
    have hw_box : w ∈ 𝔪.places.conjClosure := by
      simp_all [D.isSplitLevel_nonInducedPlaces.natCast_mem_iff]
    have hx_box : idem 𝔪.places.conjClosure * x j l ∈ Ô D.E := by tauto
    exact mul_mem (w.coe_algebraMap_mem _ _ (algebraMap (𝓞 P.K) (𝓞 D.E) δ))
      (idem_mul_mem_Ô.1 hx_box w hw_box)
  · simp

/-- Let `D.liftKernel ϑ j` be the theta kernel from `X_j` to `X_{j+1}` for the tame
character `ϑ`. Take the Heisenberg translate `D.translateDatum x j` of the integral vacuum of
`Hom (X_j, X_{j+1})`, and put on it (`schrodingerOpAt`), at the set `Σ_N = D.nonInducedPlaces` of
places above `N`, the function `directDatum`: the indicator of the integral matrices whose last
column is the last basis vector modulo `N`. The kernel of this datum multiplies the `N`-adic gauge
(`weylGauge`, the largest absolute value of a coordinate) by at most `N ^ (2 f n_{j+1} n_j)`, where `f` is the
number of infinite places of `E` and `n_j` is the rank at stage `j`. -/
lemma schrodingerOpAt_directDatum_mem_raises (x : D.Translations) {j : ℕ} :
    schrodingerOpAt (P := D.nonInducedPlaces) directDatum (D.translateDatum x j) ∈
      (D.liftKernel ϑ j).raises (p := D.N) (1 : Gf D.E (D.X j)) (1 : Gf D.E (D.X (j + 1)))
        ((D.N : ℝ) ^ (2 * D.f * (D.n (j + 1) * D.n j))) := by
  -- By Fourier expansion modulo `N`, `c = N ^ (2 f n_{j+1} n_j)` times the datum `Θ` is an integral
  -- combination of translates whose poles above `N` are simple and lie at the induced places. These
  -- are cleared by a `δ` with `1 ≤ ‖ιₚ (δ̄ d)‖`, so `c • Θ` is a standard datum for `δ`. It loses
  -- nothing, because the loss of such a datum is at most a power of `‖ιₚ (δ̄ d)‖⁻¹`.
  let δ := D.inducedBetaDifference
  obtain ⟨hδ_norm, hδ_mem⟩ := D.inducedBetaDifference_spec
  change 1 ≤ ‖ιₚ (star ↑δ * P.d)‖ at hδ_norm
  obtain ⟨𝔪, hS, h𝔪⟩ : ∃ 𝔪 : Modulus D.E,
      𝔪.places = Set.range ((↑) : D.nonInducedPlaces → FinPlace D.E) ∧
      (univ.inf fun w : D.nonInducedPlaces ↦ w.1.asIdeal) ≤ 𝔪.ideal :=
    exists_modulus_places_eq (by simp [star_notMem])
  set Θ := schrodingerOpAt (P := D.nonInducedPlaces) directDatum (D.translateDatum x j)
  let c : ℕ := absNorm (span {(D.N : 𝓞 D.E)}) ^ Fintype.card (D.X (j + 1) × D.X j)
  let δ' : 𝓞 D.E := star (algebraMap (𝓞 P.K) (𝓞 D.E) δ)
  have hN_mem : (D.N : 𝓞 D.E) * (1 : ℕ) ∈ 𝔪.ideal := h𝔪 (by simpa using natCast_level_mem)
  have hδ'_mem : δ' ∈ 𝔪.ideal := by
    suffices ∀ w ∈ D.nonInducedPlaces, δ' ∈ w.1 from h𝔪 (by simpa)
    simpa [δ', nonInducedPlaces] using hδ_mem
  -- `Θ` is given by the function `Ψ` modulo `𝔪` that tests the last column at each place.
  let Ψ : (D.X (j + 1) × D.X j → 𝔪.ResidueRing) → ℂ := fun T ↦
    if (fun (a : D.X (j + 1)) (w : D.nonInducedPlaces) ↦ residueEquiv w
      (Rows.modulusResidue 𝔪 (hS.ge ⟨w, rfl⟩) (vecToMatrix T a (.inr ())))) = lastBasisVector
    then 1 else 0
  have hΘ : (D.homX j).schrodingerOp 𝔪.places (𝔪.liftFn Ψ) (D.translateDatum x j).1 = Θ.1 := by
    simp only [Θ, IsSplitLevel.schrodingerOpAt, directDatum, lastColDatum]
    simp [Ψ, liftFn_eq_residueDatum, ← Rows.liftFn_eq_residueDatum hS, hS]
    rfl
  have hΨ (T : D.X (j + 1) × D.X j → 𝔪.ResidueRing) : Ψ T ∈ integralAway 1 := by
    unfold Ψ
    split_ifs
    exacts [one_mem _, zero_mem _]
  have h_translate (z : D.X (j + 1) × D.X j → 𝔸f D.E)
      (hz : z ∈ translations (D.X (j + 1) × D.X j) 1 (star (δ' : 𝔸f D.E))) :
      (D.homX j).finHeisenbergOp z ((D.homX j).projOn 𝔪.places (D.translateDatum x j).1) ∈
        Parameters.standardData (D.homX j) δ :=
    -- `hz` is the integrality condition up to the definition of `translations`, hence `using!`.
    finHeisenbergOp_mem_standardData (fun l w _ ↦ by simpa [δ', one_notMem] using! hz l w)
      (D.projOn_translateDatum_mem_standardData x j δ hS)
  have h_std : (c : ℂ) • Θ.1 ∈ Parameters.standardData (D.homX j) δ := by
    rw [← hΘ]
    exact (isAdmissibleCombination_schrodingerOp_of_reduction _ 𝔪 (B := 0) hN_mem hΨ id rfl
      (d := algebraMap _ _ δ') (by simpa using eq_zero_iff_mem.2 hδ'_mem)).smul_mem (by simp)
      h_translate
  have hδ_ne : δ ≠ 0 := fun hδ ↦ by norm_num [hδ] at hδ_norm
  rw [← inv_smul_smul₀ (a := (c : ℂ)) (by simp [c, NeZero.ne]) Θ]
  refine smul_mem_raises _ (mem_raises_of_standardData hδ_ne h_std) ?_
  -- The denominator has one factor of the absolute norm of `N` for each matrix entry.
  unfold c
  grw [norm_star_piMBar_le_one, ← hδ_norm, absNorm_span_natCast, RingOfIntegers.rank,
    finrank_eq_two_mul_card_infinitePlace, ← pow_mul]
  simp [norm_p_eq_inv, ← rpow_natCast, ↓card_X]

end DirectDatum

section ValuationAtLevel

open Real Matrix GeneralLinearGroup IsSplitLevel Function

variable {P : Parameters} (D : Data P) [PadicPlace D.N]

/-- The direct datum at `Σ_N`, in bases of `L_j` and
`L_{j+1}`, on a translate of the integral vacuum raises `N`-adic gauges from
`δ_j = D.diagPointN j` to `δ_{j+1}` by a factor at most `N ^ (2 f n_{j+1} n_j)`. -/
lemma schrodingerOpAtN_directDatum_mem_raises (ϑ : D.TameChar) (x : D.Translations) {j : ℕ} :
    D.schrodingerOpAtN ϑ j directDatum (D.translateDatum x j) ∈
      (D.liftKernel ϑ j).raises (p := D.N) (D.diagPointN j) (D.diagPointN (j + 1))
        ((D.N : ℝ) ^ (2 * D.f * (D.n (j + 1) * D.n j))) := by
  -- The datum is the translate by `(δ_j, δ_{j+1})` of one that raises gauges from `1` to `1`.
  rw [← mul_one (D.diagPointN j), ← mul_one (D.diagPointN (j + 1)), schrodingerOpAtN,
    LinearMap.comp_apply, LinearMap.llcomp_apply, Kernel.omega_mem_raises_iff]
  exact D.schrodingerOpAt_directDatum_mem_raises ϑ x

end ValuationAtLevel

end New.Data

end
