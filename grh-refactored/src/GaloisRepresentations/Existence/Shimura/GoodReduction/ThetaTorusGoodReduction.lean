module

public import NumberTheory.NumberFields.ClassField.Places.SUnitsAndClassNumber
public import GaloisRepresentations.Existence.Shimura.GoodReduction.GaussSums
public import GaloisRepresentations.Existence.Shimura.ThetaModuli.PELPeriodData
public import GaloisRepresentations.Existence.Shimura.ThetaModuli.ThetaCoordinateValuations
public import GaloisRepresentations.Existence.Shimura.ThetaModuli.TorsionLattices
public import GaloisRepresentations.Existence.Shimura.GoodReduction.ThetaKernelShiftBound
public import GaloisRepresentations.Existence.Shimura.GoodReduction.MultiplicativeNorm

/-!
# Good reduction of a theta torus at a good prime

Apply the multiplicative norm at a good prime and control the orders of the relevant torsion points.

## Relation to the literature

Source: variant of known. K.-W. Lan, *Elevators for degenerations of PEL structures* (2011); R. Kottwitz, *Points on some Shimura varieties over finite fields* (1992), §5. The good-reduction argument here is in analytic form.
-/

open Analysis ClassField Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule ThetaFunction UnitaryGroups Weil

namespace Existence.ThetaTori
end Existence.ThetaTori

@[expose] public section

/-! ## Good reduction of a theta torus over a good prime -/

section ArcReduction

open NumberField IsLocalRing Valuation LinearMap Ideal IsPrime valuationSubring
  Existence.ThetaTori.PeriodMap

open NumberFields.ThetaTori ThetaFunction.ThetaTori in
/-- The average `(x.automorphyForm + i^* x.automorphyForm) / 2` of the form of the theta torus `x`
over multiplication by `i` has the same Riemann form as `x.automorphyForm`. -/
private lemma Existence.ThetaTori.ThetaTorus.riemannForm_smul_add_pullForm {E : Type} [Field E]
    [CMBase E] {V : Type} [FinComplexSpace V] {D : PEL E} {g : GL D.Index (𝔸f E)}
    {ℓ : Matrix D.Index D.Index ℂ} (x : ThetaTorus D g ℓ V) :
    riemannForm ((2⁻¹ : ℂ) • (x.automorphyForm + x.automorphyForm.pullForm (Complex.I • 1))) =
      x.automorphyForm.riemannForm := by
  ext
  simp [riemannForm, re_symm]
  ring

open NumberFields.ThetaTori ThetaFunction.ThetaTori in
/-- The average `(x.automorphyForm + i^* x.automorphyForm) / 2` of the form of the theta torus `x`
over multiplication by `i` is a hermitian form for the action `x.intAction` of `𝓞 E`, with
`β = D.β`. -/
private lemma Existence.ThetaTori.ThetaTorus.isHermitianAction_smul_add_pullForm {E : Type} [Field E]
    [CMBase E] {V : Type} [FinComplexSpace V] {D : PEL E} {g : GL D.Index (𝔸f E)}
    {ℓ : Matrix D.Index D.Index ℂ} (x : ThetaTorus D g ℓ V) :
    IsHermitianAction x.periodLattice ((2⁻¹ : ℂ) •
      (x.automorphyForm + x.automorphyForm.pullForm (Complex.I • 1)))
      x.intAction D.β where
  map_mem := x.intAction_mem_periodLattice
  conj_symm y z := by
    simpa [Complex.ext_iff, re_symm, add_comm] using x.re_symm (Complex.I • y) (Complex.I • z)
  pos y hy := by simpa [riemannForm, field] using x.isPosRiemann.riemannForm_pos y hy
  adjoint := by simp [← adjoint]
  riemannForm_integral := by
    rw [x.riemannForm_smul_add_pullForm]
    exact x.isAppellHumbert_periodLattice.le_dualLattice
  star_eq_one_sub := D.star_beta

open NumberFields.ThetaTori ThetaFunction.ThetaTori in
/-- Let `ρ` map `𝓞 E` into the valuation ring of `v`, agreeing with `Φ v₀`, and let the prime of
`𝓞 E` below the maximal ideal of the valuation ring be good for `D`. Then the theta torus `x` has
good reduction for `v` (`Existence.ThetaTori.HasGoodReduction` for `x.automorphyForm`, `x.multiplier` and
`D.paddedNorm`), and the order of `D.dualTorsion` has valuation `1`. -/
lemma Existence.ThetaTori.ThetaTorus.hasGoodReduction_and_val_card_eq_one {E : Type} [Field E] [CMBase E]
    {V : Type} [FinComplexSpace V] {D : PEL E} {g : GL D.Index (𝔸f E)}
    {ℓ : Matrix D.Index D.Index ℂ} (x : ThetaTorus D g ℓ V) {v : Valuation ℂ NNReal}
    {ρ : 𝓞 E →+* v.valuationSubring} (hρ : ∀ c : 𝓞 E, ρ c = Φ v₀ c.val)
    (hw : D.IsGoodAt (Ideal.comap ρ (maximalIdeal v.valuationSubring))) :
    HasGoodReduction x.automorphyForm x.multiplier v D.paddedNorm ∧ v (Nat.card D.dualTorsion) =
      1 := by
  -- Apply `hasMultiplicativeNorm_of_expanding` with `c = star a`, where `a` generates a high power
  -- of the second prime `w` that contains `p` and `β - b`, and is large at all complex embeddings.
  obtain ⟨⟨hr, hT⟩, p, b, hp, hp_mem, hb_mem, h_coprime, -, h_second⟩ := hw
  obtain ⟨w, hw_ne, hp_w, hb_w⟩ := h_second
  have v_eq_one {y : 𝓞 E} (hy : y ∉ comap ρ (maximalIdeal v.valuationSubring)) :
      v (Φ v₀ y.val) = 1 := by
    rw [← hρ]
    exact (integers v).one_of_isUnit (of_not_not hy)
  have hvT : v (Nat.card D.dualTorsion) = 1 := by simpa using v_eq_one hT
  have hvr : v D.paddedNorm = 1 := by simpa using v_eq_one hr
  have hvp : v p < 1 := by simpa [v.mem_maximalIdeal_iff] using hp_mem
  have hvβ : v (starRingEnd ℂ (Φ v₀ D.β.val) - b) = 1 := by
    simpa using v_eq_one (notMem_of_isCoprime_of_mem h_coprime hb_mem)
  -- As `w` is maximal and differs from the prime of `ρ`, some `t ∈ w` is a unit at `Φ v₀`.
  obtain ⟨t, ht_w, ht_not⟩ : ∃ t ∈ w.asIdeal, t ∉ comap ρ (maximalIdeal v.valuationSubring) :=
    Set.not_subset.mp fun h_le ↦ hw_ne (w.isMaximal.eq_of_le ne_top' h_le)
  -- The dual lattice lies over `D.dualTorsion`, so multiplying by `Nat.card D.dualTorsion` carries
  -- it into `x.periodLattice`.
  have h_tor : ∀ a ∈ x.automorphyForm.dualLattice, Nat.card D.dualTorsion • a ∈ x.periodLattice :=
    fun a ha ↦
    x.card_nsmul_mem_periodLattice (x.dualLattice_periodLattice.le ha)
  suffices h_norm : HasMultiplicativeNorm v x.periodLattice from
    ⟨{ x.hasGoodReduction_one with
       dual_torsion := ⟨Nat.card D.dualTorsion, hvT, h_tor⟩
       val_eq_one := hvr
       hasMultiplicativeNorm := h_norm }, hvT⟩
  -- Averaging `x.automorphyForm` over multiplication by `i` gives a hermitian form with the same
  -- Riemann form.
  let H : LatticeForm x.periodLattice := (2⁻¹ : ℂ) •
    (x.automorphyForm + x.automorphyForm.pullForm (Complex.I • 1))
  have hp_ndvd : ¬p ∣ Nat.card D.dualTorsion := fun h_dvd ↦ hT (mem_of_dvd _ h_dvd.natCast hp_mem)
  have h_dual_H : ∀ a ∈ H.dualLattice, Nat.card D.dualTorsion • a ∈ x.periodLattice := fun a ha ↦
    h_tor a (by grind [RealComplexForm.dualLattice, x.riemannForm_smul_add_pullForm])
  have h_herm : IsHermitianAction x.periodLattice H x.intAction D.β :=
    x.isHermitianAction_smul_add_pullForm
  refine hasMultiplicativeNorm_of_expanding h_herm hp_ndvd h_dual_H hp hvp ?_
  -- The inverse of `x.intAction c` is `complexMul` of a small vector, and `complexMul` is
  -- continuous at `0`.
  have h_cont : Continuous x.isPeriodMap.complexMul := by
    simp [continuous_clm_apply]
    fun_prop
  refine (h_cont.tendsto' 0 _ (map_zero _)).frequently
    (Metric.nhds_basis_ball.frequently_iff.mpr fun r hr_pos ↦ ?_)
  obtain ⟨a, ⟨k, ha⟩, ha_unit, ha_large⟩ :
      ∃ a : 𝓞 E, (∃ k : ℕ, w.asIdeal ^ k = span {a}) ∧ ¬IsUnit a ∧ ∀ σ : E →+* ℂ, ‖σ a‖⁻¹ < r :=
    exists_pow_eq_span_inv_lt w.one_lt_q hr_pos
  have ha_ne : a ≠ 0 := by
    intro ha_zero
    exact pow_ne_zero k w.ne_bot (by simpa [ha_zero] using ha)
  have dvd_pow {y : 𝓞 E} (hy : y ∈ w.asIdeal) : a ∣ y ^ k := by
    simpa [ha, mem_span_singleton] using pow_mem_pow hy k
  -- If `w` contains a unit at `σ`, then `a` divides a unit among `v`-integers, so it is a unit.
  have unit_at (σ : E →+* ℂ) {y : 𝓞 E} (hy : y ∈ w.asIdeal) (hvy : v (σ y) = 1) : v (σ a) = 1 := by
    obtain ⟨c, hc⟩ := dvd_pow hy
    have v_le (z : 𝓞 E) : v (σ z) ≤ 1 :=
      (integers (v.comap σ)).mem_of_integral (RingOfIntegers.isIntegral_coe z).tower_top
    have h_prod : 1 ≤ v (σ a) * v (σ c) := by
      simpa [hvy] using (congrArg (fun z : 𝓞 E ↦ v (σ z)) hc).le
    exact eq_one_of_one_le_mul_left (v_le a) (v_le c) h_prod
  have h_star_nonunit : ¬IsUnit (star a) := by simpa using ha_unit
  have h_star_dvd : star a ∣ (p : 𝓞 E) ^ k := by simpa using map_dvd starRingAut (dvd_pow hp_w)
  refine ⟨fun u ↦ (Φ u (star a))⁻¹, by simp [pi_norm_lt_iff, hr_pos, ha_large], star a, k, ?_,
    h_star_nonunit, ?_, h_star_dvd, ?_⟩
  · simp [intAction, ← x.realEquiv.eq_symm_apply, funext_iff, ha_ne]
  · -- `a` divides a power of `β - b`, and `star a` a power of its conjugate.
    have h_star : star a ∣ (star D.β - b) ^ k := by simpa using map_dvd starRingAut (dvd_pow hb_w)
    simpa using (h_coprime.pow.mono (dvd_pow hb_w) h_star).symm
  · -- In the standard form of the action the determinant is a product of powers of `Φ v₀ a` (a unit
    -- by `t`), its conjugate and `Φ u a`, `u ≠ v₀` (units by `β - b`, using `D.emb_beta_eq_of_ne`).
    obtain ⟨ε, hε⟩ := x.exists_std_equiv
    have h_v₀ : v (Φ v₀ a.val) = 1 := unit_at _ ht_w (v_eq_one ht_not)
    have h_conj : v (star (Φ v₀) a.val) = 1 := unit_at _ hb_w (by simpa)
    have h_other u (hu : u ≠ v₀) : v (Φ u a.val) = 1 :=
      unit_at _ hb_w (by simpa [D.emb_beta_eq_of_ne u hu])
    simpa [← det_conj _ ε, det_prodMap, piMap, det_pi, hε, h_v₀,
      Subtype.forall'.mp h_other] using Or.inl h_conj

end ArcReduction
