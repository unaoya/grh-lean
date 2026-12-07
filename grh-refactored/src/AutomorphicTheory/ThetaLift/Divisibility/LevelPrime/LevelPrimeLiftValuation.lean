module

public import AutomorphicTheory.ThetaLift.UpperRow.LiftsAtLevelPrime
public import AutomorphicTheory.ThetaLift.Kernels.SchurJetGauge
public import AutomorphicTheory.ThetaFunction.SpaceTheta.VacuumData
public import AutomorphicTheory.ThetaLift.Kernels.NormalizedThetaKernel

/-!
# Gauge bounds for direct data at the level prime
-/

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section


open Exchange

namespace ThetaLift

open NumberField Finset Parameters Seesaw Ideal Quotient Space Kernel QuadField Real Matrix IsSplitLevel

/-- The integral vacuum as an element of the finite part of the Weil representation. -/
noncomputable def integralVacuumFinPart (P : Parameters)
    {s : ℕ} {n : Type} [Fintype n] [DecidableEq n] {ε : n → ℤˣ}
    (V : Space (P.E s) n ε) : V.finitePart :=
  ⟨P.intVacuum V, SMulMemClass.smul_mem _ (by simp)⟩

/-- The direct datum modulus has the specified places, with `p` and the conjugate of the
denominator `δ` in its ideal. Here `δ` is mapped into the integers of `P.E s`. -/
def IsDirectDatumModulus {P : Parameters} {s p : ℕ}
    (places : Finset (FinPlace (P.E s))) (𝔪 : Modulus (P.E s)) (δ : 𝓞 P.K) : Prop :=
  𝔪.places = (places : Set (FinPlace (P.E s))) ∧
  (p : 𝓞 (P.E s)) ∈ 𝔪.ideal ∧
  star (algebraMap (𝓞 P.K) (𝓞 (P.E s)) δ) ∈ 𝔪.ideal

private lemma projOn_integralVacuumTranslate_mem_standardData
    {P : Parameters} {s p : ℕ} [Fact p.Prime] [PadicPlace p]
    {ι : Type} [Fintype ι] [DecidableEq ι] {ε : ι → ℤˣ} (V : Space (P.E s) ι ε)
    (places : Finset (FinPlace (P.E s))) [IsSplitLevel places p] (x : ι → 𝔸f (P.E s)) (δ : 𝓞 P.K)
    {𝔪 : Modulus (P.E s)} (h_places : 𝔪.places = Set.range ((↑) : places → FinPlace (P.E s))) :
    V.projOn 𝔪.places (V.heisenbergFinPart x (integralVacuumFinPart P V)).1 ∈
      Parameters.standardData (p := p) V δ := by
  let f := integralVacuumFinPart P V
  have h_fix : V.projOn 𝔪.places f.1 = f.1 := by
    simp [f, integralVacuumFinPart, intVacuum]
  have h_proj : V.projOn 𝔪.places (V.heisenbergFinPart x f).1 =
      boxIndicator ι 𝔪.places.conjClosure x • (V.heisenbergFinPart x f).1 :=
    V.projOn_finHeisenbergOp h_fix x
  rw [h_proj, boxIndicator_apply]
  split_ifs with h_box
  · rw [one_smul]
    refine Submodule.subset_span ⟨_, fun l w hw ↦ ?_, rfl⟩
    have hw_box : w ∈ 𝔪.places.conjClosure := by
      simp_all [(inferInstance : IsSplitLevel places p).natCast_mem_iff]
    have hx_box : idem 𝔪.places.conjClosure * x l ∈ Ô (P.E s) := by tauto
    exact mul_mem (w.coe_algebraMap_mem _ _ (algebraMap (𝓞 P.K) (𝓞 (P.E s)) δ))
      (idem_mul_mem_Ô.1 hx_box w hw_box)
  · simp

/-- At the supplied base points, the direct datum of an integral vacuum translate has
gauge growth bounded by the absolute norm of the ideal `(p)` raised to the number of
matrix entries, `card ((N ⊕ Unit) × (L ⊕ Unit))`. -/
private theorem schrodingerOpAt_directDatum_mem_raises_at_basis
    {P : Parameters} {s p : ℕ} [Fact p.Prime] [PadicPlace p]
    {L N : Type} [Fintype L] [DecidableEq L] [Fintype N] [DecidableEq N]
    {κ : P.Φ s → ℕ → ℕ} {e ea eb : P.Φ s → ℤ}
    {K : Subgroup (Gf (P.E s) (L ⊕ Unit))} {a b : AutChar (P.E s)}
    {ψ ψ' : (w : FinPlace (P.E s)) → MulChar (ResField w) ℂ}
    (ha : a.HasWeight ea ψ) (hb : b.HasWeight eb ψ')
    (hκ : IsLiftWeight (L ⊕ Unit) (N ⊕ Unit) κ eb e)
    (places : Finset (FinPlace (P.E s))) [IsSplitLevel places p]
    (𝔪 : Modulus (P.E s)) (δ : 𝓞 P.K) (hmod : IsDirectDatumModulus (p := p) places 𝔪 δ)
    (hδ : 1 ≤ ‖ιₚ (star (δ : ℂ) * P.d)‖)
    {c : ℂ} (hc : ‖ιₚ c‖ ≤ 1)
    (x : (N ⊕ Unit) × (L ⊕ Unit) → 𝔸f (P.E s))
    (g₀ : Gf (P.E s) (L ⊕ Unit)) (g₁ : Gf (P.E s) (N ⊕ Unit)) :
    let V := (stdSpace (P.E s) (L ⊕ Unit)).hom (stdSpace (P.E s) (N ⊕ Unit))
    let ker := P.normalizedThetaKernel hκ c ha hb K
    let φ := V.heisenbergFinPart x (integralVacuumFinPart P V)
    ker.ω (g₀, g₁) (IsSplitLevel.schrodingerOpAt (P := places) IsSplitLevel.directDatum φ) ∈
      ker.raises (p := p) g₀ g₁
        ((Ideal.absNorm (Ideal.span {(p : 𝓞 (P.E s))}) : ℝ) ^
          Fintype.card ((N ⊕ Unit) × (L ⊕ Unit))) := by
  classical
  dsimp only
  let V := (stdSpace (P.E s) (L ⊕ Unit)).hom (stdSpace (P.E s) (N ⊕ Unit))
  let φ := V.heisenbergFinPart x (integralVacuumFinPart P V)
  have hS : 𝔪.places = Set.range ((↑) : places → FinPlace (P.E s)) := by
    simpa using hmod.1
  have hN_mem : (p : 𝓞 (P.E s)) * (1 : ℕ) ∈ 𝔪.ideal := by simpa using hmod.2.1
  set Θ := schrodingerOpAt (P := places) directDatum (φ)
  let denominator : ℕ := absNorm (span {(p : 𝓞 (P.E s))}) ^ Fintype.card ((N ⊕ Unit) × (L ⊕ Unit))
  have h_transport := Kernel.omega_mem_raises_iff (P.normalizedThetaKernel hκ c ha hb K)
    (p := p) (d := 1) (d' := 1) (g₀ := g₀) (h₀ := g₁) (Φ := Θ)
    (B := ((absNorm (span {(p : 𝓞 (P.E s))}) : ℝ) ^ Fintype.card ((N ⊕ Unit) × (L ⊕ Unit))))
  simp only [mul_one] at h_transport
  apply h_transport.2
  let δ' : 𝓞 (P.E s) := star (algebraMap (𝓞 P.K) (𝓞 (P.E s)) δ)
  have hδ'_mem : δ' ∈ 𝔪.ideal := hmod.2.2
  -- `Θ` is given by the function `Ψ` modulo `𝔪` that tests the last column at each place.
  let Ψ : ((N ⊕ Unit) × (L ⊕ Unit) → 𝔪.ResidueRing) → ℂ := fun T ↦
    if (fun (a : (N ⊕ Unit)) (w : places) ↦ residueEquiv w
      (Rows.modulusResidue 𝔪 (hS.ge ⟨w, rfl⟩) (vecToMatrix T a (.inr ())))) = lastBasisVector
    then 1 else 0
  have hΘ : V.schrodingerOp 𝔪.places (𝔪.liftFn Ψ) (φ).1 = Θ.1 := by
    simp only [Θ, IsSplitLevel.schrodingerOpAt, directDatum, lastColDatum]
    simp [Ψ, liftFn_eq_residueDatum, ← Rows.liftFn_eq_residueDatum hS, hS]
    rfl
  have hΨ (T : (N ⊕ Unit) × (L ⊕ Unit) → 𝔪.ResidueRing) : Ψ T ∈ integralAway 1 := by
    unfold Ψ
    split_ifs
    exacts [one_mem _, zero_mem _]
  have h_translate (z : (N ⊕ Unit) × (L ⊕ Unit) → 𝔸f (P.E s))
      (hz : z ∈ translations ((N ⊕ Unit) × (L ⊕ Unit)) 1 (star (δ' : 𝔸f (P.E s)))) :
      V.finHeisenbergOp z (V.projOn 𝔪.places (φ).1) ∈
        Parameters.standardData V δ :=
    -- `hz` is the integrality condition up to the definition of `translations`, hence `using!`.
    finHeisenbergOp_mem_standardData (fun l w _ ↦ by simpa [δ', one_notMem] using! hz l w)
      (projOn_integralVacuumTranslate_mem_standardData V places x δ hS)
  have h_std : (denominator : ℂ) • Θ.1 ∈ Parameters.standardData V δ := by
    rw [← hΘ]
    exact (isAdmissibleCombination_schrodingerOp_of_reduction _ 𝔪 (B := 0) hN_mem hΨ id rfl
      (d := algebraMap _ _ δ') (by simpa using eq_zero_iff_mem.2 hδ'_mem)).smul_mem (by simp)
      h_translate
  have hδ_ne : δ ≠ 0 := fun hz ↦ by norm_num [hz] at hδ
  rw [← inv_smul_smul₀ (a := (denominator : ℂ)) (by simp [denominator, NeZero.ne]) Θ]
  refine smul_mem_raises _ (mem_raises_of_standardData hδ_ne h_std) ?_
  have h_denominator : ‖ιₚ ((denominator : ℂ)⁻¹)‖ = (denominator : ℝ) := by
    unfold denominator
    rw [absNorm_span_natCast, ← pow_mul]
    simp [norm_p_eq_inv]
  grw [h_denominator, hc, ← hδ]
  simp only [denominator, Nat.cast_pow, one_div, inv_one, one_pow, mul_one, le_refl]

end ThetaLift

namespace ThetaLift

open NumberField Finset Parameters Seesaw Ideal Real IsSplitLevel

/-- The local denominator conditions give a modulus for the direct datum. The gauge exponent
counts the matrix entries over the local fields of the chosen rational prime. -/
theorem schrodingerOpAt_directDatum_mem_raises_of_denominator_places
    {P : Parameters} {s p : ℕ} [Fact p.Prime] [PadicPlace p]
    {L N : Type} [Fintype L] [DecidableEq L] [Fintype N] [DecidableEq N]
    {κ : P.Φ s → ℕ → ℕ} {e ea eb : P.Φ s → ℤ}
    {K : Subgroup (Gf (P.E s) (L ⊕ Unit))} {a b : AutChar (P.E s)}
    {ψ ψ' : (w : FinPlace (P.E s)) → MulChar (ResField w) ℂ}
    (ha : a.HasWeight ea ψ) (hb : b.HasWeight eb ψ')
    (hκ : IsLiftWeight (L ⊕ Unit) (N ⊕ Unit) κ eb e)
    (places : Finset (FinPlace (P.E s))) [IsSplitLevel places p]
    (δ : 𝓞 P.K) (hδ : 1 ≤ ‖ιₚ (star (δ : ℂ) * P.d)‖)
    (hδ_places : ∀ w ∈ places, star (algebraMap (𝓞 P.K) (𝓞 (P.E s)) δ) ∈ w.asIdeal)
    {c : ℂ} (hc : ‖ιₚ c‖ ≤ 1)
    (x : (N ⊕ Unit) × (L ⊕ Unit) → 𝔸f (P.E s))
    (g₀ : Gf (P.E s) (L ⊕ Unit)) (g₁ : Gf (P.E s) (N ⊕ Unit)) :
    let V := (stdSpace (P.E s) (L ⊕ Unit)).hom (stdSpace (P.E s) (N ⊕ Unit))
    let ker := P.normalizedThetaKernel hκ c ha hb K
    let φ := V.heisenbergFinPart x (integralVacuumFinPart P V)
    ker.ω (g₀, g₁) (IsSplitLevel.schrodingerOpAt (P := places) IsSplitLevel.directDatum φ) ∈
      ker.raises (p := p) g₀ g₁
        ((p : ℝ) ^ (2 * Fintype.card (NumberField.InfinitePlace (P.E s)) *
          (Fintype.card (N ⊕ Unit) * Fintype.card (L ⊕ Unit)))) := by
  obtain ⟨𝔪, h_places, h_ideal⟩ : ∃ 𝔪 : Modulus (P.E s),
      𝔪.places = Set.range ((↑) : places → FinPlace (P.E s)) ∧
      (univ.inf fun w : places ↦ w.1.asIdeal) ≤ 𝔪.ideal :=
    exists_modulus_places_eq (by simp [star_notMem])
  have h_mod : IsDirectDatumModulus (p := p) places 𝔪 δ :=
    ⟨by simpa using h_places, h_ideal (by simpa using natCast_level_mem),
      h_ideal (by simpa using hδ_places)⟩
  have h_norm : (absNorm (span {(p : 𝓞 (P.E s))}) : ℝ) ^
      Fintype.card ((N ⊕ Unit) × (L ⊕ Unit)) =
      (p : ℝ) ^ (2 * Fintype.card (NumberField.InfinitePlace (P.E s)) *
        (Fintype.card (N ⊕ Unit) * Fintype.card (L ⊕ Unit))) := by
    rw [absNorm_span_natCast, RingOfIntegers.rank, finrank_eq_two_mul_card_infinitePlace,
      Fintype.card_prod, Nat.cast_pow, ← pow_mul, ← rpow_natCast]
  dsimp only
  rw [← h_norm]
  exact schrodingerOpAt_directDatum_mem_raises_at_basis ha hb hκ places 𝔪 δ h_mod hδ hc x g₀ g₁

end ThetaLift

end
