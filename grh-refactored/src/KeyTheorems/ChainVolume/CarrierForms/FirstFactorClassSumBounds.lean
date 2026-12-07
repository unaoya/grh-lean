module

public import KeyTheorems.ChainVolume.CarrierForms.FirstFactorKernelBounds
public import KeyTheorems.ChainVolume.CarrierForms.CarrierSeriesConjugation
public import KeyTheorems.ChainVolume.ComparisonGeometry.LineCoordinateData

/-!
# Normalized class-sum estimates for the first-factor series

The two constant kernels transport the finite and archimedean estimates for
the remaining kernel to the class sum.
-/

open AutomorphicForm ClassField CyclotomicTower MatrixAlgebra NumberFields
  SchurModule ThetaLift UnitaryGroups Weil

@[expose] public section

open _root_.Exchange

noncomputable section

open NumberField Matrix Sum MvPolynomial ComplexConjugate Fintype ThetaLift.Rows Rows in
/-- The two normalized constant kernels preserve the integral Weyl gauge of
the third kernel. The group multiple then clears the stabilizers in both sums. -/
lemma Exchange.weylGauge_star_smul_leftSideSeries_le_one_of_kernel_bounds
    {P : Parameters} {s δ : ℕ} {n : Type} [Fintype n] [DecidableEq n]
    (m j g : ℕ) {c₀ c₁ : ℂ} (c₂ : ℂ) (H : ℤ)
    (K₀ : ThetaLift.Rows.IsModKernelScale (Fin m) (CarrierIndex m) P s δ 0 c₀)
    (K₁ : ThetaLift.Rows.IsModKernelScale (Fin j) (FirstFactorIndex n m j) P s δ 0 c₁)
    (modulus chosen : Modulus (P.E s)) (reduce : modulus.ResidueRing →+* chosen.ResidueRing)
    (ν χ : AutChar (P.E s)) {eb : InfinitePlace (P.E s) → ℤ}
    {ψχ ψb : (w : FinPlace (P.E s)) → MulChar (ResField w) ℂ}
    (hχ : χ.HasWeight 0 ψχ)
    (hb : (ν⁻¹ * WeilData.upsilonU1 ^ Nat.card (FirstFactorIndex n m j)).HasWeight eb ψb)
    (u : Matrix (CarrierIndex m) (FirstFactorIndex n m j) chosen.ResidueRing)
    (rowRep : Gf (P.E s) (FlatIndex m)) {κ : InfinitePlace (P.E s) → ℕ → ℕ}
    (ζ : WeylIndex (FirstFactorIndex n m j) κ →
      MvPolynomial (InfinitePlace (P.E s) × FirstFactorIndex n m j × AddedIndex m j) ℂ)
    (h : Gf (P.E s) (FirstFactorIndex n m j))
    {p q : ℕ} [Fact p.Prime] [PadicPlace p] (hp : p.Coprime q)
    (h_modulus : ↑(q * δ) ∈ modulus.ideal)
    (h_carrier : ∀ w : Gf (P.E s) (CarrierIndex m),
      Nat.card (classAut stdRatPoints (stdLevel (P.E s) (CarrierIndex m)) w) ∣ g)
    (h_source : ∀ v : Gf (P.E s) (Fin m),
      Nat.card (classAut stdRatPoints (stdLevel (P.E s) (Fin m)) v) ∣ g)
    (h_third : ∀ w : Gf (P.E s) (CarrierIndex m),
      weylGauge κ 0 h (star (c₂ •
        modKernelBilin (stdSpace (P.E s) (AddedIndex m j)) (stdSpace (P.E s) (FirstFactorIndex n m j))
          ν ν modulus (1, U.blockSumOne (1, U.blockSumOne (rowRep, w))) (1, h)
          (Exchange.addedDatum m j modulus chosen reduce u) ∘ (H • ζ))) ≤ 1) :
    weylGauge κ 0 h (star ((g * g * c₂ * H * c₀ * conj c₁ *
      thetaNegSourcePhase (stdSpace (P.E s) (Fin j)) (stdSpace (P.E s) (FirstFactorIndex n m j)) : ℂ) •
      Exchange.leftSideSeries m j modulus chosen reduce ν χ u rowRep ζ h)) ≤ 1 := by
  rw [(Exchange.leftSideSeries_star_smul_eq m j).2 g c₀ c₁ c₂ H
    modulus chosen reduce ν χ u rowRep ζ h]
  refine AutomorphicForm.Rows.weylGauge_sq_smul_stdClassSum_stdClassSum_le_one h h_carrier h_source ?_
  intro w v
  let ι : ℂ →+* ℂ_[p] := ιₚ.comp conj
  have h_first : ‖ι (c₀ * modKernelStdSpace (stdSpace (P.E s) (Fin m)) χ 1
      (ThetaLift.Rows.unitModulus (P.E s)) 1 1 (1, v) w)‖ ≤ 1 := by
    let : PadicPlace p := ⟨ι⟩
    exact K₀.norm_le_one_constant_of_weight_zero hχ .one
      (q := 1) Submodule.mem_top (by simp) p.coprime_one_right v w
  let Ψ : Matrix (FirstFactorIndex n m j) (Fin j) modulus.ResidueRing → ℂ := fun x ↦
    (conj ∘ Pi.single (inclMatrix modulus.ResidueRing (inl ∘ inr ∘ inl)) 1)
      (modulus.normNegOne • x)
  have h_Ψ (x) : Ψ x ∈ Seesaw.integralAway q := by
    simp [Ψ, apply_ite, Pi.single_apply]
  have h_second := K₁.norm_le_one_constant_of_integral_source .one hb h_modulus h_Ψ hp (one_mem _) h
  rw [star_smul, weylGauge_smul]
  refine (mul_le_of_le_one_left (norm_nonneg _) ?_).trans (h_third w)
  simpa [ι, Ψ] using (mul_le_of_le_one_left (norm_nonneg _) h_first).trans h_second

open NumberField Matrix Sum MvPolynomial ComplexConjugate Fintype ThetaLift.Rows Rows in
/-- Bound the two constant kernels at the conjugation of a class-sum term,
and apply the remaining kernel bound and the numerical cost of the two sums. -/
lemma Exchange.weylNormSq_star_smul_leftSideSeries_le_of_kernel_bounds
    {P : Parameters} {s δ : ℕ} {n : Type} [Fintype n] [DecidableEq n]
    (m j g : ℕ) {c₀ c₁ : ℂ} (c₂ : ℂ) (H : ℤ)
    (K₀ : ThetaLift.Rows.IsModKernelScale (Fin m) (CarrierIndex m) P s δ 0 c₀)
    (K₁ : ThetaLift.Rows.IsModKernelScale (Fin j) (FirstFactorIndex n m j) P s δ 0 c₁)
    (modulus chosen : Modulus (P.E s)) (reduce : modulus.ResidueRing →+* chosen.ResidueRing)
    (ν χ : AutChar (P.E s)) {eb : InfinitePlace (P.E s) → ℤ}
    {ψχ ψb : (w : FinPlace (P.E s)) → MulChar (ResField w) ℂ}
    (hχ : χ.HasWeight 0 ψχ)
    (hb : (ν⁻¹ * WeilData.upsilonU1 ^ Nat.card (FirstFactorIndex n m j)).HasWeight eb ψb)
    (u : Matrix (CarrierIndex m) (FirstFactorIndex n m j) chosen.ResidueRing)
    (rowRep : Gf (P.E s) (FlatIndex m)) {κ : InfinitePlace (P.E s) → ℕ → ℕ}
    (ζ : WeylIndex (FirstFactorIndex n m j) κ →
      MvPolynomial (InfinitePlace (P.E s) × FirstFactorIndex n m j × AddedIndex m j) ℂ)
    (h : Gf (P.E s) (FirstFactorIndex n m j)) (φ : ℂ ≃+* ℂ)
    {ρ X₀ X₁ B C : ℝ} (h_radius : ThetaLift.Rows.IsKernelPolydiscRadius P s δ 0 ρ)
    (h₀ : ThetaLift.Rows.modKernelConjugateBound (Fin m) (CarrierIndex m) P s δ 0
      (ThetaLift.Rows.unitModulus (P.E s)) ≤ Real.exp X₀)
    (h₁ : ThetaLift.Rows.modKernelConjugateBound (Fin j) (FirstFactorIndex n m j) P s δ 0 modulus ≤ Real.exp X₁)
    (h_size : ‖φ (g ^ 2 : ℂ)‖ ^ 2 * (Nat.card (StdClasses (stdLevel (P.E s) (CarrierIndex m))) *
      (Nat.card (StdClasses (stdLevel (P.E s) (Fin m))) * B)) ^ 2 ≤ C)
    (h_third : ∀ (w : Gf (P.E s) (CarrierIndex m)) (a : ℂ),
      ‖(starRingAut.trans φ) a‖ ≤ Real.exp X₀ * Real.exp X₁ →
      √(weylNormSq ((starRingAut.trans φ) ∘ (a • c₂ •
        modKernelBilin (stdSpace (P.E s) (AddedIndex m j)) (stdSpace (P.E s) (FirstFactorIndex n m j))
          ν ν modulus (1, U.blockSumOne (1, U.blockSumOne (rowRep, w))) (1, h)
          (Exchange.addedDatum m j modulus chosen reduce u)) ∘ (H • ζ))) ≤ B) :
    weylNormSq (φ ∘ star ((g * g * c₂ * H * c₀ * conj c₁ *
      thetaNegSourcePhase (stdSpace (P.E s) (Fin j)) (stdSpace (P.E s) (FirstFactorIndex n m j)) : ℂ) •
      Exchange.leftSideSeries m j modulus chosen reduce ν χ u rowRep ζ h)) ≤ C := by
  rw [(Exchange.leftSideSeries_star_smul_eq m j).2 g c₀ c₁ c₂ H
    modulus chosen reduce ν χ u rowRep ζ h]
  refine AutomorphicForm.Rows.weylNormSq_smul_stdClassSum_stdClassSum_le φ _ h_size ?_
  intro w v
  let σ : ℂ ≃+* ℂ := starRingAut.trans φ
  let Ψ : Matrix (FirstFactorIndex n m j) (Fin j) modulus.ResidueRing → ℂ := fun x ↦
    (conj ∘ Pi.single (inclMatrix modulus.ResidueRing (inl ∘ inr ∘ inl)) 1)
      (modulus.normNegOne • x)
  let b' := ν⁻¹ * WeilData.upsilonU1 ^ Nat.card (FirstFactorIndex n m j)
  let k₀ : ℂ := c₀ * modKernelStdSpace (stdSpace (P.E s) (Fin m)) χ 1
    (ThetaLift.Rows.unitModulus (P.E s)) 1 1 (1, v) w
  let k₁ : ℂ := c₁ * modKernelStdSpace (stdSpace (P.E s) (Fin j)) 1 b' modulus Ψ 1 (1, 1) h
  have h_Ψ (σ' : ℂ ≃+* ℂ) (x) : ‖σ' (Ψ x)‖ ≤ 1 := by
    simp [Ψ, apply_ite, ite_apply, Pi.single_apply]
  have h_first : ‖σ k₀‖ ≤ Real.exp X₀ := by
    simpa [k₀] using K₀.norm_map_le (𝔪 := ThetaLift.Rows.unitModulus (P.E s))
      h_radius h₀ hχ .one (Ψ := 1) (A := 1) (B := 1)
      (by simp) (isHomogeneous_one _ _) σ (by simp) v w
  have h_second : ‖σ (conj k₁)‖ ≤ Real.exp X₁ := by
    simpa [k₁, b'] using K₁.norm_map_le h_radius h₁ .one hb (Ψ := Ψ)
      (A := 1) (B := 1) (by simpa using h_Ψ) (isHomogeneous_one _ _) (starRingAut.trans σ) (by simp) 1 h
  exact h_third w (k₀ * conj k₁)
    (by simpa only [map_mul] using norm_mul_le_of_le h_first h_second)

end
