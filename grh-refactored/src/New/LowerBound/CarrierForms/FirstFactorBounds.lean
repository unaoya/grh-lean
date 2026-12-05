module

public import New.LowerBound.CarrierForms.FirstFactorKernelBounds
public import New.LowerBound.ComparisonGeometry.LineCoordinateIntegrality

/-!
# The common scale for the first-factor series

Express the conjugated series as a double class sum of products of three definite theta
kernels. Their respective scales and the determinant denominator give an integral and small
Weyl vector.
-/

open New Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section

open _root_.Exchange (CarrierIndex FirstFactorIndex AddedIndex)

open _root_.Exchange (firstFactorChar firstFactorCharExp)

noncomputable section

open NumberField Matrix Sum MvPolynomial ComplexConjugate Fintype in
/-- Conjugate the kernel on the negative source and expand the carrier coefficient.
After multiplying by the three scales, the result is a double class sum of products
of the three definite kernels at the chosen polynomials. -/
lemma Exchange.leftSideSeries_star_smul_eq
    {E n ι : Type} [Field E] [CMType E] [WeilData E] [Fintype n] [DecidableEq n]
    (m j : ℕ) :
    let c := thetaNegSourcePhase (stdSpace E (Fin j)) (stdSpace E (FirstFactorIndex n m j))
    ‖c‖ = 1 ∧
    ∀ (g : ℕ) (c₀ c₁ c₂ : ℂ) (H : ℤ)
      (modulus chosen : Modulus E) (reduce : modulus.ResidueRing →+* chosen.ResidueRing)
      (ν χ : AutChar E) (u : Matrix (CarrierIndex m) (FirstFactorIndex n m j) chosen.ResidueRing)
      (rowRep : Gf E (FlatIndex m))
      (ζ : ι → MvPolynomial (InfinitePlace E × FirstFactorIndex n m j × AddedIndex m j) ℂ)
      (h : Gf E (FirstFactorIndex n m j)),
      let Ψ : Matrix (FirstFactorIndex n m j) (Fin j) modulus.ResidueRing → ℂ := fun x ↦
        (conj ∘ Pi.single (inclMatrix modulus.ResidueRing (inl ∘ inr ∘ inl)) 1)
          (modulus.normNegOne • x)
      let b' : AutChar E := ν⁻¹ * WeilData.upsilonU1 ^ Nat.card (FirstFactorIndex n m j)
      let k₀ (v : Gf E (Fin m)) (w : Gf E (CarrierIndex m)) : ℂ :=
        c₀ * modKernelStdSpace (stdSpace E (Fin m)) χ 1 (New.Rows.unitModulus E) 1 1 (1, v) w
      let k₁ : ℂ := c₁ * modKernelStdSpace (stdSpace E (Fin j)) 1 b' modulus Ψ 1 (1, 1) h
      star ((g * g * c₂ * H * c₀ * conj c₁ * c : ℂ) •
          Exchange.leftSideSeries m j modulus chosen reduce ν χ u rowRep ζ h) =
        (g ^ 2 : ℂ) •
          stdClassSum (stdLevel E (CarrierIndex m)) fun w : Gf E (CarrierIndex m) ↦
            stdClassSum (stdLevel E (Fin m)) fun v : Gf E (Fin m) ↦
              star ((k₀ v w * conj k₁) • c₂ •
                modKernelBilin (stdSpace E (AddedIndex m j)) (stdSpace E (FirstFactorIndex n m j))
                  ν ν modulus (1, U.blockSumOne (1, U.blockSumOne (rowRep, w))) (1, h)
                  (Exchange.addedDatum m j modulus chosen reduce u) ∘ (H • ζ)) := by
  intro c
  obtain ⟨hc, h_neg⟩ :=
    conj_modKernel_eq_mul_modKernel_neg (stdSpace E (Fin j)) (stdSpace E (FirstFactorIndex n m j))
  refine ⟨hc, fun g c₀ c₁ c₂ H modulus chosen reduce ν χ u rowRep ζ h ↦ ?_⟩
  intro Ψ b' k₀ k₁
  ext l
  have h_char : b'⁻¹ * WeilData.upsilonU1 ^ card (FirstFactorIndex n m j) = ν := by
    rw [← Nat.card_eq_fintype_card, mul_inv, inv_inv, inv_mul_cancel_right]
  have h_first : conj k₁ = conj c₁ * c *
      modKernelStdSpace (stdSpace E (Fin j)).neg (WeilData.upsilonU1 ^ j) ν modulus
        (Pi.single (inclMatrix modulus.ResidueRing (inl ∘ inr ∘ inl)) 1) 1 1 h := by
    rw [map_mul, h_neg, h_char, mul_assoc]
    simp [c, Ψ, Prod.mk_one_one]
  let θ (w : Gf E (CarrierIndex m)) : ℂ :=
    modKernelStdSpace (stdSpace E (AddedIndex m j)) ν ν modulus
      (Exchange.addedDatum m j modulus chosen reduce u) (ζ l)
      (1, U.blockSumOne (1, U.blockSumOne (rowRep, w))) h
  let series := Exchange.leftSideSeries m j modulus chosen reduce ν χ u rowRep ζ h l
  have h_series : c₂ * H * c₀ * conj c₁ * c * series =
      stdClassSum (stdLevel E (CarrierIndex m)) fun w : Gf E (CarrierIndex m) ↦
        stdClassSum (stdLevel E (Fin m)) fun v : Gf E (Fin m) ↦
          k₀ v w * conj k₁ * (c₂ * (H * θ w)) := by
    simp only [series, Exchange.leftSideSeries, New.Rows.carrierCoeff, classSum_mul, mul_classSum,
      h_first, k₀, θ]
    ac_rfl
  have h_coord {L : Type} [Fintype L] [DecidableEq L] (F : Gf E L → ι → ℂ) :
      stdClassSum (stdLevel E L) F l = stdClassSum (stdLevel E L) fun x ↦ F x l :=
    map_classSum (Pi.evalAddMonoidHom (fun _ ↦ ℂ) l) F
  have h_scalar : g * g * c₂ * H * c₀ * conj c₁ * c * series =
      g ^ 2 * (c₂ * H * c₀ * conj c₁ * c * series) := by ring
  rw [Pi.star_apply, Pi.smul_apply, smul_eq_mul, h_scalar, h_series]
  simp [h_coord, map_classSum, θ, ← Int.cast_smul_eq_zsmul ℂ H]

open NumberField Matrix Sum MvPolynomial ComplexConjugate Fintype New.Rows in
/-- The two normalized constant kernels preserve the integral Weyl gauge of
the third kernel. The group multiple then clears the stabilizers in both sums. -/
lemma Exchange.weylGauge_star_smul_leftSideSeries_le_one
    {P : Parameters} {s δ : ℕ} {n : Type} [Fintype n] [DecidableEq n]
    (m j g : ℕ) {c₀ c₁ : ℂ} (c₂ : ℂ) (H : ℤ)
    (K₀ : IsModKernelScale (Fin m) (CarrierIndex m) P s δ 0 c₀)
    (K₁ : IsModKernelScale (Fin j) (FirstFactorIndex n m j) P s δ 0 c₁)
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
    let c := thetaNegSourcePhase (stdSpace (P.E s) (Fin j)) (stdSpace (P.E s) (FirstFactorIndex n m j))
    weylGauge κ 0 h (star ((g * g * c₂ * H * c₀ * conj c₁ * c : ℂ) •
      Exchange.leftSideSeries m j modulus chosen reduce ν χ u rowRep ζ h)) ≤ 1 := by
  intro c
  rw [(Exchange.leftSideSeries_star_smul_eq m j).2 g c₀ c₁ c₂ H
    modulus chosen reduce ν χ u rowRep ζ h]
  refine AutomorphicForm.Rows.weylGauge_sq_smul_stdClassSum_stdClassSum_le_one h h_carrier h_source ?_
  intro w v
  let ι : ℂ →+* ℂ_[p] := ιₚ.comp conj
  have h_first : ‖ι (c₀ * modKernelStdSpace (stdSpace (P.E s) (Fin m)) χ 1
      (New.Rows.unitModulus (P.E s)) 1 1 (1, v) w)‖ ≤ 1 := by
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

open NumberField Matrix Sum MvPolynomial ComplexConjugate Fintype New.Rows in
/-- Bound the two constant kernels at the conjugation of a class-sum term,
and apply the remaining kernel bound and the numerical cost of the two sums. -/
lemma Exchange.weylNormSq_star_smul_leftSideSeries_le
    {P : Parameters} {s δ : ℕ} {n : Type} [Fintype n] [DecidableEq n]
    (m j g : ℕ) {c₀ c₁ : ℂ} (c₂ : ℂ) (H : ℤ)
    (K₀ : IsModKernelScale (Fin m) (CarrierIndex m) P s δ 0 c₀)
    (K₁ : IsModKernelScale (Fin j) (FirstFactorIndex n m j) P s δ 0 c₁)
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
    {ρ X₀ X₁ B C : ℝ} (h_radius : IsKernelPolydiscRadius P s δ 0 ρ)
    (h₀ : modKernelConjugateBound (Fin m) (CarrierIndex m) P s δ 0
      (New.Rows.unitModulus (P.E s)) ≤ Real.exp X₀)
    (h₁ : modKernelConjugateBound (Fin j) (FirstFactorIndex n m j) P s δ 0 modulus ≤ Real.exp X₁)
    (h_size : ‖φ (g ^ 2 : ℂ)‖ ^ 2 * (Nat.card (StdClasses (stdLevel (P.E s) (CarrierIndex m))) *
      (Nat.card (StdClasses (stdLevel (P.E s) (Fin m))) * B)) ^ 2 ≤ C)
    (h_third : ∀ (w : Gf (P.E s) (CarrierIndex m)) (a : ℂ),
      ‖(starRingAut.trans φ) a‖ ≤ Real.exp X₀ * Real.exp X₁ →
      √(weylNormSq ((starRingAut.trans φ) ∘ (a • c₂ •
        modKernelBilin (stdSpace (P.E s) (AddedIndex m j)) (stdSpace (P.E s) (FirstFactorIndex n m j))
          ν ν modulus (1, U.blockSumOne (1, U.blockSumOne (rowRep, w))) (1, h)
          (Exchange.addedDatum m j modulus chosen reduce u)) ∘ (H • ζ))) ≤ B) :
    let c := thetaNegSourcePhase (stdSpace (P.E s) (Fin j)) (stdSpace (P.E s) (FirstFactorIndex n m j))
    weylNormSq (φ ∘ star ((g * g * c₂ * H * c₀ * conj c₁ * c : ℂ) •
      Exchange.leftSideSeries m j modulus chosen reduce ν χ u rowRep ζ h)) ≤ C := by
  intro c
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
    (New.Rows.unitModulus (P.E s)) 1 1 (1, v) w
  let k₁ : ℂ := c₁ * modKernelStdSpace (stdSpace (P.E s) (Fin j)) 1 b' modulus Ψ 1 (1, 1) h
  have h_Ψ (σ' : ℂ ≃+* ℂ) (x) : ‖σ' (Ψ x)‖ ≤ 1 := by
    simp [Ψ, apply_ite, ite_apply, Pi.single_apply]
  have h_first : ‖σ k₀‖ ≤ Real.exp X₀ := by
    simpa [k₀] using K₀.norm_map_le (𝔪 := New.Rows.unitModulus (P.E s))
      h_radius h₀ hχ .one (Ψ := 1) (A := 1) (B := 1)
      (by simp) (isHomogeneous_one _ _) σ (by simp) v w
  have h_second : ‖σ (conj k₁)‖ ≤ Real.exp X₁ := by
    simpa [k₁, b'] using K₁.norm_map_le h_radius h₁ .one hb (Ψ := Ψ)
      (A := 1) (B := 1) (by simpa using h_Ψ) (isHomogeneous_one _ _) (starRingAut.trans σ) (by simp) 1 h
  exact h_third w (k₀ * conj k₁)
    (by simpa only [map_mul] using norm_mul_le_of_le h_first h_second)

open New.Rows ComplexConjugate in
/-- The three definite kernels share a cleared denominator, and the resulting first-factor scale is nonzero. -/
lemma Exchange.leftSideSeriesScale_modKernelScales
    {n : Type} [Fintype n] [DecidableEq n]
    (P : Parameters) (s m j d : ℕ) {δ g : ℕ} {H : ℤ}
    (hδ : δ ≠ 0) (h_g : g ≠ 0) (h_H : H ≠ 0) :
    let c₀ := modKernelScaleAt P s δ 0 (Fin m) (CarrierIndex m)
    let c₁ := modKernelScaleAt P s δ 0 (Fin j) (FirstFactorIndex n m j)
    let c₂ := modKernelScaleAt P s δ d (AddedIndex m j) (FirstFactorIndex n m j)
    let phase := thetaNegSourcePhase (stdSpace (P.E s) (Fin j)) (stdSpace (P.E s) (FirstFactorIndex n m j))
    (g * g * c₂ * H * c₀ * conj c₁ * phase : ℂ) ≠ 0 ∧
      IsModKernelScale (Fin m) (CarrierIndex m) P s δ 0 c₀ ∧
      IsModKernelScale (Fin j) (FirstFactorIndex n m j) P s δ 0 c₁ ∧
      IsModKernelScale (AddedIndex m j) (FirstFactorIndex n m j) P s δ d c₂ := by
  obtain ⟨hc₀, K₀⟩ := modKernelScale_spec (Fin m) (CarrierIndex m) P s δ 0 hδ
  obtain ⟨hc₁, K₁⟩ := modKernelScale_spec (Fin j) (FirstFactorIndex n m j) P s δ 0 hδ
  obtain ⟨hc₂, K₂⟩ := modKernelScale_spec (AddedIndex m j) (FirstFactorIndex n m j) P s δ d hδ
  have h_phase := (conj_modKernel_eq_mul_modKernel_neg
    (stdSpace (P.E s) (Fin j)) (stdSpace (P.E s) (FirstFactorIndex n m j))).1
  refine ⟨?_, K₀, K₁, K₂⟩
  simp [hc₀, hc₁, hc₂, h_g, h_H, ← norm_pos_iff, h_phase]

open NumberField Matrix MvPolynomial Finset ComplexConjugate Fintype New.Rows in
/-- The common scale makes the first-factor series integral at allowed primes
and bounds its conjugates under the archimedean size conditions. -/
lemma Exchange.leftSideSeriesScale_spec_of_integral_coordinates
    {P : Parameters} {s δ d : ℕ} {n : Type} [Fintype n] [DecidableEq n]
    {m j k t halfGap width count : ℕ} (g : ℕ) (H : ℤ)
    (modulus chosen : Modulus (P.E s)) (reduce : modulus.ResidueRing →+* chosen.ResidueRing)
    (ν χ : AutChar (P.E s))
    (weight : InfinitePlace (P.E s) → ℕ) (κ : InfinitePlace (P.E s) → ℕ → ℕ)
    (rows : InfinitePlace (P.E s) → Fin (halfGap - (t + 1) / 2) → Fin (2 * m) → Exchange.FlatIndex m)
    (order : Fin (2 * m) ⊕ FirstFactorIndex n m j ≃ Fin (positiveRankAt k j) ⊕ AddedIndex m j)
    (u : Matrix (CarrierIndex m) (FirstFactorIndex n m j) chosen.ResidueRing)
    (x : Gf (P.E s) (Exchange.FlatIndex m)) (Y : Matrix (Exchange.FlatIndex m) (Exchange.FlatIndex m) (P.E s))
    (h : Gf (P.E s) (FirstFactorIndex n m j))
    (allowed : ℕ → Prop) (atTrivial : Prop) (B : ℝ)
    {q : ℕ} {ρ C X₀ X₁ X₂ : ℝ}
    (hδ : δ ≠ 0) (hg : g ≠ 0) (hH : H ≠ 0)
    (h_allowed : ∀ p, allowed p → p.Coprime q)
    (h_modulus : ↑(q * δ) ∈ modulus.ideal)
    (h_carrier : ∀ w : Gf (P.E s) (CarrierIndex m),
      Nat.card (classAut stdRatPoints (stdLevel (P.E s) (CarrierIndex m)) w) ∣ g)
    (h_source : ∀ v : Gf (P.E s) (Fin m),
      Nat.card (classAut stdRatPoints (stdLevel (P.E s) (Fin m)) v) ∣ g)
    (h_basis : IsIntMatrix (Ô (P.E s))
      (((x⁻¹ : Gf (P.E s) (Exchange.FlatIndex m)) :
        Matrix (Exchange.FlatIndex m) (Exchange.FlatIndex m) (𝔸f (P.E s))) *
        Yᵀ.map (algebraMap (P.E s) (𝔸f (P.E s)))))
    {ψχ ψν : (w : FinPlace (P.E s)) → MulChar (ResField w) ℂ}
    (hχ : χ.HasWeight 0 ψχ)
    (hk : 0 < k) (hj : 0 < j) (ht : Odd t) (h_step : j ≤ 2 * m)
    (h_rank : positiveRankAt k j < card (FirstFactorIndex n m j))
    (hρ : 1 ≤ ρ) (hC : 1 ≤ C)
    (h_entries : (card (Fin (2 * m) ⊕ FirstFactorIndex n m j) : ℝ) * ρ ^ 2 ≤ C)
    (h_width : j + card (AddedIndex m j) ≤ width)
    (h_short : atTrivial → ∀ (σ : ℂ ≃+* ℂ) (τ : InfinitePlace (P.E s)) a b,
      ‖σ (Φ τ (Y a b))‖ ≤ ρ)
    (h_radius₀ : atTrivial → IsKernelPolydiscRadius P s δ 0 ρ)
    (h_radius₂ : atTrivial → IsKernelPolydiscRadius P s δ d ρ)
    (h₀ : atTrivial → modKernelConjugateBound (Fin m) (CarrierIndex m) P s δ 0
      (New.Rows.unitModulus (P.E s)) ≤ Real.exp X₀)
    (h₁ : atTrivial → modKernelConjugateBound (Fin j) (FirstFactorIndex n m j) P s δ 0 modulus ≤ Real.exp X₁)
    (h₂ : atTrivial → modKernelConjugateBound (AddedIndex m j) (FirstFactorIndex n m j) P s δ d modulus ≤ Real.exp X₂) :
    let r := positiveRankAt k j
    let extra := halfGap - (t + 1) / 2
    let cols (τ : InfinitePlace (P.E s)) (a : ℕ) :=
      (targetParameterAt k (weight τ) halfGap (a - 1) -
        (targetParameterAt k (weight τ) halfGap a ⊔ ((t : ℤ) / 2 - liftWeightAt (weight τ) halfGap j)) - 1).toNat
    let ζ (Y₀ : Matrix (Exchange.FlatIndex m) (Exchange.FlatIndex m) (P.E s)) :=
      Exchange.stackedDetProdCoords κ order (Exchange.constantRows m j r κ rows Y₀)
    let C₀ := √((H : ℝ) ^ 2 * C ^ (width * count))
    let C₁ := (Real.exp X₀ * Real.exp X₁) * (Real.exp X₂ * card (GL (CarrierIndex m) chosen.ResidueRing) * C₀)
    (h_cols : κ = cols) →
    (hν : ν.HasWeight (fun τ ↦ -(card (Exchange.DetIndex (fun a : Fin r ↦ κ τ a) extra) : ℤ)) ψν) →
    (h_count : ∑ τ, card (Exchange.DetIndex (fun a : Fin r ↦ κ τ a) extra) ≤ count) →
    (h_degree : d = ∑ τ, ∑ a ∈ Finset.range (Fintype.card (FirstFactorIndex n m j)),
      (Fintype.card (FirstFactorIndex n m j) - a) * κ τ a) →
    (h_hook : H = hookNumber (fun τ a ↦ κ τ (Fintype.card (FirstFactorIndex n m j) - a))
      (fun _ ↦ Fintype.card (FirstFactorIndex n m j))) →
    (h_size : atTrivial → ∀ φ : ℂ ≃+* ℂ,
      ‖φ (g ^ 2 : ℂ)‖ ^ 2 * (Nat.card (StdClasses (stdLevel (P.E s) (CarrierIndex m))) *
        (Nat.card (StdClasses (stdLevel (P.E s) (Fin m))) * C₁)) ^ 2 ≤ B) →
    let c₀ := modKernelScaleAt P s δ 0 (Fin m) (CarrierIndex m)
    let c₁ := modKernelScaleAt P s δ 0 (Fin j) (FirstFactorIndex n m j)
    let c₂ := modKernelScaleAt P s δ d (AddedIndex m j) (FirstFactorIndex n m j)
    let phase := thetaNegSourcePhase (stdSpace (P.E s) (Fin j)) (stdSpace (P.E s) (FirstFactorIndex n m j))
    let scale := (g * g * c₂ * H * c₀ * conj c₁ * phase : ℂ)
    let y := star (scale • Exchange.leftSideSeries m j modulus chosen reduce ν χ u x (ζ Y) h)
    scale ≠ 0 ∧
      (∀ (p : ℕ) [Fact p.Prime] [PadicPlace p], allowed p → weylGauge κ 0 h y ≤ 1) ∧
      (atTrivial → ∀ φ : ℂ ≃+* ℂ, weylNormSq (φ ∘ y) ≤ B) := by
  intro r extra cols ζ C₀ C₁ h_cols hν h_count h_degree h_hook h_size c₀ c₁ c₂ phase scale y
  subst κ
  have h_homogeneous (Y₀) (l) : ((H • ζ Y₀) l).IsHomogeneous d := by
    rw [h_degree]
    exact Exchange.stackedDetProdCoords_zsmul_isHomogeneous cols order
      (Exchange.constantRows m j r cols rows Y₀)
      (fun τ ↦ Exchange.card_detIndex_eq_sum_of_targetParameter (weight := weight τ)
        (gap := halfGap) hk hj ht h_rank) H l
  have h_coeff (Y₀ : Matrix (Exchange.FlatIndex m) (Exchange.FlatIndex m) (P.E s))
      (A : Subring ℂ) (hA : ∀ (τ : InfinitePlace (P.E s)) a b, Φ τ (Y₀ a b) ∈ A) (l) :
      (H • ζ Y₀) l ∈ (MvPolynomial.map A.subtype).range := by
    rw [h_hook]
    exact Exchange.hookNumber_zsmul_stackedDetProdCoords_mem_range_of_targetParameter
      weight rows Y₀ order hk hj ht h_step h_rank A hA l
  obtain ⟨h_scale, K₀, K₁, K₂⟩ :=
    Exchange.leftSideSeriesScale_modKernelScales (n := n) P s m j d (δ := δ) (g := g) (H := H) hδ hg hH
  have hb := hν.inv.mul_upsilonU1_pow (Nat.card (FirstFactorIndex n m j))
  refine ⟨h_scale, fun p _ _ hp ↦ ?_, fun ht₀ φ ↦ ?_⟩
  · have hpq := h_allowed p hp
    refine Exchange.weylGauge_star_smul_leftSideSeries_le_one m j g c₂ H K₀ K₁
      modulus chosen reduce ν χ hχ hb u x (ζ Y) h hpq h_modulus h_carrier h_source fun w ↦ ?_
    refine ThetaLift.Rows.weylGauge_modKernelBilin_stackedDetProdCoords_le_one_of_integral_basis
      order rows Y x w h_basis hν (Exchange.addedDatum m j modulus chosen reduce u) c₂ H
      (fun g' hg' h' hh' Y₀ hY l ↦ ?_) h
    let : PadicPlace p := ⟨ιₚ.comp conj⟩
    exact K₂.norm_le_one hν hν h_modulus (fun a ↦
      Exchange.addedDatum_mem_integralAway m j modulus chosen reduce u a q)
      (h_homogeneous Y₀ l) hpq hg' hh' (h_coeff Y₀ embValRing.toSubring hY l)
  · let σ : ℂ ≃+* ℂ := starRingAut.trans φ
    refine Exchange.weylNormSq_star_smul_leftSideSeries_le m j g c₂ H K₀ K₁
      modulus chosen reduce ν χ hχ hb u x (ζ Y) h φ
      (h_radius₀ ht₀) (h₀ ht₀) (h₁ ht₀) (h_size ht₀ φ) fun w a ha ↦ ?_
    refine K₂.sqrt_weylNormSq_comp_modKernelBilin_le (B := C₀)
      (h_radius₂ ht₀) (h₂ ht₀) hν hν
      (Exchange.norm_map_addedDatum_le m j modulus chosen reduce u)
      σ _ (h_homogeneous Y) ?_ ha (U.blockSumOne (1, U.blockSumOne (x, w))) h
    intro z hz
    exact Exchange.sqrt_weylNormSq_zsmul_comp_eval_stackedDetProdCoords_le _ _ _ H σ z hC width h_count
      (Exchange.hasWeightNormSqLeIf_stackedDetProd_of_targetParameter weight rows Y order σ.toRingHom z
        ρ C hk hj ht h_step h_rank hρ hC h_entries h_width)
      ⟨h_short ht₀ σ, hz⟩

/-! ## Standard data -/

namespace New.Data

open Real Matrix Finset Rows MvPolynomial Ideal ComplexConjugate Sum Fintype NeZero RingHom

variable {P : Parameters} {D : Data P} {ϑ : (ClassField.TameChar D.E (D.M * D.N))}

/-- The left-side series is scaled by `g² c₂ H c₀ conj(c₁) c`: `g` is the common stabiliser
multiple, `c₀`, `c₁`, `c₂` are the three theta kernel scales, `H` is the determinant denominator,
and `c` is the phase for conjugating the kernel of `E^j` and `V″`. -/
noncomputable def leftSideSeriesScale (j : D.LiftIndex) : ℂ :=
  let c₀ := modKernelScaleAt P D.towerExp (D.M ^ 2) 0 (Fin D.m) (CarrierIndex D.m)
  let c₁ := modKernelScaleAt P D.towerExp (D.M ^ 2) 0 (Fin j) (FirstFactorIndex D.RowIndex D.m j)
  let c₂ := modKernelScaleAt P D.towerExp (D.M ^ 2) (stackedMinorDegree j)
    (AddedIndex D.m j) (FirstFactorIndex D.RowIndex D.m j)
  D.chosenGroupOrder * D.chosenGroupOrder * c₂ * stackedMinorDenominator j * c₀ * conj c₁ *
    thetaNegSourcePhase (stdSpace D.E (Fin j)) (stdSpace D.E (FirstFactorIndex D.RowIndex D.m j))

/-- The normalization of the first-factor series is nonzero because the three kernel scales,
the polynomial denominator, and the conjugation phase are nonzero. -/
lemma leftSideSeriesScale_ne_zero (j : D.LiftIndex) : leftSideSeriesScale j ≠ 0 := by
  exact (Exchange.leftSideSeriesScale_modKernelScales (n := D.RowIndex)
    P D.towerExp D.m j (stackedMinorDegree j) (δ := D.M ^ 2) (g := D.chosenGroupOrder)
    (H := stackedMinorDenominator j) (pow_ne_zero _ (NeZero.ne D.M))
    (NeZero.ne _) (stackedMinorDenominator_bounds j).1.ne').1

/-- The vector `conj (leftSideSeriesScale j • Υ)` has `weylGauge ≤ 1` at primes outside the twist
modulus `Q`. For the trivial twist, every conjugate has squared norm at most
`exp (D.f * D.m * D.b * D.logB ^ 2)`. The same nonzero scale works for every choice and finite
adelic point. -/
lemma leftSideSeriesScale_spec (bases : (Exchange.ShortRowBases D.m D.piM))
    (h_bases : UnitaryGroups.Space.IsShortBasisFamily (P.q₁ D.towerExp * P.d) bases) (j : D.LiftIndex) :
    leftSideSeriesScale j ≠ 0 ∧ ∀ (i : (Exchange.ChoiceIndex D.RowIndex D.m j D.reducedHalfGap D.piM (D.untwistedModulus 2))) (ϑ : (ClassField.TameChar D.E (D.M * D.N))) (h : Gf D.E (FirstFactorIndex D.RowIndex D.m j)),
      let y := (star (leftSideSeriesScale j • (Exchange.leftSideSeries (n := D.RowIndex) D.m j
           (D.twistModulus ϑ 2) (D.untwistedModulus 2)
           (New.Rows.reduceToChosenModulusSq (S := D.levelPlaces ϑ))
           (Exchange.firstFactorChar (D.liftChar ϑ j) D.t D.k j)
           (ClassField.AutChar.twistedPower D.chiM j ϑ) (Exchange.ChoiceIndex.matrix i)
           (Exchange.RowChoice.classRep (Exchange.ChoiceIndex.rowChoice i))
           (Exchange.stackedDetProdCoords (untwistedDescentPair j).colsPlus
             (Exchange.positiveColumnEquiv D.basisNumber D.m j (D.posRank j)
               (Exchange.rowRank_add_stage_eq_posRank_add_chainLength D.r D.k D.m j D.r_add_one D.k_pos))
             (Exchange.constantRows D.m j (D.posRank j) (untwistedDescentPair j).colsPlus
               (Exchange.RowChoice.rows (Exchange.ChoiceIndex.rowChoice i)) (UnitaryGroups.Space.classBasisRows bases (Prod.fst (Exchange.ChoiceIndex.rowChoice i)))))) h))
      (∀ (p : ℕ) [Fact p.Prime] [PadicPlace p], p.Coprime ϑ.normQ →
        weylGauge (untwistedDescentPair j).colsPlus 0 h y ≤ 1) ∧
      (ϑ.Q = ∅ → ∀ φ : ℂ ≃+* ℂ, weylNormSq (φ ∘ y) ≤ rexp (D.f * D.m * D.b * D.logB ^ 2)) := by
  let q : ℕ := card D.Φ * (D.natB + D.offWeight + D.gap + D.m * D.gap)
  have h_detCount :
      ∑ τ : D.Φ, card (Exchange.DetIndex
        (fun h : Fin (D.posRank j) ↦ (untwistedDescentPair j).colsPlus τ h) D.reducedHalfGap) ≤ q :=
    sum_le_card_nsmul _ _ _ fun τ _ ↦ card_detIndex_le j τ
  let n := stackedMinorDegree j
  let H := stackedMinorDenominator j
  have hn := (stackedMinorDegree_le j).trans (Nat.mul_le_mul_left _ h_detCount)
  obtain ⟨H_pos, H_le⟩ := stackedMinorDenominator_bounds j
  have hn_le_M : n ≤ D.M := hn.trans D.nat_le_of_hasLogBound
  have hδ : D.M ^ 2 ≠ 0 := pow_ne_zero _ (NeZero.ne D.M)
  refine ⟨(Exchange.leftSideSeriesScale_modKernelScales (n := D.RowIndex)
    P D.towerExp D.m j n (δ := D.M ^ 2) (g := D.chosenGroupOrder) (H := H)
    hδ (NeZero.ne _) H_pos.ne').1, ?_⟩
  intro ⟨u, i⟩ ϑ h
  let 𝔪 : Modulus D.E := D.twistModulus ϑ 2
  let Y : Matrix (Exchange.FlatIndex D.m) (Exchange.FlatIndex D.m) D.E :=
    UnitaryGroups.Space.classBasisRows bases i.1
  have hν := firstFactorChar_hasWeight ϑ j
  have h𝔪 : ↑(ϑ.normQ * D.M ^ 2) ∈ 𝔪.ideal := normQ_mul_M_pow_mem_modulus
  have h_trivial (hQ : ϑ.Q = ∅) : ↑(D.M ^ 2) ∈ 𝔪.ideal := by
    have h_level : ϑ.normQ = 1 := by simp [hQ]
    simpa only [h_level, one_mul] using h𝔪
  have h_basis : IsIntMatrix (Ô D.E)
      (((i.classRep⁻¹ : Gf D.E (Exchange.FlatIndex D.m)) :
        Matrix (Exchange.FlatIndex D.m) (Exchange.FlatIndex D.m) (𝔸f D.E)) *
        Yᵀ.map (algebraMap D.E (𝔸f D.E))) := by
    simpa [Y, UnitaryGroups.Space.classBasisRows, Exchange.RowChoice.classRep] using (h_bases i.1).1
  have h_stage := j.property.2
  have h_rank : D.posRank j < card (FirstFactorIndex D.RowIndex D.m j) := by
    rw [Exchange.card_firstFactorIndex h_stage, D.card_rowIndex]
    have hk := D.k_le_r
    unfold Data.posRank DiscreteSeries.positiveRankAt
    omega
  have h_rows : card (Fin (2 * D.m) ⊕ FirstFactorIndex D.RowIndex D.m j) =
      D.r + 11 * D.m + 1 := by
    rw [Fintype.card_sum, Fintype.card_fin, Exchange.card_firstFactorIndex h_stage, D.card_rowIndex]
    omega
  have h_width : (j : ℕ) + card (AddedIndex D.m j) ≤ 12 * D.m + 1 := by
    simp only [AddedIndex, Exchange.FlatIndex, Exchange.CarrierIndex, Fintype.card_sum, Fintype.card_fin]
    omega
  have h_entry : (card (Fin (2 * D.m) ⊕ FirstFactorIndex D.RowIndex D.m j) : ℝ) *
      ((D.M : ℝ) ^ 4) ^ 2 ≤ (D.M : ℝ) ^ 9 := by
    rw [h_rows]
    exact D.le_of_hasLogBound
  obtain ⟨hm, h_carrier, hj, h_first, h_added⟩ := card_le_gap j
  have h_radius {d : ℕ} (hd : d ≤ D.M) :
      IsKernelPolydiscRadius P D.towerExp (D.M ^ 2) d (D.M ^ 4) := by
    refine ⟨pow_pos (by exact_mod_cast NeZero.pos D.M) _, ?_⟩
    push_cast
    have hΩ : 0 < P.bigOmega D.towerExp := Parameters.bigOmega_pos
    grw [hd]
    exact D.le_of_hasLogBound
  have h_bound {L N : Type} [Fintype L] [DecidableEq L] [Fintype N] [DecidableEq N]
      {d : ℕ} {𝔪' : Modulus D.E} (hL : card L ≤ D.gap) (hN : card N ≤ D.gap)
      (hd : d ≤ D.M) (h𝔪' : ↑(D.M ^ 2) ∈ 𝔪'.ideal) :
      modKernelConjugateBound L N P D.towerExp (D.M ^ 2) d 𝔪' ≤ rexp D.x₁ :=
    M_pow_mul_card_mul_exp_le hL hN hd h𝔪' D.le_of_hasLogBound
  have h_cols : (untwistedDescentPair j).colsPlus = fun τ a ↦
      (targetParameterAt D.k (D.weight τ) D.halfGap (a - 1) -
        (targetParameterAt D.k (D.weight τ) D.halfGap a ⊔
          ((D.t : ℤ) / 2 - liftWeightAt (D.weight τ) D.halfGap j)) - 1).toNat := by
    funext τ a
    simp only [untwistedDescentPair, descentPair, Data.liftWeight, sub_eq_add_neg]
  have h_result := Exchange.leftSideSeriesScale_spec_of_integral_coordinates
    (P := P) (s := D.towerExp) (δ := D.M ^ 2) (d := n) (n := D.RowIndex)
    (k := D.k) (t := D.t) (halfGap := D.halfGap) (width := 12 * D.m + 1) (count := q)
    D.chosenGroupOrder H 𝔪 (D.untwistedModulus 2) (New.Rows.reduceToChosenModulusSq (S := D.levelPlaces ϑ))
    (firstFactorChar (D.liftChar ϑ j) D.t D.k j) (ClassField.AutChar.twistedPower D.chiM j ϑ)
    D.weight (untwistedDescentPair j).colsPlus (Exchange.RowChoice.rows i)
    (Exchange.positiveColumnEquiv D.basisNumber D.m j (D.posRank j)
      (Exchange.rowRank_add_stage_eq_posRank_add_chainLength D.r D.k D.m j D.r_add_one D.k_pos))
    u i.classRep Y h (fun p ↦ p.Coprime ϑ.normQ) (ϑ.Q = ∅)
    (rexp (D.f * D.m * D.b * D.logB ^ 2))
    (q := ϑ.normQ) (ρ := (D.M : ℝ) ^ 4) (C := (D.M : ℝ) ^ 9)
    (X₀ := D.x₁) (X₁ := D.x₁) (X₂ := D.x₁)
    hδ (NeZero.ne _) H_pos.ne' (fun _ hp ↦ hp) h𝔪
    (card_classAut_dvd_chosenGroupOrder (by simpa using D.nat_le_of_hasLogBound) le_rfl)
    (card_classAut_dvd_chosenGroupOrder (by simpa using D.nat_le_of_hasLogBound) le_rfl)
    h_basis (ψν := D.liftTamePart ϑ j) (ClassField.AutChar.twistedPower_hasWeight D.chiM_hasWeight j ϑ)
    D.k_pos j.property.1 D.t_odd (by omega) h_rank
    (by simp [one_le_pow₀, NeZero.one_le]) D.le_of_hasLogBound h_entry h_width
    (fun _ σ τ a b ↦ ((h_bases i.1).2 (.comp σ (Φ τ)) b a).trans
      (by simpa [Y, UnitaryGroups.Space.classBasisRows] using D.le_of_hasLogBound))
    (fun _ ↦ h_radius (Nat.zero_le _)) (fun _ ↦ h_radius hn_le_M)
    (fun _ ↦ h_bound hm h_carrier (Nat.zero_le _) Submodule.mem_top)
    (fun hQ ↦ h_bound hj h_first (Nat.zero_le _) (h_trivial hQ))
    (fun hQ ↦ h_bound h_added h_first hn_le_M (h_trivial hQ))
  dsimp only at h_result
  refine (h_result h_cols
    (by simpa only [← sub_eq_add_neg, firstFactorChar_weight_eq_neg_card_detIndex,
      Data.reducedHalfGap] using! hν)
    h_detCount rfl rfl (fun _ φ ↦ ?_)).2
  simpa only [Nat.cast_pow] using! firstFactorSize_sq_le_exp rfl hn hn_le_M H_pos H_le φ

end New.Data

end
