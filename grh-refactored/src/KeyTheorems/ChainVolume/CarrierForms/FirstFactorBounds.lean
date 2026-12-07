module

import KeyTheorems.ChainVolume.CarrierForms.FirstFactorClassSumBounds
public import KeyTheorems.ChainVolume.CarrierForms.FirstFactorKernelBounds
public import KeyTheorems.ChainVolume.CarrierForms.CarrierSeriesConjugation
public import KeyTheorems.ChainVolume.ComparisonGeometry.LineCoordinateIntegrality

/-!
# The common scale for the first-factor series

Express the conjugated series as a double class sum of products of three definite theta
kernels. Their respective scales and the determinant denominator give an integral and small
Weyl vector.
-/

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil ThetaLift

@[expose] public section

open ChainVolume

open Exchange

open Exchange

open ThetaLift.Rows Rows ThetaLift.Rows

open _root_.Exchange (CarrierIndex FirstFactorIndex AddedIndex)

open _root_.Exchange (firstFactorChar firstFactorCharExp)

noncomputable section

open ThetaLift.Rows Rows ComplexConjugate in
/-- The scale for three definite kernels, including the hook denominator and the sign phase. -/
noncomputable def Exchange.leftSideSeriesScaleAt
    {n : Type} [Fintype n] [DecidableEq n]
    (P : Parameters) (s m j d δ g : ℕ) (H : ℤ) : ℂ :=
  let c₀ := ThetaLift.Rows.modKernelScaleAt P s δ 0 (Fin m) (CarrierIndex m)
  let c₁ := ThetaLift.Rows.modKernelScaleAt P s δ 0 (Fin j) (FirstFactorIndex n m j)
  let c₂ := ThetaLift.Rows.modKernelScaleAt P s δ d (AddedIndex m j) (FirstFactorIndex n m j)
  g * g * c₂ * H * c₀ * conj c₁ *
    thetaNegSourcePhase (stdSpace (P.E s) (Fin j)) (stdSpace (P.E s) (FirstFactorIndex n m j))

open ThetaLift.Rows Rows ComplexConjugate in
/-- The three definite kernels share a cleared denominator, and the resulting first-factor scale is nonzero. -/
private lemma Exchange.leftSideSeriesScale_modKernelScales
    {n : Type} [Fintype n] [DecidableEq n]
    (P : Parameters) (s m j d : ℕ) {δ g : ℕ} {H : ℤ}
    (hδ : δ ≠ 0) (h_g : g ≠ 0) (h_H : H ≠ 0) :
    let c₀ := ThetaLift.Rows.modKernelScaleAt P s δ 0 (Fin m) (CarrierIndex m)
    let c₁ := ThetaLift.Rows.modKernelScaleAt P s δ 0 (Fin j) (FirstFactorIndex n m j)
    let c₂ := ThetaLift.Rows.modKernelScaleAt P s δ d (AddedIndex m j) (FirstFactorIndex n m j)
    let phase := thetaNegSourcePhase (stdSpace (P.E s) (Fin j)) (stdSpace (P.E s) (FirstFactorIndex n m j))
    (g * g * c₂ * H * c₀ * conj c₁ * phase : ℂ) ≠ 0 ∧
      ThetaLift.Rows.IsModKernelScale (Fin m) (CarrierIndex m) P s δ 0 c₀ ∧
      ThetaLift.Rows.IsModKernelScale (Fin j) (FirstFactorIndex n m j) P s δ 0 c₁ ∧
      ThetaLift.Rows.IsModKernelScale (AddedIndex m j) (FirstFactorIndex n m j) P s δ d c₂ := by
  have hc₀ := modKernelScaleAt_ne_zero (Fin m) (CarrierIndex m) P (s := s) (d := 0) hδ
  have hc₁ := modKernelScaleAt_ne_zero (Fin j) (FirstFactorIndex n m j) P (s := s) (d := 0) hδ
  have hc₂ := modKernelScaleAt_ne_zero (AddedIndex m j) (FirstFactorIndex n m j)
    P (s := s) (d := d) hδ
  have K₀ := isModKernelScale_modKernelScaleAt (Fin m) (CarrierIndex m) P s δ 0 hδ
  have K₁ := isModKernelScale_modKernelScaleAt (Fin j) (FirstFactorIndex n m j) P s δ 0 hδ
  have K₂ := isModKernelScale_modKernelScaleAt (AddedIndex m j) (FirstFactorIndex n m j) P s δ d hδ
  have h_phase := (conj_modKernel_eq_mul_modKernel_neg
    (stdSpace (P.E s) (Fin j)) (stdSpace (P.E s) (FirstFactorIndex n m j))).1
  refine ⟨?_, K₀, K₁, K₂⟩
  simp [hc₀, hc₁, hc₂, h_g, h_H, ← norm_pos_iff, h_phase]

open NumberField Matrix MvPolynomial Finset ComplexConjugate Fintype ThetaLift.Rows Rows in
/-- The common scale makes the first-factor series integral at allowed primes
and bounds its conjugates under the archimedean size conditions. -/
private lemma Exchange.leftSideSeriesScale_spec_of_integral_coordinates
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
    (h_radius₀ : atTrivial → ThetaLift.Rows.IsKernelPolydiscRadius P s δ 0 ρ)
    (h_radius₂ : atTrivial → ThetaLift.Rows.IsKernelPolydiscRadius P s δ d ρ)
    (h₀ : atTrivial → ThetaLift.Rows.modKernelConjugateBound (Fin m) (CarrierIndex m) P s δ 0
      (ThetaLift.Rows.unitModulus (P.E s)) ≤ Real.exp X₀)
    (h₁ : atTrivial → ThetaLift.Rows.modKernelConjugateBound (Fin j) (FirstFactorIndex n m j) P s δ 0 modulus ≤ Real.exp X₁)
    (h₂ : atTrivial → ThetaLift.Rows.modKernelConjugateBound (AddedIndex m j) (FirstFactorIndex n m j) P s δ d modulus ≤ Real.exp X₂) :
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
    let c₀ := ThetaLift.Rows.modKernelScaleAt P s δ 0 (Fin m) (CarrierIndex m)
    let c₁ := ThetaLift.Rows.modKernelScaleAt P s δ 0 (Fin j) (FirstFactorIndex n m j)
    let c₂ := ThetaLift.Rows.modKernelScaleAt P s δ d (AddedIndex m j) (FirstFactorIndex n m j)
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
    refine Exchange.weylGauge_star_smul_leftSideSeries_le_one_of_kernel_bounds m j g c₂ H K₀ K₁
      modulus chosen reduce ν χ hχ hb u x (ζ Y) h hpq h_modulus h_carrier h_source fun w ↦ ?_
    refine ThetaLift.Rows.weylGauge_modKernelBilin_stackedDetProdCoords_le_one_of_integral_basis
      order rows Y x w h_basis hν (Exchange.addedDatum m j modulus chosen reduce u) c₂ H
      (fun g' hg' h' hh' Y₀ hY l ↦ ?_) h
    let : PadicPlace p := ⟨ιₚ.comp conj⟩
    exact K₂.norm_le_one hν hν h_modulus (fun a ↦
      Exchange.addedDatum_mem_integralAway m j modulus chosen reduce u a q)
      (h_homogeneous Y₀ l) hpq hg' hh' (h_coeff Y₀ embValRing.toSubring hY l)
  · let σ : ℂ ≃+* ℂ := starRingAut.trans φ
    refine Exchange.weylNormSq_star_smul_leftSideSeries_le_of_kernel_bounds m j g c₂ H K₀ K₁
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

open NumberField Matrix MvPolynomial Finset ComplexConjugate Fintype ThetaLift.Rows Rows in
/-- The first-factor scale uses the cut `t / 2 - liftWeightAt (weight τ) halfGap j`
of the target parameter, with `d` and `H` the degree and hook number of the reflected columns. -/
lemma Exchange.leftSideSeriesScale_spec_of_targetParameter
    {P : Parameters} {s δ : ℕ} {n : Type} [Fintype n] [DecidableEq n]
    {m j k t halfGap width count : ℕ} (g : ℕ)
    (modulus chosen : Modulus (P.E s)) (reduce : modulus.ResidueRing →+* chosen.ResidueRing)
    (ν χ : AutChar (P.E s))
    (weight : InfinitePlace (P.E s) → ℕ)
    (rows : InfinitePlace (P.E s) → Fin (halfGap - (t + 1) / 2) → Fin (2 * m) → Exchange.FlatIndex m)
    (order : Fin (2 * m) ⊕ FirstFactorIndex n m j ≃ Fin (positiveRankAt k j) ⊕ AddedIndex m j)
    (u : Matrix (CarrierIndex m) (FirstFactorIndex n m j) chosen.ResidueRing)
    (x : Gf (P.E s) (Exchange.FlatIndex m)) (Y : Matrix (Exchange.FlatIndex m) (Exchange.FlatIndex m) (P.E s))
    (h : Gf (P.E s) (FirstFactorIndex n m j))
    (allowed : ℕ → Prop) (atTrivial : Prop) (B : ℝ)
    {q : ℕ} {ρ C X₀ X₁ X₂ : ℝ}
    (hδ : δ ≠ 0) (hg : g ≠ 0)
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
    (h_radius₀ : atTrivial → ThetaLift.Rows.IsKernelPolydiscRadius P s δ 0 ρ)
    (h₀ : atTrivial → ThetaLift.Rows.modKernelConjugateBound (Fin m) (CarrierIndex m) P s δ 0
      (ThetaLift.Rows.unitModulus (P.E s)) ≤ Real.exp X₀)
    (h₁ : atTrivial → ThetaLift.Rows.modKernelConjugateBound (Fin j) (FirstFactorIndex n m j) P s δ 0 modulus ≤ Real.exp X₁) :
    let r := positiveRankAt k j
    let extra := halfGap - (t + 1) / 2
    let κ (τ : InfinitePlace (P.E s)) :=
      SchurModule.positiveColumnCounts (targetParameterAt k (weight τ) halfGap)
        ((t : ℤ) / 2 - liftWeightAt (weight τ) halfGap j)
    let rank := card (FirstFactorIndex n m j)
    let d := SchurModule.reflectedColumnDegree κ rank
    let H := SchurModule.reflectedColumnHookNumber κ rank
    (atTrivial → ThetaLift.Rows.IsKernelPolydiscRadius P s δ d ρ) →
    (atTrivial → ThetaLift.Rows.modKernelConjugateBound (AddedIndex m j) (FirstFactorIndex n m j) P s δ d modulus ≤ Real.exp X₂) →
    let ζ (Y₀ : Matrix (Exchange.FlatIndex m) (Exchange.FlatIndex m) (P.E s)) :=
      Exchange.stackedDetProdCoords κ order (Exchange.constantRows m j r κ rows Y₀)
    let C₀ := √((H : ℝ) ^ 2 * C ^ (width * count))
    let C₁ := (Real.exp X₀ * Real.exp X₁) * (Real.exp X₂ * card (GL (CarrierIndex m) chosen.ResidueRing) * C₀)
    (hν : ν.HasWeight (fun τ ↦ -(card (Exchange.DetIndex (fun a : Fin r ↦ κ τ a) extra) : ℤ)) ψν) →
    (h_count : ∑ τ, card (Exchange.DetIndex (fun a : Fin r ↦ κ τ a) extra) ≤ count) →
    (h_size : atTrivial → ∀ φ : ℂ ≃+* ℂ,
      ‖φ (g ^ 2 : ℂ)‖ ^ 2 * (Nat.card (StdClasses (stdLevel (P.E s) (CarrierIndex m))) *
        (Nat.card (StdClasses (stdLevel (P.E s) (Fin m))) * C₁)) ^ 2 ≤ B) →
    let c₀ := ThetaLift.Rows.modKernelScaleAt P s δ 0 (Fin m) (CarrierIndex m)
    let c₁ := ThetaLift.Rows.modKernelScaleAt P s δ 0 (Fin j) (FirstFactorIndex n m j)
    let c₂ := ThetaLift.Rows.modKernelScaleAt P s δ d (AddedIndex m j) (FirstFactorIndex n m j)
    let phase := thetaNegSourcePhase (stdSpace (P.E s) (Fin j)) (stdSpace (P.E s) (FirstFactorIndex n m j))
    let scale := (g * g * c₂ * H * c₀ * conj c₁ * phase : ℂ)
    let y := star (scale • Exchange.leftSideSeries m j modulus chosen reduce ν χ u x (ζ Y) h)
    scale ≠ 0 ∧
      (∀ (p : ℕ) [Fact p.Prime] [PadicPlace p], allowed p → weylGauge κ 0 h y ≤ 1) ∧
      (atTrivial → ∀ φ : ℂ ≃+* ℂ, weylNormSq (φ ∘ y) ≤ B) := by
  intro r extra κ rank d H h_radius₂ h₂ ζ C₀ C₁ hν h_count h_size
  exact Exchange.leftSideSeriesScale_spec_of_integral_coordinates
    (P := P) (s := s) (δ := δ) (d := d) (n := n) (k := k) (t := t) (halfGap := halfGap)
    g H modulus chosen reduce ν χ weight κ rows order u x Y h allowed atTrivial B
    hδ hg (by exact SchurModule.hookNumber_ne_zero) h_allowed h_modulus h_carrier h_source h_basis
    hχ hk hj ht h_step h_rank hρ hC h_entries h_width h_short
    h_radius₀ h_radius₂ h₀ h₁ h₂ rfl hν h_count rfl rfl h_size

end
