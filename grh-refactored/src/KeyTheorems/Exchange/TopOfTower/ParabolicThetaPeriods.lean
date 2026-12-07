module

public import KeyTheorems.Exchange.TopOfTower.ParabolicThetaTerms
public import KeyTheorems.Exchange.MatchedFunctions.StableSpacesStandardData
public import KeyTheorems.Exchange.TopOfTower.ParabolicThetaData
public import KeyTheorems.Exchange.TopOfTower.ParabolicPeriodWeights
public import KeyTheorems.Exchange.TopOfTower.ParabolicThetaUnfolding
public import Representations.UnitaryGroups.Adelic.HermitianIsometries.IsotropicLeviRadical
public import Representations.UnitaryGroups.Adelic.HermitianIsometries.IsotropicSplitting

/-!
# Exchange of parabolic theta periods

The finite-level cutoff determines the scale and coefficient of the exchange. The period
identity yields standard exchange data on a self-dual Gram and an equality of squared norms.
-/

open Analysis ClassField MatrixAlgebra NumberFields UnitaryGroups Weil DiscreteSeries

@[expose] public section

namespace Exchange
open Analysis.Exchange DiscreteSeries.Exchange MatrixAlgebra.Exchange NumberFields.Exchange UnitaryGroups.Exchange Weil.Exchange

open Matrix WeilData MeasureTheory SemilocalField Fintype Space Splitting RingHom

variable {E : Type} [Field E] [CMType E] [WeilData E] {n a b m : Type} [Fintype n]
  [DecidableEq n] [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] [Fintype m]
  [DecidableEq m] {s : n → ℤˣ} {t : a → ℤˣ} {t' : b → ℤˣ} {r : m → ℤˣ} (X : Space E m r)
  {W₁ : Space E n s} {W : Space E a t} (D : X.Splitting W₁ b) (D₁ : W₁.Splitting W Unit)
  [IsBaseAdapted D] (V : Space E a t) (V' : Space E b t') {μ : NumberField.InfinitePlace E → ℤ}
  (𝔠 : SplitTameChar E μ)

/-- The integral of the real period weight cut off by the finite level orbit,
on the left quotient by the block diagonal group `U(V') × U(W₁)`. -/
noncomputable def periodUnfoldingFactor (ρ : GInf E (t' ⊕ᵥ s) → ℝ) : ℂ :=
  ∫ g : G E (t' ⊕ᵥ s), finiteLevelPeriodWeight ρ g ∂cosetMeasure volume (volume.prod volume) G.sum

variable {X} in
/-- The complex exchange coefficient `R * (κ₀ * ε * ν^E(d₀) * I₀)` for period `I₀`.
Here `R` is the unfolding factor of the cutoff weight, `κ₀` the vacuum factor, `ε` the frame's
row datum scalar, and `ν^E(d₀)` the base-change character on the scaled partner determinant.

The factor `R` is the integral of the cutoff weight for the left coset measure of
`U(V') × U(W₁)`. The exchange equality also holds when this integral is zero. -/
noncomputable def periodExchangeCoefficient (D : X.Splitting W₁ b) [IsBaseAdapted D]
    (V' : Space E b t') (𝔠 : SplitTameChar E μ) (σ' : b ⊕ b ⊕ n ≃ m)
    (ρ : GInf E (t' ⊕ᵥ s) → ℝ) (I₀ : ℂ) : ℂ :=
  periodUnfoldingFactor ρ *
    (periodVacuumFactor D V' * (adaptedFrame 𝔠.readsAt D).basisDetCharacterValue 𝔠.semilocalChar σ' *
      𝔠.character.baseChange.val (scaledPartnerDeterminant V') * I₀)

variable {X} in
/-- The exchange coefficient is `R * (κ₀ * ε * ν^E(d₀) * I₀)`, with the cutoff integral `R`,
vacuum factor `κ₀`, row datum scalar `ε`, and base-change character evaluated at `d₀`. -/
lemma periodExchangeCoefficient_eq (σ' : b ⊕ b ⊕ n ≃ m) (ρ : GInf E (t' ⊕ᵥ s) → ℝ) (I₀ : ℂ) :
    periodExchangeCoefficient D V' 𝔠 σ' ρ I₀ =
      periodUnfoldingFactor ρ *
        (periodVacuumFactor D V' * (adaptedFrame 𝔠.readsAt D).basisDetCharacterValue 𝔠.semilocalChar σ' *
          𝔠.character.baseChange.val (scaledPartnerDeterminant V') * I₀) := rfl

variable {X} in
/-- The scale `‖R * κ₀‖` relating the norm of the exchange coefficient to the norm of the period. -/
noncomputable def periodExchangeScale (D : X.Splitting W₁ b) [IsBaseAdapted D]
    (V' : Space E b t') (ρ : GInf E (t' ⊕ᵥ s) → ℝ) : ℝ :=
  ‖periodUnfoldingFactor ρ *
    periodVacuumFactor D V'‖

variable {X} in
/-- The scale is `‖R * κ₀‖`, where `R` is the cutoff integral and `κ₀` is the vacuum factor. -/
lemma periodExchangeScale_eq (ρ : GInf E (t' ⊕ᵥ s) → ℝ) :
    periodExchangeScale D V' ρ =
      ‖periodUnfoldingFactor ρ *
        periodVacuumFactor D V'‖ := rfl

variable {X} in
/-- The norm of the exchange coefficient is `‖R * κ₀‖ * ‖I₀‖`.
The row datum scalar and the base-change character both have norm one. -/
lemma norm_periodExchangeCoefficient (σ' : b ⊕ b ⊕ n ≃ m)
    (ρ : GInf E (t' ⊕ᵥ s) → ℝ) (I₀ : ℂ) :
    ‖periodExchangeCoefficient D V' 𝔠 σ' ρ I₀‖ = periodExchangeScale D V' ρ * ‖I₀‖ := by
  have hε : ‖(adaptedFrame 𝔠.readsAt D).basisDetCharacterValue 𝔠.semilocalChar σ'‖ = 1 :=
    ((adaptedFrame 𝔠.readsAt D).basisDetCharacterValue_spec (χ := 𝔠.semilocalChar) σ').1
  simp [periodExchangeCoefficient_eq, periodExchangeScale_eq, hε, mul_assoc, Circle.norm_coe]

variable {X} in
/-- The scale `‖R * κ₀‖` is positive for a nonnegative real weight nonzero near the identity
whose finite level cutoff is integrable and invariant under left multiplication by
`U(V') × U(W₁)`. -/
lemma periodExchangeScale_pos {ρ : GInf E (t' ⊕ᵥ s) → ℝ} (hρ₀ : 0 ≤ ρ)
    (hρ_ne_near_one : ∀ᶠ h : GInf E (t' ⊕ᵥ s) in nhds 1, ρ h ≠ 0)
    (hρ_int : Integrable (finiteLevelPeriodWeight ρ)
      (cosetMeasure volume (volume.prod volume) G.sum))
    (hρ_inv : ∀ a : G E t' × G E s, ∀ g,
      finiteLevelPeriodWeight ρ (G.sum a * g) = finiteLevelPeriodWeight ρ g) :
    0 < periodExchangeScale D V' ρ := by
  rw [periodExchangeScale_eq, norm_pos_iff]
  refine mul_ne_zero ?_ (by simp [periodVacuumFactor_eq])
  intro h_zero
  exact mem_closure_iff_frequently.1 (dense_re_eq_zero_of_integral_cosetMeasure_eq_zero volume
    (volume.prod volume) G.isClosedEmbedding_sum (finiteLevelPeriodWeight_re_nonneg hρ₀)
    hρ_inv hρ_int h_zero (1 : G E (t' ⊕ᵥ s)))
      (finiteLevelPeriodWeight_re_ne_near_one hρ_ne_near_one)

/-- At the standard Gram matrix and a self-dual finite lattice, both coefficients
are unfolded at their standard column representatives. -/
private lemma centreCoeff_eq_mul_at_selfDualGram {σ' : b ⊕ b ⊕ n ≃ m}
    {v : PairFock E r (t' ⊕ᵥ s)}
    {v' : PairFock E r t'} (hn : 2 ∣ card n) {ρ : GInf E (t' ⊕ᵥ s) → ℝ}
    (hv : IsSchwartzVector v)
    (hv' : IsSchwartzVector v')
    {I₀ : ℂ} (h_period : IsPeriodIdentity X D V' 𝔠 v v' ρ I₀)
    (c : Matrix n b (𝔸 E)) (z : Matrix b b (𝔸 E)) (q : GL b (𝔸 E)) (g : G E s)
    (Y : GL b (𝔸 E)) {k : GL b (𝔸f E)} (hk : k ∈ intGL b (Ô E))
    (hq : scaleIdele E • V'.x * Y = q)
    (hY : Y.map (RingHom.snd (NumberField.InfinitePlace E → ℂ) (𝔸f E)) * k ∈ U 1) :
    D.centreCoeff ((j : E) • V'.J)
        (ramifiedThetaIntegral X (V'.sum W₁) 𝔠 v
          (stdRowDatum σ' 𝔠.semilocalChar (adaptedFrame 𝔠.readsAt D).dualL))
        (D.radicalElement c z * D.levi (q, g)) =
      periodExchangeCoefficient D V' 𝔠 σ' ρ I₀ * D.centreCoeff ((j : E) • V'.J)
        (conjugateRamifiedThetaIntegral X V' 𝔠 v'
          (stdColDatum 𝔠.semilocalChar (adaptedFrame 𝔠.readsAt D).dualL))
        (D.radicalElement c z * D.levi (q, g)) := by
  classical
  obtain ⟨int_large, -⟩ :=
    ramifiedThetaIntegral_integrableTerms_and_centreCoeff_eq_zero X D V' 𝔠 σ' hv c z q g
  obtain ⟨int_small, -⟩ :=
    conjugateRamifiedThetaIntegral_integrableTerms_and_centreCoeff_eq_zero X D V' 𝔠 hv' c z q g
  subst q
  -- At `V'.J` each coefficient is the integral of one term: that of `fromRows 1 0`, whose
  -- stabiliser is `W₁.Γ`, and that of `1`, whose stabiliser is trivial.
  obtain ⟨inv_large, integrable_large, coeff_large⟩ :=
    D.centreCoeff_eq_integral_stabilizer int_large continuous_const (by simp)
      (by simpa only [gram_sum_fromRows_one_zero] using V'.isUnit_J)
      (mem_map_sum_iff_fixes_cols V')
  obtain ⟨-, -, coeff_small⟩ := D.centreCoeff_eq_integral_stabilizer int_small continuous_const
    (by simp) (x₀ := 1) (S := ⊥) (by simp) (by simp [eq_comm])
  simp only [mul_one, conjTranspose_one, one_mul, quotMeasure_bot, gram_sum_fromRows_one_zero]
    at inv_large integrable_large coeff_large coeff_small
  -- Unfold the integral over `W₁.Γ \ U (V' ⊕ W₁)` in stages through `U V' × U W₁`.
  have h_stages := integral_stages_eq_cosetIntegral_mul W₁.Γ volume volume volume G.sum
    G.isClosedEmbedding_sum (finiteLevelPeriodWeight ρ)
  obtain ⟨-, h_std⟩ := (adaptedFrame 𝔠.readsAt D).basisDetCharacterValue_spec (χ := 𝔠.semilocalChar) σ'
  have h_unfold := h_stages _ (by unfold Splitting.thetaTerm; fun_prop) inv_large
    integrable_large _ fun ⟨h, u⟩ ↦
      exists_integral_thetaTerm_eq_of_periods X D V' 𝔠 hn h_period h_std c z g hk hY h u
  rw [← coeff_small, ← mul_assoc
    ((∫ g : G E (t' ⊕ᵥ s), finiteLevelPeriodWeight ρ g
    ∂cosetMeasure volume (volume.prod volume) G.sum))] at h_unfold
  exact coeff_large.trans h_unfold

/-- Outside the real class, the coefficients of both standard theta integrals vanish. -/
private lemma centreCoeff_eq_zero_outsideRealClass {σ' : b ⊕ b ⊕ n ≃ m}
    {v : PairFock E r (t' ⊕ᵥ s)}
    {v' : PairFock E r t'} (hn : 2 ∣ card n)
    (hv : IsSchwartzVector v)
    (hv' : IsSchwartzVector v')
    (h_vanish_or_signs : SlicesVanishOutside D (V'.sum W₁) t' v ∨
      t' = -1 ∧ (∃ i : n, s i = 1) ∧ 2 * negCount s ≤ card n)
    (T : Matrix b b E) (c : Matrix n b (𝔸 E)) (z : Matrix b b (𝔸 E)) (q : GL b (𝔸 E))
    (g : G E s) (h_unit : IsUnit T) (h_real : ¬RepresentedBy t' (T.map toAdele)) :
    D.centreCoeff ((j : E) • T)
        (ramifiedThetaIntegral X (V'.sum W₁) 𝔠 v
          (stdRowDatum σ' 𝔠.semilocalChar (adaptedFrame 𝔠.readsAt D).dualL))
        (D.radicalElement c z * D.levi (q, g)) = 0 ∧
    D.centreCoeff ((j : E) • T)
        (conjugateRamifiedThetaIntegral X V' 𝔠 v'
          (stdColDatum 𝔠.semilocalChar (adaptedFrame 𝔠.readsAt D).dualL))
        (D.radicalElement c z * D.levi (q, g)) = 0 := by
  classical
  obtain ⟨int_large, zero_large⟩ :=
    ramifiedThetaIntegral_integrableTerms_and_centreCoeff_eq_zero X D V' 𝔠 σ' hv c z q g
  obtain ⟨-, zero_small⟩ :=
    conjugateRamifiedThetaIntegral_integrableTerms_and_centreCoeff_eq_zero X D V' 𝔠 hv' c z q g
  refine ⟨?_, zero_small T h_real⟩
  obtain h_supp | ⟨ht', ⟨i, hi⟩, h_neg⟩ := h_vanish_or_signs
  · exact zero_large T h_real h_supp
  refine centreCoeff_eq_zero_of_not_representedBy (.inr i) (fun τ ↦ ?_) hi (by simp [ht'])
    (rankTwist_eq_mul_of_splitting D) h_unit (by rwa [← ht']) int_large
  obtain ⟨N, hN⟩ : ∃ N : ℕ, card n = 2 * N := hn
  suffices (N : ℤ) < negCount (-s) + μ τ by simpa [hN]
  linarith [negCount_neg_add s, 𝔠.weight_pos τ]

/-- Let the adapted splitting `D` split `X` as `W₁`, of even rank, plus a hyperbolic space, and let
`σ' : b ⊕ b ⊕ n ≃ m` order the rows of a row datum. Let `v`, `v'` be Schwartz vectors in the real
(Fock) data `PairFock` of `(X, V' ⊕ W₁)` and `(X, V')`. The real
class of `V'` consists of the matrices of the form `yᴴ diag(t') y` at every infinite place
(`RepresentedBy t'`). Suppose that the real slices of `v` vanish at the points with Gram matrix
outside this class, or that `t' = -1` and the signs `s` contain a `1` with at most half of them
(`negCount`) equal to `-1`. Let `IsPeriodIdentity` hold for the tame character `𝔠` with weight
`ρ` and period `I₀`. At the point
`radicalElement c z * levi (q, g)` the Fourier coefficient at `j • T` of `ramifiedThetaIntegral`, the theta
integral of `(X, V' ⊕ W₁)` on `v` and the row datum `stdRowDatum σ'` of the frame
`(adaptedFrame 𝔠.readsAt D).dualL`, is `periodExchangeCoefficient D V' 𝔠 σ' ρ I₀` times that of
`conjugateRamifiedThetaIntegral`, the one of `(X, V')` on `v'`
and the column datum `stdColDatum` of that frame, if `(T, q)` is a test pair for `V'`: (a) `T` is
the form of `V'` and `q` is `scaleIdele E` times a basis of a lattice that is self-dual for `T`, or
(b) `T` is invertible and outside the real class of `V'`. -/
lemma centreCoeff_eq_mul_of_isPeriodIdentity {σ' : b ⊕ b ⊕ n ≃ m}
    {v : PairFock E r (t' ⊕ᵥ s)}
    {v' : PairFock E r t'} (hn : 2 ∣ card n) {ρ : GInf E (t' ⊕ᵥ s) → ℝ}
    (hv : IsSchwartzVector v)
    (hv' : IsSchwartzVector v')
    (h_vanish_or_signs : SlicesVanishOutside D (V'.sum W₁) t' v ∨
      t' = -1 ∧ (∃ i : n, s i = 1) ∧ 2 * negCount s ≤ card n)
    {I₀ : ℂ} (h_period : IsPeriodIdentity X D V' 𝔠 v v' ρ I₀)
    (T : Matrix b b E) (c : Matrix n b (𝔸 E)) (z : Matrix b b (𝔸 E)) (q : GL b (𝔸 E))
    (g : G E s) (hT : IsSelfDualOrNonrepresentedPair V' T q) :
    D.centreCoeff ((j : E) • T)
        (ramifiedThetaIntegral X (V'.sum W₁) 𝔠 v
          (stdRowDatum σ' 𝔠.semilocalChar (adaptedFrame 𝔠.readsAt D).dualL))
        (D.radicalElement c z * D.levi (q, g)) =
      periodExchangeCoefficient D V' 𝔠 σ' ρ I₀ * D.centreCoeff ((j : E) • T)
        (conjugateRamifiedThetaIntegral X V' 𝔠 v'
          (stdColDatum 𝔠.semilocalChar (adaptedFrame 𝔠.readsAt D).dualL))
        (D.radicalElement c z * D.levi (q, g)) := by
  obtain ⟨Y, k, hk, hq, hY, rfl⟩ | ⟨h_unit, h_real⟩ := hT
  · exact centreCoeff_eq_mul_at_selfDualGram X D V' 𝔠 hn hv hv' h_period c z q g Y hk hq hY
  · obtain ⟨h_large, h_small⟩ :=
      centreCoeff_eq_zero_outsideRealClass X D V' 𝔠 (σ' := σ') hn hv hv' h_vanish_or_signs
        T c z q g h_unit h_real
    rw [h_large, h_small, mul_zero]

/-- Let `D` split `X` as `W₁` plus a hyperbolic space, where `W₁` has even rank, and let `D₁` split
`W₁` as `W` plus a hyperbolic plane. Let both splittings be adapted. Let `v`, `v'` be Schwartz
vectors in the real (Fock) data `PairFock` of `(X, V' ⊕ W₁)` and `(X, V')`. Suppose that the real
slices of `v` vanish at the points whose Gram matrix is not represented by the signs `t'` of `V'`, or that `t' = -1` and the signs `s` of `W₁` contain a `1`
with at most half of them equal to `-1`. Let `IsPeriodIdentity` hold for the tame character `𝔠` with
weight `ρ` and period `I₀`. Then for every integral `z` at the ramified places the theta
integral `ramifiedThetaIntegral` of `(X, V' ⊕ W₁)` on `v` and the row datum `stdRowDatum σ' χ z` (`χ⁻¹ ∘ det`
of the rows of `z` and the variable, ordered by `σ'`, where `χ = 𝔠.semilocalChar`) is
`periodExchangeCoefficient D V' 𝔠 σ' ρ I₀` times the theta integral
`conjugateRamifiedThetaIntegral` of `(X, V')` on `v'` and the column datum `x ↦ χ⁻¹ (det (z x))`. -/
lemma standardExchangeAt_of_periodIdentity [IsBaseAdapted D₁] {σ' : b ⊕ b ⊕ n ≃ m}
    {v : PairFock E r (t' ⊕ᵥ s)} {v' : PairFock E r t'} (hn : 2 ∣ card n)
    {ρ : GInf E (t' ⊕ᵥ s) → ℝ} (hv : IsSchwartzVector v) (hv' : IsSchwartzVector v')
    (h_vanish_or_signs : SlicesVanishOutside D (V'.sum W₁) t' v ∨
      t' = -1 ∧ (∃ i : n, s i = 1) ∧ 2 * negCount s ≤ card n)
    {I₀ : ℂ} (h_period : IsPeriodIdentity X D V' 𝔠 v v' ρ I₀) :
    StandardExchangeAt X (V'.sum W₁) V' 𝔠 σ' v v' (periodExchangeCoefficient D V' 𝔠 σ' ρ I₀) := by
  -- The difference of the theta integrals is a linear map on data for `V'`. Its vanishing at
  -- self-dual lattices for the standard datum of the adapted frame implies vanishing for all
  -- standard data by `IsEquivariantLift.apply_eq_zero_of_areMatched`.
  let C := periodExchangeCoefficient D V' 𝔠 σ' ρ I₀
  have hm : 2 ∣ card m := (dvd_add hn (dvd_mul_right 2 _)).trans D.card_eq.symm.dvd
  let M := sameSectionSecondProjection 𝔠 σ'
  obtain ⟨𝒟, h_rep, h𝒟⟩ := exists_equivariantLift_for_ramifiedThetaDifference X (V'.sum W₁) V' 𝔠 σ'
    hm hv hv' C
  have 𝒟_std {z : Matrix b m (LocProd 𝔠.ramifiedPlaces)} (hz : IsIntMatrix O z) :
      stdColDatum 𝔠.semilocalChar z ∈ M ∧ 𝒟 (stdColDatum 𝔠.semilocalChar z) =
        ramifiedThetaIntegral X (V'.sum W₁) 𝔠 v (stdRowDatum σ' 𝔠.semilocalChar z) -
          C • conjugateRamifiedThetaIntegral X V' 𝔠 v' (stdColDatum 𝔠.semilocalChar z) :=
    h𝒟 (stdColDatum_mem_schwartzBruhat _ hz).1 (areMatched_stdRowDatum_stdColDatum σ' hz)
  refine fun z hz ↦ sub_eq_zero.1 ?_
  set z₀ : Matrix b m (LocProd 𝔠.ramifiedPlaces) := (adaptedFrame 𝔠.readsAt D).dualL
  have hz₀ : IsIntMatrix O z₀ := (adaptedFrame 𝔠.readsAt D).blockRelations.isIntMatrix_dualL
  obtain ⟨h_mem₀, h_diff₀⟩ := 𝒟_std hz₀
  rw [← (𝒟_std hz).right]
  refine h_rep.apply_eq_zero_of_areMatched D D₁ V' (fun T c y q g hT ↦ ?_) h_mem₀
    (stdColDatum_mem_schwartzBruhat _ hz).1 (areMatched_stdRowDatum_stdColDatum σ' hz)
  -- the coefficient of `𝒟` at `z₀` is the difference of the two sides of `coeff_eq`
  let F : G E r → ℂ := ramifiedThetaIntegral X (V'.sum W₁) 𝔠 v (stdRowDatum σ' 𝔠.semilocalChar z₀)
  let F' : G E r → ℂ := conjugateRamifiedThetaIntegral X V' 𝔠 v' (stdColDatum 𝔠.semilocalChar z₀)
  let p : G E r := D.radicalElement c y * D.levi (q, g)
  have hF : IsAutFunction X F :=
    (𝔠.readsAt.isTargetBounded hv (stdRowDatum_mem σ' 𝔠.semilocalChar)).isAutFunction_thetaIntegral
  have hF' : IsAutFunction X F' := (𝔠.readsAt.star.isTargetBounded hv'
    (stdColDatum_mem_schwartzBruhat 𝔠.semilocalChar hz₀).transpose_mem_schwartzBruhat
    ).isAutFunction_thetaIntegral
  calc D.centreCoeff ((j : E) • T) (𝒟 (stdColDatum 𝔠.semilocalChar z₀)) p
      = D.centreCoeff ((j : E) • T) F p - C * D.centreCoeff ((j : E) • T) F' p := by
        simpa only [h_diff₀, mul_one] using
          D.centreCoeff_mul_right_sub_smul hF hF' C 1 ((j : E) • T) p
    _ = 0 := sub_eq_zero.2 (centreCoeff_eq_mul_of_isPeriodIdentity X D V' 𝔠 (σ' := σ') hn
      hv hv' h_vanish_or_signs h_period T c y q g hT)

/-- Let the adapted splittings `D` and `D₁` split `X` as `W₁` plus a hyperbolic space and `W₁`, of
even rank, as `W` plus a hyperbolic plane. Let `V = V' ⊕ W₁`, let `v`, `v'` be Schwartz vectors in
the real (Fock) data `PairFock` of `(X, V)`, `(X, V')`, and let `ρ ≥ 0` be nonzero near `1`.
Assume its finite level cutoff is left invariant and integrable for the left coset measure. Suppose
(a): for every tame character `𝔠` of weight `μ`, `IsPeriodIdentity` holds with weight `ρ` and period
`period 𝔠`. Suppose (b): either the real slices of `v` vanish at the points whose Gram matrix is not
represented by the signs `t'` of `V'`, or `t' = -1` and the signs `s` of `W₁` contain a `1` with at
most half of them equal to `-1`. Then the positive scale is `periodExchangeScale D V' ρ`, and
the standard exchange has coefficient `periodExchangeCoefficient D V' 𝔠 σ' ρ (period 𝔠)`.
The squared norm divided by the square of that scale is
`L_*(rk V - rk X / 2) * (‖period 𝔠‖ ^ 2 / L_*(rk W₁ / 2))`.
Here `L_*(e) = lValueProdInt 𝔠 e`, the product of squared absolute L-values and residue powers. -/
lemma norm_sq_and_standardExchangeAt_of_periodIdentity [IsBaseAdapted D₁] {σ' : b ⊕ b ⊕ n ≃ m}
    {v : PairFock E r (t' ⊕ᵥ s)} {v' : PairFock E r t'} (period : SplitTameChar E μ → ℂ)
    (hn : 2 ∣ card n) {ρ : GInf E (t' ⊕ᵥ s) → ℝ} (hρ₀ : 0 ≤ ρ)
    (hρ_ne_near_one : ∀ᶠ h : GInf E (t' ⊕ᵥ s) in nhds 1, ρ h ≠ 0)
    (hρ_int : Integrable (finiteLevelPeriodWeight ρ)
      (cosetMeasure volume (volume.prod volume) G.sum))
    (hρ_inv : ∀ a : G E t' × G E s, ∀ g,
      finiteLevelPeriodWeight ρ (G.sum a * g) = finiteLevelPeriodWeight ρ g)
    (hv : IsSchwartzVector v) (hv' : IsSchwartzVector v')
    (h_period : ∀ 𝔠 : SplitTameChar E μ, IsPeriodIdentity X D V' 𝔠 v v' ρ (period 𝔠))
    (h_vanish_or_signs : SlicesVanishOutside D (V'.sum W₁) t' v ∨
      t' = -1 ∧ (∃ i : n, s i = 1) ∧ 2 * negCount s ≤ card n) :
    0 < periodExchangeScale D V' ρ ∧
      ∀ 𝔠 : SplitTameChar E μ,
        let c := periodExchangeCoefficient D V' 𝔠 σ' ρ (period 𝔠)
        (periodExchangeScale D V' ρ)⁻¹ ^ 2 * ‖c‖ ^ 2 =
          lValueProdInt 𝔠 (targetRankSubHalfCommonRank (card m) (card (b ⊕ n))) *
            (‖period 𝔠‖ ^ 2 / lValueProdInt 𝔠 (card n / 2)) ∧
        StandardExchangeAt X (V'.sum W₁) V' 𝔠 σ' v v' c := by
  have h_scale := periodExchangeScale_pos D V' hρ₀ hρ_ne_near_one hρ_int hρ_inv
  refine ⟨h_scale, fun 𝔠 ↦ ⟨?_, standardExchangeAt_of_periodIdentity X D D₁ V' 𝔠 hn hv hv'
    h_vanish_or_signs (h_period 𝔠)⟩⟩
  -- `periodScale` cancels, and `card (b ⊕ n) - card m / 2 = card n / 2`
  have h_rank : targetRankSubHalfCommonRank (card m) (card (b ⊕ n)) = (card n : ℤ) / 2 := by
    unfold targetRankSubHalfCommonRank
    grind [card_sum, D.card_eq]
  rw [norm_periodExchangeCoefficient, h_rank]
  field [h_scale.ne', (lValueProdInt_pos 𝔠 (card n / 2)).ne']

end Exchange
