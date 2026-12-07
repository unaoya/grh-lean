module

public import KeyTheorems.ChainVolume.ComparisonOperators.CarrierBlockWeights
public import Representations.UnitaryGroups.Adelic.Reduction.LatticeTransference

/-!
# Approximation of carrier periods by a fixed coefficient

For a principal square modulus separated at a carrier peak, a fixed Weil
coefficient approximates a combination of the carrier trace periods.
-/

@[expose] public section

open AutomorphicForm ClassField DiscreteSeries Exchange Finset Fintype Matrix MatrixAlgebra NumberField NumberFields
  Norms.L2Operator Prod ThetaLift UnitaryGroups Weil WeilData
open scoped BigOperators NumberField

namespace ThetaLift.Rows

section

variable {E R : Type} [Field E] [CMType E] [WeilData E]
  [Fintype R] [DecidableEq R] [Nonempty R]
  {s : R → ℤˣ} {m j k positive halfGap t : ℕ} [NeZero m]
  (W : Space E R s) (rowAt : ℕ → R) (columns : InfinitePlace E → Fin positive → ℕ)

local notation "δ" => (halfGap - (t + 1) / 2 : ℕ)
local notation "carrierSigns" => (1 ⊕ᵥ -1 : CarrierIndex m → ℤˣ)
local notation "paddingSigns" => (-1 ⊕ᵥ 1 : PadIndex m j → ℤˣ)
local notation "detCount(" w ")" => card (DetIndex (columns w) δ)
local notation "factorCount(" w ")" => (detCount(w) + card (FirstFactorIndex R m j) + m)
local notation "totalDegree" => (∑ w : InfinitePlace E, paddedMinorDegreeAt m (columns w) (factorCount(w)))
local notation "cutDegree" => kernelSeparationExponent (Core.numInfPlaces E) t

/-- At every row point with the required first minimum, a linear combination
of the carrier trace periods approximates the same nonzero coefficient.
The error is the kernel error times twice the holomorphic tail bound. -/
theorem exists_uniformCarrierPeriodApproximation_of_paddedMinorProd
    (hj : j ≤ m) (ht : 0 < t)
    (h_gap : holomorphicKernelGap (Core.numInfPlaces E) t + t ≤ halfGap)
    (h_carrierRank : card (CarrierIndex m) ≤ t) (h_paddedRank : card (R ⊕ PadIndex m j) ≤ t)
    (h_negCount : Exchange.negCount s = m - j)
    (h_neg_inj : Function.Injective (paddedNegativeRow m j k rowAt))
    (h_pos_inj : ∀ h : Fin positive, Function.Injective (paddedPositiveRow m j positive rowAt h))
    (h_neg_rows : ∀ i, padSigns m j s (paddedNegativeRow m j k rowAt i) = -1)
    (h_pos_rows : ∀ (h : Fin positive) i, padSigns m j s (paddedPositiveRow m j positive rowAt h i) = 1)
    (𝔪 : Modulus E) (π : 𝓞 E) [Fact (π ^ 2 ≠ 0)] (bases : ShortRowBases m π)
    {M q conductor : ℕ} [NeZero M] [NeZero q] [NeZero conductor]
    (h_principal : 𝔪.ideal = Ideal.span {π ^ 2}) (h_places : Nonempty 𝔪.places)
    (h_normPi : π * star π = M) (h_alpha : (q : 𝔸f E) * α.val ∈ Ô E)
    (h_diff : (conductor : 𝓞 E) ∈ differentIdeal ℤ (𝓞 E))
    {ρ minimumBound A : ℝ} (hρ : 0 < ρ)
    (h_scale : ∀ w : InfinitePlace E, ρ * ((q : ℝ) / M) ≤
      √(2 * .pi * (Φ w WeilData.j).im) *
        (minimumBound / (6 * conductor * (Core.numInfPlaces E * t : ℝ) ^ 2 * t * t)))
    {χ : AutChar E} (hχ : χ.HasWeight (fun w : InfinitePlace E ↦ (m : ℤ) - detCount(w)) 1)
    (o : CarrierIndex m → ℤ) (ho : IsPosFirstOrder carrierSigns o)
    (h_level : carrierForm E m ∈ rapidOfLevel (signedSpace E carrierSigns) (π ^ 2))
    (h_hol : IsAdelicHol o (fun _ : InfinitePlace E ↦ (0 ⊕ᵥ 3 * m : CarrierIndex m → ℤ)) (carrierForm E m))
    (h_factorCount : ∀ w, (2 * factorCount(w) : ℕ) ≤ A)
    (g₁ : G E carrierSigns) (h_peak : IsPeak (carrierForm E m) g₁)
    (X : Set (G E s)) (h_min : ∀ g ∈ X,
      minimumBound ≤ ((signedSpace E carrierSigns).move g₁).firstMinimum *
        ((padCarrierSpace W m j).move (G.sum (g, (1 : G E paddingSigns)))).firstMinimum) :
    ∃ (F₀ : GInf E s → ℂ) (C : ℝ), F₀ 1 ≠ 0 ∧ (∀ h, ‖F₀ h‖ ≤ C) ∧
      ∀ g ∈ X, ∃ c : ChoiceIndex R m j δ π 𝔪 → ℂ, ∀ h : GInf E s,
        ‖(∑ i, c i * carrierTracePeriodAtChoice W m j k positive δ rowAt columns χ 𝔪 bases i (g * (h, 1))) - F₀ h‖ ≤
          (2 * separatedLatticeKernelErrorCoefficient totalDegree (2 * cutDegree) ρ *
            holomorphicMinorTailIntegralBound (card (CarrierIndex m)) cutDegree
              (fun _ : InfinitePlace E ↦ 2 * ⌊A⌋₊ + card (CarrierIndex m)) * ‖F₀ 1‖) *
            maxOpNorm h ^ (6 * cutDegree) := by
  let S := signedSpace E carrierSigns
  let V := padCarrierSpace W m j
  let ι : G E s →* G E (padSigns m j s) := G.sum.comp (MonoidHom.inl _ _)
  let e (h : GInf E s) : GInf E (padSigns m j s) := (G.sum ((h, 1), 1)).1
  let flatWeight (_ : InfinitePlace E) := carrierBlockWeight (m := m) (-δ) (6 * m + 1)
  let holWeight (w : InfinitePlace E) :=
    carrierBlockWeight (m := m) δ (detCount(w) + card R + 2 * m)
  let antiWeight (w : InfinitePlace E) :=
    carrierBlockWeight (m := m) 0 (detCount(w) + card (FirstFactorIndex R m j) + 2 * m)
  have h_weights (w : InfinitePlace E) := carrierBlockWeights_bounds_of_halfGap o
    (rank := card (FirstFactorIndex R m j)) (detCount := detCount(w)) h_gap ht (by
      simp only [Exchange.DetIndex, Fintype.card_sum, Fintype.card_fin]
      omega)
  have u₁_dom : ∀ w, IsKDominant carrierSigns o (flatWeight w) := fun w ↦ (h_weights w).1
  have u₁_gap : ∀ w, HasHolGap carrierSigns (flatWeight w) (holomorphicKernelGap (Core.numInfPlaces E) t) :=
    fun w ↦ (h_weights w).2.1
  have u₃_le (w : InfinitePlace E) (i : CarrierIndex m) : |(antiWeight w i : ℝ)| ≤ A :=
    ((h_weights w).2.2.2.2 i).trans (h_factorCount w)
  have h_flat : flatWeight =
      fun _ ↦ (-δ ⊕ᵥ card (FlatIndex m) : CarrierIndex m → ℤ) := by
    ext w (_ | _) <;> simp [flatWeight, carrierBlockWeight]
  let f (x : GInf E carrierSigns) := carrierForm E m (g₁ * (x, 1))
  let negRows := paddedNegativeRow m j k rowAt
  let posRows (h : Fin positive) := paddedPositiveRow m j positive rowAt h
  let Q := Exchange.paddedMinorProd negRows posRows (fun w ↦ factorCount(w)) columns
  let C := polyMatrixCoeff carrierSigns (padSigns m j s)
    (fun _ ↦ (m : ℤ)) (fun w ↦ (m : ℤ) - detCount(w)) Q
  let a : AutChar E := upsilonU1 ^ m
  let Ψ (g : X) := averagedKernelDatum (S := S) V a χ 𝔪 Q g₁ (ι g.val)
  let K (g : X) (x : GInf E carrierSigns) (y : GInf E (padSigns m j s)) :=
    modKernel S V a χ 𝔪 (Ψ g) Q (g₁ * (x, 1)) (ι g.val * (y, 1))
  obtain ⟨hC_ne, hC_le⟩ := DiscreteSeries.polyMatrixCoeff_ne_zero_and_norm_le
    carrierSigns (padSigns m j s) (fun _ ↦ (m : ℤ)) (fun w ↦ (m : ℤ) - detCount(w)) Q
    (Exchange.paddedMinorProd_ne_zero (fun w ↦ factorCount(w)) columns h_neg_inj h_pos_inj)
  let ε := separatedLatticeKernelErrorCoefficient totalDegree (2 * cutDegree) ρ
  have h_approx (g : X) (x : GInf E carrierSigns) (y : GInf E (padSigns m j s)) :
      ‖K g x y - C x y‖ ≤ ε * (maxOpNorm x * maxOpNorm y) ^ (6 * cutDegree) * ‖C 1 1‖ :=
    averagedKernelDatum_error_le_of_separation 𝔪 π h_principal h_normPi h_alpha h_diff hρ h_scale
      S V h_carrierRank h_paddedRank (hasWeight_upsilonU1_pow m) hχ
      (Q := Q) (d := totalDegree) (by
        intro r y
        simpa only [Q, paddedMinorDegreeAt, Fintype.card_fin] using
          Exchange.eval_smul_paddedMinorProd negRows posRows (fun w ↦ factorCount(w)) columns r y)
      (g := g₁) (g' := ι g.val) (h_min g.val g.property) x y
  let period (i : ChoiceIndex R m j δ π 𝔪) (g : X) (h : GInf E s) :=
    carrierTracePeriodAtChoice W m j k positive δ rowAt columns χ 𝔪 bases i (g.val * (h, 1))
  have h_sum (g : X) : ∃ c : ChoiceIndex R m j δ π 𝔪 → ℂ,
      ∀ h, ∑ i, c i * period i g h = ∫ x, f x * K g x (e h) * holMinorsPi carrierSigns flatWeight x := by
    obtain ⟨c, hc⟩ := exists_sum_thetaKernelPeriod_eq_integral_of_pairedDetProd
      (d := δ) ho S V 𝔪 h_principal h_places
      (hasWeight_upsilonU1_pow m) hχ (Ψ g) Q
      (UnitaryGroups.Space.classBasisRows bases) (fun c ↦ by simp [UnitaryGroups.Space.classBasisRows])
      (carrierForm E m) g₁ h_level
      (integrable_holMinorsPi (t := t) h_carrierRank
        ⟨ho, fun w ↦ (congrFun h_flat w) ▸ u₁_dom w, fun w ↦ (congrFun h_flat w) ▸ u₁_gap w⟩)
    refine ⟨c, fun h ↦ ?_⟩
    have h_point : ι (g.val * (h, 1)) = ι g.val * (e h, 1) := by
      rw [map_mul]
      exact congrArg (ι g.val * ·) (Prod.ext rfl ((U.sum Matrix.fromBlocks_one).map_one))
    refine (hc (ι (g.val * (h, 1)))).trans ?_
    simp only [h_point, ← h_flat, K, f, Ψ]
    rfl
  let L : InfinitePlace E → ℕ := fun _ ↦ 2 * ⌊A⌋₊ + card (CarrierIndex m)
  have hL (w : InfinitePlace E) (i : CarrierIndex m) : |2 * antiWeight w i + twoRho (-o) ⊤ i| ≤ L w :=
    abs_two_mul_add_twoRho_le_of_abs_le o (antiWeight w) i (u₃_le w i)
  have hε : 0 ≤ ε := by
    unfold ε separatedLatticeKernelErrorCoefficient
    positivity
  have h_dom₂ (w : InfinitePlace E) : IsKDominant carrierSigns o (holWeight w) := by
    simp [holWeight, carrierBlockWeight, IsKDominant]
  have h_weight : antiWeight = (fun _ ↦ (0 ⊕ᵥ 3 * m : CarrierIndex m → ℤ)) + flatWeight + holWeight := by
    funext w
    exact Exchange.carrierAntiholomorphicWeight_eq_add (R := R) hj δ (detCount(w))
  have h_neg : Exchange.negCount (padSigns m j s) = m := by
    simp [padSigns_eq_sum, h_negCount, hj]
  have h_holWeight : holWeight = fun (w : InfinitePlace E) (i : CarrierIndex m) ↦
      if carrierSigns i = 1 then -((∑ h : Fin positive, columns w h : ℕ) : ℤ) + (detCount(w) : ℤ)
      else (card (R ⊕ PadIndex m j) - m : ℕ) + (detCount(w) : ℤ) := by
    funext w
    exact Exchange.carrierHolomorphicWeight_eq_signedColumns (R := R) hj δ (columns w)
  have h_antiWeight : antiWeight = fun (w : InfinitePlace E) (i : CarrierIndex m) ↦
      if carrierSigns i = 1 then 0 else (factorCount(w) : ℕ) + (m : ℤ) := by
    funext w
    exact Exchange.carrierAntiholomorphicWeight_eq_factorCount (m := m)
      (detCount(w)) (card (FirstFactorIndex R m j))
  have h_reproduction := DiscreteSeries.integral_mul_paddedMinorProd_coefficient
    (s := padSigns m j s) (f := f) (u₁ := flatWeight)
    negRows posRows (fun w ↦ factorCount(w)) columns h_neg_rows h_pos_rows
    (fun _ ↦ (m : ℤ)) (fun w ↦ (m : ℤ) - detCount(w)) ho (h_hol g₁) u₁_dom
  dsimp only at h_reproduction
  simp only [h_neg, sub_sub_cancel] at h_reproduction
  rw [← h_holWeight, ← h_antiWeight] at h_reproduction
  obtain ⟨h_coefficient_ne, h_coefficient_bound, h_period_approx⟩ :=
    DiscreteSeries.coefficientIntegral_spec_of_kernel_approximation
      (t := t) (f := f) h_carrierRank
      ⟨ho, fun w ↦ (h_weights w).2.2.1, fun w ↦ (h_weights w).2.2.2.1⟩
      ⟨ho, u₁_dom, u₁_gap⟩ hL (h_hol g₁).continuous
      (by simpa only [f, mk_one_one, mul_one] using h_peak.ne_zero)
      (fun x ↦ by simpa only [f, mk_one_one, mul_one] using h_peak.norm_le (g₁ * (x, 1)))
      C (fun y ↦ by dsimp only [C]; fun_prop [polyMatrixCoeff])
      hC_ne hC_le e (by simp [e, mk_one_one]) (maxOpNorm_blockSumOne_le paddingSigns)
      (h_reproduction
        (fun w ↦ by rw [← congrFun h_holWeight w]; exact h_dom₂ w)
        (fun w ↦ by rw [← congrFun h_antiWeight w]; exact (h_weights w).2.2.1)
        h_weight)
      K period (fun _ _ ↦ by dsimp only [K]; fun_prop [modKernel]) hε h_approx h_sum
  let F₀ (h : GInf E s) := DiscreteSeries.weightedCoefficientIntegral f C (holMinorsPi carrierSigns flatWeight) (e h)
  let bound := DiscreteSeries.weightedCoefficientIntegralBound (f 1) (C 1 1)
    (holomorphicMinorTailIntegralBound (card (CarrierIndex m)) cutDegree L) (∫ h, ‖holMinorsPi carrierSigns antiWeight h‖ ^ 2)
  exact ⟨F₀, bound, h_coefficient_ne, h_coefficient_bound, fun g hg ↦ h_period_approx ⟨g, hg⟩⟩

end

end ThetaLift.Rows
