module

public import KeyTheorems.ChainVolume.CarrierForms.FirstFactorBounds
import KeyTheorems.ChainVolume.CarrierForms.FirstFactorClassSumBounds

/-!
# Separate finite and archimedean bounds for the first-factor series

The finite gauge estimate uses integral coordinates and stabilizer
divisibility. The archimedean norm estimate uses the kernel and class-sum
bounds and estimates for the reflected degree, hook number and count.
-/

open AutomorphicForm ClassField CyclotomicTower DiscreteSeries Fintype Matrix
  MatrixAlgebra NumberField NumberFields SchurModule ThetaLift ThetaLift.Rows UnitaryGroups Weil

@[expose] public section

namespace Exchange

open ComplexConjugate Finset MvPolynomial

section

variable {P : Parameters} {s δ : ℕ} {n : Type} [Fintype n] [DecidableEq n]
  {m j k t halfGap width : ℕ} (g : ℕ)
  (modulus chosen : Modulus (P.E s)) (reduce : modulus.ResidueRing →+* chosen.ResidueRing)
  (ν χ : AutChar (P.E s))
  (weight : InfinitePlace (P.E s) → ℕ)
  (rows : InfinitePlace (P.E s) → Fin (halfGap - (t + 1) / 2) → Fin (2 * m) → FlatIndex m)
  (order : Fin (2 * m) ⊕ FirstFactorIndex n m j ≃ Fin (positiveRankAt k j) ⊕ AddedIndex m j)
  (u : Matrix (CarrierIndex m) (FirstFactorIndex n m j) chosen.ResidueRing)
  (x : Gf (P.E s) (FlatIndex m)) (Y : Matrix (FlatIndex m) (FlatIndex m) (P.E s))
  (h : Gf (P.E s) (FirstFactorIndex n m j))

local notation "κ" => (fun τ ↦ positiveColumnCounts (targetParameterAt k (weight τ) halfGap)
  ((t : ℤ) / 2 - liftWeightAt (weight τ) halfGap j))
local notation "degree" => reflectedColumnDegree κ (card (FirstFactorIndex n m j))
local notation "hook" => reflectedColumnHookNumber κ (card (FirstFactorIndex n m j))
local notation "coords" =>
  (fun Y₀ ↦ stackedDetProdCoords κ order (constantRows m j (positiveRankAt k j) κ rows Y₀))
local notation "series" => star (leftSideSeriesScaleAt (n := n) P s m j degree δ g hook •
  leftSideSeries m j modulus chosen reduce ν χ u x (coords Y) h)


private lemma firstFactor_modKernelScales (d : ℕ) (hδ : δ ≠ 0) :
    IsModKernelScale (Fin m) (CarrierIndex m) P s δ 0
        (modKernelScaleAt P s δ 0 (Fin m) (CarrierIndex m)) ∧
      IsModKernelScale (Fin j) (FirstFactorIndex n m j) P s δ 0
        (modKernelScaleAt P s δ 0 (Fin j) (FirstFactorIndex n m j)) ∧
      IsModKernelScale (AddedIndex m j) (FirstFactorIndex n m j) P s δ d
        (modKernelScaleAt P s δ d (AddedIndex m j) (FirstFactorIndex n m j)) :=
  ⟨isModKernelScale_modKernelScaleAt _ _ _ _ _ _ hδ,
    isModKernelScale_modKernelScaleAt _ _ _ _ _ _ hδ,
    isModKernelScale_modKernelScaleAt _ _ _ _ _ _ hδ⟩

private lemma reflectedCoordinates_isHomogeneous
    (hk : 0 < k) (hj : 0 < j) (ht : Odd t)
    (h_rank : positiveRankAt k j < card (FirstFactorIndex n m j))
    (Y₀ : Matrix (FlatIndex m) (FlatIndex m) (P.E s))
    (l : WeylIndex (FirstFactorIndex n m j) κ) :
    ((hook • coords Y₀) l).IsHomogeneous degree :=
  stackedDetProdCoords_zsmul_isHomogeneous κ order
    (constantRows m j (positiveRankAt k j) κ rows Y₀)
    (fun τ ↦ card_detIndex_eq_sum_of_targetParameter (weight := weight τ)
      (gap := halfGap) hk hj ht h_rank) hook l

/-- The finite gauge bound uses the integral row basis and the stabilizer
divisibility at the given prime. -/
theorem leftSideSeriesScale_weylGauge_le_one
    {p q : ℕ} [Fact p.Prime] [PadicPlace p] (hp : p.Coprime q)
    (hδ : δ ≠ 0)
    (h_modulus : ↑(q * δ) ∈ modulus.ideal)
    (h_carrier : ∀ w : Gf (P.E s) (CarrierIndex m),
      Nat.card (classAut stdRatPoints (stdLevel (P.E s) (CarrierIndex m)) w) ∣ g)
    (h_source : ∀ v : Gf (P.E s) (Fin m),
      Nat.card (classAut stdRatPoints (stdLevel (P.E s) (Fin m)) v) ∣ g)
    (h_basis : IsIntMatrix (Ô (P.E s))
      (((x⁻¹ : Gf (P.E s) (FlatIndex m)) :
        Matrix (FlatIndex m) (FlatIndex m) (𝔸f (P.E s))) *
        Yᵀ.map (algebraMap (P.E s) (𝔸f (P.E s)))))
    {ψχ ψν : (w : FinPlace (P.E s)) → MulChar (ResField w) ℂ}
    (hχ : χ.HasWeight 0 ψχ)
    (hk : 0 < k) (hj : 0 < j) (ht : Odd t) (h_step : j ≤ 2 * m)
    (h_rank : positiveRankAt k j < card (FirstFactorIndex n m j))
    (hν : ν.HasWeight (fun τ ↦ -(card (DetIndex (fun a : Fin (positiveRankAt k j) ↦ κ τ a)
      (halfGap - (t + 1) / 2)) : ℤ)) ψν) :
    weylGauge κ 0 h series ≤ 1 := by
  obtain ⟨K₀, K₁, K₂⟩ := firstFactor_modKernelScales (P := P) (s := s) (m := m) (j := j)
    (n := n) degree hδ
  have hb := hν.inv.mul_upsilonU1_pow (Nat.card (FirstFactorIndex n m j))
  have h_coeff (Y₀ : Matrix (FlatIndex m) (FlatIndex m) (P.E s))
      (A : Subring ℂ) (hA : ∀ (τ : InfinitePlace (P.E s)) a b, Φ τ (Y₀ a b) ∈ A) (l) :
      (hook • coords Y₀) l ∈ (MvPolynomial.map A.subtype).range :=
    hookNumber_zsmul_stackedDetProdCoords_mem_range_of_targetParameter
      weight rows Y₀ order hk hj ht h_step h_rank A hA l
  refine weylGauge_star_smul_leftSideSeries_le_one_of_kernel_bounds m j g _ hook K₀ K₁
    modulus chosen reduce ν χ hχ hb u x (coords Y) h hp h_modulus h_carrier h_source fun w ↦ ?_
  refine ThetaLift.Rows.weylGauge_modKernelBilin_stackedDetProdCoords_le_one_of_integral_basis
    order rows Y x w h_basis hν (addedDatum m j modulus chosen reduce u) _ hook
    (fun g' hg' h' hh' Y₀ hY l ↦ ?_) h
  let : PadicPlace p := ⟨ιₚ.comp conj⟩
  exact K₂.norm_le_one hν hν h_modulus (fun a ↦
    addedDatum_mem_integralAway m j modulus chosen reduce u a q)
    (reflectedCoordinates_isHomogeneous weight rows order hk hj ht h_rank Y₀ l)
    hp hg' hh' (h_coeff Y₀ embValRing.toSubring hY l)

/-- A bound for the conjugate squared norm from the degree and denominator
bounds, the polydisc estimates, and the cost of the class sums. -/
theorem leftSideSeriesScale_weylNormSq_le_of_degree_and_denominator
    (φ : ℂ ≃+* ℂ) (B : ℝ) (degreeBound denominatorBound countBound : ℕ)
    {ρ C X₀ X₁ X₂ : ℝ} (hδ : δ ≠ 0)
    {ψχ ψν : (w : FinPlace (P.E s)) → MulChar (ResField w) ℂ}
    (hχ : χ.HasWeight 0 ψχ)
    (hk : 0 < k) (hj : 0 < j) (ht : Odd t) (h_step : j ≤ 2 * m)
    (h_rank : positiveRankAt k j < card (FirstFactorIndex n m j))
    (hρ : 1 ≤ ρ) (hC : 1 ≤ C)
    (h_entries : (card (Fin (2 * m) ⊕ FirstFactorIndex n m j) : ℝ) * ρ ^ 2 ≤ C)
    (h_width : j + card (AddedIndex m j) ≤ width)
    (h_short : ∀ (σ : ℂ ≃+* ℂ) (τ : InfinitePlace (P.E s)) a b, ‖σ (Φ τ (Y a b))‖ ≤ ρ)
    (h_radius₀ : IsKernelPolydiscRadius P s δ 0 ρ)
    (h₀ : modKernelConjugateBound (Fin m) (CarrierIndex m) P s δ 0
      (ThetaLift.Rows.unitModulus (P.E s)) ≤ Real.exp X₀)
    (h₁ : modKernelConjugateBound (Fin j) (FirstFactorIndex n m j) P s δ 0 modulus ≤ Real.exp X₁)
    (h_degree : degree ≤ degreeBound)
    (h_hook : hook ≤ denominatorBound)
    (h_radius₂ : ∀ d ≤ degreeBound, IsKernelPolydiscRadius P s δ d ρ)
    (h₂ : ∀ d ≤ degreeBound,
      modKernelConjugateBound (AddedIndex m j) (FirstFactorIndex n m j) P s δ d modulus ≤ Real.exp X₂)
    (hν : ν.HasWeight (fun τ ↦ -(card (DetIndex (fun a : Fin (positiveRankAt k j) ↦ κ τ a)
      (halfGap - (t + 1) / 2)) : ℤ)) ψν)
    (h_count : ∑ τ, card (DetIndex (fun a : Fin (positiveRankAt k j) ↦ κ τ a)
      (halfGap - (t + 1) / 2)) ≤ countBound)
    (h_size : ‖φ (g ^ 2 : ℂ)‖ ^ 2 * (Nat.card (StdClasses (stdLevel (P.E s) (CarrierIndex m))) *
        (Nat.card (StdClasses (stdLevel (P.E s) (Fin m))) *
          ((Real.exp X₀ * Real.exp X₁) * (Real.exp X₂ *
            card (GL (CarrierIndex m) chosen.ResidueRing) *
              √((denominatorBound : ℝ) ^ 2 * C ^ (width * countBound)))))) ^ 2 ≤ B) :
    weylNormSq (φ ∘ series) ≤ B := by
  obtain ⟨K₀, K₁, K₂⟩ := firstFactor_modKernelScales (P := P) (s := s) (m := m) (j := j)
    (n := n) degree hδ
  have hb := hν.inv.mul_upsilonU1_pow (Nat.card (FirstFactorIndex n m j))
  let σ : ℂ ≃+* ℂ := starRingAut.trans φ
  let C₀ := √((hook : ℝ) ^ 2 * C ^ (width * countBound))
  have h_cost : ‖φ (g ^ 2 : ℂ)‖ ^ 2 * (Nat.card (StdClasses (stdLevel (P.E s) (CarrierIndex m))) *
        (Nat.card (StdClasses (stdLevel (P.E s) (Fin m))) *
          ((Real.exp X₀ * Real.exp X₁) * (Real.exp X₂ * card (GL (CarrierIndex m) chosen.ResidueRing) * C₀)))) ^ 2 ≤ B := by
    refine le_trans ?_ h_size
    have h_hook' : (hook : ℝ) ≤ denominatorBound := by exact_mod_cast h_hook
    have h_hook_nonneg : 0 ≤ (hook : ℝ) := by exact_mod_cast (reflectedColumnHookNumber_pos κ _).le
    dsimp [C₀]
    gcongr
  refine weylNormSq_star_smul_leftSideSeries_le_of_kernel_bounds m j g _ hook K₀ K₁ modulus chosen reduce
    ν χ hχ hb u x (coords Y) h φ h_radius₀ h₀ h₁ h_cost fun w a ha ↦ ?_
  refine K₂.sqrt_weylNormSq_comp_modKernelBilin_le (B := C₀)
    (h_radius₂ _ h_degree) (h₂ _ h_degree) hν hν
    (norm_map_addedDatum_le m j modulus chosen reduce u)
    σ _ (reflectedCoordinates_isHomogeneous weight rows order hk hj ht h_rank Y) ?_
    ha (U.blockSumOne (1, U.blockSumOne (x, w))) h
  intro z hz
  exact sqrt_weylNormSq_zsmul_comp_eval_stackedDetProdCoords_le _ _ _ hook σ z hC width h_count
    (hasWeightNormSqLeIf_stackedDetProd_of_targetParameter weight rows Y order σ.toRingHom z
      ρ C hk hj ht h_step h_rank hρ hC h_entries h_width)
    ⟨h_short σ, hz⟩

end

end Exchange
