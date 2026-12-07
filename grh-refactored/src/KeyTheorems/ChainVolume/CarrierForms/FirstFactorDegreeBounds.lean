module

public import KeyTheorems.ChainVolume.CarrierForms.FirstFactorBounds

/-!
# First-factor bounds from degree and denominator estimates

Upper bounds for the reflected degree, hook number and number of determinants
allow the scale and the Weyl norm to be estimated independently of the
individual columns.
-/

open AutomorphicForm ClassField CyclotomicTower DiscreteSeries Exchange Fintype Matrix
  MatrixAlgebra NumberField NumberFields SchurModule ThetaLift ThetaLift.Rows UnitaryGroups Weil

@[expose] public section

namespace Exchange

/-- The product of the three kernel scales, the hook factor and the sign phase
is nonzero when their integer factors and the modulus parameter are nonzero. -/
theorem leftSideSeriesScaleAt_ne_zero
    {n : Type} [Fintype n] [DecidableEq n]
    (P : Parameters) (s m j d : ℕ) {δ g : ℕ} {H : ℤ}
    (hδ : δ ≠ 0) (hg : g ≠ 0) (hH : H ≠ 0) :
    leftSideSeriesScaleAt (n := n) P s m j d δ g H ≠ 0 := by
  have h_phase := (conj_modKernel_eq_mul_modKernel_neg
    (stdSpace (P.E s) (Fin j)) (stdSpace (P.E s) (FirstFactorIndex n m j))).1
  simp [leftSideSeriesScaleAt, modKernelScaleAt_ne_zero _ _ P hδ, hg, hH,
    ← norm_pos_iff, h_phase]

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
local notation "series" => star (leftSideSeriesScaleAt (n := n) P s m j degree δ g hook •
  leftSideSeries m j modulus chosen reduce ν χ u x
    (stackedDetProdCoords κ order (constantRows m j (positiveRankAt k j) κ rows Y)) h)

/-- Degree and hook bounds give the finite Weyl gauge estimate and the
archimedean Weyl norm estimate for the first-factor series. -/
theorem leftSideSeriesScale_bounds_of_degree_and_denominator
    (allowed : ℕ → Prop) (atTrivial : Prop) (B : ℝ)
    (degreeBound denominatorBound countBound : ℕ)
    {q : ℕ} {ρ C X₀ X₁ X₂ : ℝ}
    (hδ : δ ≠ 0) (hg : g ≠ 0)
    (h_allowed : ∀ p, allowed p → p.Coprime q)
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
    (hρ : 1 ≤ ρ) (hC : 1 ≤ C)
    (h_entries : (card (Fin (2 * m) ⊕ FirstFactorIndex n m j) : ℝ) * ρ ^ 2 ≤ C)
    (h_width : j + card (AddedIndex m j) ≤ width)
    (h_short : atTrivial → ∀ (σ : ℂ ≃+* ℂ) (τ : InfinitePlace (P.E s)) a b,
      ‖σ (Φ τ (Y a b))‖ ≤ ρ)
    (h_radius₀ : atTrivial → ThetaLift.Rows.IsKernelPolydiscRadius P s δ 0 ρ)
    (h₀ : atTrivial → ThetaLift.Rows.modKernelConjugateBound (Fin m) (CarrierIndex m) P s δ 0
      (ThetaLift.Rows.unitModulus (P.E s)) ≤ Real.exp X₀)
    (h₁ : atTrivial → ThetaLift.Rows.modKernelConjugateBound (Fin j) (FirstFactorIndex n m j) P s δ 0 modulus ≤ Real.exp X₁)
    (h_degree : degree ≤ degreeBound)
    (h_hook : hook ≤ denominatorBound)
    (h_radius₂ : ∀ d ≤ degreeBound, atTrivial → IsKernelPolydiscRadius P s δ d ρ)
    (h₂ : ∀ d ≤ degreeBound, atTrivial →
      modKernelConjugateBound (AddedIndex m j) (FirstFactorIndex n m j) P s δ d modulus ≤ Real.exp X₂)
    (hν : ν.HasWeight (fun τ ↦ -(card (DetIndex (fun a : Fin (positiveRankAt k j) ↦ κ τ a)
      (halfGap - (t + 1) / 2)) : ℤ)) ψν)
    (h_count : ∑ τ, card (DetIndex (fun a : Fin (positiveRankAt k j) ↦ κ τ a)
      (halfGap - (t + 1) / 2)) ≤ countBound)
    (h_size : atTrivial → ∀ φ : ℂ ≃+* ℂ,
      ‖φ (g ^ 2 : ℂ)‖ ^ 2 * (Nat.card (StdClasses (stdLevel (P.E s) (CarrierIndex m))) *
        (Nat.card (StdClasses (stdLevel (P.E s) (Fin m))) *
          ((Real.exp X₀ * Real.exp X₁) * (Real.exp X₂ *
            card (GL (CarrierIndex m) chosen.ResidueRing) *
              √((denominatorBound : ℝ) ^ 2 * C ^ (width * countBound)))))) ^ 2 ≤ B) :
    (∀ (p : ℕ) [Fact p.Prime] [PadicPlace p], allowed p → weylGauge κ 0 h series ≤ 1) ∧
      (atTrivial → ∀ φ : ℂ ≃+* ℂ, weylNormSq (φ ∘ series) ≤ B) := by
  refine (leftSideSeriesScale_spec_of_targetParameter (count := countBound)
    g modulus chosen reduce ν χ weight rows order u x Y h allowed atTrivial B
    hδ hg h_allowed h_modulus h_carrier h_source h_basis hχ hk hj ht h_step h_rank
    hρ hC h_entries h_width h_short h_radius₀ h₀ h₁
    (h_radius₂ _ h_degree) (h₂ _ h_degree) hν h_count ?_).2
  intro ht₀ φ
  refine le_trans ?_ (h_size ht₀ φ)
  have h_hook' : (hook : ℝ) ≤ denominatorBound := by exact_mod_cast h_hook
  have h_hook_nonneg : 0 ≤ (hook : ℝ) := by
    exact_mod_cast (hookNumber_reflected_bounds κ (card (FirstFactorIndex n m j))).1.le
  gcongr

end

end Exchange
