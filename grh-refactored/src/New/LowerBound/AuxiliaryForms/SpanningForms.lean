module

public import New.LowerBound.AuxiliaryForms.LowerChainPairings
public import New.LowerBound.AuxiliaryForms.DiagonalTurns
public import New.LowerBound.AuxiliaryForms.FirstPath
public import New.LowerBound.AuxiliaryForms.LastPathPeriods
public import New.AutomorphicForm.Levels.FirstFactorModulus
public import New.NumberTheory.Twists.TrivialTwist
public import AutomorphicTheory.ThetaLift.DescentPair.AuxiliaryPair
public import New.ThetaLift.Kernels.DefiniteKernelSize -- shake: keep
public import New.AutomorphicForm.FormSpaces.ClassNumberBounds
public import AutomorphicTheory.AutomorphicForm.General.ClassCount
public import AutomorphicTheory.AutomorphicForm.General.ShortForms

/-!
# Spanning by scaled short lifts

The last-path denominator and dual hook number give a nonzero scale for the
chain of lifts from the first-path restrictions of short forms. After scaling,
the lifts are integral away from the twist modulus and their conjugates for
the trivial twist are bounded. The restrictions still span the source space.
-/

open New Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section

open GoodTwists

noncomputable section

namespace New.Data

open Real Matrix Fintype Submodule LevelPlaces.LevelForm Space Rows Finset Function

variable {P : Parameters} (D : Data P)

/-! ### Integrality and size of the values -/

open scoped Classical in
/-- A nonzero scale for all dual pairings on the lower chain. If the pairing coefficient
`β` is nonzero, multiplication by this scale replaces it by the hook number times the
last-path denominator. If `β = 0`, every pairing in the period formula already vanishes
and the scale is `1`. -/
def lowerChainIntegralScale (D : Data P) (β : ℂ) : ℂ :=
  if β = 0 then 1 else D.dualHook * D.lastPathPeriodDenominator / β

/-- The integral scale is nonzero, including when the pairing coefficient is zero. -/
lemma lowerChainIntegralScale_ne_zero (D : Data P) (β : ℂ) :
    D.lowerChainIntegralScale β ≠ 0 := by
  have hN : D.lastPathPeriodDenominator ≠ 0 := D.lastPathPeriodDenominator_spec.1
  have h_hook : (D.dualHook : ℂ) ≠ 0 := by exact_mod_cast D.dualHook_pos.ne'
  by_cases hβ : β = 0 <;> simp [lowerChainIntegralScale, hβ, hN, h_hook]

open scoped Classical in
/-- Scaling the pairing coefficient gives the hook number times the period denominator
when the coefficient is nonzero. At a zero coefficient the scaled pairing is zero. -/
lemma lowerChainIntegralScale_mul (D : Data P) (β : ℂ) :
    D.lowerChainIntegralScale β * β =
      D.dualHook * ((if β = 0 then (0 : ℂ) else 1) * D.lastPathPeriodDenominator) := by
  by_cases hβ : β = 0 <;> simp [lowerChainIntegralScale, hβ]

/-- The explicit scale makes the chains of integral forms integral and bounds the conjugate norms
for the trivial twist. -/
lemma lowerChain_integral_and_weylNormSq_le (D : Data P) {c : D.MFoldTwist → ℂˣ} {β₀ : ℂ}
    (h_transfer : D.IsFirstPathPeriodTransfer c β₀) :
    let r := D.transposedChainPeterssonMap D.gridRestrictionPoint
    let s := D.lowerChainIntegralScale (D.lowerChainPairingFactor c β₀)
    s ≠ 0 ∧
    (∀ (ϑ : D.MFoldTwist) (p : ℕ) [Fact p.Prime] (place : PadicPlace p)
        (φ : D.GridLevelForm D.m),
      p.Coprime ϑ.normQ → GaugeLe 1 1 (D.lastPathToAlgForm true φ.val) →
      (c ϑ / c 1 : ℂ) • D.lowerChainAtLevel ϑ (s • r φ) ∈ IntegralForm (l := p) place) ∧
    ∀ (σ : ℂ ≃+* ℂ) (φ : D.GridLevelForm D.m) (B : ℝ),
      (∀ g : Gf D.E (D.LastPathIndex true 0),
        weylNormSq (σ ∘ (D.lastPathToAlgForm true φ.val).val g) ≤ B) →
      ∀ g : Gf D.E (D.Y D.m), weylNormSq (σ ∘ (D.lowerChain .one (s • r φ)).val g) ≤
        exp (2 * D.x ^ 201 * D.b ^ 2) * B := by
  intro r s
  let Ψ := D.lastPathDatumFromFirst
  let β := D.lowerChainPairingFactor c β₀
  have hΨ := D.isPathDatum_lastPathDatumFromFirst
  have h_value (ϑ : D.MFoldTwist) (φ : D.GridLevelForm D.m) (x : Gf D.E (D.Y D.m))
      (v : D.DualVector) :
      v ⬝ᵥ D.dualPairing.map (↑) *ᵥ ((c ϑ / c 1 : ℂ) • D.lowerChain ϑ (r φ)).val x =
        β * lastPathPeriod (Ψ ϑ) (fun z : Bool ↦ z.rec (lastPathConjDelta ϑ x v) φ.val) :=
    D.dualPairing_eq_mul_lastPathPeriod h_transfer ϑ φ x v
  let N := D.lastPathPeriodDenominator
  obtain ⟨-, hN_le, h_int⟩ := D.lastPathPeriodDenominator_spec
  let ε : ℂ := if β = 0 then 0 else 1
  have hε : ε = 0 ∨ ε = 1 := by
    by_cases hβ : β = 0 <;> simp [ε, hβ]
  have hs : s * β = D.dualHook * (ε * N) := D.lowerChainIntegralScale_mul β
  let Ξ (ϑ : D.MFoldTwist) (φ : D.GridLevelForm D.m) (x : Gf D.E (D.Y D.m))
      (v : D.DualVector) : ℂ :=
    lastPathPeriod (Ψ ϑ) fun z ↦ z.rec (lastPathConjDelta ϑ x v) φ.1
  have h_pair (ϑ : D.MFoldTwist) (φ : D.GridLevelForm D.m) (x : Gf D.E (D.Y D.m))
      (v : D.DualVector) :
      v ⬝ᵥ D.dualPairing.map (↑) *ᵥ ((c ϑ / c 1 : ℂ) • D.lowerChain ϑ (s • r φ)).1 x =
        D.dualHook * (ε * (N * Ξ ϑ φ x v)) :=
    calc
      _ = s * β * Ξ ϑ φ x v := by
        simp [r, Ξ, ← h_value, mulVec_smul, mul_left_comm, mul_assoc]
      _ = _ := by rw [hs, mul_assoc, mul_assoc]
  refine ⟨D.lowerChainIntegralScale_ne_zero β, fun ϑ p _ _ φ hp hφ ↦ ?_, fun σ φ B hB x ↦ ?_⟩
  · -- (a) At integral points the delta forms of integral vectors are integral.
    have hε_int : ε ∈ embValRing := by rcases hε with h | h <;> simp [h]
    have hΞ_int {x : Gf D.E (D.Y D.m)} (hx : x ∈ integralAbove (D.Y D.m) p)
        (w : WeylIndex (D.Y D.m) (D.lastPathColumns false) → ℤ) :
        N * Ξ ϑ φ x (fun i ↦ w i) ∈ embValRing := by
      refine h_int (hΨ ϑ) (fixedByOuterLevels_lastPathConjDelta ϑ x _ φ) hp (Bool.forall_bool.2
        ⟨weylGauge_lastPathConjDelta_le_one ϑ x hx w, fun g ↦ ?_⟩)
      simpa only [mul_one] using hφ g
    exact weylGauge_le_one_of_integralAbove _ fun x hx ↦
      D.mem_embValRing_of_dualPairing_eq_dualHook_mul fun w ↦
        ⟨_, mul_mem hε_int (hΞ_int hx w), h_pair ϑ φ x _⟩
  -- (b) The conjugates of the sum `Ξ` for delta forms are small.
  have hΞ_le (v : D.DualVector) :
      ‖σ (Ξ 1 φ x v)‖ ≤ exp (D.x ^ 200 * D.b ^ 2) * √(weylNormSq (σ ∘ v)) * √B :=
    D.norm_lastPathPeriod_le (hΨ 1) (fixedByOuterLevels_lastPathConjDelta 1 x v φ) σ
      (B := fun z ↦ if z then B else weylNormSq (σ ∘ v))
      (Bool.forall_bool.2 ⟨weylNormSq_lastPathConjDelta_le 1 x v σ, hB⟩)
  have hε_le : ‖σ ε‖ ≤ 1 := by rcases hε with h | h <;> simp [h]
  have h_hook : (0 : ℝ) ≤ D.dualHook := by exact_mod_cast D.dualHook_pos.le
  have h_pair_le (v : D.DualVector) :
      ‖σ (v ⬝ᵥ D.dualPairing.map (↑) *ᵥ (D.lowerChain .one (s • r φ)).1 x)‖ ≤
        exp (D.x ^ 201 * D.b ^ 2) * √B * √(weylNormSq (σ ∘ v)) :=
    calc _ = ‖σ (D.dualHook * (ε * (N * Ξ 1 φ x v)))‖ := by
          rw [← h_pair, div_self (c 1).ne_zero, one_smul]
          rfl
      _ = D.dualHook * ‖σ ε‖ * N * ‖σ (Ξ 1 φ x v)‖ := by
          simp [abs_of_nonneg h_hook, mul_assoc]
      _ ≤ D.dualHook * 1 * exp (D.x ^ 99 * D.b ^ 2) *
          (exp (D.x ^ 200 * D.b ^ 2) * √(weylNormSq (σ ∘ v)) * √B) := by
          grw [hε_le, hN_le, hΞ_le]
      _ = D.dualHook * exp (D.x ^ 99 * D.b ^ 2) * exp (D.x ^ 200 * D.b ^ 2) * √B *
          √(weylNormSq (σ ∘ v)) := by ring
      _ ≤ _ := by grw [D.dualHook_mul_exp_le]
  refine (D.weylNormSq_le_of_dualPairing σ (by positivity) h_pair_le).trans_eq ?_
  rw [mul_pow, sq_sqrt ((weylNormSq_nonneg _).trans (hB 1)), ← exp_nat_mul, Nat.cast_ofNat,
    ← mul_assoc]

/-- The space `GridLevelForm` of forms of level `J(𝔟)` on `Ỹ^m_0`, the space at the outer end of
the half `true` of the last path, is spanned by the forms `φ` whose algebraic forms
`lastPathToAlgForm true φ` are short: their values are integral at every prime and all conjugates of
the values have squared norm at most `exp (x ^ 99 * b ^ 2)`, with `x = D.x` the length of the prime
sum and `b = D.b` the weight at the `b`-places. -/
lemma span_isShort_eq_top_gridLevelForm : span ℂ {φ : D.GridLevelForm D.m |
    IsIntegralAndWeylNormSqLe (exp (D.x ^ 99 * D.b ^ 2)) (D.lastPathToAlgForm true φ.val)} = ⊤ := by
  have h_card : card (D.LastPathIndex true 0) ≤ 2 * D.n D.m := card_lastPathIndex_le true zero_le
  have h_alg : span ℂ {φ : levelSpace (algFormRep (D.lastPathColumns true)
    (D.lastPathDetExp true 0))
      (principalLevel (D.LastPathIndex true 0) D.gridLevelGen) |
        IsIntegralAndWeylNormSqLe (exp (D.x ^ 99 * D.b ^ 2)) φ.1} = ⊤ := by
    refine AutomorphicForm.span_isShort_eq_top
      (D.classAut_eq_bot_of_le_chosenLevel
        (D.principalLevel_le_chosenLevel piM_dvd_gridLevelGen) h_card)
      P.conductor_mem_differentIdeal (by grw [boxes_lastPathColumns_le_natB_mul true zero_le,
        h_card]) ?_
    grw [shortBasisConst, h_card]
    exact le_exp_of_log_le D.le_of_hasLogBound
  -- Transport along the isomorphism `e` between algebraic forms and forms of level `gridLevelGen`.
  let e : _ ≃ₗ[ℂ] D.GridLevelForm D.m :=
    (D.gridSpace 0 true 0 D.m).algFormEquiv (D.isHCParam_lastPathColumns true zero_le)
      (principalLevel (D.LastPathIndex true 0) D.gridLevelGen)
  have h_symm (φ : D.GridLevelForm D.m) : (e.symm φ).1 = D.lastPathToAlgForm true φ.1 := rfl
  rw [← e.range, e.range_eq_map, ← h_alg, map_span, LinearEquiv.coe_coe, e.image_eq_preimage_symm]
  simp only [Set.preimage_ofPred_eq, h_symm]

/-- Short forms with integral lifts span the forms of principal level, for the given period
transfer factors. -/
lemma span_short_lifts_eq_top (D : Data P) {c : D.MFoldTwist → ℂˣ} {β : ℂ}
    (h_transfer : D.IsFirstPathPeriodTransfer c β) :
    span ℂ {y : D.PrincipalForm (D.spaceY 0) |
      (∀ (ϑ : D.MFoldTwist) (p : ℕ) [Fact p.Prime] (place : PadicPlace p), p.Coprime ϑ.normQ →
        (c ϑ / c 1 : ℂ) • D.lowerChainAtLevel ϑ y ∈ IntegralForm (l := p) place) ∧
      ∀ (σ : ℂ ≃+* ℂ) (g : Gf D.E (D.Y D.m)),
        weylNormSq (σ ∘ (D.lowerChain .one y).val g) ≤ exp (D.x ^ 202 * D.b ^ 2)} = ⊤ := by
  -- Short forms `φ` span and `r` is onto, so the forms `s • r φ` span.
  obtain ⟨hs_ne, h_int, h_small⟩ := D.lowerChain_integral_and_weylNormSq_le h_transfer
  let r := D.transposedChainPeterssonMap D.gridRestrictionPoint
  refine eq_top_mono ?_ D.transposedChainPeterssonMap_range_eq_top
  rw [r.range_eq_map, ← D.span_isShort_eq_top_gridLevelForm, map_span_le]
  intro φ ⟨hφ_int, hφ_small⟩
  refine (smul_mem_iff _ hs_ne).1 (subset_span
    ⟨fun ϑ p _ place hp ↦ h_int ϑ p place φ hp (hφ_int p), fun σ g ↦ ?_⟩)
  calc _ ≤ exp (2 * D.x ^ 201 * D.b ^ 2) * exp (D.x ^ 99 * D.b ^ 2) :=
        h_small σ φ _ (hφ_small σ) g
    _ = exp (2 * D.x ^ 201 * D.b ^ 2 + D.x ^ 99 * D.b ^ 2) := by rw [exp_add]
    _ ≤ _ := exp_le_exp.2 D.le_of_hasLogBound

end New.Data

end
