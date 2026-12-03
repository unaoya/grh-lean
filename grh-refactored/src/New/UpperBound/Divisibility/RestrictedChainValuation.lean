module

public import AutomorphicTheory.AutomorphicForm.General.GaugeBounds
import AutomorphicTheory.ThetaLift.Chains.ChainGauge
import AutomorphicTheory.ThetaLift.Chains.EndomorphismTransport
public import New.ThetaLift.UpperRow.ChainValuation
public import New.UpperBound.Divisibility.StandardLiftValuation

/-!
# Gauge bounds for the restricted chain of lifts
-/

open New Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section

open Module Finset Submodule Real

namespace New.Data

section FixedPrime

variable {P : Parameters} {D : Data P} {p : ℕ} [hp : Fact p.Prime] [PadicPlace p]
  {Λ : Finset (FinPlace D.E)}

/-! ## The valuation of the chains of lifts of a weak chain datum -/

variable {ϑ : D.TameChar} {Ψ : D.Translations →₀ ℂ} {bound : ℝ}

/-- Let `Ψ` be a weak chain datum for the twist `ϑ`: coefficients, subject to integrality and
invariance conditions, of tuples of translations. Let `p` be a prime prime to the norm of the level
of `ϑ` and different from the level `N` and from `d`, the prime parameter that defines the quadratic
character `χ_K`. Then the combination with coefficients `Ψ` of chains of `m` theta lifts, sends an integral source form `v` to an integral form: in `GaugeLe 1 1`, the first `1`
is the base point, the second the bound on the `p`-adic gauge. -/
lemma IsWeakChainDatum.gaugeLe_chain_one (hΨ : IsWeakChainDatum ϑ Ψ bound)
    (hQ : p.Coprime ϑ.normQ) {v : D.SourceForm}
    (hv : v ∈ D.IntegralSourceForm) (hN : p ≠ D.N) (hd : p ≠ P.d) :
    GaugeLe 1 1 (chainCombination ϑ Ψ D.translateDatum D.m v.val) := by
  -- The data are standard for `δ = piMBar` and the scale is `star δ`, so each lift multiplies
  -- gauges by at most a power of `‖ιₚ d‖⁻¹ = 1`.
  have h_norm_d : ‖(P.d : PadicComplex p)‖ = 1 :=
    ((p.coprime_primes hp.1 P.d_prime).2 hd).norm_natCast_eq_one _
  have h_ratio : ‖ιₚ (star (D.piMBar : ℂ))‖ / ‖ιₚ (star (D.piMBar : ℂ) * P.d)‖ = 1 := by
    simp [h_norm_d]
  have h_raises (x : D.Translations) (hx : x ∈ Ψ.support) (j : ℕ) :
      D.translateDatum x j ∈ (D.liftKernel ϑ j).raises 1 1 (p ^ (0 : ℝ)) := by
    suffices h : D.translateDatum x j ∈ (D.liftKernel ϑ j).raises 1 1
        ((‖ιₚ (star (D.piMBar : ℂ))‖ / ‖ιₚ (star (D.piMBar : ℂ) * P.d)‖) ^
          boxes D.columnCount (Fintype.card (D.X (j + 1)))) by
      simpa only [h_ratio, one_pow, rpow_zero] using h
    exact P.mem_raises_of_standardData (c := star D.piMBar) D.piMBar_ne_zero
      (hΨ.translateDatum_mem_standardData hQ hN hx j (.inl rfl))
  have h_free (j : ℕ) (hj : j < D.m) :
      ∀ g : Gf D.E (D.X j), classAut stdRatPoints (D.levelX j) g = ⊥ := by
    apply D.classAut_eq_bot_of_le_chosenLevel inf_le_left
    rw [card_X]
    have hjm := D.n_mono hj.le
    omega
  have h_chain := ThetaLift.gaugeLe_weightedChainSum (D.liftKernel ϑ) (r := fun _ ↦ 0) h_free
    hΨ.isJointlyInvariant (fun x _ ↦ by simpa using hΨ.integral x p hQ ιₚ)
    (fun _ ↦ 1) (fun x hx j _ ↦ h_raises x hx j) v.prop hv.2
  simpa only [sum_const_zero, rpow_zero] using h_chain

/-- Let `Ψ` be a weak chain datum for the twist `ϑ`, and `p < x₁` a non-split prime
(`IsSmallNonsplit`) prime to the norm of the level of `ϑ`. For an integral source form `v`, the
image under the combination with coefficients `Ψ` of chains of `m` theta lifts has valuation at
least the gain minus the sum of the diagram comparison losses and the collision loss. -/
lemma IsWeakChainDatum.gaugeLe_chain_collisionSum (hΨ : IsWeakChainDatum ϑ Ψ bound)
    (hQ : p.Coprime ϑ.normQ)
    {v : D.SourceForm} (hv : v ∈ D.IntegralSourceForm) (hp_small : D.IsSmallNonsplit p) :
    GaugeLe 1 (p ^ (D.collisionLoss p + (diagramComparisonLossSum P.d p D.m (fun j ↦ D.n (j + 1)) D.columnCount (fun e ↦ Equiv.mulLeft (D.placeOfInt (-p ^ e))) ∅ D.x₁ (D.x ^ 60)) - D.gain p)) (chainCombination ϑ Ψ D.translateDatum D.m v.val) := by
  obtain ⟨hp_M, hp_N, -⟩ := hp_small.not_dvd_M_mul_N
  have hm_pos : (0 : ℝ) < D.m := HasLogBound.pos D
  -- As `p` does not divide `D.M`, the product of the two level primes, the data are standard for
  -- every `δ`, so lift `j` raises valuations by the diagram divisibility at the empty set.
  have h_raises (x : D.Translations) (hx : x ∈ Ψ.support) (j : ℕ) :
      D.translateDatum x j ∈ (D.liftKernel ϑ j).raises 1 1
        (p ^ (-diagramDivisibilityAt P.d p (P.partner D.towerExp p) D.columnCount (D.n (j + 1)) ∅)) := by
    have h_exponent :
        diagramDivisibilityAt P.d p (P.partner D.towerExp p) D.columnCount (D.n (j + 1)) ∅ =
          diagramDivisibilityAt P.d p (P.partner D.towerExp p) D.columnCount
            (Fintype.card (D.X (j + 1))) ∅ := by rw [card_X]
    rw [h_exponent, liftKernel]
    exact mem_raises_neg_divisibilityBound_of_standardData _ _ _ hp_small.2 norm_star_piMBar_le_one
      (hΨ.translateDatum_mem_standardData hQ hp_N hx j (.inr hp_M))
  have h_free (j : ℕ) (hj : j < D.m) :
      ∀ g : Gf D.E (D.X j), classAut stdRatPoints (D.levelX j) g = ⊥ := by
    apply D.classAut_eq_bot_of_le_chosenLevel inf_le_left
    rw [card_X]
    have hjm := D.n_mono hj.le
    omega
  have h_chain := ThetaLift.gaugeLe_weightedChainSum (D.liftKernel ϑ)
    (r := fun j ↦ -diagramDivisibilityAt P.d p (P.partner D.towerExp p) D.columnCount (D.n (j + 1)) ∅) h_free
    hΨ.isJointlyInvariant (fun x _ ↦ by simpa using hΨ.integral x p hQ ιₚ)
    (fun _ ↦ 1) (fun x hx j _ ↦ h_raises x hx j) v.prop hv.2
  refine h_chain.rpow_mono ?_
  calc
    _ ≤ ∑ j ∈ range D.m, (D.collisionSum p ∅ - D.gain p / D.m + (diagramComparisonLoss P.d p (D.n (j + 1)) D.columnCount (fun e ↦ Equiv.mulLeft (D.placeOfInt (-p ^ e))) ∅ D.x₁ (D.x ^ 60))) := by
      refine sum_le_sum fun j hj ↦ ?_
      have h_bound := le_divisibilityBound_sub_liftDiagramLoss (mem_range.1 hj) hp_small ∅
      simp only [inter_empty, card_empty, Nat.cast_zero, mul_zero, zero_mul, add_zero] at h_bound
      linarith
    _ = _ := by
      simp only [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, diagramComparisonLossSum, collisionLoss]
      rw [mul_sub, mul_div_cancel₀ _ hm_pos.ne']
      ring

end FixedPrime

end New.Data

end
