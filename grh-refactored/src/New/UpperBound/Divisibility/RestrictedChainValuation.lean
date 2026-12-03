module

public import AutomorphicTheory.AutomorphicForm.General.GaugeBounds
public import New.ThetaLift.UpperRow.ChainValuation
public import New.UpperBound.Divisibility.StandardLiftValuation

/-!
# Gauge bounds for the restricted chain of lifts
-/

open New Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section

open Module Finset Submodule Real

/-- For `m ≠ 0`, a sum of `m` terms is at most `R` when each term is at most `R / m`. -/
lemma New.sum_range_le_of_le_div {m : ℕ} (hm : (m : ℝ) ≠ 0) {r : ℕ → ℝ} {R : ℝ}
    (h : ∀ j ∈ range m, r j ≤ R / m) : ∑ j ∈ range m, r j ≤ R := by
  calc _ ≤ ∑ _j ∈ range m, R / m := sum_le_sum h
    _ = R := by rw [sum_const, card_range, nsmul_eq_mul, mul_div_cancel₀ _ hm]

namespace New.Data

section FixedPrime

variable {P : Parameters} {D : Data P} {p : ℕ} [hp : Fact p.Prime] [PadicPlace p]
  {Λ : Finset (FinPlace D.E)}

/-! ## The valuation of the chains of lifts of a weak chain datum -/

variable {ϑ : D.TameChar} {Ψ : D.Translations →₀ ℂ} {bound : ℝ}

/-- Let `Ψ` be a weak chain datum for the twist `ϑ`: coefficients, subject to integrality and
invariance conditions, of tuples `x` of translations. The datum `translateDatum x j` of the `j`-th
theta lift is the normalised vacuum vector translated by `x j`. That it lies in
`raises 1 1 (p ^ r j)` says that this lift, with both gauges based at the identity, multiplies
`p`-adic gauges by at most `p ^ r j`. Suppose this holds for every `x` in the support of `Ψ`, that
`p ≠ D.N`, and that `p` is prime to `ϑ.normQ`, the product of the norms of the places in the set Q
of `ϑ`. Then `restrictedChain ϑ Ψ`, the combination with coefficients `Ψ` of chains of `D.m` lifts,
sends an integral source form to a form of gauge at most `p ^ ∑ j < D.m, r j`. -/
lemma IsWeakChainDatum.gaugeLe_restrictedChain_of_mem_raises (hΨ : IsWeakChainDatum ϑ Ψ bound)
    (hQ : p.Coprime ϑ.normQ) (hN : p ≠ D.N) {r : ℕ → ℝ}
    (h_raises : ∀ x ∈ Ψ.support, ∀ j : ℕ,
      D.translateDatum x j ∈ (D.liftKernel ϑ j).raises 1 1 (p ^ r j))
    {v : D.SourceForm} (hv : v ∈ D.IntegralSourceForm) :
    GaugeLe 1 (p ^ ∑ j ∈ range D.m, r j) (restrictedChain ϑ Ψ v) := by
  exact GaugeLe.restrictToY D hN (hΨ.gaugeLe_chain hQ (t := 1) (by simp) (d := 1)
    (fun x hx j _ ↦ h_raises x hx j) hv.2)

/-- Let `Ψ` be a weak chain datum for the twist `ϑ`: coefficients, subject to integrality and
invariance conditions, of tuples of translations. Let `p` be a prime prime to the norm of the level
of `ϑ` and different from the level `N` and from `d`, the prime parameter that defines the quadratic
character `χ_K`. Then `restrictedChain ϑ Ψ`, the combination with coefficients `Ψ` of chains of `m`
theta lifts, sends an integral source form `v` to an integral form: in `GaugeLe 1 1`, the first `1`
is the base point, the second the bound on the `p`-adic gauge. -/
lemma IsWeakChainDatum.gaugeLe_restrictedChain_one (hΨ : IsWeakChainDatum ϑ Ψ bound)
    (hQ : p.Coprime ϑ.normQ) {v : D.SourceForm}
    (hv : v ∈ D.IntegralSourceForm) (hN : p ≠ D.N) (hd : p ≠ P.d) :
    GaugeLe 1 1 (restrictedChain ϑ Ψ v) := by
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
  simpa only [sum_const_zero, rpow_zero] using
    hΨ.gaugeLe_restrictedChain_of_mem_raises hQ hN h_raises hv

/-- Let `Ψ` be a weak chain datum for the twist `ϑ`, and `p < x₁` a non-split prime
(`IsSmallNonsplit`) prime to the norm of the level of `ϑ`. For an integral source form `v`, the
image under the combination `restrictedChain ϑ Ψ` of chains of `m` theta lifts has valuation at
least `gain p - chainDiagramLoss p - collisionLoss p`. -/
lemma IsWeakChainDatum.gaugeLe_restrictedChain_collisionSum (hΨ : IsWeakChainDatum ϑ Ψ bound)
    (hQ : p.Coprime ϑ.normQ)
    {v : D.SourceForm} (hv : v ∈ D.IntegralSourceForm) (hp_small : D.IsSmallNonsplit p) :
    GaugeLe 1 (p ^ (D.collisionLoss p + D.chainDiagramLoss p - D.gain p)) (restrictedChain ϑ Ψ v) := by
  obtain ⟨hp_M, hp_N, -⟩ := hp_small.not_dvd_M_mul_N
  have hm_pos : (0 : ℝ) < D.m := HasLogBound.pos D
  -- As `p` does not divide `D.M`, the product of the two level primes, the data are standard for
  -- every `δ`, so lift `j` raises valuations by `divisibilityBound p j ∅`.
  have h_raises (x : D.Translations) (hx : x ∈ Ψ.support) (j : ℕ) :
      D.translateDatum x j ∈ (D.liftKernel ϑ j).raises 1 1 (p ^ (-D.divisibilityBound p j ∅)) :=
    D.mem_raises_neg_divisibilityBound hp_small.2 ϑ
      (hΨ.translateDatum_mem_standardData hQ hp_N hx j (.inr hp_M))
  refine (hΨ.gaugeLe_restrictedChain_of_mem_raises hQ hp_N h_raises hv).rpow_mono ?_
  calc
    _ ≤ ∑ j ∈ range D.m, (D.collisionSum p ∅ - D.gain p / D.m + D.liftDiagramLoss p j ∅) := by
      refine sum_le_sum fun j hj ↦ ?_
      have h_bound := le_divisibilityBound_sub_liftDiagramLoss (mem_range.1 hj) hp_small ∅
      simp only [inter_empty, card_empty, Nat.cast_zero, mul_zero, zero_mul, add_zero] at h_bound
      linarith
    _ = _ := by
      simp only [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, chainDiagramLoss, collisionLoss]
      rw [mul_sub, mul_div_cancel₀ _ hm_pos.ne']
      ring

/-- The collision exponent pays for the full collision loss. Let `Ψ` be a weak chain datum for
the twist `ϑ`, and `p < x₁` a non-split prime (`IsSmallNonsplit`) prime to the norm of the
level of `ϑ`. For an integral source form `v` and
`j_p = D.collisionExponent p = ⌈2 m f a / p⌉`, the image of `p ^ j_p • v` under the combination
`restrictedChain ϑ Ψ` of chains of `m` theta lifts has valuation at least `gain p - chainDiagramLoss p`. -/
lemma IsWeakChainDatum.gaugeLe_pow_collisionExponent_smul (hΨ : IsWeakChainDatum ϑ Ψ bound)
    (hQ : p.Coprime ϑ.normQ) {v : D.SourceForm} (hv : v ∈ D.IntegralSourceForm)
    (hp_small : D.IsSmallNonsplit p) :
    GaugeLe 1 (p ^ (D.chainDiagramLoss p - D.gain p))
      (restrictedChain ϑ Ψ ((p : ℂ) ^ D.collisionExponent p • v)) := by
  have hp_pos : (0 : ℝ) < p := mod_cast hp.1.pos
  -- Every collision `(τ, e)` has `e ≥ 1`, so `j_p` pays for the collisions of all `m` lifts.
  have h_paid : D.collisionLoss p ≤ D.collisionExponent p :=
    mul_collisionSum_le_collisionExponent
  have h_norm : ‖ιₚ ((p : ℂ) ^ D.collisionExponent p)‖ = p ^ (-D.collisionExponent p : ℝ) := by
    simp [norm_p_eq_inv, rpow_neg]
  have h_gauge :
      GaugeLe 1 (p ^ (-D.collisionExponent p + (D.collisionLoss p + D.chainDiagramLoss p - D.gain p)))
        ((p : ℂ) ^ D.collisionExponent p • restrictedChain ϑ Ψ v) := by
    rw [rpow_add hp_pos, ← h_norm]
    exact (hΨ.gaugeLe_restrictedChain_collisionSum hQ hv hp_small).smul _
  rw [map_smul]
  exact h_gauge.rpow_mono (by linarith)

end FixedPrime

end New.Data

end
