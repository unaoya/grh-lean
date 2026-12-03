module

import AutomorphicTheory.AutomorphicForm.General.GaugeLatticeSum

public import New.UpperBound.Divisibility.RestrictedChainValuation
public import New.UpperBound.Divisibility.ExceptionalPrimes.ValuationAtNonSplitPrimes
public import New.YoungDiagram.Sizes.MarkedDiagramCounts
public import New.ThetaLift.UpperRow.ChainDatumExpansion

/-!
# Composite-lift gauge at an exceptional prime
-/

open New Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section

open Module Finset Submodule Real

namespace New

/-- Transfer and low-column costs for the marked chain, less the gain restored
at the erased a-places. The ranks are indexed by the steps of the chain. -/
noncomputable def markedNeighborLoss {E : Type} [Field E] [NumberField E]
    [DecidableEq (NumberField.InfinitePlace E)]
    (Λ : Finset (FinPlace E)) (S A : Finset (NumberField.InfinitePlace E))
    (κ : NumberField.InfinitePlace E → ℕ → ℕ) (rankAt : ℕ → ℕ)
    (m orderBound : ℕ) (transfer restoredPerPlace : ℝ) : ℝ :=
  (∑ j ∈ range m, ((#Λ : ℝ) * transfer +
    orderBound * ∑ σ ∈ S, (lowColumnCount κ (rankAt j) σ : ℝ))) -
    m * (#(A ∩ S) * restoredPerPlace)

end New

namespace New.Data

section FixedPrime

variable {P : Parameters} {D : Data P} {p : ℕ} [hp : Fact p.Prime] [PadicPlace p]
  {Λ : Finset (FinPlace D.E)}

variable {ϑ : D.TameChar} {Ψ : D.Translations →₀ ℂ} {bound : ℝ}

/-- The marked transfer and the low columns together cost at most `2 f a / p` after
crediting the amount at erased a-places. -/
lemma IsMarked.markedNeighborLoss_le (hΛ : D.IsMarked Λ) :
    markedNeighborLoss (E := D.E) Λ (placesInducing Λ) D.aPlaces D.columnCount
        (fun j ↦ D.n (j + 1)) D.m (D.ceilLogLifts p) (D.transferExponent p) (D.a / D.x₁) ≤ 2 * D.f * D.a / p := by
  have hm : (D.m : ℝ) ≠ 0 := (HasLogBound.pos D).ne'
  have h_term (j : ℕ) (hj : j < D.m) :
      (#Λ : ℝ) * D.transferExponent p + D.ceilLogLifts p * (∑ σ ∈ placesInducing Λ,
        (lowColumnCount D.columnCount (D.n (j + 1)) σ : ℝ)) ≤
          2 * D.f * D.a / p / D.m + #(D.aPlaces ∩ placesInducing Λ) * (D.a / D.x₁) := by
    -- The size of `p < x₁`, as an instance for `D.le_of_hasLogBound`.
    have hp_size : D.HasLogUpper p D.logX₁ :=
      D.hasLogUpper_of_le_of_nonneg hΛ.isSmallNonsplit.1.le p.cast_nonneg
    have hp_pos : 0 < p := hp.1.pos
    have h_place (σ : D.Φ) (hσ : σ ∈ placesInducing Λ) :
        D.ceilLogLifts p * (lowColumnCount D.columnCount (D.n (j + 1)) σ : ℝ) ≤ D.a / p / D.m + ite (σ ∈ D.aPlaces) (D.a / D.x₁)
          0 := by
      obtain ⟨h_inert, -, h_odd, h_order⟩ := hΛ.isExceptional
      -- A place inducing a prime of `Λ` is not a b-place, so it has about `a / x₁` low columns.
      grw [lowColumns_le hj σ, hΛ.cast_weight_eq σ (.inl (by simpa using hσ))]
      obtain hpm | hmp := le_total p D.m
      · grw [hpm]
        split <;> simpa using D.le_of_hasLogBound
      · -- Here `ceilLogLifts p = 1`, so the odd number `o₀ p ≤ ceilLogLifts p` is `1`: the orbit of
        -- the a-place that induces `inducedPlace σ` under `-p` consists of a-places, and `σ` lies on
        -- it.
        have h_one : D.ceilLogLifts p = 1 := Nat.clog_eq_one D.nat_le_of_hasLogBound hmp
        have h_aPlace : σ ∈ D.aPlaces := by
          have h_induced : inducedPlace σ ∈ Λ := by simpa using hσ
          obtain ⟨τ, ha, hind⟩ := hΛ.inducingAPlace_spec h_induced
          grind [inducedPlace_eq_or_star_iff, aPlaces, one_pow, o₀,
            orderOf_eq_one_iff]
        grw [h_one, ite_eq_left h_aPlace, add_comm]
        simpa using D.le_of_hasLogBound
    grw [mul_sum, sum_le_sum h_place, hΛ.card_le, transferExponent]
    have h_count : #(placesInducing Λ) ≤ D.f := card_le_univ _
    have h_transfer :
        (D.f ^ 2 * D.ceilLogLifts p * (D.n D.m + D.ceilLogLifts p) * p : ℝ) ≤
          D.f * D.a / D.m := D.le_of_hasLogBound
    have h_places : (↑(#(placesInducing Λ)) * D.a / D.m : ℝ) ≤ D.f * D.a / D.m := by
      gcongr
    suffices (D.f ^ 2 * D.ceilLogLifts p * (D.n D.m + D.ceilLogLifts p) * p +
        #(placesInducing Λ) * D.a / D.m : ℝ) ≤ 2 * D.f * D.a / D.m by
      simpa [inter_comm, ← add_assoc, sum_add_distrib, field] using this
    exact (add_le_add h_transfer h_places).trans_eq (by ring)
  unfold markedNeighborLoss
  apply sub_le_iff_le_add.2
  calc
    _ ≤ ∑ _j ∈ range D.m, (2 * D.f * D.a / p / D.m +
      #(D.aPlaces ∩ placesInducing Λ) * (D.a / D.x₁)) :=
      sum_le_sum fun j hj ↦ h_term j (mem_range.1 hj)
    _ = _ := by simp only [sum_const, card_range, nsmul_eq_mul, mul_add, mul_div_cancel₀ _ hm]

/-- On the image of the marked Hecke product, the chain loses the diagram comparison sum and
the transfers and low columns at the mark, after crediting the erased a-places. -/
theorem IsWeakChainDatum.gaugeLe_chain_of_isFullMark (hΨ : IsWeakChainDatum ϑ Ψ bound)
    (hQ : p.Coprime ϑ.normQ)
    {v : D.SourceForm} (hv : v ∈ D.IntegralSourceForm) (hΛ : D.IsFullMark Λ) :
    GaugeLe 1 (p ^ (diagramComparisonLossSum P.d p D.m (fun j ↦ D.n (j + 1)) D.columnCount
      (fun e ↦ Equiv.mulLeft (D.placeOfInt (-p ^ e))) ∅ D.x₁ (D.x ^ 60)
      + markedNeighborLoss (E := D.E) Λ (placesInducing Λ) D.aPlaces D.columnCount
        (fun j ↦ D.n (j + 1)) D.m (D.ceilLogLifts p) (D.transferExponent p) (D.a / D.x₁) - D.gain p))
      (chainCombination ϑ Ψ D.translateDatum D.m ((hΛ.scaledHeckeOperatorProduct ^ D.m) v).val) := by
  have hm : (D.m : ℝ) ≠ 0 := (HasLogBound.pos D).ne'
  have h_ne : p ≠ P.d := ne_of_chiK_ne_zero (by simp [hΛ.isExceptional.chiK_eq_neg_one])
  refine (hΨ.gaugeLe_chain_scaledHeckeOperator_pow hQ hΛ.toIsMarked hv).rpow_mono ?_
  calc
    _ ≤ ∑ j ∈ range D.m, ((#Λ : ℝ) * D.transferExponent p +
        D.ceilLogLifts p * (∑ σ ∈ placesInducing Λ,
          (lowColumnCount D.columnCount (D.n (j + 1)) σ : ℝ)) +
        (diagramComparisonLoss P.d p (D.n (j + 1)) D.columnCount (fun e ↦ Equiv.mulLeft (D.placeOfInt (-p ^ e))) ∅ D.x₁ (D.x ^ 60)) -
        (#(D.aPlaces ∩ placesInducing Λ) * (D.a / D.x₁) + D.gain p / D.m)) := by
      refine sum_le_sum fun j hj ↦ ?_
      have h_bound := le_divisibilityBound_sub_liftDiagramLoss (mem_range.1 hj)
        hΛ.isSmallNonsplit (placesInducing Λ)
      have h_diagram : (diagramComparisonLoss P.d p (D.n (j + 1)) D.columnCount (fun e ↦ Equiv.mulLeft (D.placeOfInt (-p ^ e))) (placesInducing Λ) D.x₁ (D.x ^ 60)) = (diagramComparisonLoss P.d p (D.n (j + 1)) D.columnCount (fun e ↦ Equiv.mulLeft (D.placeOfInt (-p ^ e))) ∅ D.x₁ (D.x ^ 60)) := by
        simp [diagramComparisonLoss, h_ne]
      rw [hΛ.collisionSum_placesInducing_eq_zero, h_diagram, piPrimeValuation_of_ne h_ne] at h_bound
      simp only [neighborLiftGaugeExponent, Nat.cast_sum]
      linarith
    _ = _ := by
      simp only [sum_sub_distrib, sum_add_distrib, sum_const, card_range, nsmul_eq_mul,
        diagramComparisonLossSum, markedNeighborLoss]
      rw [mul_div_cancel₀ _ hm]
      ring

open scoped Pointwise in
/-- On the source module `Y ^ m M + p ^ j_p M`, the chain at the terminal rank has gauge at most
`p` raised to the diagram comparison loss plus the nonnegative part of the marked neighbor loss,
less the gain, when `p` is prime to the twist modulus norm `ϑ.normQ`.
The module `M` consists of source forms integral at the embedding `ιₚ`, and
`j_p = collisionExponent p = ⌈2 m f a / p⌉`. The operator `Y` is the product of the
Hecke operators at the full mark `Λ`, scaled at each `l ∈ Λ` by `p ^ heckeScalingExponent l`.
A full mark at `p < x₁` is disjoint from its conjugate, consists of primes induced by a-places,
and contains the prime of each a-place or its conjugate. The weak datum `Ψ` gives the
expanded chain of `m` single theta lifts ending at `X_m`. -/
lemma IsWeakChainDatum.gaugeLe_chain_on_fullMarkModule (hΨ : IsWeakChainDatum ϑ Ψ bound)
    (hQ : p.Coprime ϑ.normQ) (hΛ : D.IsFullMark Λ) {φ : D.SourceForm}
    (hφ : φ ∈ D.IntegralSourceForm.map (hΛ.scaledHeckeOperatorProduct ^ D.m) ⊔
      (p : embValRing) ^ D.collisionExponent p • D.IntegralSourceForm) :
    GaugeLe 1 (p ^ (diagramComparisonLossSum P.d p D.m (fun j ↦ D.n (j + 1)) D.columnCount
      (fun e ↦ Equiv.mulLeft (D.placeOfInt (-p ^ e))) ∅ D.x₁ (D.x ^ 60)
      + max 0 (markedNeighborLoss (E := D.E) Λ (placesInducing Λ) D.aPlaces D.columnCount
        (fun j ↦ D.n (j + 1)) D.m (D.ceilLogLifts p) (D.transferExponent p) (D.a / D.x₁)) - D.gain p))
      (chainCombination ϑ Ψ D.translateDatum D.m φ.val) := by
  let chainMap := (chainCombination ϑ Ψ D.translateDatum D.m).comp
    D.SourceForm.subtype
  refine (GaugeLe.rpow_of_mem_sup chainMap
    (a := diagramComparisonLossSum P.d p D.m (fun j ↦ D.n (j + 1)) D.columnCount
      (fun e ↦ Equiv.mulLeft (D.placeOfInt (-p ^ e))) ∅ D.x₁ (D.x ^ 60)
      + markedNeighborLoss (E := D.E) Λ (placesInducing Λ) D.aPlaces D.columnCount
        (fun j ↦ D.n (j + 1)) D.m (D.ceilLogLifts p) (D.transferExponent p) (D.a / D.x₁) - D.gain p)
    (b := diagramComparisonLossSum P.d p D.m (fun j ↦ D.n (j + 1)) D.columnCount
      (fun e ↦ Equiv.mulLeft (D.placeOfInt (-p ^ e))) ∅ D.x₁ (D.x ^ 60) - D.gain p) ?_ ?_ hφ).rpow_mono ?_
  · rintro _ ⟨u, hu, rfl⟩
    exact hΨ.gaugeLe_chain_of_isFullMark hQ hu hΛ
  · rintro _ ⟨v, hv, rfl⟩
    have hp_pos : (0 : ℝ) < p := mod_cast hp.1.pos
    have h_paid : D.collisionLoss p ≤ D.collisionExponent p :=
      mul_collisionSum_le_collisionExponent
    have h_norm : ‖ιₚ ((p : ℂ) ^ D.collisionExponent p)‖ = p ^ (-D.collisionExponent p : ℝ) := by
      simp [norm_p_eq_inv, rpow_neg]
    have h_chain : GaugeLe 1
        (p ^ (D.collisionLoss p + diagramComparisonLossSum P.d p D.m
          (fun j ↦ D.n (j + 1)) D.columnCount (fun e ↦ Equiv.mulLeft (D.placeOfInt (-p ^ e)))
          ∅ D.x₁ (D.x ^ 60) - D.gain p))
        (chainMap v) := hΨ.gaugeLe_chain_collisionSum hQ hv hΛ.isSmallNonsplit
    have h_scaled := h_chain.smul ((p : ℂ) ^ D.collisionExponent p)
    rw [h_norm, ← rpow_add hp_pos, ← map_smul] at h_scaled
    exact h_scaled.rpow_mono (by linarith)
  exact max_le
    (by linarith [le_max_right 0 (markedNeighborLoss (E := D.E) Λ (placesInducing Λ) D.aPlaces
      D.columnCount (fun j ↦ D.n (j + 1)) D.m (D.ceilLogLifts p) (D.transferExponent p) (D.a / D.x₁))])
    (by linarith [le_max_left 0 (markedNeighborLoss (E := D.E) Λ (placesInducing Λ) D.aPlaces
      D.columnCount (fun j ↦ D.n (j + 1)) D.m (D.ceilLogLifts p) (D.transferExponent p) (D.a / D.x₁))])

end FixedPrime

end New.Data

end
