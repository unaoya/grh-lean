module

public import AutomorphicTheory.AutomorphicForm.Adelic.TraceFormula.PoincareRestrictionEstimate
public import AutomorphicTheory.AutomorphicForm.DiscreteSeries.CuspOscillation
public import Representations.UnitaryGroups.Adelic.Reduction.LatticeTransference

/-!
# Vanishing under Petersson orthogonality to restrictions

Small first minimum gives control by cuspidal oscillation. Large first
minimum gives control by the Poincaré period and the local pairings.

## Relation to the literature

Source: undetermined.
-/

open AutomorphicForm DiscreteSeries Matrix MatrixAlgebra MeasureTheory NumberField NumberFields
  UnitaryGroups

@[expose] public section


noncomputable section

open ComplexConjugate Finset Fintype U Norms.L2Operator

namespace UnitaryGroups.Space.IsForm

/-- When the cusp estimate and the Poincaré restriction estimate each
contract a supremum bound on their respective ranges of first minima,
a form orthogonal to the level restrictions is zero. -/
theorem eq_zero_of_petersson_orthogonal_to_principalLevel_restrictions
    {E n : Type} [Field E] [CMType E] [HasPrimitiveRoot5040 E]
    [Fintype n] [DecidableEq n] [Nonempty n] {s : n → ℤˣ} {V : Space E n s}
    {A L M N : ℕ} [NeZero M] [NeZero N] {β δ R d : ℝ}
    {a : NumberField.RingOfIntegers E} [Fact (a ≠ 0)]
    {l : InfinitePlace E → HCParam s}
    {l' : InfinitePlace E → HCParam (s ⊕ᵥ (1 : Unit → ℤˣ))}
    {ω : GInf E (s ⊕ᵥ (1 : Unit → ℤˣ))}
    (h_pack : PoincareColumnPackingBounds E n A d)
    (h_depth : 0 ≤ R ∧ (∀ w : InfinitePlace E, R ≤ ‖Φ w (a : E)‖) ∧
      d ^ 2 ≤ R * (δ / (M * cuspConst E n N ^ 2)) ^ card n)
    (h_cusp : δ ∈ Set.Ioc 0 1 ∧ (N : 𝓞 E) ∈ differentIdeal ℤ (𝓞 E))
    (h_type : (∀ w : InfinitePlace E, (l w).HasLargeGap (4 * A)) ∧
      (∀ w : InfinitePlace E, (l' w).HasLargeGap (2 * A)) ∧
      (∀ (w : InfinitePlace E) (i : n), |l w i| ≤ L))
    (h_point : 16 ≤ β ∧ ∀ w : InfinitePlace E,
      ‖(ω w : Matrix (n ⊕ Unit) (n ⊕ Unit) ℂ)‖ ^ 2 ≤ β)
    (h_oscillation :
      2 * (∫ z, typeKernelHalfDecayMajorant l A z) *
        √(card (InfinitePlace E) * (100 * (card n + L + 1) ^ 5 * δ)) ≤ 1 / 2)
    (h_pairing :
      let η := ∏ w : InfinitePlace E, ∫ r : USign s, (l w).dsCoeff r *
        conj ((l' w).dsCoeff ((ω w)⁻¹ * inl s 1 r * ω w : USign (s ⊕ᵥ 1)))
      let v := volume.real {r : USign s | ‖(r : Matrix n n ℂ) - 1‖ ≤ 1}
      0 < ‖η‖ ∧ (∫ z, typeKernelHalfDecayMajorant l A z) *
        (((2 * β) ^ (3 * A) * v) ^ card (InfinitePlace E) * (10 / d)) ≤ ‖η‖ / 2)
    {y : G E s → ℂ} (hy : V.IsForm (typeKernel l s) y)
    (hy_level : HasLevel y (principalLevel n M) ∧ HasLevel y (principalLevel n a))
    (h_orth : ∀ φ ∈ levelSpace
        ((V.sum (signedSpace E (1 : Unit → ℤˣ))).formRep (typeKernel l' (s ⊕ᵥ 1)))
        (principalLevel (n ⊕ Unit) a),
      V.petersson y (fun x : G E s ↦ φ (G.inlLine E s x * (ω, 1))) = 0) :
    y = 0 := by
  obtain ⟨h_gap, h_gap', h_entry⟩ := h_type
  obtain ⟨hβ, hω⟩ := h_point
  obtain ⟨hR, hR_arch, h_sep⟩ := h_depth
  have h_rank : 8 * card n ^ 2 < 2 * A := calc
    _ ≤ 8 * (card n + 1) ^ 2 := by
      gcongr
      omega
    _ < A := h_pack.rank_sq_lt
    _ ≤ _ := by omega
  have h_majorant :=
    (integrable_and_integral_typeKernelHalfDecayMajorant_le h_rank h_gap h_entry).1
  have half (S : ℝ) (hS : ∀ g : G E s, ‖y g‖ ≤ S) (x : G E s) : ‖y x‖ ≤ S / 2 := by
    have hS_nonneg := (norm_nonneg (y x)).trans (hS x)
    obtain h_large | h_small :=
      le_or_gt ((δ / (M * cuspConst E n N ^ 2)) ^ card n) (V.move x).firstMinimum
    · have h_separation := h_sep.trans (mul_le_mul_of_nonneg_left h_large hR)
      have h_conv (α : GInf E (s ⊕ᵥ (1 : Unit → ℤˣ))) :
          Integrable (fun r : GInf E s ↦ translatedTypeCoefficient l' α ω (inl s 1 ∘ r)) ∧
          ‖realConv (fun r : GInf E s ↦ translatedTypeCoefficient l' α ω (inl s 1 ∘ r)) y x‖ ≤
            sliceConst A α ω * (S * (10 / d)) := by
        simpa only [mul_assoc] using
          norm_realConv_translatedTypeCoefficient_le_of_petersson_orthogonal
            h_pack h_gap' Fact.out ⟨hR, hR_arch⟩ hy.toIsAutomorphic hy_level.2 h_orth hS
            h_separation α
      have hC : 0 ≤ S * (10 / d) :=
        mul_nonneg hS_nonneg (div_nonneg (by norm_num) (by linarith [h_pack.ten_le]))
      have h_average := hy.norm_mul_restrictionPairing_le h_gap hβ hω x h_majorant hC h_conv
      refine (mul_le_mul_iff_right₀ h_pairing.1).1 ?_
      apply h_average.trans
      convert mul_le_mul_of_nonneg_right h_pairing.2 hS_nonneg using 1 <;> ring
    · have h_small_bound := hy.norm_le_typeKernel_oscillation_of_firstMinimum_lt
        h_gap h_entry h_rank h_cusp.2 (NeZero.ne M) hy_level.1 h_cusp.1 hS h_small
      exact h_small_bound.trans ((mul_le_mul_of_nonneg_right h_oscillation hS_nonneg).trans_eq
        (by ring))
  exact funext fun x ↦
    norm_le_zero_iff.1 (FormalSeries.le_of_halving hy.norm_le_formSupNorm le_rfl (fun S _ hS x ↦ .inl (half S hS x)) x)

end UnitaryGroups.Space.IsForm

end
