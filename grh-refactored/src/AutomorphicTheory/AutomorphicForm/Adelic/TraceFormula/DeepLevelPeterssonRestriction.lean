module

public import AutomorphicTheory.AutomorphicForm.Adelic.TraceFormula.PeterssonRestrictionVanishing

/-!
# Petersson vanishing at a deep principal level

The size bounds on the restriction test yield the cusp and Poincaré halving estimates.
-/

open Analysis AutomorphicForm DiscreteSeries Matrix MatrixAlgebra MeasureTheory NumberField NumberFields
  UnitaryGroups Weil
open ComplexConjugate Finset Fintype U Norms.L2Operator

@[expose] public section


namespace UnitaryGroups.Space

/-- Numerical hypotheses for a deep principal level with generator `a` over the CM field `E`.
The constants control the volume of the local restriction test, the cusp estimate at level `M`,
and the depth of the level of the test forms. -/
structure HasDeepLevelSizes (E n : Type) [Field E] [CMType E] [Fintype n]
    (M conductor : ℕ) (a : RingOfIntegers E) (A L N : ℕ)
    (β m : ℝ) : Prop where
  /-- `A` is large against the square of the rank. -/
  rank_sq_lt : 8 * (card n + 1) ^ 2 < A
  /-- `A` exceeds the exponent `N` of the lower bound for the local pairings. -/
  exponent_lt : N < A
  /-- `A` exceeds by `2` or more the real dimension of a space of rank `card n + 1` over `E ⊗ ℝ`. -/
  dim_le : 2 * card (InfinitePlace E) * (card n + 1) + 2 ≤ A
  /-- `β` bounds the constant of the cusp estimate: `M` is the level and `cuspConst` depends on
  the rank and on the number `conductor` in the different of `E`. -/
  cuspConst_sq_le : M * cuspConst E n conductor ^ 2 ≤ β
  /-- `β` bounds `2000 * (card n + L + 1)^6`, which controls both the local Lipschitz constant
  and the polynomial factor in the integral of the local tail. -/
  rank_pow_le : 2000 * (card n + L + 1) ^ 6 ≤ β
  /-- `β` bounds the number of infinite places. -/
  places_le : card (InfinitePlace E) ≤ β
  /-- `m` is at least a large power of `β`. -/
  pow_le : β ^ (20 * A * (card (InfinitePlace E) + 1)) ≤ m
  /-- The level is deep: its generator is large at every infinite place. -/
  pow_le_norm_generator : ∀ w : NumberField.InfinitePlace E,
    m ^ (3 * card n + 2) ≤ ‖Φ w (a : E)‖

variable {E n : Type} [Field E] [CMType E] [Fintype n] {M conductor A L N : ℕ}
  {a : RingOfIntegers E} {β m : ℝ}

namespace HasDeepLevelSizes

lemma sixteen_le
    (h_size : HasDeepLevelSizes E n M conductor a A L N β m) : 16 ≤ β :=
  h_size.rank_pow_le.trans' (mod_cast by lia)

/-- The size conditions for the deep level force the constant `β` to be at most the radius `m`,
which is at least a power of `β`. -/
lemma beta_le_m (h_size : HasDeepLevelSizes E n M conductor a A L N β m) :
    β ≤ m := by
  have one_le : 1 ≤ β := by linarith [h_size.sixteen_le]
  have hA : N < A := h_size.exponent_lt
  exact (le_self_pow₀ one_le (by lia)).trans h_size.pow_le

/-- The comparison of constants for the integral of the kernel majorant. Of the size conditions for
the deep level it uses `8 (card n + 1)² < A`, `N < A`, `2000 (card n + L + 1)⁶ ≤ β` and
`β ^ (20 A (card (InfinitePlace E) + 1)) ≤ m`. The left side is the `card (InfinitePlace E)`-th power of the local integral bound
`integral_tail_le`. In the denominator, `16 * β` is used in the halving estimate, and
`(β ^ N * (2 * β) ^ (3 * A)) ^ card (InfinitePlace E)` accounts for the local period and growth estimates. -/
lemma pow_places_le_div
    (h_size : HasDeepLevelSizes E n M conductor a A L N β m) :
    (8 * (2000 * (card n + L + 1) ^ 6) ^ (2 * card n ^ 2) * 2 ^ (2 * A)) ^ card (InfinitePlace E) ≤
      m / (16 * β) / (β ^ N * (2 * β) ^ (3 * A)) ^ card (InfinitePlace E) := by
  have hA : 8 * (card n + 1) ^ 2 < A := h_size.rank_sq_lt
  have hN : N < A := h_size.exponent_lt
  have hβ₁₆ : 16 ≤ β := h_size.sixteen_le
  have exponent_le : 1 + 2 * card n ^ 2 + 2 * A + (N + 2 * (3 * A)) ≤ 20 * A := by nlinarith
  rw [le_div_iff₀ (by positivity), le_div_iff₀ (by positivity)]
  calc
    _ ≤ (β * β ^ (2 * card n ^ 2) * β ^ (2 * A)) ^ card (InfinitePlace E) * (β ^ N * (β * β) ^ (3 * A)) ^ card (InfinitePlace E) *
        (β * β) := by
      gcongr
      exacts [by linarith, h_size.rank_pow_le, by linarith, by linarith]
    _ = β ^ ((1 + 2 * card n ^ 2 + 2 * A + (N + 2 * (3 * A))) * card (InfinitePlace E) + 2) := by ring
    _ ≤ β ^ (20 * A * (card (InfinitePlace E) + 1)) :=
      pow_le_pow_right₀ (by linarith) (by nlinarith [Nat.mul_le_mul_right (card (InfinitePlace E)) exponent_le])
    _ ≤ m := h_size.pow_le

end HasDeepLevelSizes

variable [HasPrimitiveRoot5040 E] [NeZero M] [NeZero conductor] [Fact (a ≠ 0)]
  [DecidableEq n] [Nonempty n] {s : n → ℤˣ} {V : Space E n s} {K : Subgroup (Gf E n)}

/-- A form with level `K` vanishes if it is orthogonal to the deep principal-level restrictions
at the archimedean point `ω`, under the given depth and local pairing bounds. -/
theorem eq_zero_of_deepLevel_petersson_restrictions {t : n ⊕ Unit → ℤˣ}
    {l : InfinitePlace E → HCParam s}
    {l' : InfinitePlace E → HCParam t} {h_signs : s ⊕ᵥ 1 = t}
    (h_gap : ∀ w : InfinitePlace E, (l w).HasLargeGap (4 * A))
    (h_gap' : ∀ w : InfinitePlace E, (l' w).HasLargeGap (2 * A))
    (h_entry : ∀ (w : InfinitePlace E) (i : n), |l w i| ≤ L)
    (h_sizes : HasDeepLevelSizes E n M conductor a A L N β m)
    (h_shallow : principalLevel n (M : RingOfIntegers E) ≤ K)
    (h_deep : principalLevel n a ≤ K)
    (h_different : (conductor : RingOfIntegers E) ∈ differentIdeal ℤ (RingOfIntegers E))
    (ω : GInf E (s ⊕ᵥ (1 : Unit → ℤˣ)))
    (h_place : ∀ w : InfinitePlace E,
      ‖(ω w : Matrix (n ⊕ Unit) (n ⊕ Unit) ℂ)‖ ^ 2 ≤ β ∧
      volume.real {r : USign s | ‖(r : Matrix n n ℂ) - 1‖ ≤ 1} ≤ β ^ N *
        ‖∫ r : USign s, (l w).dsCoeff r *
          conj ((toHCParam (s ⊕ᵥ 1) (l' w)).dsCoeff
            ((ω w)⁻¹ * inl s 1 r * ω w : USign (s ⊕ᵥ (1 : Unit → ℤˣ))))‖) :
    let g : GInf E t := h_signs ▸ ω
    ∀ y ∈ levelSpace (V.formRep (typeKernel l s)) K,
      (∀ φ ∈ levelSpace
          (((V.sum (signedSpace E 1)).reindex (.refl (n ⊕ Unit)) h_signs).formRep
            (typeKernel l' t))
          (principalLevel (n ⊕ Unit) a),
        V.petersson y
          (fun x : G E s ↦ φ (G.reindex (.refl (n ⊕ Unit)) h_signs (.sum (x, 1)) * (g, 1))) = 0) →
      y.val = 0 := by
  subst h_signs
  dsimp only
  intro y hy_level h_orth
  have hβ₁₆ := h_sizes.sixteen_le
  have m_ge := hβ₁₆.trans h_sizes.beta_le_m
  have level {b : RingOfIntegers E} (hb : principalLevel n b ≤ K) :
      HasLevel y.val (principalLevel n b) :=
    fun k hk ↦ (mem_levelSpace_formRep_iff.1 hy_level) k (hb hk)
  have h_sep : m ^ 2 ≤ m ^ (3 * card n + 2) *
      (m⁻¹ ^ 2 / (M * cuspConst E n conductor ^ 2)) ^ card n := by
    have const_le : M * cuspConst E n conductor ^ 2 ≤ m :=
      h_sizes.cuspConst_sq_le.trans h_sizes.beta_le_m
    have const_pos : 0 < M * cuspConst E n conductor ^ 2 := by
      grw [← one_le_cuspConst]
      simp [NeZero.pos]
    calc m ^ 2
      _ = m ^ (3 * card n + 2) * (m⁻¹ ^ 2 / m) ^ card n := by
        have h_inv : m⁻¹ ^ 2 / m = (m ^ 3)⁻¹ := by field
        rw [h_inv, inv_pow, ← pow_mul, pow_add]
        field
      _ ≤ _ := by grw [const_le]
  have h_rank := h_sizes.rank_sq_lt
  have integral_major := (integrable_and_integral_typeKernelHalfDecayMajorant_le
    (by lia) h_gap h_entry).2.trans h_sizes.pow_places_le_div
  have h_oscillation :
      2 * (∫ z, typeKernelHalfDecayMajorant l A z) *
        √(card (InfinitePlace E) * (100 * (card n + L + 1) ^ 5 * m⁻¹ ^ 2)) ≤ 1 / 2 := by
    have integral_le : ∫ z, typeKernelHalfDecayMajorant l A z ≤ m / (16 * β) :=
      integral_major.trans (div_le_self (by positivity) (by bound))
    have h_count : (card (InfinitePlace E) : ℝ) ≤ β := h_sizes.places_le
    have h_local : (100 * (card n + L + 1) ^ 5 : ℝ) ≤ β :=
      h_sizes.rank_pow_le.trans' (mod_cast by lia)
    have h_ratio : √(card (InfinitePlace E) *
        (100 * (card n + L + 1) ^ 5 * m⁻¹ ^ 2)) ≤ β / m := by
      refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
      calc _ ≤ β * (β * m⁻¹ ^ 2) := by grw [h_count, h_local]
        _ = _ := by ring
    calc
      _ ≤ 2 * (m / (16 * β)) * (β / m) := by grw [integral_le, h_ratio]
      _ = 1 / 8 := by field
      _ ≤ _ := by norm_num
  let v : ℝ := volume.real {r : USign s | ‖(r : Matrix n n ℂ) - 1‖ ≤ 1}
  let η : ℂ := ∏ w : InfinitePlace E, ∫ r : USign s, (l w).dsCoeff r *
    conj ((l' w).dsCoeff ((ω w)⁻¹ * inl s 1 r * ω w : USign (s ⊕ᵥ 1)))
  have v_pos : 0 < v := ENNReal.toReal_pos (measure_sublevel_ne_zero volume (by simp))
    (measure_ball_ne_top_of_isProperMap volume .monoidHom_id 1)
  have η_ge : (v / β ^ N) ^ card (InfinitePlace E) ≤ ‖η‖ := by
    simp only [η, norm_prod]
    grw [← fun w ↦ (div_le_iff₀' (by bound)).2 (h_place w).2]
    simp [div_pow, v]
  have h_pairing : 0 < ‖η‖ ∧ (∫ z, typeKernelHalfDecayMajorant l A z) *
      (((2 * β) ^ (3 * A) * v) ^ card (InfinitePlace E) * (10 / m)) ≤ ‖η‖ / 2 := by
    have h_ratio : 10 / (16 * β) ≤ (1 / 2 : ℝ) :=
      (div_le_iff₀ (by positivity)).2 (by linarith)
    refine ⟨(by positivity : 0 < (v / β ^ N) ^ card (InfinitePlace E)).trans_le η_ge, ?_⟩
    calc
      _ ≤ m / (16 * β) / (β ^ N * (2 * β) ^ (3 * A)) ^ card (InfinitePlace E) *
          (((2 * β) ^ (3 * A) * v) ^ card (InfinitePlace E) * (10 / m)) := by grw [integral_major]
      _ = (v / β ^ N) ^ card (InfinitePlace E) * (10 / (16 * β)) := by
        simp [field, mul_pow, div_pow]
      _ ≤ (v / β ^ N) ^ card (InfinitePlace E) / 2 := by
        simpa only [div_eq_mul_inv, mul_assoc, one_mul] using
          mul_le_mul_of_nonneg_left h_ratio (by positivity : 0 ≤ (v / β ^ N) ^ card (InfinitePlace E))
      _ ≤ ‖η‖ / 2 := by grw [η_ge]
  exact y.prop.eq_zero_of_petersson_orthogonal_to_principalLevel_restrictions
    (M := M) (N := conductor) (a := a)
    (δ := m⁻¹ ^ 2) (d := m) (R := m ^ (3 * card n + 2))
    ⟨h_sizes.dim_le, h_sizes.rank_sq_lt, h_sizes.places_le.trans h_sizes.beta_le_m, by linarith⟩
    ⟨by positivity, h_sizes.pow_le_norm_generator, h_sep⟩
    ⟨⟨by positivity, by bound⟩, h_different⟩
    ⟨h_gap, h_gap', h_entry⟩ ⟨hβ₁₆, fun w ↦ (h_place w).1⟩ h_oscillation h_pairing
    ⟨level h_shallow, level h_deep⟩
    h_orth

end UnitaryGroups.Space

end
