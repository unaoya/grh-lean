module

public import AutomorphicTheory.AutomorphicForm.Adelic.AutomorphicForms.RealConvolution
public import AutomorphicTheory.AutomorphicForm.Adelic.TraceFormula.PoincareRestrictionPeriod
public import Representations.UnitaryGroups.Adelic.Reduction.FirstMinimumShortBases
public import Representations.UnitaryGroups.Adelic.UnitaryArithmetic.CongruenceLevels
public import Representations.DiscreteSeries.FlenstedJensen.SquareIntegrability
public import Representations.DiscreteSeries.Haar.TotalMass
public import Foundations.Analysis.General.Analysis.PackingAndSobolev
public import Foundations.LinearAlgebra.General.LinearAlgebra.BlockEmbeddings
public import AutomorphicTheory.AutomorphicForm.Adelic.TraceFormula.QuotientPeriods

/-!
# Periods of Poincaré series of deep level

The rational cosets meeting the level condition are indexed by well-separated last columns.
A packing bound for these columns bounds the error in replacing the period by its identity term.

## Relation to the literature

Source: undetermined.
-/

open Analysis AutomorphicForm ClassField DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields SchurModule ThetaFunction UnitaryGroups Weil

@[expose] public section


namespace AutomorphicForm

open MeasureTheory Matrix Space G EuclideanSpace Fintype Set Measure Subtype U Norms.L2Operator
  ComplexConjugate

section RealSlices

open DiscreteSeries.Exchange MatrixAlgebra.Exchange NumberFields.Exchange UnitaryGroups.Exchange in
/-- The constant in the decay of the slices of `translatedTypeCoefficient l α ω`: the product over the
infinite places `w` of `(2 (‖α w‖ ‖ω w‖)²) ^ A` and `16 ^ A` times the volume of the unit ball
around `1` in `U(s)`. -/
noncomputable def sliceConst {E : Type*} {n : Type} {s : n → ℤˣ} [Field E]
    [CMType E] [Fintype n] [DecidableEq n] (A : ℕ) (α ω : GInf E (s ⊕ᵥ (1 : Unit → ℤˣ))) : ℝ :=
  ∏ w : NumberField.InfinitePlace E,
    (2 * (‖(α w : Matrix (n ⊕ Unit) (n ⊕ Unit) ℂ)‖ *
      ‖(ω w : Matrix (n ⊕ Unit) (n ⊕ Unit) ℂ)‖) ^ 2) ^ A *
    (16 ^ A * volume.real {r : USign s | ‖(r : Matrix n n ℂ) - 1‖ ≤ 1})

open DiscreteSeries.Exchange MatrixAlgebra.Exchange NumberFields.Exchange UnitaryGroups.Exchange in
/-- Decay of a translated matrix coefficient on `U(diag s)`: if `l` has a large gap for `2 A`, then
the norm of `l.dsCoeff` at `α⁻¹ x ω` is at most `(2 (‖α‖ ‖ω‖)²) ^ A * (2 / ‖x‖) ^ A * ‖x‖⁻¹ ^ A`
in the operator norm. -/
lemma norm_dsCoeff_translate_le {n : Type} {s : n → ℤˣ} [Fintype n] [DecidableEq n]
    [Nonempty n] {A : ℕ} {l : HCParam s} (h_gap : l.HasLargeGap (2 * A)) (α x ω : USign s) :
    ‖l.dsCoeff (α⁻¹ * x * ω : USign s)‖ ≤
      (2 * (‖(α : Matrix n n ℂ)‖ * ‖(ω : Matrix n n ℂ)‖) ^ 2) ^ A *
        (2 / ‖(x : Matrix n n ℂ)‖) ^ A * ‖(x : Matrix n n ℂ)‖⁻¹ ^ A := by
  -- `x = α (α⁻¹ x ω) ω⁻¹` bounds the norm of `α⁻¹ x ω` below, and the coefficient decays in it.
  have h_norm : ‖x.val.val‖ ≤ ‖α.val.val‖ * ‖(α⁻¹ * x * ω).val.val‖ * ‖ω.val.val‖ := by
    grw [← U.norm_inv ω, ← norm_mul₃_le]
    simp [mul_assoc]
  have h_div : 2 / ‖(α⁻¹ * x * ω).val.val‖ ≤ 2 * (‖α.val.val‖ * ‖ω.val.val‖) / ‖x.val.val‖ := by
    rw [div_le_div_iff₀ (Units.norm_pos _) (Units.norm_pos _)]
    linarith
  calc ‖l.dsCoeff (α⁻¹ * x * ω : USign s)‖
    _ ≤ (2 / ‖(α⁻¹ * x * ω).val.val‖) ^ (2 * A) :=
      DiscreteSeries.norm_dsCoeff_le_pow h_gap le_add_self (α⁻¹ * x * ω)
    _ ≤ (2 * (‖α.val.val‖ * ‖ω.val.val‖) / ‖x.val.val‖) ^ (2 * A) :=
      pow_le_pow_left₀ (by positivity) h_div _
    _ = (2 * (‖α.val.val‖ * ‖ω.val.val‖) ^ 2 * (2 / ‖x.val.val‖) * ‖x.val.val‖⁻¹) ^ A := by
      rw [pow_mul]
      congr 1
      ring
    _ = (2 * (‖α.val.val‖ * ‖ω.val.val‖) ^ 2) ^ A * (2 / ‖x.val.val‖) ^ A * ‖x.val.val‖⁻¹ ^ A := by
      rw [mul_pow _ ‖x.val.val‖⁻¹, mul_pow _ (2 / ‖x.val.val‖)]

open DiscreteSeries.Exchange MatrixAlgebra.Exchange NumberFields.Exchange UnitaryGroups.Exchange in
/-- Let `E` be a CM field. Let each parameter `l w` have a large gap for `2 A` (gap at least
`500 N ^ 3 + 2 A` for `N = card n + 1`), and let `A > 8 N²`. Let `inl s 1` be the block embedding
`r ↦ diag(r, 1)`. Let `t > 0` bound below the products over the infinite places `w` of the operator
norms of `g w * inl s 1 (r w)`. The function `translatedTypeCoefficient l α ω` is the product over the places
of the conjugates of the discrete series matrix coefficients of parameters `l w`, taken at
`(α w)⁻¹ * g w * ω w`. Its slice `r ↦ translatedTypeCoefficient l α ω (g * inl s 1 ∘ r)` is integrable on the
real group `GInf E s` (one copy of `U(diag s)` for each place). The integral of its norm is at most
`sliceConst A α ω * t⁻¹ ^ A`. -/
lemma integrable_translatedTypeCoefficient_and_integral_norm_le {E : Type*} {n : Type}
    {s : n → ℤˣ} [Field E] [CMType E] [Fintype n] [DecidableEq n] {A : ℕ}
    {l : NumberField.InfinitePlace E → HCParam (s ⊕ᵥ (1 : Unit → ℤˣ))}
    (hA_sq : 8 * (card n + 1) ^ 2 < A)
    (h_gap : ∀ w : NumberField.InfinitePlace E, (l w).HasLargeGap (2 * A))
    (ω α g : GInf E (s ⊕ᵥ (1 : Unit → ℤˣ))) {t : ℝ} (ht : 0 < t)
    (ht_le : ∀ r : GInf E s,
      t ≤ ∏ w : NumberField.InfinitePlace E,
        ‖((g w * inl s 1 (r w) : USign (s ⊕ᵥ 1)) : Matrix (n ⊕ Unit) (n ⊕ Unit) ℂ)‖) :
    Integrable (fun r : GInf E s ↦ translatedTypeCoefficient l α ω (g * inl s 1 ∘ r)) ∧
    ∫ r : GInf E s, ‖translatedTypeCoefficient l α ω (g * inl s 1 ∘ r)‖ ≤ sliceConst A α ω * t⁻¹ ^ A := by
  let ψ (r : GInf E s) := translatedTypeCoefficient l α ω (g * inl s 1 ∘ r)
  have h_ψ : ψ = fun r : GInf E s ↦ ∏ w : NumberField.InfinitePlace E,
      conj ((l w).dsCoeff ((α w)⁻¹ * (g w * inl s 1 (r w)) * ω w : USign (s ⊕ᵥ 1))) := rfl
  let B (w : NumberField.InfinitePlace E) : ℝ := (2 * (‖(α w).val.val‖ * ‖(ω w).val.val‖) ^ 2) ^ A
  have h_slice : sliceConst A α ω = ∏ w : NumberField.InfinitePlace E,
      B w * (16 ^ A * volume.real {r : USign s | ‖(r : Matrix n n ℂ) - 1‖ ≤ 1}) := rfl
  rw [h_slice]
  let D (w : NumberField.InfinitePlace E) (r : USign s) : ℝ :=
    (2 / ‖(inl s 1 r * (g w)⁻¹).val.val‖) ^ A
  have decay (w : NumberField.InfinitePlace E) :
      Integrable (D w) ∧
      ∫ r : USign s, D w r ≤
        16 ^ A * volume.real {r : USign s | ‖(inl s (1 : Unit → ℤˣ) r).val.val - 1‖ ≤ 1} :=
    DiscreteSeries.integral_decay_le volume DiscreteSeries.isProperMap_inl (by simpa) (g w)⁻¹
  -- the coefficient decays with exponent `2 A`: one half gives `t⁻¹ ^ A`, the other half `D`
  have pointwise (r : GInf E s) :
      ‖ψ r‖ ≤ (∏ w : NumberField.InfinitePlace E, B w * D w (r w)⁻¹) * t⁻¹ ^ A := by
    rw [h_ψ]
    grw [ht_le r, ← Finset.prod_inv_distrib, ← Finset.prod_pow, ← Finset.prod_mul_distrib,
      norm_prod]
    gcongr with w
    have norm_eq : ‖(inl s 1 (r w)⁻¹ * (g w)⁻¹).val.val‖ = ‖(g w * inl s 1 (r w)).val.val‖ := by
      rw [map_inv, ← _root_.mul_inv_rev, U.norm_inv]
    rw [Complex.norm_conj]
    simp only [B, D, norm_eq]
    exact norm_dsCoeff_translate_le (h_gap w) (α w) (g w * inl s 1 (r w)) (ω w)
  have major_int : Integrable fun r : GInf E s ↦
      (∏ w : NumberField.InfinitePlace E, B w * D w (r w)⁻¹) * t⁻¹ ^ A :=
    (Integrable.fintype_prod fun w ↦ (decay w).1.comp_inv.const_mul (B w)).mul_const _
  have h_continuous : Continuous ψ := by
    rw [h_ψ]
    fun_prop
  refine ⟨major_int.mono' h_continuous.aestronglyMeasurable (ae_of_all _ pointwise), ?_⟩
  grw [integral_mono_of_nonneg (.of_forall (by simp)) major_int (ae_of_all _ pointwise)]
  rw [integral_mul_const, integral_fintype_prod_volume_eq_prod fun w r ↦ B w * D w r⁻¹]
  simp_rw [integral_const_mul, integral_inv_eq_self]
  gcongr with w
  simpa [← fromBlocks_one, sub_eq_add_neg, fromBlocks_neg, fromBlocks_add] using (decay w).2

end RealSlices

open DiscreteSeries.Exchange MatrixAlgebra.Exchange NumberFields.Exchange UnitaryGroups.Exchange in
/-- The product of an integrable function on the real group and the indicator function of the level
`a ≠ 0` is integrable on the adelic group. -/
lemma integrable_mul_indicator {E n : Type} {s : n → ℤˣ} [Field E] [CMType E]
    [Fintype n] [DecidableEq n] {a : NumberField.RingOfIntegers E} (ha : a ≠ 0)
    {ψ : GInf E s → ℂ} (hψ : Integrable ψ) :
    Integrable fun h : G E s ↦ ψ h.1 * indicator (principalLevel n a) 1 h.2 := by
  have level_int : Integrable (indicator (principalLevel n a : Set (Gf E n)) (1 : Gf E n → ℂ)) :=
    ((integrableOn_const (by simp)).mono_set principalLevel_le_stdLevel).integrable_indicator
      (isOpen_principalLevel ha).measurableSet
  exact hψ.mul_prod level_int

open DiscreteSeries.Exchange MatrixAlgebra.Exchange NumberFields.Exchange UnitaryGroups.Exchange in
/-- The `L¹` norm of `ψ` times the indicator function of the level `a ≠ 0` is the `L¹` norm of
`ψ` on the real group times the volume of the level. -/
lemma integral_norm_mul_indicator {E n : Type} {s : n → ℤˣ} [Field E] [CMType E]
    [Fintype n] [DecidableEq n] {a : NumberField.RingOfIntegers E} (ha : a ≠ 0) (ψ : GInf E s → ℂ) :
    ∫ h : G E s, ‖ψ h.1 * indicator (principalLevel n a) 1 h.2‖ =
      (∫ r : GInf E s, ‖ψ r‖) * volume.real (principalLevel n a : Set (Gf E n)) := by
  simp_rw [norm_mul, volume_eq_prod, norm_indicator_eq_indicator_norm]
  rw [integral_prod_mul fun r ↦ ‖ψ r‖]
  simp [(isOpen_principalLevel ha).measurableSet]

open DiscreteSeries.Exchange MatrixAlgebra.Exchange NumberFields.Exchange UnitaryGroups.Exchange in
/-- For `F` of level `a`, the integral of `ψ` times the indicator function of the level against the
translate of `F` by `x` is the volume of the level times `realConv ψ F x`, the integral of
`r ↦ ψ r * F (x * (r, 1))` over the real group (right convolution). -/
lemma integral_mul_indicator_mul_eq_smul_realConv {E n : Type} {s : n → ℤˣ} [Field E]
    [CMType E] [Fintype n] [DecidableEq n] {F : G E s → ℂ}
    {a : NumberField.RingOfIntegers E} (ha : a ≠ 0) (hF_level : HasLevel F (principalLevel n a))
    (ψ : GInf E s → ℂ) (x : G E s) :
    ∫ h : G E s, ψ h.1 * indicator (principalLevel n a) 1 h.2 * F (x * h) =
      volume.real (principalLevel n a : Set (Gf E n)) • realConv ψ F x := by
  have split (h : G E s) : ψ h.1 * indicator (principalLevel n a) 1 h.2 * F (x * h) =
      ψ h.1 * F (x * (h.1, 1)) * indicator (principalLevel n a) (fun _ ↦ 1) h.2 := by
    by_cases h_mem : h.2 ∈ principalLevel n a
    · simp [h_mem, ← hF_level _ h_mem (x * (h.1, 1)), mul_assoc]
    · simp [h_mem]
  simp_rw [split, volume_eq_prod]
  rw [integral_prod_mul fun r ↦ ψ r * F (x * (r, 1)),
    integral_indicator_const _ (isOpen_principalLevel ha).measurableSet, mul_smul_one]
  rfl

open DiscreteSeries.Exchange MatrixAlgebra.Exchange NumberFields.Exchange UnitaryGroups.Exchange in
/-- Let `E` be a CM field and let the finite part of `g` have principal level `a`. Then the kernel
of level `a` at `g (h ⊕ 1)` is the value of `φ` at the real part of `g (h ⊕ 1)` times the indicator
function of the level `a` at the finite part of `h`. -/
lemma poincareLevelKernel_mul_inlLine {E n : Type} {s : n → ℤˣ} [Field E] [CMType E]
    [Fintype n] [DecidableEq n] (φ : GInf E (s ⊕ᵥ (1 : Unit → ℤˣ)) → ℂ)
    {a : NumberField.RingOfIntegers E} {g : G E (s ⊕ᵥ (1 : Unit → ℤˣ))}
    (hg : g.2 ∈ principalLevel (n ⊕ Unit) a) (h : G E s) :
    poincareLevelKernel φ (principalLevel (n ⊕ Unit) a) (g * inlLine E s h) =
      φ (g.1 * inl s 1 ∘ h.1) * indicator (principalLevel n a) 1 h.2 := by
  have real_eq : (g * inlLine E s h).1 = g.1 * inl s 1 ∘ h.1 :=
    congrArg (g.1 * ·) (inlLine_fst h)
  have mem_iff :
      g.2 * (inlLine E s h).2 ∈ principalLevel (n ⊕ Unit) a ↔ h.2 ∈ principalLevel n a :=
    (mul_mem_cancel_left hg).trans (inlLine_snd_mem_principalLevel_iff h)
  by_cases h_mem : h.2 ∈ principalLevel n a <;> simp [poincareLevelKernel, real_eq, h_mem, mem_iff]

open DiscreteSeries.Exchange MatrixAlgebra.Exchange NumberFields.Exchange UnitaryGroups.Exchange in
/-- Decay of one term of a Poincaré series over a CM field `E`. The kernel `poincareLevelKernel φ K g` is
`φ` at the real part of `g` times the indicator function of `K` at its finite part. Here
`φ = translatedTypeCoefficient l α ω` is the product over the infinite places `w` of the conjugated discrete
series coefficients of parameters `l w` at `(α w)⁻¹ * g w * ω w`, and `K` is the principal level
`a`. Let each `l w` have a large gap for `2 A`, with `A > 8 (card n + 1)²`, and let `g (k ⊕ 1)` have
finite part of level `a ≠ 0`. Let `t > 0` bound below the products over the infinite places of the
operator norms of `g (h ⊕ 1)`. Then the kernel at `g (h ⊕ 1)` is integrable in `h`. Its `L¹` norm is
at most the volume of the principal level `a` in `Gf E n` times `sliceConst A α ω * t⁻¹ ^ A`. -/
lemma integral_norm_poincareLevelKernel_le {E n : Type} {s : n → ℤˣ} [Field E] [CMType E]
    [Fintype n] [DecidableEq n] {a : NumberField.RingOfIntegers E} (ha : a ≠ 0)
    {A : ℕ} {l : NumberField.InfinitePlace E → HCParam (s ⊕ᵥ (1 : Unit → ℤˣ))}
    (hA_sq : 8 * (card n + 1) ^ 2 < A)
    (h_gap : ∀ w : NumberField.InfinitePlace E, (l w).HasLargeGap (2 * A))
    (ω α : GInf E (s ⊕ᵥ (1 : Unit → ℤˣ))) {g : G E (s ⊕ᵥ (1 : Unit → ℤˣ))} {k : G E s}
    (hk : (g * inlLine E s k).2 ∈ principalLevel (n ⊕ Unit) a) {t : ℝ} (ht : 0 < t)
    (ht_le : ∀ h : G E s, t ≤ ∏ w : NumberField.InfinitePlace E,
      ‖((g * inlLine E s h).1 w : Matrix (n ⊕ Unit) (n ⊕ Unit) ℂ)‖) :
    Integrable (fun h : G E s ↦
      poincareLevelKernel (translatedTypeCoefficient l α ω) (principalLevel (n ⊕ Unit) a) (g * inlLine E s h)) ∧
    ∫ h : G E s,
        ‖poincareLevelKernel (translatedTypeCoefficient l α ω) (principalLevel (n ⊕ Unit) a) (g * inlLine E s h)‖ ≤
      volume.real (principalLevel n a : Set (Gf E n)) * sliceConst A α ω * t⁻¹ ^ A := by
  -- Translated by `k`, the kernel is the slice `ψ` times the indicator function of the level.
  let kernel (h : G E s) : ℂ :=
    poincareLevelKernel (translatedTypeCoefficient l α ω) (principalLevel (n ⊕ Unit) a) (g * inlLine E s h)
  let ψ (r : GInf E s) : ℂ := translatedTypeCoefficient l α ω ((g * inlLine E s k).1 * inl s 1 ∘ r)
  have kernel_eq (h : G E s) : kernel (k * h) = ψ h.1 * indicator (principalLevel n a) 1 h.2 := by
    simp only [kernel, map_mul, ← mul_assoc]
    exact poincareLevelKernel_mul_inlLine _ hk h
  have slice_ge (r : GInf E s) : t ≤ ∏ w : NumberField.InfinitePlace E,
      ‖((g * inlLine E s k).1 w * inl s 1 (r w)).val.val‖ := by
    have h_le := ht_le (k * (r, 1))
    rwa [map_mul, ← mul_assoc] at h_le
  obtain ⟨ψ_int, ψ_le⟩ : Integrable ψ ∧ ∫ r : GInf E s, ‖ψ r‖ ≤ sliceConst A α ω * t⁻¹ ^ A :=
    integrable_translatedTypeCoefficient_and_integral_norm_le hA_sq h_gap ω α _ ht slice_ge
  have shifted_int : Integrable fun h : G E s ↦ kernel (k * h) := by
    simpa only [kernel_eq] using integrable_mul_indicator ha ψ_int
  refine ⟨by simpa using shifted_int.comp_mul_left k⁻¹, ?_⟩
  calc ∫ h : G E s, ‖kernel h‖
    _ = ∫ h : G E s, ‖kernel (k * h)‖ := (integral_mul_left_eq_self (‖kernel ·‖) k).symm
    _ = (∫ r : GInf E s, ‖ψ r‖) * volume.real (principalLevel n a : Set (Gf E n)) := by
      simp_rw [kernel_eq]
      exact integral_norm_mul_indicator ha ψ
    _ ≤ volume.real (principalLevel n a : Set (Gf E n)) * sliceConst A α ω * t⁻¹ ^ A := by
      grw [ψ_le, mul_comm, mul_assoc]

open DiscreteSeries.Exchange MatrixAlgebra.Exchange NumberFields.Exchange UnitaryGroups.Exchange in
/-- The packing bound. Let the points `col i` of a real normed space of finite dimension at most
`A - 2` have mutual distances at least `d²`, and let `‖col base‖ ≤ d` with `d ≥ 10`. Then the sum
of `(d / ‖col i‖) ^ A` over `i ≠ base` converges and is at most `10 / d`. -/
lemma tsum_div_norm_pow_le_of_separated {ι X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [FiniteDimensional ℝ X] {col : ι → X} {base : ι} {d : ℝ} {A : ℕ}
    (hd_ten_le : 10 ≤ d) (h_sep : Pairwise fun i j : ι ↦ d ^ 2 ≤ ‖col i - col j‖)
    (h_base : ‖col base‖ ≤ d) (hA : Module.finrank ℝ X + 2 ≤ A) :
    Summable (fun i : Elem {base}ᶜ ↦ (d / ‖col i‖) ^ A) ∧
    ∑' i : Elem {base}ᶜ, (d / ‖col i‖) ^ A ≤ 10 / d := by
  have d_pos : 0 < d := by linarith
  -- away from `base`, norms and mutual distances are at least `d ^ 2 / 2`
  have norm_ge (i : Elem {base}ᶜ) : d ^ 2 / 2 ≤ ‖col i‖ := by
    nlinarith only [h_sep i.property, norm_sub_le (col i) (col base), h_base, hd_ten_le]
  have dist_ge : Pairwise fun i j : Elem {base}ᶜ ↦ d ^ 2 / 2 ≤ ‖col i - col j‖ :=
    fun i j h_ne ↦ (half_le_self (sq_nonneg d)).trans (h_sep (mt Subtype.ext h_ne))
  obtain ⟨summable, tsum_le⟩ : Summable (fun i : Elem {base}ᶜ ↦ ‖col i‖⁻¹ ^ A) ∧
      ∑' i : Elem {base}ᶜ, ‖col i‖⁻¹ ^ A ≤ (5 / (d ^ 2 / 2)) ^ A :=
    tsum_inv_pow_le_of_separated (by positivity) dist_ge norm_ge hA
  simp_rw [div_eq_mul_inv d, mul_pow]
  refine ⟨summable.mul_left _, ?_⟩
  calc ∑' i : Elem {base}ᶜ, d ^ A * ‖col i‖⁻¹ ^ A
    _ ≤ (d * (5 / (d ^ 2 / 2))) ^ A := by grw [tsum_mul_left, tsum_le, mul_pow]
    _ = (10 / d) ^ A := by
      congr 1
      field
    _ ≤ 10 / d := pow_le_of_le_one (by positivity) ((div_le_one d_pos).2 hd_ten_le) (by omega)

open DiscreteSeries.Exchange MatrixAlgebra.Exchange NumberFields.Exchange UnitaryGroups.Exchange in
/-- The error in replacing the deep-level Poincaré period by the level volume times
`realConv ψ F x` is bounded by that volume times `sliceConst A α ω * S * (10 / d)`.
Let `E` have a primitive root of unity of order `5040` and let `F` be automorphic on `V` of level `a ≠ 0`
and bounded by `S`. Let the parameters `l w` for `V ⊕ ⟨1⟩` have a large gap for `2 A`, and let
`φ = translatedTypeCoefficient l α ω`, the product over the infinite places `w` of their conjugated discrete
series coefficients at `(α w)⁻¹ * g w * ω w`. Let `|a| ≥ R ≥ 0` at all infinite places and
`d² ≤ R λ`, where `λ = (V.move x).firstMinimum` is the least length of a nonzero lattice vector at
the point `x`, cut off at `1`. Let `d ≥ 10` be at least the number `f` of infinite places,
`A ≥ 2 f (N + 1) + 2` and `A > 8 (N + 1)²` for `N = card n`. Then the function `ψ : r ↦ φ (r ⊕ 1)`
on the real group of `V` is integrable. The centre is `x ⊕ 1`, and the level volume is the volume
of `principalLevel n a`. -/
lemma norm_poincare_period_sub_le {E n : Type} {s : n → ℤˣ} [Field E] [CMType E]
    [Fintype n] [DecidableEq n] {V : Space E n s} [HasPrimitiveRoot5040 E]
    {F : G E s → ℂ} {S : ℝ} {a : NumberField.RingOfIntegers E} {R : ℝ} {A : ℕ} {d : ℝ}
    (hF : V.IsAutomorphic F) (hS : ∀ g : G E s, ‖F g‖ ≤ S) (ha : a ≠ 0)
    {l : NumberField.InfinitePlace E → HCParam (s ⊕ᵥ (1 : Unit → ℤˣ))}
    (hF_level : HasLevel F (principalLevel n a))
    (hR_le : ∀ w : NumberField.InfinitePlace E, R ≤ ‖Φ w (a : E)‖)
    (hA : 2 * Core.numInfPlaces E * (card n + 1) + 2 ≤ A) (hA_sq : 8 * (card n + 1) ^ 2 < A)
    (h_gap : ∀ w : NumberField.InfinitePlace E, (l w).HasLargeGap (2 * A)) (hR_nonneg : 0 ≤ R)
    (x : G E s) (h_sep : d ^ 2 ≤ R * (V.move x).firstMinimum) (hd : Core.numInfPlaces E ≤ d)
    (hd_ten_le : 10 ≤ d) (ω α : GInf E (s ⊕ᵥ (1 : Unit → ℤˣ))) :
    Integrable (fun r : GInf E s ↦ translatedTypeCoefficient l α ω (inl s 1 ∘ r)) ∧
    ‖∫ h : G E s, ∑' γ : (V.sum (signedSpace (n := Unit) E 1)).Γ,
          poincareLevelKernel (translatedTypeCoefficient l α ω) (principalLevel (n ⊕ Unit) a)
            ((inlLine E s x)⁻¹ * γ * inlLine E s h) * F h ∂V.quotMeasure -
        volume.real (principalLevel n a : Set (Gf E n)) •
          realConv (fun r : GInf E s ↦ translatedTypeCoefficient l α ω (inl s 1 ∘ r)) F x‖ ≤
      volume.real (principalLevel n a : Set (Gf E n)) * sliceConst A α ω * S * (10 / d) := by
  -- Unfold the period over the cosets `γ` of `V.Γ` in `Z.Γ`; only those that can meet the level
  -- condition contribute. The coset of `1` is the main term. The others are indexed by their last
  -- columns `col γ`, which are `d ^ 2`-separated, and the term of `γ` decays like `‖col γ‖⁻¹ ^ A`.
  set Z : Space E (n ⊕ Unit) (s ⊕ᵥ 1) := V.sum (signedSpace (n := Unit) E 1)
  set vol : ℝ := volume.real (principalLevel n a : Set (Gf E n))
  let transl (γ : Z.Γ) (h : G E s) : G E (s ⊕ᵥ 1) := (inlLine E s x)⁻¹ * γ.val * inlLine E s h
  let kernel (g : G E (s ⊕ᵥ 1)) : ℂ :=
    poincareLevelKernel (translatedTypeCoefficient l α ω) (principalLevel (n ⊕ Unit) a) g
  let term (γ : Z.Γ) (h : G E s) : ℂ := kernel (transl γ h) * F h
  have slice_int (g : GInf E (s ⊕ᵥ 1)) :
      Integrable fun r : GInf E s ↦ translatedTypeCoefficient l α ω (g * inl s 1 ∘ r) :=
    (integrable_translatedTypeCoefficient_and_integral_norm_le hA_sq h_gap ω α g one_pos
      fun r ↦ (le_prod_opNorm fun w ↦ g w * inl s 1 (r w)).1).1
  refine ⟨by simpa only [one_mul] using slice_int 1, ?_⟩
  have d_pos : 0 < d := by linarith
  have S_nonneg : 0 ≤ S := (norm_nonneg _).trans (hS x)
  -- `reps` represents the cosets, `supp` those meeting the level condition, `base` is that of `1`
  obtain ⟨reps, hC, one_mem⟩ := ((inlLine E s).range.subgroupOf Z.Γ).exists_isComplement_left 1
  have : Countable reps := reps.to_countable.to_subtype
  let supp : Set reps := {γ : reps | ∃ k : G E s, (transl γ k).2 ∈ principalLevel (n ⊕ Unit) a}
  obtain ⟨k, hk⟩ :
      ∃ k : supp → G E s, ∀ γ : supp, (transl γ (k γ)).2 ∈ principalLevel (n ⊕ Unit) a :=
    Classical.skolem.1 fun γ : supp ↦ γ.property
  let base : supp := ⟨⟨1, one_mem⟩, x, by simp [transl]⟩
  -- `col γ`: the last column of `γ` in the Euclidean coordinates at `x ⊕ 1`
  let y := V.rationalLineLastColumn
  have hy := V.rationalLineLastColumn_spec
  let col (γ : supp) : EuclideanSpace ℂ (NumberField.InfinitePlace E × (n ⊕ Unit)) :=
    (Z.move (inlLine E s x)).archCoords (y γ)
  have separated : Pairwise fun γ γ' : supp ↦ d ^ 2 ≤ ‖col γ - col γ'‖ := by
    intro γ γ' h_ne
    -- if the columns agreed, `γ⁻¹ * γ'` would lie in the image of `inlLine E s`, so `γ = γ'`
    have y_ne : y γ ≠ y γ' := by
      intro y_eq
      have hγ' : V.IsLastColumn γ' (y γ) := by simpa only [y_eq] using hy γ'
      exact h_ne (Subtype.ext (hC.leftQuotientEquiv.symm.injective
        (QuotientGroup.eq.2 ((hy γ).inv_mul_mem_range hγ'))))
    rw [← map_sub]
    exact h_sep.trans
      ((hy γ).le_norm_archCoords_sub (hy γ') y_ne ha (hk γ) (hk γ') hR_nonneg hR_le)
  have norm_base_le : ‖col base‖ ≤ d := ((hy 1).norm_archCoords_one_le x).trans hd
  obtain ⟨summable, tsum_le⟩ : Summable (fun γ : Elem {base}ᶜ ↦ (d / ‖col γ‖) ^ A) ∧
      ∑' γ : Elem {base}ᶜ, (d / ‖col γ‖) ^ A ≤ 10 / d :=
    tsum_div_norm_pow_le_of_separated hd_ten_le separated norm_base_le
      (by simpa [← mul_assoc, finrank_real_of_complex])
  have kernel_int (γ : supp) : Integrable fun h : G E s ↦ kernel (transl γ h) :=
    (integral_norm_poincareLevelKernel_le ha hA_sq h_gap ω α (hk γ) one_pos fun h ↦
      (le_prod_opNorm (transl γ h).1).1).1
  have term_int (γ : supp) : Integrable (term γ) :=
    (kernel_int γ).mul_bdd hF.1.aestronglyMeasurable (.of_forall hS)
  -- the decay: the product of the local operator norms of `transl γ h` is at least `‖col γ‖ / d`
  have term_le (γ : Elem {base}ᶜ) :
      ∫ h, ‖term γ h‖ ≤ vol * sliceConst A α ω * S * (d / ‖col γ‖) ^ A := by
    have col_pos : 0 < ‖col γ‖ := by
      nlinarith only [separated γ.property, norm_sub_le (col γ) (col base), norm_base_le, hd_ten_le]
    have norm_transl_ge (h : G E s) :
        ‖col γ‖ / d ≤ ∏ w, ‖((transl γ h).1 w : Matrix (n ⊕ Unit) (n ⊕ Unit) ℂ)‖ := by
      have column_le : ‖col γ‖ ≤
          (∏ w, ‖((transl γ h).1 w : Matrix (n ⊕ Unit) (n ⊕ Unit) ℂ)‖) * Core.numInfPlaces E :=
        (hy γ).norm_archCoords_le x h
      grw [div_le_iff₀ d_pos, column_le, hd]
    have kernel_le : ∫ h, ‖kernel (transl γ h)‖ ≤ vol * sliceConst A α ω * (‖col γ‖ / d)⁻¹ ^ A :=
      (integral_norm_poincareLevelKernel_le ha hA_sq h_gap ω α (hk γ) (div_pos col_pos d_pos)
        norm_transl_ge).2
    calc
      ∫ h, ‖term γ h‖ ≤ ∫ h, ‖kernel (transl γ h)‖ * S :=
        integral_mono (term_int γ).norm ((kernel_int γ).norm.mul_const S) fun h ↦ by
          grw [norm_mul, hS]
      _ ≤ vol * sliceConst A α ω * S * (d / ‖col γ‖) ^ A := by
        grw [integral_mul_const, kernel_le, inv_div, mul_right_comm]
  -- the sum over `Z.Γ` is a sum over cosets in `supp` and elements of `V.Γ`
  have tsum_eq (h : G E s) : ∑' γ : Z.Γ, term γ h = ∑' q : supp × V.Γ, term q.1 (q.2 * h) := by
    let p (g : G E (s ⊕ᵥ 1)) : ℂ := kernel ((inlLine E s x)⁻¹ * g * inlLine E s h) * F h
    have p_supp (σ : reps) (δ : G E s) (h_ne : p (σ * inlLine E s δ) ≠ 0) : σ ∈ supp := by
      have level : ((inlLine E s x)⁻¹ * (σ * inlLine E s δ) * inlLine E s h).2 ∈
          principalLevel (n ⊕ Unit) a :=
        mem_of_indicator_ne_zero (right_ne_zero_of_mul (left_ne_zero_of_mul h_ne))
      exact ⟨δ * h, by simpa [transl, mul_assoc] using level⟩
    have cosets : ∑' γ : Z.Γ, p γ = ∑' q : supp × V.Γ, p (q.1 * inlLine E s q.2) :=
      V.tsum_eq_tsum_cosets hC p_supp
    simpa [hF.2, p, term, transl, mul_assoc] using cosets
  -- unfolding over `V.Γ` turns the period into the sum of the integrals of `term γ` over the group
  have summable_norm : Summable fun γ : supp ↦ ∫ h, ‖term γ h‖ :=
    .compl_add (s := {base}) (.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      term_le (summable.mul_left _)) .of_finite
  have period : HasSum (fun γ : supp ↦ ∫ h, term γ h)
      (∫ h, ∑' γ : Z.Γ, term γ h ∂V.quotMeasure) := by
    simp_rw [tsum_eq]
    exact V.hasSum_integral_of_summable_integral_norm term_int summable_norm
  -- at `base`, translate by `x`: as `F` has level `a`, the integral is `vol` times the convolution
  have main_term : ∫ h, term base h =
      vol • realConv (fun r : GInf E s ↦ translatedTypeCoefficient l α ω (inl s 1 ∘ r)) F x := by
    have kernel_base (h : G E s) : kernel (transl base (x * h)) =
        translatedTypeCoefficient l α ω (inl s 1 ∘ h.1) * indicator (principalLevel n a) 1 h.2 := by
      simpa [kernel, transl, base] using
        poincareLevelKernel_mul_inlLine (translatedTypeCoefficient l α ω) (g := 1) (Subgroup.one_mem _) h
    rw [← integral_mul_left_eq_self _ x, ← integral_mul_indicator_mul_eq_smul_realConv ha hF_level]
    simp only [term, kernel_base]
  have rest : HasSum (fun γ : Elem {base}ᶜ ↦ ∫ h, term γ h)
      (∫ h, ∑' γ : Z.Γ, term γ h ∂V.quotMeasure - ∫ h, term base h) :=
    (hasSum_singleton ..).hasSum_iff_compl.1 period
  have const_nonneg : 0 ≤ sliceConst A α ω := Finset.prod_nonneg fun w _ ↦ by positivity
  rw [← main_term]
  calc
    _ ≤ vol * sliceConst A α ω * S * ∑' γ : Elem {base}ᶜ, (d / ‖col γ‖) ^ A :=
      rest.norm_le_of_bounded (summable.hasSum.mul_left _)
        fun γ ↦ (norm_integral_le_integral_norm _).trans (term_le γ)
    _ ≤ vol * sliceConst A α ω * S * (10 / d) := by grw [tsum_le]

end AutomorphicForm

namespace UnitaryGroups.Space

open MeasureTheory Matrix Fintype Set U Norms.L2Operator

/-- The dimension, rank and radius bounds for packing separated Poincaré columns. -/
structure PoincareColumnPackingBounds (E n : Type) [Field E] [CMType E] [Fintype n]
    (A : ℕ) (d : ℝ) : Prop where
  /-- The decay exponent exceeds the real dimension of the column space by at least two. -/
  dimension_le : 2 * Core.numInfPlaces E * (card n + 1) + 2 ≤ A
  /-- The decay exponent also controls the rank in the Poincaré kernel estimates. -/
  rank_sq_lt : 8 * (card n + 1) ^ 2 < A
  /-- The radius bounds the number of infinite places. -/
  places_le : Core.numInfPlaces E ≤ d
  /-- The radius is large enough for the packing estimate. -/
  ten_le : 10 ≤ d

/-- Above the first-minimum threshold for separated columns, Petersson
orthogonality bounds the real convolution by the Poincaré period error.
The positive volume of the principal level cancels. -/
lemma norm_realConv_translatedTypeCoefficient_le_of_petersson_orthogonal
    {E n : Type} [Field E] [CMType E] [HasPrimitiveRoot5040 E] [Fintype n] [DecidableEq n]
    {s : n → ℤˣ} {V : Space E n s} {A : ℕ} {R d : ℝ} {a : NumberField.RingOfIntegers E}
    {l : NumberField.InfinitePlace E → HCParam (s ⊕ᵥ (1 : Unit → ℤˣ))}
    (h_size : PoincareColumnPackingBounds E n A d)
    (h_gap : ∀ w : NumberField.InfinitePlace E, (l w).HasLargeGap (2 * A))
    (ha : a ≠ 0) (hR : 0 ≤ R ∧ ∀ w : NumberField.InfinitePlace E, R ≤ ‖Φ w (a : E)‖)
    {ω : GInf E (s ⊕ᵥ (1 : Unit → ℤˣ))} {y : G E s → ℂ} (hy : V.IsAutomorphic y)
    (hy_level : HasLevel y (principalLevel n a))
    (h_orth : ∀ φ ∈ levelSpace
        ((V.sum (signedSpace E (1 : Unit → ℤˣ))).formRep (typeKernel l (s ⊕ᵥ 1)))
        (principalLevel (n ⊕ Unit) a),
      V.petersson y (fun x : G E s ↦ φ (G.inlLine E s x * (ω, 1))) = 0)
    {S : ℝ} (hS : ∀ g : G E s, ‖y g‖ ≤ S) {x : G E s}
    (h_sep : d ^ 2 ≤ R * (V.move x).firstMinimum)
    (α : GInf E (s ⊕ᵥ (1 : Unit → ℤˣ))) :
    Integrable (fun r : GInf E s ↦ translatedTypeCoefficient l α ω (inl s 1 ∘ r)) ∧
    ‖realConv (fun r : GInf E s ↦ translatedTypeCoefficient l α ω (inl s 1 ∘ r)) y x‖ ≤
      AutomorphicForm.sliceConst A α ω * S * (10 / d) := by
  let : Fact (a ≠ 0) := ⟨ha⟩
  let vol : ℝ := volume.real (principalLevel n a : Set (Gf E n))
  let slice (r : GInf E s) : ℂ := translatedTypeCoefficient l α ω (inl s 1 ∘ r)
  have period_zero :
      ∫ h : G E s, ∑' γ : (V.sum (signedSpace E (1 : Unit → ℤˣ))).Γ,
        poincareLevelKernel (translatedTypeCoefficient l α ω) (principalLevel (n ⊕ Unit) a)
          ((G.inlLine E s x)⁻¹ * γ * G.inlLine E s h) * y h ∂V.quotMeasure = 0 :=
    poincareLevelKernel_period_eq_zero_of_petersson_orthogonal (V := V)
      h_size.rank_sq_lt h_gap h_orth x α
  have key : Integrable slice ∧
      ‖0 - vol • realConv slice y x‖ ≤ vol * AutomorphicForm.sliceConst A α ω * S * (10 / d) := by
    rw [← period_zero]
    exact AutomorphicForm.norm_poincare_period_sub_le hy hS ha hy_level hR.2
      h_size.dimension_le h_size.rank_sq_lt h_gap hR.1 x h_sep h_size.places_le h_size.ten_le ω α
  simpa [slice, vol, measureReal_pos_of_isLevel, abs_of_pos, mul_assoc] using key

end UnitaryGroups.Space
