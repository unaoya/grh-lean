module

public import AutomorphicTheory.ThetaLift.Weil.HolomorphicTheta.SparseThetaSums
public import AutomorphicTheory.ThetaLift.DiscreteSeries.Holomorphic.ModelFunction
public import AutomorphicTheory.ThetaLift.DiscreteSeries.Holomorphic.PeaksAwayFromCusp
public import AutomorphicTheory.ThetaLift.DiscreteSeries.Holomorphic.KernelSeparationBounds

/-!
## Integrals of holomorphic discrete series coefficients and isolation

Archimedean estimates on `UnitaryGroups.GInf E s`, the product of the groups `U(diag s)` over the `f`
infinite places. `DiscreteSeries.holMinorsPi s k` is the basic function `Min^hol` of weight `k`, a product of
quotients of principal minors, written `m_k`. For dominant `k` (`DiscreteSeries.IsKDominant`) with a large gap
between the two sign blocks (`DiscreteSeries.HasHolGap`) it is a matrix coefficient of a holomorphic discrete
series. Below, `u`, `u'` are two such weights, the entries of `u` at most `5 b` in modulus, and
`b` is the weight bound and `n_*` is the separation exponent for the number of infinite places and `t`.

* `DiscreteSeries.integral_norm_holMinorsPi_mul_pow_le`: `∫ |m_u|²` is positive, and
  `∫ |m_u'(h)| |h| ^ (6 n_*) dh ≤ Γ ∫ |m_u|²`, where `Γ` is the product bound for the
  formal-degree tail integrals. The comparison `Γ ≤ b ^ n_*` gives the bound at scale `b`.
* `DiscreteSeries.integrable_mul_holMinorsPi`: a continuous function of growth at most
  `C |h| ^ (6 n_*)` is integrable against `m_u'`, with integral at most `C Γ ∫ |m_u|²`.
* `DiscreteSeries.integrable_holMinorsPi`: `m_u` is integrable; the bound on its entries is not needed.
-/

open Analysis AutomorphicForm ClassField DiscreteSeries MatrixAlgebra NumberFields SchurModule ThetaLift UnitaryGroups Weil

@[expose] public section


open ThetaLift

open Exchange

open Exchange

open ThetaLift.Rows Rows

open PoincareMap

section Isolation

open MeasureTheory Matrix Norms.L2Operator Finset Fintype AddCircle NumberField

namespace ThetaLift.Rows
open ThetaLift.Rows Rows
open ThetaLift.Rows

/-- A point of the archimedean unitary group has operator norm at least `1` at every place, so the
largest of these norms is at least `1`. -/
@[bound] theorem one_le_maxOpNorm {E n : Type} [Field E] [NumberField E] [IsCMField E] [Fintype n]
    [DecidableEq n] [Nonempty n] {s : n → ℤˣ} (h : GInf E s) : 1 ≤ maxOpNorm h := by
  obtain ⟨w⟩ : Nonempty (InfinitePlace E) := inferInstance
  exact (U.one_le_norm (h w)).trans (norm_le_pi_norm (fun w ↦ (h w : Matrix n n ℂ)) w)

end ThetaLift.Rows

namespace DiscreteSeries

open ThetaLift.Rows Rows ThetaLift.Rows

/-- `formalDegreeTailIntegralBound n L` is
`8 * (2000 * (n + L + 1)^6)^(2*n^2) * 2^(10*n^3)`, the bound from `integral_tail_le`
in rank `n` with parameter bound `L`. The decay exponent `10*n^3` is chosen to exceed `8*n^2`
in positive rank. -/
def formalDegreeTailIntegralBound (n L : ℕ) : ℝ :=
  8 * (2000 * ((n : ℝ) + L + 1) ^ 6) ^ (2 * n ^ 2) * 2 ^ (10 * n ^ 3)

/-- `holomorphicMinorTailIntegralBound n d L = 2^(6*d) * ∏ τ, formalDegreeTailIntegralBound n (L τ)`
combines the local tail integrals and the growth factor `2^(6*d)`. -/
def holomorphicMinorTailIntegralBound {Φ : Type*} [Fintype Φ]
    (n d : ℕ) (L : Φ → ℕ) : ℝ :=
  2 ^ (6 * d) * ∏ τ, formalDegreeTailIntegralBound n (L τ)

/-- For natural numbers `n ≤ t` and `L ≤ 10 b + t`, an upper bound on the base
`2000 (t + (10 b + t) + 1)⁶` gives a bound for the tail constant. The constant
`8 (2000 (n + L + 1)⁶) ^ (2 n²) 2 ^ (10 n³)` of `DiscreteSeries.integral_tail_le` is at most
`2 ^ (13 t³) b ^ (14 t²)`. -/
private lemma eight_mul_pow_mul_two_pow_le {b : ℝ} {n L t : ℕ} (hn : n ≤ t)
    (ht : 0 < t) (hb : 1 ≤ b)
    (h_scale : (2000 * ((t : ℝ) + (2 * (5 * b) + t) + 1) ^ 6 : ℝ) ≤ b ^ 7)
    (hL : (L : ℝ) ≤ 2 * (5 * b) + t) :
    (8 * (2000 * (n + L + 1) ^ 6) ^ (2 * n ^ 2) * 2 ^ (10 * n ^ 3) : ℝ) ≤
      2 ^ (13 * t ^ 3) * b ^ (14 * t ^ 2) := by
  have hbase : (2000 * (n + L + 1) ^ 6 : ℝ) ≤ b ^ 7 := by
    grw [hL, hn]
    exact h_scale
  have hb_pow : 1 ≤ b ^ 7 := one_le_pow₀ hb
  calc _ ≤ 2 ^ (3 * 1) * (b ^ 7) ^ (2 * n ^ 2) * 2 ^ (10 * n ^ 3) := by grw [hbase]; norm_num
    _ ≤ 2 ^ (3 * t ^ 3) * (b ^ 7) ^ (2 * t ^ 2) * 2 ^ (10 * t ^ 3) := by
        gcongr
        exacts [one_le_two, Nat.one_le_pow _ _ ht, one_le_two]
    _ = _ := by ring

variable {E : Type} [Field E] [CMType E] {n : Type} [Fintype n] [DecidableEq n] [Nonempty n]
  {b : ℝ} {t : ℕ} {s : n → ℤˣ} {o : n → ℤ} {u u' : InfinitePlace E → n → ℤ}

/-- `IsDominantWeightFamilyWithHolomorphicGap s o gap u` means that `o` orders the positive signs
first and each weight `u τ` is dominant for `o` with holomorphic gap `gap`. -/
structure IsDominantWeightFamilyWithHolomorphicGap
    {I : Type} {Φ : Type*} (s : I → ℤˣ) (o : I → ℤ) (gap : ℕ) (u : Φ → I → ℤ) : Prop where
  /-- `IsPosFirstOrder s o` orders the positive signs before the negative signs. -/
  isPosFirstOrder : IsPosFirstOrder s o
  /-- `IsKDominant s o (u τ)` gives dominance within each sign block at every place `τ`. -/
  isKDominant : ∀ τ, IsKDominant s o (u τ)
  /-- `HasHolGap s (u τ) gap` separates the negative and positive weights at every place `τ`. -/
  hasHolGap : ∀ τ, HasHolGap s (u τ) gap

attribute [fun_prop] IsHolOfWeight IsHolOfWeight.continuous

omit [DecidableEq n] in
/-- In rank `n ≥ 1` the order of decay `10 n³` exceeds `8 n²`, the threshold for integrability on
`U(diag s)`. -/
private lemma eight_mul_card_sq_lt : 8 * card n ^ 2 < 10 * card n ^ 3 := by
  linarith [Nat.pow_le_pow_right (card_pos (α := n)) (Nat.le_succ 2),
    Nat.pow_pos (n := 2) (card_pos (α := n))]

/-- In rank `1 ≤ n ≤ t` let the order `o` put the signs `+1` first, and let the weight `v` be
dominant within each sign block, with gap `300 n_*` between the blocks, `n_* = kernelSeparationExponent (Core.numInfPlaces E) t`. Let
`2 ρ = twoRho (-o) ⊤`, with entries `#{j | o i < o j} - #{j | o j < o i}`. Then `l = 2 v + 2 ρ` is a
doubled Harish-Chandra parameter of gap `500 n³ + 8 n_*`, and its discrete series coefficient
`dsCoeff` is `holMinors s v`: the quotient `m_{v+c} / m_c` of products of principal minors, where
`c i = 2 ∑ |v j|` at a sign `+1` and `c i = 0` otherwise. -/
private lemma hasLargeGap_and_dsCoeff_eq_holMinors {f : ℕ} (hf : 0 < f) (h_rank : card n ≤ t) (ho : IsPosFirstOrder s o)
    {v : n → ℤ} (hv_dom : IsKDominant s o v) (hv_gap : HasHolGap s v (holomorphicKernelGap f t)) :
    let l : HCParam s := 2 * v + twoRho (-o) ⊤
    l.HasLargeGap (8 * kernelSeparationExponent f t) ∧ ∀ g : USign s, l.dsCoeff g = holMinors s v g := by
  exact dsCoeff_eq_holMinors ho (8 * kernelSeparationExponent f t) (holomorphicKernelGap f t) v hv_dom hv_gap
    (holomorphicKernelGap_exceeds_discreteSeriesThreshold hf card_pos h_rank)

/-- The tail `l.formalDegree * (2 / ‖g‖)^(10*n^3)` on `U(diag s)` is integrable
with integral at most `formalDegreeTailIntegralBound n L` if `|l i| ≤ L` at each index.
The chosen decay exponent `10*n^3` exceeds the threshold `8*n^2` in positive rank. -/
private lemma integrable_tail_and_integral_le {l : HCParam s} {gap L : ℕ}
    (hl_gap : l.HasLargeGap gap) (hl_le : ∀ i : n, |l i| ≤ L) :
    let tail (g : USign s) : ℝ := l.formalDegree * (2 / ‖(g : Matrix n n ℂ)‖) ^ (10 * card n ^ 3)
    Integrable tail ∧ ∫ g : USign s, tail g ≤ formalDegreeTailIntegralBound (card n) L :=
  integral_tail_le (hg := hl_gap) hl_le (10 * card n ^ 3) eight_mul_card_sq_lt

/-- In rank `1 ≤ n ≤ t` let the order `o` put the signs `+1` first, and let the weights `u' τ`
be dominant within each sign block, with gap `300 n_*` between the blocks, `n_* = kernelSeparationExponent (Core.numInfPlaces E) t`. Then
`|m_u'(h)| |h| ^ (6 n_*) ≤ 2 ^ (6 n_*) ∏_τ (2 / ‖h τ‖) ^ (10 n³)` for `h` in the archimedean group
`GInf E s`. Here `τ` runs over the infinite places, `m_u' = holMinorsPi s u'` is the product
over `τ` of the quotients of minors `holMinors s (u' τ)`, and `|h| = maxOpNorm h` is the largest
of the operator norms `‖h τ‖`. -/
private lemma norm_holMinorsPi_mul_pow_le (h_rank : card n ≤ t)
    (hu' : IsDominantWeightFamilyWithHolomorphicGap s o (holomorphicKernelGap (Core.numInfPlaces E) t) u') (h : GInf E s) :
    ‖holMinorsPi s u' h‖ * maxOpNorm h ^ (6 * kernelSeparationExponent (Core.numInfPlaces E) t) ≤
      2 ^ (6 * kernelSeparationExponent (Core.numInfPlaces E) t) * ∏ τ : InfinitePlace E, (2 / ‖(h τ : Matrix n n ℂ)‖) ^ (10 * card n ^ 3) := by
  -- Use `6 n_*` more powers of decay at a place `a` of largest norm.
  obtain ⟨a, ha⟩ : ∃ a : InfinitePlace E, ‖(h a : Matrix n n ℂ)‖ = maxOpNorm h := (IsGreatest.pi_norm _).1
  have ha_ne : ‖(h a : Matrix n n ℂ)‖ ≠ 0 := (one_pos.trans_le (U.one_le_norm (h a))).ne'
  have hdecay (τ : InfinitePlace E) : ‖holMinors s (u' τ) (h τ)‖ ≤
      (2 / ‖(h τ : Matrix n n ℂ)‖) ^ (10 * card n ^ 3 + if τ = a then 6 * kernelSeparationExponent (Core.numInfPlaces E) t else 0) := by
    let l : HCParam s := 2 * u' τ + twoRho (-o) ⊤
    obtain ⟨hgap, hcoeff⟩ : l.HasLargeGap (8 * kernelSeparationExponent (Core.numInfPlaces E) t) ∧
        ∀ g : USign s, l.dsCoeff g = holMinors s (u' τ) g :=
      hasLargeGap_and_dsCoeff_eq_holMinors (card_pos (α := InfinitePlace E)) h_rank hu'.isPosFirstOrder (hu'.isKDominant τ) (hu'.hasHolGap τ)
    rw [← hcoeff]
    exact norm_dsCoeff_le_pow hgap (by lia) (h τ)
  calc ‖holMinorsPi s u' h‖ * maxOpNorm h ^ (6 * kernelSeparationExponent (Core.numInfPlaces E) t)
      ≤ (∏ τ, (2 / ‖(h τ : Matrix n n ℂ)‖) ^ (10 * card n ^ 3 + if τ = a then 6 * kernelSeparationExponent (Core.numInfPlaces E) t else 0)) *
          ‖(h a : Matrix n n ℂ)‖ ^ (6 * kernelSeparationExponent (Core.numInfPlaces E) t) := by
        grw [holMinorsPi, norm_prod, hdecay, ha]
    _ = (∏ τ, (2 / ‖(h τ : Matrix n n ℂ)‖) ^ (10 * card n ^ 3)) *
          (2 / ‖(h a : Matrix n n ℂ)‖ * ‖(h a : Matrix n n ℂ)‖) ^ (6 * kernelSeparationExponent (Core.numInfPlaces E) t) := by
        simp only [pow_add, prod_mul_distrib, pow_ite, pow_zero, Fintype.prod_ite_eq', mul_pow,
          mul_assoc]
    _ = _ := by rw [div_mul_cancel₀ _ ha_ne, mul_comm]

/-- In rank `1 ≤ n ≤ t` let the order `o` put the signs `+1` first, and let the weights `u τ`
be dominant within each sign block, with gap `300 n_*` between the blocks, `n_* = kernelSeparationExponent (Core.numInfPlaces E) t`. Then
`|m_u(h)| |h| ^ (6 n_*)` is integrable on `GInf E s`, the product of the groups `U(diag s)` over
the infinite places `τ` of `E`. Here `m_u = holMinorsPi s u` is the product over `τ` of the
quotients of minors `holMinors s (u τ)` of weight `u τ`, and `|h| = maxOpNorm h` is the largest of
the operator norms `‖h τ‖`. -/
private lemma integrable_norm_holMinorsPi_mul_pow (h_rank : card n ≤ t)
    (hu : IsDominantWeightFamilyWithHolomorphicGap s o (holomorphicKernelGap (Core.numInfPlaces E) t) u) :
    Integrable fun h : GInf E s ↦ ‖holMinorsPi s u h‖ * maxOpNorm h ^ (6 * kernelSeparationExponent (Core.numInfPlaces E) t) := by
  have hcont : Continuous (holMinorsPi s u) := (isHolOfWeight_holMinorsPi hu.isPosFirstOrder hu.isKDominant).continuous
  have hdom_int : Integrable fun h : GInf E s ↦
      2 ^ (6 * kernelSeparationExponent (Core.numInfPlaces E) t) * ∏ τ : InfinitePlace E, (2 / ‖(h τ : Matrix n n ℂ)‖) ^ (10 * card n ^ 3) :=
    (Integrable.fintype_prod fun _ ↦ integrable_two_div_norm_pow eight_mul_card_sq_lt).const_mul _
  exact hdom_int.mono' (by fun_prop) (.of_forall fun h ↦ by
    simpa [abs_of_nonneg] using norm_holMinorsPi_mul_pow_le h_rank hu h)

omit [Nonempty n] in
/-- If the factor `holMinors s (u τ)` of `m_u = holMinorsPi s u` is the discrete series coefficient
of parameter `l τ` at every infinite place `τ`, then `∫ |m_u|²` is the inverse of the product of
the formal degrees of the `l τ`. -/
private lemma integral_norm_holMinorsPi_sq_eq_inv_prod {l : InfinitePlace E → HCParam s}
    (hl_coeff : ∀ (τ : InfinitePlace E) (g : USign s), (l τ).dsCoeff g = holMinors s (u τ) g) :
    ∫ h : GInf E s, ‖holMinorsPi s u h‖ ^ 2 = (∏ τ : InfinitePlace E, (l τ).formalDegree)⁻¹ := by
  simp [holMinorsPi, HCParam.formalDegree, prod_pow, ← integral_fintype_prod_volume_eq_prod,
    hl_coeff]

/-- In rank `1 ≤ n ≤ t` let the order `o` put the signs `+1` first, and let the weights `u τ`
be dominant within each sign block, with gap `300 n_*` between the blocks, `n_* = kernelSeparationExponent (Core.numInfPlaces E) t`. Then
`∫ |m_u|² > 0`, with the integral over `GInf E s`, the product of the groups `U(diag s)` over
the infinite places `τ` of `E`. Here `m_u = holMinorsPi s u` is the product over `τ` of the
quotients of minors `holMinors s (u τ)` of weight `u τ`. -/
lemma integral_norm_holMinorsPi_sq_pos (h_rank : card n ≤ t)
    (hu : IsDominantWeightFamilyWithHolomorphicGap s o (holomorphicKernelGap (Core.numInfPlaces E) t) u) :
    0 < ∫ h : GInf E s, ‖holMinorsPi s u h‖ ^ 2 := by
  let l (τ : InfinitePlace E) : HCParam s := 2 * u τ + twoRho (-o) ⊤
  obtain ⟨hl_gap, hl_coeff⟩ : (∀ τ : InfinitePlace E, (l τ).HasLargeGap (8 * kernelSeparationExponent (Core.numInfPlaces E) t)) ∧
      ∀ (τ : InfinitePlace E) (g : USign s), (l τ).dsCoeff g = holMinors s (u τ) g :=
    forall_and.1 fun τ ↦ hasLargeGap_and_dsCoeff_eq_holMinors (card_pos (α := InfinitePlace E)) h_rank hu.isPosFirstOrder (hu.isKDominant τ) (hu.hasHolGap τ)
  rw [integral_norm_holMinorsPi_sq_eq_inv_prod hl_coeff]
  exact inv_pos.2 (prod_pos fun τ _ ↦ formalDegree_pos (hl_gap τ))

/-- The integral of `‖holMinorsPi s u' h‖ * maxOpNorm h^(6*d)` is bounded by
`holomorphicMinorTailIntegralBound (card n) d L * ∫ h, ‖holMinorsPi s u h‖^2`.
Here `d` is the separation exponent and `L τ` bounds the Harish-Chandra parameter at `τ`. -/
private theorem integral_norm_holMinorsPi_mul_pow_le
    (h_rank : card n ≤ t)
    (hu : IsDominantWeightFamilyWithHolomorphicGap s o (holomorphicKernelGap (Core.numInfPlaces E) t) u)
    (hu' : IsDominantWeightFamilyWithHolomorphicGap s o (holomorphicKernelGap (Core.numInfPlaces E) t) u')
    {L : InfinitePlace E → ℕ} (hL : ∀ τ (i : n), |2 * u τ i + twoRho (-o) ⊤ i| ≤ L τ) :
    0 < ∫ h : GInf E s, ‖holMinorsPi s u h‖ ^ 2 ∧
    Integrable (fun h : GInf E s ↦ ‖holMinorsPi s u' h‖ * maxOpNorm h ^ (6 * kernelSeparationExponent (Core.numInfPlaces E) t)) ∧
    ∫ h : GInf E s, ‖holMinorsPi s u' h‖ * maxOpNorm h ^ (6 * kernelSeparationExponent (Core.numInfPlaces E) t) ≤
      holomorphicMinorTailIntegralBound (card n) (kernelSeparationExponent (Core.numInfPlaces E) t) L *
        ∫ h : GInf E s, ‖holMinorsPi s u h‖ ^ 2 := by
  refine ⟨integral_norm_holMinorsPi_sq_pos h_rank hu,
    integrable_norm_holMinorsPi_mul_pow h_rank hu', ?_⟩
  -- At each place the factors of `m_u` and `m_u'` are discrete series coefficients. So the
  -- integrand is at most `2 ^ (6 n_*) ∫ |m_u|²` times a product of tails
  -- `deg * (2 / ‖g‖) ^ (10 n³)`; the formal degrees are those of `u`, with product `(∫ |m_u|²)⁻¹`.
  let l (τ : InfinitePlace E) : HCParam s := 2 * u τ + twoRho (-o) ⊤
  obtain ⟨hl_gap, hl_coeff⟩ : (∀ τ, (l τ).HasLargeGap (8 * kernelSeparationExponent (Core.numInfPlaces E) t)) ∧
      ∀ (τ : InfinitePlace E) (g : USign s), (l τ).dsCoeff g = holMinors s (u τ) g :=
    forall_and.1 fun τ ↦ hasLargeGap_and_dsCoeff_eq_holMinors (card_pos (α := InfinitePlace E)) h_rank hu.isPosFirstOrder (hu.isKDominant τ) (hu.hasHolGap τ)
  let tail (τ : InfinitePlace E) (g : USign s) : ℝ :=
    (l τ).formalDegree * (2 / ‖(g : Matrix n n ℂ)‖) ^ (10 * card n ^ 3)
  obtain ⟨htail_int, htail_le⟩ : (∀ τ : InfinitePlace E, Integrable (tail τ)) ∧
      ∀ τ : InfinitePlace E, ∫ g, tail τ g ≤ formalDegreeTailIntegralBound (card n) (L τ) :=
    forall_and.1 fun τ ↦ integrable_tail_and_integral_le (hl_gap τ) (hL τ)
  set I : ℝ := ∫ h : GInf E s, ‖holMinorsPi s u h‖ ^ 2
  have hI : I = (∏ τ, (l τ).formalDegree)⁻¹ := integral_norm_holMinorsPi_sq_eq_inv_prod hl_coeff
  have hdeg_pos (τ : InfinitePlace E) : 0 < (l τ).formalDegree := formalDegree_pos (hl_gap τ)
  have hbound (h : GInf E s) : ‖‖holMinorsPi s u' h‖ * maxOpNorm h ^ (6 * kernelSeparationExponent (Core.numInfPlaces E) t)‖ ≤
      2 ^ (6 * kernelSeparationExponent (Core.numInfPlaces E) t) * I * ∏ τ, tail τ (h τ) := by
    rw [Real.norm_of_nonneg (by positivity), hI, prod_mul_distrib, mul_assoc,
      inv_mul_cancel_left₀ (prod_pos fun τ _ ↦ hdeg_pos τ).ne']
    exact norm_holMinorsPi_mul_pow_le h_rank hu' h
  have hI_pos : 0 < I := integral_norm_holMinorsPi_sq_pos h_rank hu
  calc _ ≤ ∫ h : GInf E s, 2 ^ (6 * kernelSeparationExponent (Core.numInfPlaces E) t) * I * ∏ τ, tail τ (h τ) :=
        (le_abs_self _).trans (norm_integral_le_of_norm_le
          ((Integrable.fintype_prod htail_int).const_mul _) (.of_forall hbound))
    _ = 2 ^ (6 * kernelSeparationExponent (Core.numInfPlaces E) t) * (∏ τ, ∫ g, tail τ g) * I := by
        rw [integral_const_mul, integral_fintype_prod_volume_eq_prod, mul_right_comm]
    _ ≤ holomorphicMinorTailIntegralBound (card n) (kernelSeparationExponent (Core.numInfPlaces E) t) L * I := by
        unfold holomorphicMinorTailIntegralBound
        gcongr with τ
        exacts [fun τ _ ↦ integral_nonneg fun g ↦ mul_nonneg (hdeg_pos τ).le (by positivity),
          htail_le τ]

/-- The doubled parameter satisfies `|2 * u i + twoRho (-o) ⊤ i| ≤ 2 * ⌊A⌋₊ + card n`
if the weight entry has `|(u i : ℝ)| ≤ A`. -/
lemma abs_two_mul_add_twoRho_le_of_abs_le
    {n : Type} [Fintype n] [DecidableEq n] (o u : n → ℤ) (i : n) {A : ℝ}
    (hi : |(u i : ℝ)| ≤ A) :
    |2 * u i + twoRho (-o) ⊤ i| ≤ (2 * ⌊A⌋₊ + Fintype.card n : ℕ) := by
  have h_abs : (u i).natAbs ≤ ⌊A⌋₊ := Nat.le_floor (by simpa using hi)
  have hρ : |twoRho (-o) ⊤ i| ≤ Fintype.card n := abs_twoRho_le ⊤ i (-o)
  calc
    _ ≤ 2 * (u i).natAbs + |twoRho (-o) ⊤ i| :=
      (abs_add_le _ _).trans_eq (by simp)
    _ ≤ _ := by lia

/-- The product of tail bounds is at most `b^d` when the rank and the parameter bounds satisfy
the stated scale inequalities, with `d = kernelSeparationExponent (card Φ) t`. -/
lemma holomorphicMinorTailIntegralBound_le_pow
    {Φ : Type*} [Fintype Φ] {b : ℝ} {n t : ℕ} {L : Φ → ℕ}
    (h_rank : n ≤ t) (hb : (2 : ℝ)^25 ≤ b) (ht : 14 ≤ t)
    (h_scale : (2000 * ((t : ℝ) + (2 * (5 * b) + t) + 1)^6 : ℝ) ≤ b^7)
    (hL : ∀ τ, (L τ : ℝ) ≤ 2 * (5 * b) + t) :
    holomorphicMinorTailIntegralBound n (kernelSeparationExponent (Fintype.card Φ) t) L ≤
      b ^ kernelSeparationExponent (Fintype.card Φ) t := by
  have hb_one : 1 ≤ b := (by norm_num : (1 : ℝ) ≤ 2^25).trans hb
  have ht_pos : 0 < t := by omega
  unfold holomorphicMinorTailIntegralBound
  calc
    _ ≤ 2 ^ (6 * kernelSeparationExponent (Fintype.card Φ) t) *
        ∏ _τ : Φ, (2 ^ (13 * t^3) * b ^ (14 * t^2)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact Finset.prod_le_prod₀
        (fun τ _ ↦ by unfold formalDegreeTailIntegralBound; positivity)
        (fun τ _ ↦ eight_mul_pow_mul_two_pow_le h_rank ht_pos hb_one h_scale (hL τ))
    _ = 2 ^ (6 * kernelSeparationExponent (Fintype.card Φ) t) *
        (2 ^ (13 * t^3) * b ^ (14 * t^2)) ^ Fintype.card Φ := by
      rw [prod_const, card_univ]
    _ ≤ _ := two_pow_mul_tailConstant_pow_le hb ht

/-- `A * holMinorsPi s u'` is integrable and its integral has norm at most
`C * holomorphicMinorTailIntegralBound (card n) d L * ∫ h, ‖holMinorsPi s u h‖^2`
when `‖A h‖ ≤ C * maxOpNorm h^(6*d)`. -/
theorem integrable_mul_holMinorsPi
    (h_rank : card n ≤ t)
    (hu : IsDominantWeightFamilyWithHolomorphicGap s o (holomorphicKernelGap (Core.numInfPlaces E) t) u)
    (hu' : IsDominantWeightFamilyWithHolomorphicGap s o (holomorphicKernelGap (Core.numInfPlaces E) t) u')
    {L : InfinitePlace E → ℕ} (hL : ∀ τ (i : n), |2 * u τ i + twoRho (-o) ⊤ i| ≤ L τ)
    {A : GInf E s → ℂ} {C : ℝ} (hA : Continuous A)
    (hA_le : ∀ h : GInf E s, ‖A h‖ ≤ C * maxOpNorm h ^ (6 * kernelSeparationExponent (Core.numInfPlaces E) t)) :
    Integrable (A * holMinorsPi s u') ∧
    ‖∫ h : GInf E s, A h * holMinorsPi s u' h‖ ≤
      C * holomorphicMinorTailIntegralBound (card n) (kernelSeparationExponent (Core.numInfPlaces E) t) L * ∫ h : GInf E s, ‖holMinorsPi s u h‖ ^ 2 := by
  obtain ⟨-, hint, hle⟩ : 0 < ∫ h : GInf E s, ‖holMinorsPi s u h‖ ^ 2 ∧
      Integrable (fun h : GInf E s ↦ ‖holMinorsPi s u' h‖ * maxOpNorm h ^ (6 * kernelSeparationExponent (Core.numInfPlaces E) t)) ∧
      ∫ h : GInf E s, ‖holMinorsPi s u' h‖ * maxOpNorm h ^ (6 * kernelSeparationExponent (Core.numInfPlaces E) t) ≤
        holomorphicMinorTailIntegralBound (card n) (kernelSeparationExponent (Core.numInfPlaces E) t) L * ∫ h : GInf E s, ‖holMinorsPi s u h‖ ^ 2 :=
    integral_norm_holMinorsPi_mul_pow_le h_rank hu hu' hL
  have hC : 0 ≤ C := by simpa [maxOpNorm] using (norm_nonneg _).trans (hA_le 1)
  have hcont : Continuous (holMinorsPi s u') := (isHolOfWeight_holMinorsPi hu'.isPosFirstOrder hu'.isKDominant).continuous
  have hbound (h : GInf E s) : ‖A h * holMinorsPi s u' h‖ ≤
      C * (‖holMinorsPi s u' h‖ * maxOpNorm h ^ (6 * kernelSeparationExponent (Core.numInfPlaces E) t)) := by
    grw [norm_mul, hA_le, mul_assoc, mul_comm (maxOpNorm h ^ _)]
  refine ⟨(hint.const_mul C).mono' (by fun_prop) (.of_forall hbound), ?_⟩
  calc _ ≤ ∫ h : GInf E s, C * (‖holMinorsPi s u' h‖ * maxOpNorm h ^ (6 * kernelSeparationExponent (Core.numInfPlaces E) t)) :=
        norm_integral_le_of_norm_le (hint.const_mul C) (.of_forall hbound)
    _ ≤ _ := by grw [integral_const_mul, hle, mul_assoc]

/-- For the separation exponent `n_*`, let the rank satisfy `1 ≤ n ≤ t`. Let the
order `o` put the signs `+1` first, and let the weights `u τ` be dominant within each sign block,
with gap `300 n_*` between the blocks. Then `holMinorsPi s u`, the product of quotients of minors of
weight `u`, is integrable. -/
theorem integrable_holMinorsPi (h_rank : card n ≤ t)
    (hu : IsDominantWeightFamilyWithHolomorphicGap s o (holomorphicKernelGap (Core.numInfPlaces E) t) u) :
    Integrable (holMinorsPi s u) := by
  have hbound (h : GInf E s) :
      ‖holMinorsPi s u h‖ ≤ ‖holMinorsPi s u h‖ * maxOpNorm h ^ (6 * kernelSeparationExponent (Core.numInfPlaces E) t) :=
    le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ (ThetaLift.Rows.one_le_maxOpNorm h))
  exact (integrable_norm_holMinorsPi_mul_pow h_rank hu).mono'
    (isHolOfWeight_holMinorsPi hu.isPosFirstOrder hu.isKDominant).continuous.aestronglyMeasurable (.of_forall hbound)

/-- When `∫ W K' m_u' = 0` and both kernels are within `δ * maxOpNorm h^(6*d)` of `K₀`,
the weighted integral of `K` has norm at most `2 * δ * M * Γ * ∫ h, ‖holMinorsPi s u h‖^2`.
Here `m_u' = holMinorsPi s u'`, `Γ = holomorphicMinorTailIntegralBound (card n) d L` and
`‖W h‖ ≤ M`. -/
private lemma norm_integral_mul_holMinorsPi_mul_le
    (h_rank : card n ≤ t)
    (hu : IsDominantWeightFamilyWithHolomorphicGap s o (holomorphicKernelGap (Core.numInfPlaces E) t) u)
    (hu' : IsDominantWeightFamilyWithHolomorphicGap s o (holomorphicKernelGap (Core.numInfPlaces E) t) u')
    {L : InfinitePlace E → ℕ} (hL : ∀ τ (i : n), |2 * u τ i + twoRho (-o) ⊤ i| ≤ L τ)
    {W K K' K₀ : GInf E s → ℂ} {M δ : ℝ} (hW : Continuous W) (hK : Continuous K)
    (hK' : Continuous K') (hW_le : ∀ h : GInf E s, ‖W h‖ ≤ M)
    (hK_close : ∀ h : GInf E s, ‖K h - K₀ h‖ ≤ δ * maxOpNorm h ^ (6 * kernelSeparationExponent (Core.numInfPlaces E) t))
    (hK'_close : ∀ h : GInf E s, ‖K' h - K₀ h‖ ≤ δ * maxOpNorm h ^ (6 * kernelSeparationExponent (Core.numInfPlaces E) t))
    (h_orth : ∫ h : GInf E s, W h * K' h * holMinorsPi s u' h = 0)
    (h_int : Integrable fun h : GInf E s ↦ (K * holMinorsPi s u') h * W h) :
    ‖∫ h : GInf E s, (K * holMinorsPi s u') h * W h‖ ≤
      2 * δ * M * holomorphicMinorTailIntegralBound (card n) (kernelSeparationExponent (Core.numInfPlaces E) t) L * ∫ h : GInf E s, ‖holMinorsPi s u h‖ ^ 2 := by
  -- Orthogonality lets us replace `K` by the small function `K - K'`.
  have hM : 0 ≤ M := (norm_nonneg _).trans (hW_le 1)
  have hdiff_le (h : GInf E s) :
      ‖(W * (K - K')) h‖ ≤ 2 * δ * M * maxOpNorm h ^ (6 * kernelSeparationExponent (Core.numInfPlaces E) t) :=
    calc ‖W h * (K h - K' h)‖ ≤ M * (‖K h - K₀ h‖ + ‖K' h - K₀ h‖) := by
          grw [norm_mul, hW_le, norm_sub_le_norm_sub_add_norm_sub _ (K₀ h), norm_sub_rev (K₀ h)]
      _ ≤ M * (δ * maxOpNorm h ^ (6 * kernelSeparationExponent (Core.numInfPlaces E) t) + δ * maxOpNorm h ^ (6 * kernelSeparationExponent (Core.numInfPlaces E) t)) := by
          grw [hK_close, hK'_close]
      _ = _ := by ring
  obtain ⟨hdiff_int, hdiff⟩ : Integrable (W * (K - K') * holMinorsPi s u') ∧
      ‖∫ h, (W * (K - K')) h * holMinorsPi s u' h‖ ≤
        2 * δ * M * holomorphicMinorTailIntegralBound (card n) (kernelSeparationExponent (Core.numInfPlaces E) t) L * ∫ h, ‖holMinorsPi s u h‖ ^ 2 :=
    integrable_mul_holMinorsPi h_rank hu hu' hL
      (hW.mul (hK.sub hK')) hdiff_le
  have hsub : ∫ h, (K * holMinorsPi s u') h * W h - (W * (K - K') * holMinorsPi s u') h = 0 :=
    (integral_congr_ae (.of_forall fun h ↦ by simp; ring)).trans h_orth
  rw [integral_sub h_int hdiff_int, sub_eq_zero] at hsub
  rwa [hsub]

omit [Nonempty n] in
/-- Let the order `o` put the signs `+1` first, let `u` be dominant within each sign block, write
`m_u = holMinorsPi s u`, and let `f` be holomorphic of weight `u`: it extends analytically to
products with `o`-triangular matrices, on which it transforms by the character `u`. Let `W θ` be a
family of functions on the group whose mean over the circle is the conjugate of `c m_u`, with
`c ≠ 0`. If `f(h) W θ h` is jointly integrable and `|∫ f W θ| ≤ B` whenever this integral converges,
then `(∫ |m_u|²) |f 1| |c| ≤ B`. -/
private lemma integral_mul_norm_apply_one_mul_le (ho : IsPosFirstOrder s o)
    (hu_dom : ∀ τ : InfinitePlace E, IsKDominant s o (u τ)) {f : GInf E s → ℂ} (hf : IsHolOfWeight s o u f)
    {W : UnitAddCircle → GInf E s → ℂ} {c : ℂ} {B : ℝ} (hc : c ≠ 0)
    (hW_mean : ∀ h : GInf E s,
      ∫ θ : UnitAddCircle, W θ h = starRingEnd ℂ (holMinorsPi s u h * c))
    (h_int : Integrable (Function.uncurry fun (θ : UnitAddCircle) (h : GInf E s) ↦ f h * W θ h)
      (volume.prod volume))
    (h_le : ∀ θ : UnitAddCircle, Integrable (fun h : GInf E s ↦ f h * W θ h) →
      ‖∫ h : GInf E s, f h * W θ h‖ ≤ B) :
    (∫ h : GInf E s, ‖holMinorsPi s u h‖ ^ 2) * ‖f 1‖ * ‖c‖ ≤ B := by
  -- Exchange the integrals over `θ` and `h`, then use the reproducing formula for `f`.
  set I : ℝ := ∫ h : GInf E s, ‖holMinorsPi s u h‖ ^ 2 with hI
  have hI_nonneg : 0 ≤ I := integral_nonneg fun h ↦ sq_nonneg _
  let A (h : GInf E s) : ℂ := f h * starRingEnd ℂ (holMinorsPi s u h)
  have hA (h : GInf E s) : ∫ θ, f h * W θ h = A h * starRingEnd ℂ c := by
    rw [integral_const_mul, hW_mean, map_mul, ← mul_assoc]
  have hA_int : Integrable A := by
    simpa [hA, integrable_mul_const_iff, hc] using h_int.integral_prod_right
  have hrepr : ∫ h, A h = I * f 1 := by
    simpa [A, ← hI] using hf.integral_mul_conj_holMinorsPi ho hu_dom hA_int
  calc _ = ‖∫ h, ∫ θ, f h * W θ h‖ := by
        simp [hA, integral_mul_const, hrepr, abs_of_nonneg hI_nonneg]
    _ = ‖∫ θ, ∫ h, f h * W θ h‖ := by rw [integral_integral_swap h_int]
    _ ≤ B * (volume : Measure UnitAddCircle).real .univ :=
        norm_integral_le_of_norm_le_const (h_int.prod_right_ae.mono h_le)
    _ = B := by simp [Measure.real]

/-- `‖K₀ 1‖ ≤ (4 * holomorphicMinorTailIntegralBound (card n) d L + 1) * δ` when every peak
of `F` supplies a holomorphic kernel within `δ * maxOpNorm h^(6*d)` of `K₀` with
vanishing weighted integral. The exponent `d` is the separation exponent. -/
theorem norm_apply_one_le_of_forall_isPeak
    (h_rank : card n ≤ t)
    (hu : IsDominantWeightFamilyWithHolomorphicGap s o (holomorphicKernelGap (Core.numInfPlaces E) t) u)
    (hu' : IsDominantWeightFamilyWithHolomorphicGap s o (holomorphicKernelGap (Core.numInfPlaces E) t) u')
    {L : InfinitePlace E → ℕ} (hL : ∀ τ (i : n), |2 * u τ i + twoRho (-o) ⊤ i| ≤ L τ)
    {F : UnitaryGroups.G E s → ℂ} {z : UnitaryGroups.G E s} {K₀ : GInf E s → ℂ} {C δ : ℝ}
    (hF : Continuous F) (hF_hol : IsAdelicHol o u F) (hz : IsPeak F z)
    (hK₀_le : ∀ h : GInf E s, ‖K₀ h‖ ≤ C)
    (h_orth : ∀ x : UnitaryGroups.G E s, IsPeak F x → ∃ K : GInf E s → ℂ,
      IsHolOfWeight s o (u - u') K ∧
      (∀ h : GInf E s, ‖K h - K₀ h‖ ≤ δ * maxOpNorm h ^ (6 * kernelSeparationExponent (Core.numInfPlaces E) t)) ∧
      ∫ h : GInf E s, star (F (x * (h, 1))) * K h * holMinorsPi s u' h = 0) :
    ‖K₀ 1‖ ≤ (4 * holomorphicMinorTailIntegralBound (card n) (kernelSeparationExponent (Core.numInfPlaces E) t) L + 1) * δ := by
  -- Fix one function at the base peak. Each rotated peak supplies a comparison function only
  -- for estimating its individual error. Average the base function against the rotating translate
  -- of `F`, whose mean is `F z * m_u`, and apply the reproducing formula.
  set I : ℝ := ∫ h : GInf E s, ‖holMinorsPi s u h‖ ^ 2
  have hI_pos : 0 < I := integral_norm_holMinorsPi_sq_pos h_rank hu
  let rot (θ : UnitAddCircle) : GInf E s := fun _ ↦ diagTorus s fun i ↦ θ.toCircle ^ o i
  have hpeak (θ : UnitAddCircle) : IsPeak F (z * (rot θ, 1)) := by
    have hF_rot : F (z * (rot θ, 1)) = (∏ τ, ∏ i, (↑(θ.toCircle ^ o i) : ℂ) ^ u τ i) * F z := by
      simpa [Prod.mk_one_one] using (hF_hol z).apply_mul_diagTorus 1 fun i ↦ θ.toCircle ^ o i
    exact hz.of_norm_le (by simp [hF_rot, Circle.norm_coe])
  have hK (θ : UnitAddCircle) : ∃ K : GInf E s → ℂ, IsHolOfWeight s o (u - u') K ∧
      (∀ h, ‖K h - K₀ h‖ ≤ δ * maxOpNorm h ^ (6 * kernelSeparationExponent (Core.numInfPlaces E) t)) ∧
      ∫ h, star (F (z * (rot θ, 1) * (h, 1))) * K h * holMinorsPi s u' h = 0 :=
    h_orth (z * (rot θ, 1)) (hpeak θ)
  obtain ⟨K_base, hK_base_hol, hK_base_close, -⟩ := hK 0
  -- `W θ` is the conjugate of the quotient of the rotated translate of `F` by the character.
  let W (θ : UnitAddCircle) (h : GInf E s) : ℂ :=
    starRingEnd ℂ (F (z * (rot θ * h, 1)) * ∏ τ, ∏ i, ↑((θ.toCircle ^ o i) ^ u τ i)⁻¹)
  have hW_orth (θ : UnitAddCircle) (K : GInf E s → ℂ)
      (h_orth_K : ∫ h, star (F (z * (rot θ, 1) * (h, 1))) * K h * holMinorsPi s u' h = 0) :
      ∫ h, W θ h * K h * holMinorsPi s u' h = 0 :=
    calc
      _ = ∫ h, star (F (z * (rot θ, 1) * (h, 1))) * K h * holMinorsPi s u' h *
          starRingEnd ℂ (∏ τ, ∏ i, ↑((θ.toCircle ^ o i) ^ u τ i)⁻¹) := by
          congr with h
          simp [W, mul_assoc z]
          ring
      _ = 0 := by rw [integral_mul_const, h_orth_K, zero_mul]
  -- As `h ↦ F (z h)` is holomorphic of weight `u`, this quotient has circle mean `m_u * F z`.
  have hW_mean (h : GInf E s) : ∫ θ, W θ h = starRingEnd ℂ (holMinorsPi s u h * F z) := by
    rw [← mul_one z, ← Prod.mk_one_one, ← (hF_hol z).circle_mean_holMinorsPi hu.isPosFirstOrder hu.isKDominant h,
      integral_conj]
  have hW_le (θ : UnitAddCircle) (h : GInf E s) : ‖W θ h‖ ≤ 2 * ‖F z‖ := by
    simpa [W, Circle.norm_coe] using hz.norm_le (z * (rot θ * h, 1))
  have hK_le (h : GInf E s) : ‖K_base h‖ ≤ (C + δ) * maxOpNorm h ^ (6 * kernelSeparationExponent (Core.numInfPlaces E) t) := by
    grw [norm_le_insert' _ (K₀ h), hK_base_close, hK₀_le, add_mul,
      ← le_mul_of_one_le_right ((norm_nonneg _).trans (hK₀_le h))
        (one_le_pow₀ (ThetaLift.Rows.one_le_maxOpNorm h))]
  have hK_int : Integrable (K_base * holMinorsPi s u') :=
    (integrable_mul_holMinorsPi h_rank hu hu' hL
      hK_base_hol.continuous hK_le).1
  have hprod_int : Integrable
      (Function.uncurry fun θ h ↦ (K_base * holMinorsPi s u') h * W θ h) (volume.prod volume) :=
    (hK_int.comp_snd volume).mul_bdd (g := W.uncurry) (by fun_prop)
      (.of_forall fun x ↦ hW_le x.1 x.2)
  have hslice (θ : UnitAddCircle) (hθ : Integrable fun h ↦ (K_base * holMinorsPi s u') h * W θ h) :
      ‖∫ h, (K_base * holMinorsPi s u') h * W θ h‖ ≤ 2 * δ * (2 * ‖F z‖) * holomorphicMinorTailIntegralBound (card n) (kernelSeparationExponent (Core.numInfPlaces E) t) L * I := by
    obtain ⟨K, hK_hol, hK_close, hK_orth⟩ := hK θ
    exact norm_integral_mul_holMinorsPi_mul_le h_rank hu hu' hL
      (by fun_prop) hK_base_hol.continuous hK_hol.continuous (hW_le θ) hK_base_close hK_close
      (hW_orth θ K hK_orth) hθ
  -- `K_base * m_u'` is holomorphic of weight `u`, and its value at `1` is `K_base 1`.
  have hhol : IsHolOfWeight s o u (K_base * holMinorsPi s u') := by
    simpa using hK_base_hol.mul hu.isPosFirstOrder.1 (isHolOfWeight_holMinorsPi hu'.isPosFirstOrder hu'.isKDominant)
  have h_le : I * ‖K_base 1‖ * ‖F z‖ ≤ 2 * δ * (2 * ‖F z‖) * holomorphicMinorTailIntegralBound (card n) (kernelSeparationExponent (Core.numInfPlaces E) t) L * I := by
    simpa using
      integral_mul_norm_apply_one_mul_le hu.isPosFirstOrder hu.isKDominant hhol hz.ne_zero hW_mean hprod_int hslice
  have hK_one : ‖K_base 1‖ ≤ 4 * δ * holomorphicMinorTailIntegralBound (card n) (kernelSeparationExponent (Core.numInfPlaces E) t) L :=
    le_of_mul_le_mul_right (by linarith) (mul_pos hI_pos (norm_pos_iff.2 hz.ne_zero))
  have hK_diff : ‖K_base 1 - K₀ 1‖ ≤ δ := by simpa [maxOpNorm] using hK_base_close 1
  linarith [norm_le_insert (K_base 1) (K₀ 1)]

end DiscreteSeries

end Isolation
