module

public import AutomorphicTheory.ThetaFunction.JetEstimates.Sharpness.ResolutionForms
public import AutomorphicTheory.ThetaFunction.NumberTheory.PrimeSums.PartnerWeightSums
public import Foundations.LinearAlgebra.NumberTheory.General.PadicFactorials

/-! # Valuation bounds at split, inert and ramified primes from the frame and degrees -/

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule ThetaFunction UnitaryGroups Weil

@[expose] public section


namespace ThetaFunction

open MvPowerSeries Finset Nat Parameters CMLattice NumberField

/-- The partner permutation at exponent `e`, given by left multiplication by the place of `-p^e`. -/
noncomputable def partnerPerm (P : Parameters) (s p e : ℕ) : Equiv.Perm (P.Φ s) :=
  Equiv.mulLeft (P.placeOfInt s (-p ^ e))

@[simp]
lemma partnerPerm_apply (P : Parameters) (s p e : ℕ) (τ : P.Φ s) :
    partnerPerm P s p e τ = P.partner s p e τ := rfl

/-- The product of the `h` integers immediately following `(l - h)₊`. -/
def lossProductAt (h l : ℕ) : ℕ := (l - h + 1).ascFactorial h

lemma lossProductAt_ne_zero (h l : ℕ) : lossProductAt h l ≠ 0 := (ascFactorial_pos _ _).ne'

/-- The degree at each infinite place lies between its prescribed weight and that weight
plus the common radius. -/
structure IsDegreeInWeightInterval {P : Parameters} {s : ℕ}
    (W : P.Φ s → ℕ) (radius : ℝ) (l : P.Φ s × Unit →₀ ℕ) : Prop where
  /-- The degree at each place is at least the weight. -/
  weight_le (τ : P.Φ s) : (W τ : ℝ) ≤ l (τ, ())
  /-- The degree at each place exceeds the weight by at most the radius. -/
  le_weight_add (τ : P.Φ s) : l (τ, ()) ≤ (W τ : ℝ) + radius

/-- The degree bounds and the local loss-product inequality for sharpness at the assigned
weights. Here `k` is the prime cutoff, `h` is the number of loss factors, and
`aOverX₁` is the ratio entering the bound for the sum of the partner minima. -/
def SharpnessDegreeConditions {P : Parameters} {s : ℕ} (W : P.Φ s → ℕ)
    (k h : ℕ) (b logB aOverX₁ : ℝ) (l : P.Φ s × Unit →₀ ℕ) : Prop :=
  (∀ τ : P.Φ s, (W τ : ℝ) ≤ l (τ, ())) ∧
  (∀ τ : P.Φ s, (l (τ, ()) : ℝ) ≤ 2 * b) ∧
  (∀ τ : P.Φ s, (l (τ, ()) : ℝ) ≤ (W τ : ℝ) + h) ∧
  ∀ (p : ℕ) [Fact p.Prime], p ≤ k → ∀ τ : P.Φ s,
    3 * (logB + 2) + ((l (τ, ()) : ℝ) - W τ) +
      1 + l₀ s * aOverX₁ + 2 * b / (k * p) ≤ padicValNat p (lossProductAt h (l (τ, ())))

/-- At `τ`, the degree `l = ell (τ, ())` lies between `W τ` and `W τ + h`, and the
quotient `(l - h) / p` is at most `h`. Here `l - h` is truncated subtraction in `ℕ`. -/
def FitsLargeInertDegrees {Φ : Type} (p h : ℕ) (W : Φ → ℕ) (ell : Φ × Unit →₀ ℕ) : Prop :=
  (∀ τ, W τ ≤ ell (τ, ()) ∧ ell (τ, ()) ≤ W τ + h) ∧
  ∀ τ, (ell (τ, ()) - h) / p ≤ h

/-- On the coupling set `T`, require `e τ ∈ positivePartnerExponents d p` and
`j τ = ell (τ, ()) / p ^ e τ`. Off `T`, require `j τ = 0`. The set `T` can be nonempty
only at an inert prime.

The source and partner degrees satisfy `α + β ≤ ell`, with `η = ell - (α + β)`.
At each place the valuation of the loss product bounds the factorial splitting loss
plus the degree excess weighted by `gammaPrime d p` and the partner minimum weighted by
`piPrimeValuation d p`, after deducting `j τ`. -/
def FitsSmallPrimeCouplings {Φ : Type} [Fintype Φ] [DecidableEq Φ]
    (d p h : ℕ) [Fact d.Prime] (pr : ℕ → Equiv.Perm Φ) (W : Φ → ℕ) (ell : Φ × Unit →₀ ℕ)
    (T : Finset Φ) (e j : Φ → ℕ) : Prop :=
  (∀ τ ∈ T, e τ ∈ positivePartnerExponents d p ∧ j τ = ell (τ, ()) / p ^ e τ) ∧
  (∀ τ ∉ T, j τ = 0) ∧ (T.Nonempty → chiK d p = -1) ∧
  IsCouplingFamily (fun e τ ↦ pr e τ) T e ∧
  let α := powerDegree p T e j
  let β := partnerDegree (fun e τ ↦ pr e τ) T e j
  let η := ell - (α + β)
  α + β ≤ ell ∧ ∀ τ,
    let u := (τ, ())
    let splitLoss : ℝ := (padicValNat p (ell u)! : ℝ) -
      padicValNat p (α u)! - padicValNat p (β u)! - padicValNat p (η u)!
    gammaPrime d p * ((ell u : ℝ) - W τ) +
      piPrimeValuation d p * partnerMinAt d p pr W τ - j τ + splitLoss ≤
      padicValNat p (lossProductAt h (ell u))

/-- At least one linear form of the resolution has unit coefficients at all places. -/
def HasUnitResolutionForm {P : Parameters} {s p : ℕ} [Fact p.Prime] [PadicPlace p]
    {J : Type} [Fintype J] (w : J → P.E s) : Prop :=
  ∃ i : J, ∀ u : P.Φ s × Unit, ‖(P.resolutionForms s w i u : ℂ_[p])‖ = 1

/-- The cutoff `k` is at least `P.d`. Each inert prime above `k` has the prescribed degree
window, and each nonsplit prime at most `k` has compatible couplings. -/
def HasSharpnessCouplings (P : Parameters) (s k h : ℕ)
    (W : P.Φ s → ℕ) (ell : P.Φ s × Unit →₀ ℕ) : Prop :=
  P.d ≤ k ∧
  (∀ (p : ℕ) [Fact p.Prime], k < p → chiK P.d p = -1 →
    FitsLargeInertDegrees p h W ell) ∧
  (∀ (p : ℕ) [Fact p.Prime], p ≤ k → chiK P.d p ≠ 1 →
    ∃ (T : Finset (P.Φ s)) (e j : P.Φ s → ℕ),
      FitsSmallPrimeCouplings P.d p h (partnerPerm P s p) W ell T e j)

variable {P : Parameters} {s M h : ℕ} {piBar : 𝓞 P.K} {W : P.Φ s → ℕ}

private lemma padicValNat_factorial_sub_min_le {p : ℕ} [Fact p.Prime] {l : P.Φ s × Unit →₀ ℕ}
    (hl : FitsLargeInertDegrees p h W l) (h_inert : chiK P.d p = -1) (τ : P.Φ s) :
    (padicValNat p (l (τ, ()))! : ℝ) -
        (min ((l (τ, ()) - h) / p) (l (P.partner s p 1 τ, ())) : ℕ) ≤
      weightPrimeSum P.d p (partnerPerm P s p) W (W τ) τ + 2 * padicValNat p (lossProductAt h (l (τ, ()))) := by
  set i : ℕ := (l (τ, ()) - h) / p with hi
  set B : ℕ := lossProductAt h (l (τ, ())) with hB_def
  have hB : B ≠ 0 := lossProductAt_ne_zero _ _
  have h_fact : padicValNat p i ! ≤ padicValNat p B :=
    (padicValNat_mono_of_dvd (factorial_dvd_factorial (hl.2 τ)) (factorial_ne_zero _)).trans
      (padicValNat_mono_of_dvd (factorial_dvd_ascFactorial _ _) hB)
  have h_split : padicValNat p (l (τ, ()))! ≤ padicValNat p (l (τ, ()) - h)! + padicValNat p B := by
    rw [← padicValNat.mul (factorial_ne_zero _) hB, hB_def, lossProductAt, factorial_mul_ascFactorial]
    exact padicValNat_mono_of_dvd (factorial_dvd_factorial le_tsub_add) (factorial_ne_zero _)
  have h_val : padicValNat p (l (τ, ()))! ≤ i + 2 * padicValNat p B :=
    calc _ ≤ _ := h_split
      _ = i + padicValNat p i ! + padicValNat p B := by rw [padicValNat_factorial_eq_div_add]
      _ ≤ i + 2 * padicValNat p B := by lia
  have h_sub_le_weight : ((l (τ, ()) - h : ℕ) : ℝ) ≤ W τ :=
    cast_le.2 (tsub_le_iff_right.2 (hl.1 τ).2)
  have h_quot : (i : ℝ) ≤ W τ / p := by grw [hi, cast_div_le, h_sub_le_weight]
  have h_min : (i : ℝ) - (min i (l (P.partner s p 1 τ, ())) : ℕ) ≤
      (W τ / p - W (P.partner s p 1 τ) : ℝ)⁺ := by
    rw [cast_min, ← max_sub_sub_left, sub_self]
    exact max_le (posPart_nonneg _) ((sub_le_sub h_quot (cast_le.2 (hl.1 _).1)).trans (le_posPart _))
  rw [← cast_le (α := ℝ), cast_add, cast_mul, cast_ofNat] at h_val
  have h_local := posPart_le_weightPrimeSum_of_inert P.d p (partnerPerm P s p) W h_inert τ
  rw [partnerPerm_apply] at h_local
  linarith

variable {p : ℕ} [hp : Fact p.Prime] [PadicPlace p]
  {J : Type} [Fintype J] {w : J → P.E s} {c : J → ℕ} {l : P.Φ s × Unit →₀ ℕ}

private lemma leastValLE_twelve_of_split
    (h_unit : HasUnitResolutionForm (p := p) w) (h_split : chiK P.d p = 1) :
    P.cmCurve.LeastValLE (p := p) (P.resolutionForms s w) c 12 l
      (-∑ x : P.Φ s × Unit, (padicValNat p (l x)! : ℝ)) := by
  obtain ⟨i, hi⟩ := h_unit
  have h_six : P.cmCurve.LeastValLE (p := p) (P.resolutionForms s w) c 6 l
      (0 - ∑ x : P.Φ s × Unit, (padicValNat p (l x)! : ℝ)) := by
    simpa only [gammaPrime_of_split h_split, zero_mul] using
      P.cmCurve.leastValLE_of_unit_coefficients c hi l
  simpa only [zero_add, zero_sub] using (leastValLE_zero (n := 6)).add h_six

omit hp [PadicPlace p] in
private lemma powerDegree_add_partnerDegree_le_of_largeInertDegrees
    (hl : FitsLargeInertDegrees p h W l) {j : P.Φ s → ℕ}
    (hj : ∀ τ, j τ = min ((l (τ, ()) - h) / p) (l (P.partner s p 1 τ, ()))) :
    powerDegree p univ 1 j + partnerDegree (P.partner s p) univ 1 j ≤ l := by
  classical
  rintro ⟨t, ⟨⟩⟩
  let τ := (partnerPerm P s p 1).symm t
  have ht : P.partner s p 1 τ = t := (partnerPerm P s p 1).apply_symm_apply t
  rw [← ht]
  have h_power : p * j (P.partner s p 1 τ) ≤
      l (P.partner s p 1 τ, ()) - h := by grw [hj, min_le_left, mul_div_le]
  have h_partner : j τ ≤ min h (l (P.partner s p 1 τ, ())) := by grw [hj, hl.2 τ]
  have h_inj {a b : P.Φ s} : P.partner s p 1 a = P.partner s p 1 b ↔ a = b :=
    (partnerPerm P s p 1).injective.eq_iff
  have h_end : partnerDegree (P.partner s p) univ 1 j (P.partner s p 1 τ, ()) = j τ := by
    simp [partnerDegree_apply, h_inj, filter_eq']
  rw [Finsupp.add_apply, powerDegree_apply_of_mem (mem_univ _), h_end, Pi.one_apply, pow_one]
  lia

private lemma leastValLE_twelve_of_largeInertDegrees (hlevel : IsSharpnessLevel P s M piBar)
    (hw : IsTightFrame w c M) (h_inert : chiK P.d p = -1) (hl : FitsLargeInertDegrees p h W l) :
    P.cmCurve.LeastValLE (p := p) (P.resolutionForms s w) c 12 l
      ((∑ τ, weightPrimeSum P.d p (partnerPerm P s p) W (W τ) τ) +
        2 * ∑ x : P.Φ s × Unit, (padicValNat p (lossProductAt h (l x)) : ℝ) -
        ∑ x : P.Φ s × Unit, (padicValNat p (l x)! : ℝ)) := by
  have h_five : 5 ≤ p := P.five_le_of_chiK_ne_one hp.out (by norm_num [h_inert])
  let j (τ : P.Φ s) : ℕ := min ((l (τ, ()) - h) / p) (l (P.partner s p 1 τ, ()))
  have h_family : IsCouplingFamily (P.partner s p) univ 1 := by
    refine ⟨fun _ _ ↦ odd_one, fun τ _ τ₁ _ e' he' h_odd h_end ↦ ?_⟩
    obtain rfl : e' = 1 := le_antisymm he' h_odd.pos
    exact ⟨(partnerPerm P s p 1).injective h_end, rfl⟩
  let ν := powerDegree p univ 1 j + partnerDegree (P.partner s p) univ 1 j
  let η := l - ν
  have h_decomp : l = ν + η :=
    (add_tsub_cancel_of_le (powerDegree_add_partnerDegree_le_of_largeInertDegrees hl (j := j)
      fun _ ↦ rfl)).symm
  obtain ⟨ϖ, h_root⟩ := P.cmCurve.exists_formalParamScale (p := p)
  obtain ⟨hϖ, h_lam_unit, h_normal⟩ := hlevel.hasNormalForm_resolutionForms_atRoot hw h_inert h_root
  have h_couple : P.cmCurve.LeastValLE (p := p) (P.resolutionForms s w) c 6 ν
      (-∑ τ : P.Φ s, (j τ : ℝ)) :=
    (P.cmCurve.leastValLE_six_of_isCouplingFamily h_inert (by lia)
      (norm_resolutionForms_le_one_of_tightFrame hw) hϖ h_lam_unit h_normal h_family j).1
  have h_twelve : P.cmCurve.LeastValLE (p := p) (P.resolutionForms s w) c 12 l
      (-∑ τ : P.Φ s, (j τ : ℝ)) := by
    simpa only [h_decomp, add_zero] using
      h_couple.add (hlevel.leastValLE_six_zero_of_inert hw h_inert η)
  refine h_twelve.mono ?_
  have h_sum : ∑ τ : P.Φ s, (padicValNat p (l (τ, ()))! : ℝ) - ∑ τ : P.Φ s, (j τ : ℝ) ≤
      (∑ τ, weightPrimeSum P.d p (partnerPerm P s p) W (W τ) τ) +
        2 * ∑ τ : P.Φ s, (padicValNat p (lossProductAt h (l (τ, ()))) : ℝ) := by
    rw [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_le_sum fun τ _ ↦ padicValNat_factorial_sub_min_le hl h_inert τ
  simp only [Fintype.sum_prod_type, Fintype.sum_unique]
  linarith

private lemma leastValLE_twelve_of_smallCouplings
    (hlevel : IsSharpnessLevel P s M piBar) (hw : IsTightFrame w c M)
    (h_unit : HasUnitResolutionForm (p := p) w) (h_nonsplit : chiK P.d p ≠ 1)
    {T : Finset (P.Φ s)} {e j : P.Φ s → ℕ}
    (hfit : FitsSmallPrimeCouplings P.d p h (partnerPerm P s p) W l T e j) :
    P.cmCurve.LeastValLE (p := p) (P.resolutionForms s w) c 12 l
      ((∑ τ, weightPrimeSum P.d p (partnerPerm P s p) W (W τ) τ) +
        ∑ x : P.Φ s × Unit, (padicValNat p (lossProductAt h (l x)) : ℝ) -
        ∑ x : P.Φ s × Unit, (padicValNat p (l x)! : ℝ)) := by
  classical
  obtain ⟨-, hj, h_inert, h_family, h_le, h_local⟩ := hfit
  obtain ⟨i, hi⟩ := h_unit
  let α := powerDegree p T e j
  let β := partnerDegree (P.partner s p) T e j
  let η := l - (α + β)
  let v (ν : P.Φ s × Unit →₀ ℕ) : ℝ := ∑ x : P.Φ s × Unit, (padicValNat p (ν x)! : ℝ)
  let γ := gammaPrime P.d p
  have h_couple : P.cmCurve.LeastValLE (p := p) (P.resolutionForms s w) c 6
      (α + β) (γ * (α + β).degree - ∑ τ ∈ T, (j τ : ℝ) - v α - v β) := by
    rcases T.eq_empty_or_nonempty with rfl | hT
    · simpa [α, β, v, powerDegree, partnerDegree] using leastValLE_zero
    have inert := h_inert hT
    have h_five : 5 ≤ p := P.five_le_of_chiK_ne_one hp.out h_nonsplit
    obtain ⟨ϖ, h_root⟩ := P.cmCurve.exists_formalParamScale (p := p)
    obtain ⟨hϖ, h_lam_unit, h_normal⟩ := hlevel.hasNormalForm_resolutionForms_atRoot hw inert h_root
    exact (P.cmCurve.leastValLE_six_of_isCouplingFamily inert (by lia)
      (norm_resolutionForms_le_one_of_tightFrame hw) hϖ h_lam_unit h_normal h_family j).2
  have h_decomp : l = α + β + η := (add_tsub_cancel_of_le h_le).symm
  have h_sum_j : ∑ τ ∈ T, (j τ : ℝ) = ∑ τ : P.Φ s, (j τ : ℝ) :=
    sum_subset (subset_univ _) fun τ _ hτ ↦ cast_eq_zero.2 (hj τ hτ)
  have h_twelve : P.cmCurve.LeastValLE (p := p) (P.resolutionForms s w) c 12 l
      (γ * l.degree - ∑ τ : P.Φ s, (j τ : ℝ) - v α - v β - v η) := by
    rw [← h_sum_j, h_decomp]
    refine (h_couple.add (P.cmCurve.leastValLE_of_unit_coefficients c hi η)).mono (le_of_eq ?_)
    rw [map_add _ _ η, cast_add]
    ring
  refine h_twelve.mono ?_
  have h_per_place (τ : P.Φ s) :
      γ * l (τ, ()) - weightPrimeSum P.d p (partnerPerm P s p) W (W τ) τ - j τ +
        ((padicValNat p (l (τ, ()))! : ℝ) - padicValNat p (α (τ, ()))! -
          padicValNat p (β (τ, ()))! - padicValNat p (η (τ, ()))!) ≤
        padicValNat p (lossProductAt h (l (τ, ()))) := by
    have h_here := h_local τ
    have h_identity : γ * W τ - weightPrimeSum P.d p (partnerPerm P s p) W (W τ) τ =
        piPrimeValuation P.d p * partnerMinAt P.d p (partnerPerm P s p) W τ :=
      gammaPrime_mul_weight_sub_weightPrimeSum P.d p (partnerPerm P s p) W τ
    simp only [α, β, η, γ, partnerPerm_apply] at h_here h_identity ⊢
    nlinarith only [h_here, h_identity]
  have h_sum := sum_le_sum (s := univ) fun τ _ ↦ h_per_place τ
  simp only [Finsupp.degree_eq_sum, cast_sum, Fintype.sum_prod_type, Fintype.sum_unique,
    PUnit.default_eq_unit, v, mul_sum, sum_add_distrib, sum_sub_distrib] at h_sum ⊢
  linarith

/-- For twelve copies, the sum of the partner-weight gains and twice the loss-product
valuation, minus the sum of the factorial valuations, bounds the least valuation from above.
The proof treats split primes, inert primes above `k`, and nonsplit primes at most `k`. -/
theorem leastValLE_twelve_of_couplings {k : ℕ}
    (hlevel : IsSharpnessLevel P s M piBar) (hw : IsTightFrame w c M)
    (h_unit : HasUnitResolutionForm (p := p) w) (hfit : HasSharpnessCouplings P s k h W l) :
    P.cmCurve.LeastValLE (p := p) (P.resolutionForms s w) c 12 l
      ((∑ τ, weightPrimeSum P.d p (partnerPerm P s p) W (W τ) τ) +
        2 * ∑ x : P.Φ s × Unit, (padicValNat p (lossProductAt h (l x)) : ℝ) -
        ∑ x : P.Φ s × Unit, (padicValNat p (l x)! : ℝ)) := by
  have h_nonneg : 0 ≤ ∑ x : P.Φ s × Unit, (padicValNat p (lossProductAt h (l x)) : ℝ) := by positivity
  by_cases h_split : chiK P.d p = 1
  · have hS : ∑ τ, weightPrimeSum P.d p (partnerPerm P s p) W (W τ) τ = 0 := by
      simp [weightPrimeSum, positivePartnerExponents_of_split h_split]
    rw [hS]
    exact (leastValLE_twelve_of_split (c := c) h_unit h_split).mono (by linarith)
  rcases lt_or_ge k p with hk | hk
  · have h_ne : p ≠ P.d := (hfit.1.trans_lt hk).ne'
    have inert : chiK P.d p = -1 := by simpa [h_ne, h_split] using chiK_cases P.d p
    exact leastValLE_twelve_of_largeInertDegrees hlevel hw inert (hfit.2.1 p hk inert)
  · obtain ⟨T, e, j, h_small⟩ := hfit.2.2 p hk h_split
    exact (leastValLE_twelve_of_smallCouplings hlevel hw h_unit h_split h_small).mono (by linarith)

end ThetaFunction
