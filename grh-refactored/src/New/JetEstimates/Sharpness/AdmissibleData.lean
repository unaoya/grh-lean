module

public import New.NumberTheory.Levels.LevelM.ChosenPlaces
public import AutomorphicTheory.ThetaFunction.JetEstimates.Sharpness.BoundAttained
public import AutomorphicTheory.ThetaFunction.JetEstimates.Sharpness.VacuumScale
public import New.NumberTheory.PrimeSums.NearPairs
public import AutomorphicTheory.ThetaFunction.TightFrames.LevelFrame

/-! # The sharpness bound at the admissible level and weights -/

open New Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule ThetaFunction UnitaryGroups Weil

@[expose] public section

open Finset MvPowerSeries ComplexConjugate Real IsUltrametricDist Fintype Nat Finsupp
namespace CyclotomicTower.Parameters

/-- Near pairs in one place class of a sparse set give a family of couplings.
An odd smaller exponent from another start with the same end is itself a near pair,
so the uniqueness of the pair applies. Rewritten from
`New.Data.isCouplingFamily_of_isNearPair`. -/
lemma isCouplingFamily_of_nearPairs {P : Parameters} {s L p : ℕ} [hp : Fact p.Prime]
    {S starts : Finset (P.Φ s)} {e : P.Φ s → ℕ} (h_sparse : P.IsSparse s L S)
    (h_class : ∀ {u v}, u ∈ S → v ∈ S →
      P.placeClass (P.q₀.dvd_mul_right (towerDeg s)) u =
        P.placeClass (P.q₀.dvd_mul_right (towerDeg s)) v)
    (h_nonsplit : chiK P.d p ≠ 1) (hpL : p ≤ L)
    (he : ∀ τ ∈ starts, P.IsNearPair s S p τ (e τ)) :
    IsCouplingFamily (P.partner s p) starts e := by
  have h_inert_odd (τ : P.Φ s) (hτ : τ ∈ starts) : chiK P.d p = -1 ∧ Odd (e τ) :=
    P.inert_and_odd_of_partner_placeClass_eq (he τ hτ).exponent_mem
      (h_class (he τ hτ).end_mem (he τ hτ).start_mem)
  refine ⟨fun τ hτ ↦ (h_inert_odd τ hτ).2, fun τ hτ τ₁ hτ₁ e' he' h_odd h_end ↦ ?_⟩
  have h_pair : P.IsNearPair s S p τ₁ e' :=
    { exponent_mem := ⟨h_odd.pos, .inr ⟨(h_inert_odd τ hτ).1, h_odd⟩⟩
      two_mul_lt := (Nat.mul_le_mul_left 2 he').trans_lt (he τ hτ).two_mul_lt
      start_mem := (he τ₁ hτ₁).start_mem
      end_mem := by simpa only [h_end] using (he τ hτ).end_mem }
  exact IsNearPair.eq_and_eq_of_partner_eq h_sparse hp.out h_nonsplit hpL
    h_pair (he τ hτ) h_odd (h_inert_odd τ hτ).2 h_end

/-- The starts and ends of near pairs in a sparse set are disjoint, and distinct pairs
have distinct ends. Each coupling contributes at most the available degree at either
of its places. Rewritten from
`New.Data.powerDegree_add_partnerDegree_le_of_isNearPair`. -/
lemma powerDegree_add_partnerDegree_le_of_nearPairs {P : Parameters} {s L p : ℕ} [hp : Fact p.Prime]
    {S starts : Finset (P.Φ s)} {e j weight : P.Φ s → ℕ} {b : ℝ}
    {l : P.Φ s × Unit →₀ ℕ} (h_sparse : P.IsSparse s L S)
    (h_nonsplit : chiK P.d p ≠ 1) (hpL : p ≤ L)
    (he : ∀ τ ∈ starts, P.IsNearPair s S p τ (e τ)) (he_odd : ∀ τ ∈ starts, Odd (e τ))
    (h_degree_lower : ∀ τ, (weight τ : ℝ) ≤ l (τ, ()))
    (h_degree_upper : ∀ τ, (l (τ, ()) : ℝ) ≤ 2 * b)
    (h_end_weight : ∀ τ ∈ S, b ≤ weight τ)
    (hj : ∀ τ ∈ starts, j τ = l (τ, ()) / p ^ e τ) :
    powerDegree p starts e j + partnerDegree (P.partner s p) starts e j ≤ l := by
  classical
  rintro ⟨t, ⟨⟩⟩
  rw [Finsupp.add_apply, partnerDegree_apply]
  set ends : Finset (P.Φ s) := {τ ∈ starts | P.partner s p (e τ) τ = t}
  by_cases ht : t ∈ starts
  · have h_zero : ∑ τ ∈ ends, j τ = 0 := sum_eq_zero fun τ hτ ↦
      absurd (mem_filter.1 hτ).2 (IsNearPair.end_ne_start h_sparse hp.out h_nonsplit hpL
        (he τ (mem_filter.1 hτ).1) (he t ht) (he_odd τ (mem_filter.1 hτ).1) (he_odd t ht))
    simpa [powerDegree_apply_of_mem ht, hj t ht, h_zero] using mul_div_le _ _
  rw [powerDegree_apply_of_notMem ht, zero_add]
  rcases ends.eq_empty_or_nonempty with h_empty | ⟨τ, hτ⟩
  · simp [h_empty]
  obtain ⟨hτ₀, h_end⟩ := mem_filter.1 hτ
  have h_single : ∑ τ' ∈ ends, j τ' = j τ := by
    refine sum_eq_single_of_mem τ hτ fun τ' hτ' hne ↦ ?_
    obtain ⟨hτ'₀, h_end'⟩ := mem_filter.1 hτ'
    exact absurd (IsNearPair.eq_and_eq_of_partner_eq h_sparse hp.out h_nonsplit hpL
      (he τ' hτ'₀) (he τ hτ₀) (he_odd τ' hτ'₀) (he_odd τ hτ₀) (h_end'.trans h_end.symm)).1 hne
  have h_pow : (2 : ℝ) ≤ p ^ e τ :=
    mod_cast hp.out.two_le.trans (le_self_pow (he_odd τ hτ₀).pos.ne' p)
  have h_end_mem : t ∈ S := by simpa only [h_end] using (he τ hτ₀).end_mem
  rw [h_single, ← cast_le (α := ℝ)]
  calc (j τ : ℝ) ≤ 2 * b / 2 := by
        grw [hj τ hτ₀, cast_div_le, h_degree_upper τ, cast_pow, ← h_pow]
        exact (Nat.cast_nonneg _).trans (h_degree_upper τ)
    _ ≤ weight t := by linarith [h_end_weight t h_end_mem]
    _ ≤ l (t, ()) := h_degree_lower t

/-- Near pairs in one place class supply all the small-prime couplings. Their
exponents are recovered by summing over the finite set of pairs. The degree
and valuation bounds control the remaining coefficient. Rewritten from
`New.Data.fitsSmallPrimeCouplings`. -/
lemma fitsSmallPrimeCouplings_of_nearPairs {P : Parameters} {s L p k cut : ℕ} [hp : Fact p.Prime]
    {S : Finset (P.Φ s)} {weight : P.Φ s → ℕ} {logB off : ℝ} {l : P.Φ s × Unit →₀ ℕ}
    (h_sparse : P.IsSparse s L S)
    (h_class : ∀ {u v}, u ∈ S → v ∈ S →
      P.placeClass (P.q₀.dvd_mul_right (towerDeg s)) u =
        P.placeClass (P.q₀.dvd_mul_right (towerDeg s)) v)
    (h_logB : 0 ≤ logB) (h_off : 0 ≤ off)
    (h_weight_off : ∀ τ ∉ S, (weight τ : ℝ) = off)
    (h_weight_le : ∀ τ, (weight τ : ℝ) ≤ exp logB)
    (h_weight_on : ∀ τ ∈ S, exp logB ≤ weight τ)
    (hk_pos : (0 : ℝ) < k) (hk_tower : (k : ℝ) ≤ 2 ^ s)
    (hl : SharpnessDegreeConditions weight k cut (exp logB) logB off l)
    (h_nonsplit : chiK P.d p ≠ 1) (hk : p ≤ k) (hpL : p ≤ L) :
    ∃ (T : Finset (P.Φ s)) (e j : P.Φ s → ℕ),
      FitsSmallPrimeCouplings P.d p cut (partnerPerm P s p) weight l T e j := by
  classical
  have h_ends {τ : P.Φ s} {v : ℕ} (h : P.IsNearPair s S p τ v) :
      chiK P.d p = -1 ∧ Odd v :=
    P.inert_and_odd_of_partner_placeClass_eq h.exponent_mem
      (h_class h.end_mem h.start_mem)
  let pairs : Finset (P.Φ s × ℕ) :=
    (univ ×ˢ range (l₀ s)).filter fun z ↦ P.IsNearPair s S p z.1 z.2
  let Φ₀ := pairs.image Prod.fst
  have mem_pairs (τ : P.Φ s) (v : ℕ) : (τ, v) ∈ pairs ↔ P.IsNearPair s S p τ v := by
    refine ⟨fun h ↦ (mem_filter.1 h).2, fun h ↦ mem_filter.2 ⟨?_, h⟩⟩
    exact mem_product.2 ⟨mem_univ _, mem_range.2 (by have := h.two_mul_lt; omega)⟩
  let e (τ : P.Φ s) : ℕ := ∑ z ∈ pairs with z.1 = τ, z.2
  have h_exponent (τ : P.Φ s) (v : ℕ) (h_near : P.IsNearPair s S p τ v) : v = e τ := by
    symm
    refine sum_eq_single_of_mem (τ, v) (mem_filter.2 ⟨(mem_pairs τ v).2 h_near, rfl⟩) ?_
    rintro ⟨τ', v'⟩ hz hne
    obtain ⟨hz_pair, h_place : τ' = τ⟩ := mem_filter.1 hz
    subst τ'
    have h_start := (mem_pairs τ v').1 hz_pair
    have h_eq := CyclotomicTower.Parameters.IsNearPair.exponent_unique h_sparse
      hp.out h_nonsplit hpL h_start h_near (h_ends h_start).2 (h_ends h_near).2
    exact (hne (Prod.ext rfl h_eq)).elim
  have he (τ : P.Φ s) (hτ : τ ∈ Φ₀) : P.IsNearPair s S p τ (e τ) := by
    obtain ⟨⟨t, v⟩, h_pair, h_place : t = τ⟩ := mem_image.1 hτ
    subst t
    have h_near := (mem_pairs τ v).1 h_pair
    exact (h_exponent τ v h_near) ▸ h_near
  let j (τ : P.Φ s) : ℕ := if τ ∈ Φ₀ then l (τ, ()) / p ^ e τ else 0
  have hj_mem : ∀ τ ∈ Φ₀, j τ = l (τ, ()) / p ^ e τ := fun τ hτ ↦ ite_eq_left hτ
  have h_mem {τ : P.Φ s} {e' : ℕ} (h_near : P.IsNearPair s S p τ e') : τ ∈ Φ₀ :=
    mem_image.2 ⟨(τ, e'), (mem_pairs τ e').2 h_near, rfl⟩
  have h_floor (τ : P.Φ s) (e' : ℕ) (h_near : P.IsNearPair s S p τ e') : j τ = l (τ, ()) / p ^ e' := by
    rw [h_exponent τ e' h_near, hj_mem τ (h_mem h_near)]
  have h_family := CyclotomicTower.Parameters.isCouplingFamily_of_nearPairs h_sparse
    h_class
    h_nonsplit hpL he
  refine ⟨Φ₀, e, j, fun τ hτ ↦ ⟨(he τ hτ).exponent_mem, hj_mem τ hτ⟩,
    fun τ hτ ↦ ite_eq_right hτ, fun ⟨τ, hτ⟩ ↦ (h_ends (he τ hτ)).1, h_family, ?_⟩
  let α := powerDegree p Φ₀ e j
  let β := partnerDegree (P.partner s p) Φ₀ e j
  let η := l - (α + β)
  have h_degrees : α + β ≤ l :=
    CyclotomicTower.Parameters.powerDegree_add_partnerDegree_le_of_nearPairs h_sparse
      h_nonsplit hpL he h_family.1 hl.1 hl.2.1 h_weight_on hj_mem
  have h_decomp : l = α + β + η := (add_tsub_cancel_of_le h_degrees).symm
  refine ⟨h_degrees, fun τ ↦ ?_⟩
  have h_five : 5 ≤ p := P.five_le_of_chiK_ne_one hp.out h_nonsplit
  have h_split : (padicValNat p (l (τ, ()))! : ℝ) ≤
      padicValNat p (α (τ, ()))! + padicValNat p (β (τ, ()))! + padicValNat p (η (τ, ()))! +
        3 * (logB + 2) := by
    have hw : ((α + β + η) (τ, ()) : ℝ) ≤ 2 * exp logB := by
      rw [← h_decomp]
      exact hl.2.1 τ
    have h := New.padicValNat_factorial_add_add_le_of_le_exp (L := logB)
      h_logB (p := p) (by lia) (n₁ := α (τ, ())) (n₂ := β (τ, ())) (n₃ := η (τ, ()))
      (by simpa only [Finsupp.add_apply, cast_add] using hw)
    simpa only [← Finsupp.add_apply, ← h_decomp] using h
  have h_excess : gammaPrime P.d p * ((l (τ, ()) : ℝ) - weight τ) ≤
      (l (τ, ()) : ℝ) - weight τ :=
    mul_le_of_le_one_left (sub_nonneg.2 (hl.1 τ)) (gammaPrime_le_one P.d p)
  let overlap := partnerMinAt P.d p (fun e ↦ Equiv.mulLeft (P.placeOfInt s (-p ^ e))) weight τ
  have h_min_bound : overlap ≤ j τ + 1 + l₀ s * (off) +
      2 * exp logB / (k * p) := by
    refine ThetaFunction.partnerMinAt_le_of_nearPair weight (S := S) (e₀ := e τ)
      (by positivity) h_off h_weight_off (h_weight_le τ) hk_pos hk_tower fun e' he' ↦
        ⟨h_exponent τ e' he', ?_⟩
    calc (weight τ : ℝ) / p ^ e' ≤ l (τ, ()) / (p ^ e' : ℕ) := by grw [hl.1 τ, cast_pow]
      _ ≤ j τ + 1 := by grw [h_floor τ e' he', ← floor_div_eq_div (K := ℝ), ← lt_floor_add_one]
  have h_overlap_nonneg : 0 ≤ overlap := by
    unfold overlap partnerMinAt
    exact tsum_nonneg fun v ↦ by split <;> positivity
  have h_min : piPrimeValuation P.d p * partnerMinAt P.d p (partnerPerm P s p) weight τ ≤
      overlap :=
    mul_le_of_le_one_left h_overlap_nonneg (piPrimeValuation_le_one P.d p)
  simp only [α, β, η, partnerPerm_apply] at h_split ⊢
  linarith [hl.2.2.2 p hk τ]

/-- The near-pair conditions give the small-prime couplings, while the quotient
bound at primes greater than the rank gives the large-prime couplings. -/
lemma hasSharpnessCouplings_of_nearPairs
    {P : Parameters} {s L k cut : ℕ} {S : Finset (P.Φ s)}
    {weight : P.Φ s → ℕ} {logB off : ℝ} {l : P.Φ s × Unit →₀ ℕ}
    (h_sparse : P.IsSparse s L S)
    (h_class : ∀ {u v}, u ∈ S → v ∈ S →
      P.placeClass (P.q₀.dvd_mul_right (towerDeg s)) u =
        P.placeClass (P.q₀.dvd_mul_right (towerDeg s)) v)
    (h_logB : 0 ≤ logB) (h_off : 0 ≤ off)
    (h_weight_off : ∀ τ ∉ S, (weight τ : ℝ) = off)
    (h_weight_le : ∀ τ, (weight τ : ℝ) ≤ exp logB)
    (h_weight_on : ∀ τ ∈ S, exp logB ≤ weight τ)
    (hk_pos : (0 : ℝ) < k) (hk_tower : (k : ℝ) ≤ 2 ^ s)
    (hd : P.d ≤ k) (hkL : k ≤ L) (h_cut : 2 * exp logB / k ≤ cut)
    (hl : SharpnessDegreeConditions weight k cut (exp logB) logB off l) :
    HasSharpnessCouplings P s k cut weight l := by
  refine ⟨hd, fun p _ hk _ ↦ ?_, fun p _ hk hn ↦ ?_⟩
  · refine ⟨fun τ ↦ ⟨(Nat.cast_le (α := ℝ)).1 (hl.1 τ), ?_⟩, fun τ ↦ ?_⟩
    · exact_mod_cast hl.2.2.1 τ
    · rw [← Nat.cast_le (α := ℝ)]
      calc (((l (τ, ()) - cut) / p : ℕ) : ℝ) ≤ l (τ, ()) / p := by grw [cast_div_le, Nat.sub_le]
        _ ≤ 2 * exp logB / k := by grw [hl.2.1 τ, ← hk]
        _ ≤ cut := h_cut
  · exact fitsSmallPrimeCouplings_of_nearPairs h_sparse h_class
      h_logB h_off h_weight_off h_weight_le h_weight_on hk_pos hk_tower
      hl hn hk (hk.trans hkL)

/-- The conductor bound controls a power at the ceiling logarithm of the
cyclotomic order. -/
lemma pow_ceilLogQ₁_le_exp (P : Parameters) (s : ℕ) {L : ℝ}
    (h_exponent : ((P.q₀ + 3 * s + 10 : ℕ) * P.d : ℝ) ≤ L) :
    (P.d : ℝ) ^ P.ceilLogQ₁ s ≤ exp L := by
  have hd : (P.d : ℝ) ≤ exp P.d := (le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp _)
  calc
    _ ≤ exp P.d ^ P.ceilLogQ₁ s := by gcongr
    _ = exp (P.ceilLogQ₁ s * P.d) := (exp_nat_mul _ _).symm
    _ ≤ exp ((P.q₀ + 3 * s + 10 : ℕ) * P.d) := by grw [ceilLogQ₁_le]
    _ ≤ exp L := exp_le_exp.2 h_exponent

end CyclotomicTower.Parameters

namespace Finsupp

/-- A pointwise bound on the degrees controls a multiple of their total degree. -/
lemma mul_degree_le_of_forall_le
    {I : Type*} [Fintype I] (ν : I →₀ ℕ) (c : ℕ) {R : ℕ} {b : ℝ}
    (h_point : ∀ i, (ν i : ℝ) ≤ b) (h_limit : (c : ℝ) * (Fintype.card I * b) ≤ R) :
    c * ν.degree ≤ R := by
  have h_sum : (ν.degree : ℝ) ≤ Fintype.card I * b := by
    rw [degree_eq_sum, cast_sum]
    calc
      _ ≤ ∑ _i : I, b := Finset.sum_le_sum fun i _ ↦ h_point i
      _ = _ := by simp
  rw [← Nat.cast_le (α := ℝ), Nat.cast_mul]
  exact (mul_le_mul_of_nonneg_left h_sum (Nat.cast_nonneg c)).trans h_limit

end Finsupp

namespace ThetaFunction

open CMLattice Parameters QuadField Pointwise NumberField

/-- The level frame attains the local coefficient bound when its multiplicity
covers three copies of the degree and the coupling conditions hold. -/
theorem sharpnessVacuumScale_spec_of_levelFrame
    {P : Parameters} {s M k h R : ℕ}
    (piBar : 𝓞 P.K) (hlevel : IsSharpnessLevel P s M piBar)
    (W : P.Φ s → ℕ) (ν : P.Φ s × Unit →₀ ℕ)
    (h_frame : P.q₁ s * P.pairedOrbitLength s + R * (P.q₁ s + P.pairedOrbitLength s) ≤ M)
    (h_degree : 3 * ν.degree ≤ R)
    (hcouplings : HasSharpnessCouplings P s k h W ν)
    (y : Fin 12 × Unit → 𝔸f (P.E s)) (hy : P.intVacuum (V₁₂ P s) (finVec y) ≠ 0) :
    let l := fun τ : P.Φ s ↦ ν (τ, ())
    let t := sharpnessVacuumScale P s M h l y
    t ≠ 0 ∧ (∀ σ : ℂ ≃+* ℂ, ‖σ t‖ ≤ sharpnessVacuumConjugateBound P s M h l) ∧
    ∀ 𝔪 : Modulus (P.E s), 𝔪.ideal = .span {star (algebraMap (𝓞 P.K) (𝓞 (P.E s)) piBar)} →
      ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p],
        ∃ (γ : P.Φ s × Fin 12 × Unit →₀ ℕ) (y₀ : Matrix (Fin 12) Unit 𝔪.ResidueRing),
          (∀ τ, ∑ b : Fin 12, γ (τ, b, ()) = l τ) ∧
          (p : ℝ) ^ (-(localPrimeSumTotal P.d p (fun e ↦ P.placeOfInt s (-p ^ e)) W)) ≤
            ‖ιₚ (P.vacuumScale s ^ 12 / t * (∏ τ, (l τ)!) *
              coeff γ (twelveTaylorAt s piBar (indicatorDatumAt 𝔪 y₀)))‖ := by
  obtain ⟨hw, hc, h_unit⟩ := levelFrame_spec P s h_frame
  have h_norm (p : ℕ) [Fact p.Prime] [PadicPlace p] :
      HasUnitResolutionForm (P := P) (s := s) (p := p) (levelFrameVector P s) :=
    ⟨levelUnitIndex P s p, fun x ↦ h_unit p x.1⟩
  have h_bound := sharpnessVacuumScale_spec_of_tightFrame piBar hlevel
    (levelFrameVector P s) (levelFrameCopies P s M R) hw W ν
    (fun i ↦ h_degree.trans (hc i)) h_norm hcouplings y hy
  simpa [sharpnessVacuumScale, sharpnessVacuumConjugateBound,
    localPrimeSumTotal, localPrimeSum, weightPrimeSum, partnerPerm_apply, partner,
    Nat.mul_comm 12 (Fintype.card (P.Φ s))] using h_bound

/-- Bounds on the upper endpoint of the degree interval give the size and
loss-product conditions at every degree in the interval. -/
lemma IsDegreeInWeightInterval.toSharpnessDegreeConditions
    {P : Parameters} {s k h : ℕ} {W : P.Φ s → ℕ} {radius b logB aOverX₁ : ℝ}
    {l : P.Φ s × Unit →₀ ℕ} (hl : IsDegreeInWeightInterval W radius l)
    (h_size : ∀ τ, (W τ : ℝ) + radius ≤ 2 * b) (h_radius : radius ≤ h)
    (h_loss : ∀ (p : ℕ) [Fact p.Prime], p ≤ k → ∀ τ : P.Φ s,
      3 * (logB + 2) + radius + 1 + l₀ s * aOverX₁ + 2 * b / (k * p) ≤
        padicValNat p (lossProductAt h (l (τ, ())))) :
    SharpnessDegreeConditions W k h b logB aOverX₁ l := by
  refine ⟨hl.weight_le, fun τ ↦ (hl.le_weight_add τ).trans (h_size τ),
    fun τ ↦ (hl.le_weight_add τ).trans (add_le_add_right h_radius _), ?_⟩
  intro p _ hp τ
  linarith [hl.le_weight_add τ, h_loss p hp τ]

end ThetaFunction

namespace New.Data

open CMLattice Parameters QuadField Pointwise

/-! ## Standard data -/

/-- The uniform degree window supplies the local conditions for the sharpness argument. -/
lemma sharpnessDegreeConditions_of_degreeInWeightInterval {P : Parameters} {D : Data P} {l : D.Φ × Unit →₀ ℕ}
    (hl : IsDegreeInWeightInterval D.weight (D.x ^ 42) l) :
    SharpnessDegreeConditions D.weight D.k D.lossFactorCount D.b D.logB (D.a / D.x₁) l := by
  exact hl.toSharpnessDegreeConditions D.weight_add_x_pow_le_two_mul_b
    D.x_pow_le_lossFactorCount (fun p _ hp τ ↦
      New.add_partnerErrors_le_padicValNat_ascFactorial D.towerExp D.k (l (τ, ()))
        D.towerExp_ne_zero D.k_pos hp (Real.exp_pos D.logB).le
        D.le_of_hasLogBound D.le_of_hasLogBound D.le_of_hasLogBound)

variable {P : Parameters} in
/-- At the admissible weights, near pairs supply couplings for small primes. The loss-factor count
bounds the excess and the discarded quotient at each large inert prime. -/
lemma hasSharpnessCouplings_of_degreeConditions {D : Data P} {l : D.Φ × Unit →₀ ℕ}
    (hl : SharpnessDegreeConditions D.weight D.k D.lossFactorCount D.b D.logB (D.a / D.x₁) l) :
    HasSharpnessCouplings P D.towerExp D.k D.lossFactorCount D.weight l := by
  have hk_pos : (0 : ℝ) < D.k := by exact_mod_cast D.k_pos
  refine CyclotomicTower.Parameters.hasSharpnessCouplings_of_nearPairs D.sparse
    (fun {u v} hu hv ↦ (D.placeClass_of_mem_bPlaces u hu).trans (D.placeClass_of_mem_bPlaces v hv).symm)
    (HasLogBound.pos D).le (by positivity) (fun τ hτ ↦ by rw [D.cast_weight, ite_eq_right hτ])
    D.weight_le_b (fun τ hτ ↦ by rw [D.weight_eq_ite, ite_eq_left hτ, D.cast_natB]) hk_pos
    D.le_of_hasLogBound D.nat_le_of_hasLogBound (Nat.le_mul_of_pos_right _ D.t_odd.pos) ?_ hl
  calc
    _ ≤ 6 * D.b / D.k := by
      gcongr
      norm_num
    _ ≤ D.lossFactorCount := le_ceil _

/-- The local degree conditions give a nonzero scale `t` with conjugates bounded by
`sharpnessVacuumConjugateBound`. At each `p`-adic embedding, a residue indicator at the
level `D.piM` has a coefficient of the prescribed degrees whose normalized norm is at least
`p ^ (-ThetaFunction.localPrimeSumTotal p)`. -/
theorem sharpnessVacuumScale_spec_of_degreeConditions {P : Parameters} (D : Data P)
    (ν : D.Φ × Unit →₀ ℕ)
    (hl : SharpnessDegreeConditions D.weight D.k D.lossFactorCount D.b D.logB (D.a / D.x₁) ν)
    (y : Fin 12 × Unit → 𝔸f D.E) (hy : intVacuum (V₁₂ P D.towerExp) (finVec y) ≠ 0) :
    let l := fun τ : D.Φ ↦ ν (τ, ())
    let t := sharpnessVacuumScale P D.towerExp D.M D.lossFactorCount l y
    t ≠ 0 ∧
      (∀ σ : ℂ ≃+* ℂ, ‖σ t‖ ≤ sharpnessVacuumConjugateBound P D.towerExp D.M D.lossFactorCount l) ∧
      ∀ 𝔪 : Modulus D.E, 𝔪.ideal = .span {D.piM} → ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p],
        ∃ (γ : D.Φ × Fin 12 × Unit →₀ ℕ) (y₀ : Matrix (Fin 12) Unit 𝔪.ResidueRing),
          (∀ τ : D.Φ, ∑ b : Fin 12, γ (τ, b, ()) = l τ) ∧
          p ^ (-(ThetaFunction.localPrimeSumTotal P.d p (fun e ↦ D.placeOfInt (-p ^ e)) D.weight)) ≤ ‖ιₚ
            (P.vacuumScale D.towerExp ^ 12 / t * (∏ τ : D.Φ, (l τ)!) *
            coeff γ (twelveTaylorAt D.towerExp D.piMBar (indicatorDatumAt 𝔪 y₀)))‖ := by
  intro l t
  let R := ⌈6 * D.f * D.b⌉₊
  let h := P.pairedOrbitLength D.towerExp
  have h_size : D.q₁ * h + R * (D.q₁ + h) ≤ D.M := by
    have h_pow : D.HasLogUpper ((P.d : ℝ) ^ P.ceilLogQ₁ D.towerExp) (D.logB / 100) := by
      rw [hasLogUpper_iff, abs_of_nonneg (by positivity)]
      exact P.pow_ceilLogQ₁_le_exp D.towerExp D.le_of_hasLogBound
    have h_short : (h : ℝ) ≤ D.b :=
      pairedOrbitLength_le_of_dualBasis_bound P D.towerExp
        (fun τ ↦ one_le_norm_phi_relDifferentGen τ D.le_of_hasLogBound) (by
          dsimp only
          exact D.le_of_hasLogBound)
    have h_log : D.HasLogUpper h D.logB := ⟨by rwa [ite_eq_left rfl, Nat.abs_cast]⟩
    exact D.nat_le_of_hasLogBound
  have h_degree : 3 * ν.degree ≤ R := by
    refine Finsupp.mul_degree_le_of_forall_le (b := 2 * D.b) ν 3 (fun x ↦ hl.2.1 x.1) ?_
    calc
      _ = 6 * D.f * D.b := by
        simp only [Fintype.card_prod, Fintype.card_unit, Nat.mul_one]
        ring
      _ ≤ R := Nat.le_ceil _
  have h_level : IsSharpnessLevel P D.towerExp D.M D.piMBar :=
    IsSharpnessLevel.of_split_levelPrimes D.levelPrime D.levelPrime_prime
      D.levelPrime_modEq_one D.piMBar_mul_star
  exact sharpnessVacuumScale_spec_of_levelFrame D.piMBar h_level D.weight ν h_size h_degree
    (hasSharpnessCouplings_of_degreeConditions (D := D) hl) y hy


/-- Sharpness. Let `D` be admissible data for the parameters `P`, with `K = ℚ(√-d)` for the prime
`d = P.d` and `E = D.E = P.E D.towerExp` the extension of `K` by the roots of unity of order
`q₁ = D.q₁`. For degrees `l` with `κ ≤ l ≤ κ + x ^ 42` at the weights `κ = D.weight`, the scale
`t = sharpnessVacuumScale P D.towerExp D.M D.lossFactorCount l y` at a nonzero vacuum value
is nonzero and has all conjugates at most
`exp (f m b / k)`. At each prime `p` and embedding `ιₚ : ℂ → ℂ_[p]`, there are an exponent `γ` of
degree `l` and a class `y₀` modulo `𝔪 = (π_M)` for which the coefficient of
`twelveTaylorAt D.towerExp D.piMBar (indicatorDatumAt 𝔪 y₀)` at `γ`, times
`vacuumScale ^ 12 ∏ l!`, has valuation at most
`S_p + v(t)`.

The numbers `x`, `b` are scales and `m`, `r` ranks of `D`, `k = r + 1 - m`, and `π_M = D.piM` is an
integer of `K` of norm `D.M`. -/
theorem sharpnessVacuumScale_spec {P : Parameters} (D : Data P) (l : D.Φ → ℕ)
    (hl : ∀ τ : D.Φ, (D.weight τ : ℝ) ≤ l τ ∧ l τ ≤ (D.weight τ : ℝ) + D.x ^ 42)
    (y : Fin 12 × Unit → 𝔸f D.E) (hy : intVacuum (V₁₂ P D.towerExp) (finVec y) ≠ 0) :
    let t := sharpnessVacuumScale P D.towerExp D.M D.lossFactorCount l y
    t ≠ 0 ∧
      (∀ σ : ℂ ≃+* ℂ, ‖σ t‖ ≤ exp (D.f * D.m / D.k * D.b)) ∧
      ∀ 𝔪 : Modulus D.E, 𝔪.ideal = .span {D.piM} → ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p],
        ∃ (γ : D.Φ × Fin 12 × Unit →₀ ℕ) (y₀ : Matrix (Fin 12) Unit 𝔪.ResidueRing),
          (∀ τ : D.Φ, ∑ b : Fin 12, γ (τ, b, ()) = l τ) ∧
          p ^ (-(ThetaFunction.localPrimeSumTotal P.d p (fun e ↦ D.placeOfInt (-p ^ e)) D.weight)) ≤ ‖ιₚ
            (P.vacuumScale D.towerExp ^ 12 / t * (∏ τ : D.Φ, (l τ)!) *
            coeff γ (twelveTaylorAt D.towerExp D.piMBar (indicatorDatumAt 𝔪 y₀)))‖ := by
  obtain ⟨ν, rfl⟩ : ∃ ν : D.Φ × Unit →₀ ℕ, (fun τ ↦ ν (τ, ())) = l :=
    ⟨equivFunOnFinite.symm fun x ↦ l x.1, rfl⟩
  have hnear : IsDegreeInWeightInterval D.weight (D.x ^ 42) ν := ⟨fun τ ↦ (hl τ).1, fun τ ↦ (hl τ).2⟩
  have hdeg := sharpnessDegreeConditions_of_degreeInWeightInterval (D := D) hnear
  obtain ⟨hne, hnorm, hcoeff⟩ := D.sharpnessVacuumScale_spec_of_degreeConditions ν hdeg y hy
  have h_exponent : 12 * D.f * Real.log D.M + 2 * D.f * D.lossFactorCount *
      Real.log (2 * D.b + D.lossFactorCount) + 12 * (P.constantBound * D.q₁ ^ 2) ≤
        D.f * D.m / D.k * D.b := by
    rw [lossFactorCount]
    exact D.le_of_hasLogBound
  have h_bound := sharpnessVacuumConjugateBound_le_exp P D.towerExp D.M D.lossFactorCount
    (b := D.b) (by positivity) hdeg.2.1 h_exponent
  exact ⟨hne, fun σ ↦ (hnorm σ).trans h_bound, hcoeff⟩


end New.Data
