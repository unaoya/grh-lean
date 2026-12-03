module

public import AutomorphicTheory.ThetaFunction.YoungDiagram.General.DiagramWeightBounds
public import AutomorphicTheory.ThetaFunction.JetEstimates.Divisibility
public import AutomorphicTheory.ThetaFunction.NumberTheory.PrimeSums.PartnerWeightSums

/-! # Divisibility from diagram weights and partner places -/

open New Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule ThetaFunction UnitaryGroups Weil

@[expose] public section

noncomputable section

namespace New

open Finset Real Nat

variable {Φ : Type} [Fintype Φ] [DecidableEq Φ]

open scoped Classical in
/-- Sum `a / p ^ e` over `e ∈ positivePartnerExponents d p` and places `τ` with both
`τ` and `pr e τ` in `A ∖ S`, the places whose height-one rows of size `a` survive. -/
noncomputable def rowCollisionSum (d p a : ℕ) [Fact d.Prime]
    (pr : ℕ → Equiv.Perm Φ) (A S : Finset Φ) : ℝ :=
  ∑ τ : Φ, ∑' e : ℕ, if e ∈ positivePartnerExponents d p ∧ τ ∈ A \ S ∧ pr e τ ∈ A \ S
    then (a / p ^ e : ℝ) else 0

/-- The divisibility for the diagram with the height-one columns at `S` erased, with the gain of
the erased boxes restored and the factorial loss deducted. -/
noncomputable def diagramDivisibilityAt (d p : ℕ) [Fact d.Prime] (pr : ℕ → Φ → Φ)
    (κ : Φ → ℕ → ℕ) (N : ℕ) (S : Finset Φ) : ℝ :=
  predictedDivisibility d p pr (eraseHeightOne κ S) N
    + gammaPrime d p * (boxes κ N - boxes (eraseHeightOne κ S) N)
    - directionJetFactorialLoss p (Fintype.card Φ) N (boxes κ N)

/-- The sum of the error `2 * ε` per place and exponent below `Nat.clog p ⌈x₁⌉₊`, weighted
by `piPrimeValuation d p`, the low column count weighted by `gammaPrime d p`, half the
exponent-zero overlap when `p = d`, and the factorial loss. -/
noncomputable def diagramComparisonLoss (d p N : ℕ) [Fact d.Prime] (κ : Φ → ℕ → ℕ)
    (pr : ℕ → Equiv.Perm Φ) (S : Finset Φ) (x₁ ε : ℝ) : ℝ :=
  piPrimeValuation d p * Fintype.card Φ * Nat.clog p ⌈x₁⌉₊ * (2 * ε) +
    gammaPrime d p * (∑ τ : Φ, (lowColumnCount κ N τ : ℝ)) +
    (if p = d then 1 / 2 * ∑ τ : Φ, columnBoxOverlapBound p κ N S τ (pr 0 τ) 0 else 0) +
    directionJetFactorialLoss p (Fintype.card Φ) N (boxes κ N)

/-- The accumulated comparison loss for the diagrams truncated at the given sequence of ranks. -/
noncomputable def diagramComparisonLossSum (d p m : ℕ) [Fact d.Prime]
    (rankAt : ℕ → ℕ) (κ : Φ → ℕ → ℕ) (pr : ℕ → Equiv.Perm Φ)
    (S : Finset Φ) (x₁ ε : ℝ) : ℝ :=
  ∑ j ∈ range m, diagramComparisonLoss d p (rankAt j) κ pr S x₁ ε

/-- The four contributions to the comparison loss are nonnegative. -/
lemma diagramComparisonLoss_nonneg (d p N : ℕ) [Fact d.Prime] [Fact p.Prime]
    (κ : Φ → ℕ → ℕ) (pr : ℕ → Equiv.Perm Φ) (S : Finset Φ) {x₁ ε : ℝ} (hε : 0 ≤ ε) :
    0 ≤ diagramComparisonLoss d p N κ pr S x₁ ε := by
  have h_pi : 0 ≤ piPrimeValuation d p := by
    unfold piPrimeValuation
    split <;> norm_num
  have h_overlap : 0 ≤ if p = d then
      1 / 2 * ∑ τ : Φ, columnBoxOverlapBound p κ N S τ (pr 0 τ) 0 else 0 := by
    split
    · refine mul_nonneg (by norm_num) (sum_nonneg fun τ _ ↦ ?_)
      unfold columnBoxOverlapBound
      positivity
    · exact le_rfl
  have h_gamma := gammaPrime_nonneg d p
  unfold diagramComparisonLoss directionJetFactorialLoss
  positivity

/-- The sum of the comparison losses at the successive ranks is nonnegative. -/
lemma diagramComparisonLossSum_nonneg (d p m : ℕ) [Fact d.Prime] [Fact p.Prime]
    (rankAt : ℕ → ℕ) (κ : Φ → ℕ → ℕ) (pr : ℕ → Equiv.Perm Φ) (S : Finset Φ)
    {x₁ ε : ℝ} (hε : 0 ≤ ε) :
    0 ≤ diagramComparisonLossSum d p m rankAt κ pr S x₁ ε :=
  sum_nonneg fun j _ ↦ diagramComparisonLoss_nonneg d p (rankAt j) κ pr S hε

variable {d p N k a : ℕ} [Fact d.Prime] [q : Fact p.Prime]
  {κ : Φ → ℕ → ℕ} {W : Φ → ℕ} {pr : ℕ → Equiv.Perm Φ} {A S : Finset Φ} {x₁ ε : ℝ}

omit [Fintype Φ] in
private lemma erased_heightOne (S : Finset Φ) (τ : Φ) :
    heightOneColumns (eraseHeightOne κ S) N τ = if τ ∈ S then 0 else heightOneColumns κ N τ := by
  by_cases hτ : τ ∈ S
  · simp [heightOneColumns, eraseHeightOne, hτ]
  · simp [heightOneColumns, eraseHeightOne, hτ]

omit [Fintype Φ] in
private lemma erased_lowColumn (S : Finset Φ) (τ : Φ) :
    lowColumnCount (eraseHeightOne κ S) N τ = lowColumnCount κ N τ :=
  sum_congr rfl fun h _ ↦ by simp +contextual [eraseHeightOne]

omit [Fintype Φ] in
private lemma erased_lowBox (S : Finset Φ) (τ : Φ) :
    lowBoxCount (eraseHeightOne κ S) N τ = lowBoxCount κ N τ :=
  sum_congr rfl fun h _ ↦ by simp +contextual [eraseHeightOne]

/-- At a positive partner exponent, take the positive part of the scaled surviving height-one
count minus the partner's surviving height-one and low-column counts. Add the positive part of
the analogous difference of low-box counts, then deduct the scaled source low-column count. -/
private noncomputable def diagramPartnerTerm (d p : ℕ) [Fact d.Prime] (κ : Φ → ℕ → ℕ) (N : ℕ)
    (pr : ℕ → Equiv.Perm Φ) (S : Finset Φ) (τ : Φ) (e : ℕ) : ℝ :=
  let rows := heightOneColumns (eraseHeightOne κ S) N
  let columns := lowColumnCount κ N
  let boxes := lowBoxCount κ N
  if e ∈ positivePartnerExponents d p then
    (rows τ / p ^ e - rows (pr e τ) - columns (pr e τ) : ℝ)⁺ +
      (boxes τ / p ^ e - boxes (pr e τ) : ℝ)⁺ - columns τ / p ^ e
  else 0

omit [Fintype Φ] in
private lemma summable_diagramPartnerTerm (S : Finset Φ) (τ : Φ) :
    Summable (diagramPartnerTerm d p κ N pr S τ) := by
  refine (hasSum_div_pow_positivePartnerExponents d p
    ((heightOneColumns (eraseHeightOne κ S) N τ : ℝ) + lowBoxCount κ N τ
      + lowColumnCount κ N τ)).summable.of_norm_bounded fun e ↦ ?_
  have h_abs {u u' b b' c : ℝ} (hu : 0 ≤ u) (hu' : 0 ≤ u') (hb : 0 ≤ b) (hb' : 0 ≤ b')
      (hc : 0 ≤ c) : |(u - u')⁺ + (b - b')⁺ - c| ≤ u + b + c := by grind [posPart_def]
  simp only [diagramPartnerTerm]
  rw [sub_sub, add_div, add_div, norm_eq_abs]
  split_ifs
  · apply h_abs <;> positivity
  · simp

private lemma diagramPartnerTerm_tsum (S : Finset Φ) :
    piPrimeValuation d p * ∑ τ : Φ, ∑' e, diagramPartnerTerm d p κ N pr S τ e -
      (if p = d then 1 / 2 * ∑ τ : Φ, columnBoxOverlapBound p κ N S τ (pr 0 τ) 0 else 0) =
        predictedDivisibility d p (fun e τ ↦ pr e τ) (eraseHeightOne κ S) N := by
  rw [predictedDivisibility_eq_posPart]
  simp only [erased_lowColumn, erased_lowBox]
  rw [← Summable.tsum_finsetSum fun τ _ ↦ summable_diagramPartnerTerm (d := d) (p := p) (κ := κ) (pr := pr) S τ]
  simp only [diagramPartnerTerm, sum_ite_irrel, sum_const_zero]
  congr 1
  split_ifs
  · congr 1
    apply sum_congr rfl
    intro τ _
    rw [← columnBoxOverlapBound_eraseHeightOne, columnBoxOverlapBound_empty, erased_lowColumn, erased_lowBox]
    simp [erased_lowColumn, erased_lowBox]
  · rfl

omit [Fintype Φ] in
private lemma posPart_sub_weight_le_erase (hdiagram : DiagramWeightBounds κ W A N k a x₁ ε)
    (hp : (p : ℝ) < x₁) (hε : 0 ≤ ε) (S : Finset Φ) (τ : Φ) {e : ℕ}
    (he : e ∈ positivePartnerExponents d p) :
    (if τ ∈ A then (a / p ^ e - W (pr e τ) : ℝ)⁺ else 0) +
        (if e = 1 ∧ τ ∈ A ∩ S then a / x₁ else 0) ≤
      ((heightOneColumns (eraseHeightOne κ S) N τ : ℝ) / p ^ e -
          heightOneColumns (eraseHeightOne κ S) N (pr e τ) -
          lowColumnCount κ N (pr e τ))⁺ +
        (if τ ∈ A ∩ S then (a / p ^ e : ℝ) else 0) +
        (if e ∈ positivePartnerExponents d p ∧ τ ∈ A \ S ∧ pr e τ ∈ A \ S then
          (a / p ^ e : ℝ) else 0) + ε := by
  have hp_pos : (0 : ℝ) < p := mod_cast q.out.pos
  have h_quot : (0 : ℝ) ≤ a / p ^ e := by positivity
  have h_weight := (hdiagram.2.1 (pr e τ)).1
  by_cases h_aPlace : τ ∈ A
  swap
  · simp only [h_aPlace, mem_inter, mem_sdiff, false_and, and_false, ite_false, add_zero]
    positivity
  have h_nonneg : (0 : ℝ) ≤ W (pr e τ) := Nat.cast_nonneg _
  simp only [mem_inter, mem_sdiff, h_aPlace, he, posPart_def, erased_heightOne, hdiagram.1,
    ite_true, true_and, Nat.cast_ite, Nat.cast_zero]
  by_cases h_removed : τ ∈ S
  · have h_surplus (h_one : e = 1) : (a / x₁ : ℝ) ≤ a / p ^ e := by
      simpa [h_one] using div_le_div_of_nonneg_left (Nat.cast_nonneg a) hp_pos hp.le
    grind
  · grind [hdiagram.2.2.1 (pr e τ)]

omit [Fintype Φ] in
private lemma mul_posPart_weight_le_lowBox (hdiagram : DiagramWeightBounds κ W A N k a x₁ ε)
    (hε : 0 ≤ ε) (τ τ' : Φ) {z : ℝ} (hz : 0 < z) :
    k * (W τ / z - W τ')⁺ ≤
      (lowBoxCount κ N τ / z - lowBoxCount κ N τ')⁺ + ε := by
  have h_lower : k * (W τ / z) ≤ lowBoxCount κ N τ / z := by
    grw [← mul_div_assoc, (hdiagram.2.2.2 τ).1]
  rw [posPart_def, posPart_def, mul_max_of_nonneg _ _ (Nat.cast_nonneg _), mul_zero, mul_sub]
  grind [(hdiagram.2.2.2 τ').2]

private lemma removed_heightOne_boxes (hdiagram : DiagramWeightBounds κ W A N k a x₁ ε)
    (S : Finset Φ) : (boxes κ N - boxes (eraseHeightOne κ S) N : ℝ) = #(A ∩ S) * a := by
  classical
  have h_card : (#A : ℝ) = #(A \ S) + #(A ∩ S) :=
    mod_cast (card_sdiff_add_card_inter A S).symm
  have h_keep (τ : Φ) :
      (heightOneColumns (eraseHeightOne κ S) N τ : ℝ) = if τ ∈ A \ S then (a : ℝ) else 0 := by
    by_cases h : τ ∈ S <;> simp [erased_heightOne, hdiagram.1, h]
  simp [-Nat.cast_sum, boxes_eq_sum, erased_lowBox, hdiagram.1, h_keep, sum_add_distrib, h_card,
    add_mul, sum_ite_mem, -mem_sdiff]

omit [Fintype Φ] [DecidableEq Φ] in
private lemma summable_weightPrimeSum (y : ℝ) (τ : Φ) :
    Summable (fun e : ℕ ↦ if e ∈ positivePartnerExponents d p then
      (y / p ^ e - W (pr e τ))⁺ else 0) := by
  refine (hasSum_div_pow_positivePartnerExponents d p y).summable.norm.of_norm_bounded fun e ↦ ?_
  split_ifs
  · rw [Real.norm_of_nonneg (posPart_nonneg _), posPart_def]
    exact sup_le ((sub_le_self _ (cast_nonneg _)).trans (le_norm_self _)) (norm_nonneg _)
  · simp

omit [Fintype Φ] in
private lemma weightPrimeSum_compare_at_place (hdiagram : DiagramWeightBounds κ W A N k a x₁ ε)
    (hp : (p : ℝ) < x₁) (hnonsplit : chiK d p ≠ 1) (hε : 0 ≤ ε) (S : Finset Φ) (τ : Φ) :
    (if τ ∈ A then weightPrimeSum d p pr W a τ else 0) +
        k * weightPrimeSum d p pr W (W τ) τ +
        piPrimeValuation d p * (if τ ∈ A ∩ S then a / x₁ else 0) ≤
      piPrimeValuation d p * ((∑' e : ℕ, diagramPartnerTerm d p κ N pr S τ e) +
          (∑' e : ℕ, if e ∈ positivePartnerExponents d p ∧ τ ∈ A \ S ∧ pr e τ ∈ A \ S
            then (a / p ^ e : ℝ) else 0) + clog p ⌈x₁⌉₊ * (2 * ε)) +
        gammaPrime d p * (lowColumnCount κ N τ + if τ ∈ A ∩ S then (a : ℝ) else 0) := by
  classical
  -- Divide by `v`. Each of the seven terms is then the sum of a series in `e`; compare the series
  -- term by term.
  have hv_pos : 0 < piPrimeValuation d p := piPrimeValuation_pos d p
  suffices h_div :
      (if τ ∈ A then 1 else 0) * (weightPrimeSum d p pr W a τ / piPrimeValuation d p) +
          k * (weightPrimeSum d p pr W (W τ) τ / piPrimeValuation d p) +
          (if τ ∈ A ∩ S then a / x₁ else 0) ≤
        ∑' e : ℕ, diagramPartnerTerm d p κ N pr S τ e +
          (lowColumnCount κ N τ +
          if τ ∈ A ∩ S then (a : ℝ) else 0) * gammaPrime d p /
            piPrimeValuation d p +
          (∑' e : ℕ, if (e ∈ positivePartnerExponents d p ∧ τ ∈ A \ S ∧ pr e τ ∈ A \ S) then (a / p ^ e : ℝ) else 0) +
          clog p ⌈x₁⌉₊ * (2 * ε) by
    rw [← boole_mul (τ ∈ A)]
    refine le_of_eq_of_le ?_ ((mul_le_mul_of_nonneg_left h_div hv_pos.le).trans_eq ?_)
    · field
    · field
  have h_gain (y : ℝ) : HasSum (fun e : ℕ ↦ if e ∈ positivePartnerExponents d p then
        (y / p ^ e - W (pr e τ))⁺ else 0)
      (weightPrimeSum d p pr W y τ / piPrimeValuation d p) := by
    rw [weightPrimeSum, mul_div_cancel_left₀ _ hv_pos.ne']
    exact (summable_weightPrimeSum (pr := pr) (W := W) y τ).hasSum
  have h_surplus : HasSum
      (fun e : ℕ ↦ if e = 1 then (if τ ∈ A ∩ S then a / x₁ else 0) else 0)
      (if τ ∈ A ∩ S then a / x₁ else 0) :=
    hasSum_ite_eq 1 _
  have h_full : HasSum (fun e : ℕ ↦ if e ∈ positivePartnerExponents d p then
        ((lowColumnCount κ N τ +
          if τ ∈ A ∩ S then (a : ℝ) else 0) / p ^ e : ℝ) else 0)
      ((lowColumnCount κ N τ +
          if τ ∈ A ∩ S then (a : ℝ) else 0) * gammaPrime d p /
        piPrimeValuation d p) :=
    hasSum_div_pow_positivePartnerExponents d p _
  have h_coll : Summable fun e : ℕ ↦ if (e ∈ positivePartnerExponents d p ∧ τ ∈ A \ S ∧ pr e τ ∈ A \ S) then (a / p ^ e : ℝ) else 0 := by
    refine (hasSum_div_pow_positivePartnerExponents d p a).summable.of_nonneg_of_le
      (fun e ↦ by positivity) fun e ↦ ?_
    by_cases h_collision : (e ∈ positivePartnerExponents d p ∧ τ ∈ A \ S ∧ pr e τ ∈ A \ S)
    · rw [ite_eq_left h_collision, ite_eq_left h_collision.1]
    · rw [ite_eq_right h_collision]
      positivity
  have h_err : HasSum (fun e : ℕ ↦ if e ∈ range (clog p ⌈x₁⌉₊) then 2 * ε else 0)
      (clog p ⌈x₁⌉₊ * (2 * ε)) := by
    simpa only [sum_ite_mem, inter_self, sum_const, card_range, nsmul_eq_mul] using
      (hasSum_sum_of_ne_finset_zero (L := SummationFilter.unconditional ℕ)
        (s := range (clog p ⌈x₁⌉₊))
        (f := fun e ↦ if e ∈ range (clog p ⌈x₁⌉₊) then 2 * ε else 0)
        (fun _ he ↦ ite_eq_right he))
  refine hasSum_le (fun e ↦ ?_)
    ((((h_gain a).mul_left _).add ((h_gain (W τ)).mul_left _)).add h_surplus)
    ((((summable_diagramPartnerTerm (d := d) (p := p) (κ := κ) (pr := pr) S τ).hasSum.add h_full).add h_coll.hasSum).add h_err)
  by_cases he : e ∈ positivePartnerExponents d p
  swap
  · have h_ne : e ≠ 1 := fun h_one ↦
      he (by simpa [h_one] using one_mem_positivePartnerExponents hnonsplit)
    simpa [diagramPartnerTerm, he, h_ne] using by positivity
  simp only [diagramPartnerTerm, he, ite_true, add_div, ite_div, zero_div, ite_mul, one_mul, zero_mul,
    ← ite_and]
  by_cases h_small : e ∈ range (clog p ⌈x₁⌉₊)
  · rw [ite_eq_left h_small]
    have h_erase := posPart_sub_weight_le_erase (pr := pr) hdiagram hp hε S τ he
    simp only [he, true_and] at h_erase ⊢
    linarith [h_erase,
      mul_posPart_weight_le_lowBox hdiagram hε τ (pr e τ) (pow_pos (Nat.cast_pos.2 q.out.pos) e)]
  · -- Here `p ^ e ≥ x₁`, so the terms of the gain vanish, as every weight is at least `a / x₁`.
    have h_pow : x₁ ≤ p ^ e := (Nat.le_ceil x₁).trans <| mod_cast
      (clog_le_iff_le_pow q.out.one_lt).1 (by simpa using h_small)
    have hx₁_pos : 0 < x₁ := (Nat.cast_pos.2 q.out.pos).trans hp
    have h_zero {y : ℝ} (hy : y ≤ a) (σ : Φ) : (y / p ^ e - W σ)⁺ = 0 :=
      posPart_eq_zero.2 <| sub_nonpos.2 <|
        (div_le_div₀ (Nat.cast_nonneg _) hy hx₁_pos h_pow).trans (hdiagram.2.1 σ).1
    have h_ne : e ≠ 1 := fun h_one ↦ hp.not_ge (by simpa [h_one] using h_pow)
    simp only [h_zero le_rfl, h_zero ((hdiagram.2.1 τ).2), h_ne, h_small,
      false_and, ite_false, ite_self, mul_zero, add_zero, ← add_assoc, sub_add_cancel]
    positivity

/-- At a nonsplit prime `p < x₁`, for `ε ≥ 0` and diagrams satisfying `DiagramWeightBounds`,
the diagram divisibility is at least the sum of `weightPrimeSum d p pr W a τ` over `A`, plus
`k` times the sum of `weightPrimeSum d p pr W (W τ) τ` over all places, plus
`piPrimeValuation d p * (A ∩ S).card * (a / x₁)`, after deducting `rowCollisionSum`
and `diagramComparisonLoss`. -/
theorem le_divisibilityBound_for_diagrams
    (d p N k a : ℕ) [Fact d.Prime] [Fact p.Prime]
    (κ : Φ → ℕ → ℕ) (W : Φ → ℕ) (pr : ℕ → Equiv.Perm Φ) (A S : Finset Φ)
    (x₁ ε : ℝ) (hp : (p : ℝ) < x₁) (hnonsplit : chiK d p ≠ 1) (hε : 0 ≤ ε)
    (hdiagram : DiagramWeightBounds κ W A N k a x₁ ε) :
    (∑ τ ∈ A, weightPrimeSum d p pr W a τ) +
        k * (∑ τ, weightPrimeSum d p pr W (W τ) τ) -
        rowCollisionSum d p a pr A S +
        piPrimeValuation d p * (A ∩ S).card * (a / x₁) -
        diagramComparisonLoss d p N κ pr S x₁ ε ≤
      diagramDivisibilityAt d p (fun e τ ↦ pr e τ) κ N S := by
  classical
  set v := piPrimeValuation d p
  set γ := gammaPrime d p
  have hv_le : v ≤ 1 := piPrimeValuation_le_one d p
  have h_place (τ : Φ) :
      (if τ ∈ A then weightPrimeSum d p pr W a τ else 0) +
          k * weightPrimeSum d p pr W (W τ) τ +
          v * (if τ ∈ A ∩ S then a / x₁ else 0) ≤
        v * ∑' e, diagramPartnerTerm d p κ N pr S τ e +
          γ * (if τ ∈ A ∩ S then (a : ℝ) else 0) +
          (∑' e : ℕ, if e ∈ positivePartnerExponents d p ∧ τ ∈ A \ S ∧ pr e τ ∈ A \ S then
            (a / p ^ e : ℝ) else 0) +
          v * (clog p ⌈x₁⌉₊ * (2 * ε)) + γ * lowColumnCount κ N τ := by
    have h_coll : 0 ≤ ∑' e : ℕ,
        if e ∈ positivePartnerExponents d p ∧ τ ∈ A \ S ∧ pr e τ ∈ A \ S then (a / p ^ e : ℝ) else 0 :=
      tsum_nonneg fun _ ↦ by positivity
    linarith [weightPrimeSum_compare_at_place (pr := pr) hdiagram hp hnonsplit hε S τ,
      mul_le_of_le_one_left h_coll hv_le]
  have h_sum :
      (∑ τ ∈ A, weightPrimeSum d p pr W a τ) +
          k * (∑ τ, weightPrimeSum d p pr W (W τ) τ) +
          v * (A ∩ S).card * (a / x₁) ≤
        v * ∑ τ, ∑' e, diagramPartnerTerm d p κ N pr S τ e + γ * ((A ∩ S).card * a) +
          rowCollisionSum d p a pr A S + v * Fintype.card Φ * clog p ⌈x₁⌉₊ * (2 * ε) +
          γ * ∑ τ, (lowColumnCount κ N τ : ℝ) := by
    simpa [sum_add_distrib, ← mul_sum, rowCollisionSum, mul_assoc, mul_left_comm, -mem_inter] using
      sum_le_sum (s := univ) fun τ _ ↦ h_place τ
  rw [diagramDivisibilityAt, removed_heightOne_boxes hdiagram S,
    ← diagramPartnerTerm_tsum (pr := pr) S]
  unfold diagramComparisonLoss
  linarith

end New

end
