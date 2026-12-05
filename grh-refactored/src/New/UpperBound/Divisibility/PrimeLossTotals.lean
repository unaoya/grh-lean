module

public import New.UpperBound.Divisibility.ExceptionalPrimes.ExceptionalSourceValuation
import Foundations.Analysis.General.Analysis.HarmonicSums

/-!
# Allowed losses by kind of prime

| Notation | Lean |
| --- | --- |
| `x₁`, the cutoff for small nonsplit primes | `cutoff : ℝ` |
| `W(τ)`, the weight at the infinite place `τ` | `W : Φ → ℕ` |
| `pr e`, multiplication by the partner place of exponent `e` | `pr : ℕ → Equiv.Perm Φ` |
| `κ(τ, h)`, the count of columns of height `h` at `τ` | `κ : Φ → ℕ → ℕ` |

## Relation to the literature

Source: new.
The local losses for the theta lift and its source colength give a single rational-prime
allowance for the product formula.
-/

open New Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section

noncomputable section

namespace New

open scoped Classical in
/-- Ordinary small nonsplit primes congruent to one or minus one modulo the number of lifts. -/
def ordinaryPrimesModLifts (smallNonsplit : Finset ℕ)
    (exceptional congruent : ℕ → Prop) : Finset ℕ :=
  smallNonsplit.filter fun p ↦ ¬exceptional p ∧ congruent p

open scoped Classical in
/-- Ordinary small nonsplit primes outside the two congruence classes for the number of lifts. -/
def ordinaryPrimesOffModLifts (smallNonsplit : Finset ℕ)
    (exceptional congruent : ℕ → Prop) : Finset ℕ :=
  smallNonsplit.filter fun p ↦ ¬exceptional p ∧ ¬congruent p

open scoped Classical in
/-- The small nonsplit exceptional primes, where the marked source module is used. -/
def exceptionalSmallPrimes (smallNonsplit : Finset ℕ) (exceptional : ℕ → Prop) : Finset ℕ :=
  smallNonsplit.filter exceptional

private lemma mem_ordinaryPrimesModLifts {smallNonsplit : Finset ℕ}
    {exceptional congruent : ℕ → Prop} {p : ℕ} :
    p ∈ ordinaryPrimesModLifts smallNonsplit exceptional congruent ↔
      p ∈ smallNonsplit ∧ ¬exceptional p ∧ congruent p := by
  classical
  exact Finset.mem_filter

private lemma mem_ordinaryPrimesOffModLifts {smallNonsplit : Finset ℕ}
    {exceptional congruent : ℕ → Prop} {p : ℕ} :
    p ∈ ordinaryPrimesOffModLifts smallNonsplit exceptional congruent ↔
      p ∈ smallNonsplit ∧ ¬exceptional p ∧ ¬congruent p := by
  classical
  exact Finset.mem_filter

private lemma mem_exceptionalSmallPrimes {smallNonsplit : Finset ℕ}
    {exceptional : ℕ → Prop} {p : ℕ} :
    p ∈ exceptionalSmallPrimes smallNonsplit exceptional ↔ p ∈ smallNonsplit ∧ exceptional p := by
  classical
  exact Finset.mem_filter

/-- Away from the level prime, a split prime or a prime at or above the cutoff incurs no loss. -/
def IsLossFreePrime (d levelPrime : ℕ) [Fact d.Prime] (cutoff : ℝ) (p : ℕ) : Prop :=
  p ≠ levelPrime ∧ (chiK d p = 1 ∨ cutoff ≤ p)

/-- At a small ordinary nonsplit prime, add the loss from the row collisions to the comparison
loss of the column diagrams at the successive ranks. -/
def ordinaryPrimeLoss {E : Type} [Field E] [NumberField E]
    [DecidableEq (NumberField.InfinitePlace E)] (d p m : ℕ) [Fact d.Prime]
    (rankAt : ℕ → ℕ) (κ : NumberField.InfinitePlace E → ℕ → ℕ)
    (pr : ℕ → Equiv.Perm (NumberField.InfinitePlace E))
    (cutoff ε collisionLoss : ℝ) : ℝ :=
  collisionLoss + diagramComparisonLossSum d p m rankAt κ pr ∅ cutoff ε

/-- The ordinary prime loss is nonnegative when the collision loss and diagram error are nonnegative. -/
lemma ordinaryPrimeLoss_nonneg {E : Type} [Field E] [NumberField E]
    [DecidableEq (NumberField.InfinitePlace E)] (d p m : ℕ) [Fact d.Prime] [Fact p.Prime]
    (rankAt : ℕ → ℕ) (κ : NumberField.InfinitePlace E → ℕ → ℕ)
    (pr : ℕ → Equiv.Perm (NumberField.InfinitePlace E))
    {cutoff ε collisionLoss : ℝ} (hε : 0 ≤ ε) (h_collision : 0 ≤ collisionLoss) :
    0 ≤ ordinaryPrimeLoss d p m rankAt κ pr cutoff ε collisionLoss :=
  add_nonneg h_collision (diagramComparisonLossSum_nonneg d p m rankAt κ pr ∅ hε)

open scoped Classical in
/-- Choose the exceptional or ordinary cost at a small nonsplit prime. Outside the
small primes only the level prime contributes. -/
noncomputable def primeLossByKind (small : Finset ℕ) (exceptional : ℕ → Prop) (level : ℕ)
    (ordinaryLoss : ℕ → ℝ) (exceptionalLoss : ∀ p, p ∈ small → ℝ) (levelLoss : ℝ) (p : ℕ) : ℝ :=
  if hp : p ∈ small then
    if exceptional p then exceptionalLoss p hp else ordinaryLoss p
  else if p = level then levelLoss else 0

open scoped Classical in
/-- The loss sum splits into the two ordinary congruence classes, the exceptional primes,
and the level prime. -/
lemma sum_primeLoss_mul_log_eq (U small : Finset ℕ) (exceptional congruent : ℕ → Prop)
    (level : ℕ) (h_level : level ∉ small) (loss : ℕ → ℝ)
    (h_zero : ∀ p, p ∉ small → p ≠ level → loss p = 0) :
    (∑ p ∈ U, loss p * Real.log p) =
      (∑ p ∈ U.filter (· ∈ ordinaryPrimesModLifts small exceptional congruent), loss p * Real.log p) +
      (∑ p ∈ U.filter (· ∈ ordinaryPrimesOffModLifts small exceptional congruent), loss p * Real.log p) +
      (∑ p ∈ U.filter (· ∈ exceptionalSmallPrimes small exceptional), loss p * Real.log p) +
      ∑ p ∈ U.filter (· = level), loss p * Real.log p := by
  simp only [Finset.sum_filter, mem_ordinaryPrimesModLifts, mem_ordinaryPrimesOffModLifts,
    mem_exceptionalSmallPrimes, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  by_cases h : p = level
  · subst p
    simp [h_level]
  · by_cases hp : p ∈ small
    · by_cases he : exceptional p <;> by_cases hc : congruent p <;> simp [h, hp, he, hc]
    · simp [h, hp, h_zero p hp h]

open Finset in
open scoped Classical in
/-- Sum the collision, diagram, marked and level losses over a finite set of primes.
The two ordinary congruence classes use the quotient slots; outside them, a
nonexceptional collision starts after the logarithmic cutoff for the lift count.
Rewritten from `New.Data.sum_allowedLoss_mul_log_le`. -/
lemma sum_primeLossByKind_mul_log_le
    {Φ : Type} [Fintype Φ] [Mul Φ] [DecidableEq Φ]
    (U small : Finset ℕ) (d m level : ℕ) [Fact d.Prime]
    (exceptional : ℕ → Prop) (order : ℕ → ℕ)
    (places : Finset Φ) (partner : ℕ → ℕ → Φ)
    (X a diagramBound markBound levelBound levelLoss : ℝ)
    (diagram : ℕ → ℝ) (marked : ∀ p, p ∈ small → ℝ)
    (h_m : 2 < m) (hX : 1 ≤ X) (ha : 0 ≤ a)
    (h_diagram_nonneg : 0 ≤ diagramBound) (h_mark_nonneg : 0 ≤ markBound)
    (h_level_nonneg : 0 ≤ levelBound) (h_level_out : level ∉ small)
    (h_small : ∀ p ∈ small, p.Prime ∧ (p : ℝ) ≤ X)
    (h_order : ∀ {p τ e}, ThetaFunction.IsCollision d p places ∅ (partner p) τ e →
      p ≠ d ∧ order p ∣ e)
    (h_exceptional : ∀ p : ℕ, chiK d p = -1 → ¬(m ∣ p - 1 ∨ m ∣ p + 1) →
      Odd (order p) → order p ≤ p.clog m → exceptional p)
    (h_diagram : ∀ p ∈ small, diagram p ≤ diagramBound / p)
    (h_marked : ∀ p (hp : p ∈ small), exceptional p → marked p hp ≤ markBound / p)
    (h_level : levelLoss * Real.log level ≤ levelBound) :
    let C : ℝ := 2 * Fintype.card Φ * a
    let loss := primeLossByKind small exceptional level
      (fun p ↦ m * ThetaFunction.collisionSum d p a places ∅ (partner p) + diagram p)
      (fun p hp ↦ diagram p + marked p hp) levelLoss
    ∑ p ∈ U, loss p * Real.log p ≤
      (4 * (C + diagramBound) + (C + diagramBound) + (diagramBound + markBound)) *
        Real.log X * (1 + Real.log X) + levelBound := by
  classical
  intro C loss
  let congruent (p : ℕ) := m ∣ p - 1 ∨ m ∣ p + 1
  let on := U.filter (· ∈ ordinaryPrimesModLifts small exceptional congruent)
  let off := U.filter (· ∈ ordinaryPrimesOffModLifts small exceptional congruent)
  let exc := U.filter (· ∈ exceptionalSmallPrimes small exceptional)
  let L := U.filter (· = level)
  have h_part : (∑ p ∈ U, loss p * Real.log p) =
      (∑ p ∈ on, loss p * Real.log p) + (∑ p ∈ off, loss p * Real.log p) +
        (∑ p ∈ exc, loss p * Real.log p) + ∑ p ∈ L, loss p * Real.log p :=
    sum_primeLoss_mul_log_eq U small exceptional congruent level h_level_out loss
      (fun p hp hN ↦ by simp [loss, primeLossByKind, hp, hN])
  have h_on : ∑ p ∈ on, loss p * Real.log p ≤ 4 * (C + diagramBound) * Real.log X * (1 + Real.log X) := by
    refine Analysis.sum_mul_log_le_of_two_congruence_classes on loss m X hX
      (A := C + diagramBound) (by dsimp [C]; positivity) ?_ ?_
    · intro p hp
      obtain ⟨hs, he, -⟩ := mem_ordinaryPrimesModLifts.1 (mem_filter.1 hp).2
      obtain ⟨hp_prime, hp_cut⟩ := h_small p hs
      let : Fact p.Prime := ⟨hp_prime⟩
      refine ⟨hp_prime.pos, hp_cut, ?_⟩
      simp only [loss, primeLossByKind, hs, he, dite_true, ite_false]
      have hc : ThetaFunction.collisionSum d p a places ∅ (partner p) ≤ C / p := by
        simpa only [C, pow_one] using
          ThetaFunction.collisionSum_le_of_exponent_ge d p ha places ∅ (partner p) (o := 1)
            (fun h ↦ (mem_positivePartnerExponents.1 h.1).1)
      have hm_nat : 1 ≤ m := by omega
      have hm_one : (1 : ℝ) ≤ m := by exact_mod_cast hm_nat
      have hdp : diagramBound / p ≤ m * (diagramBound / p) :=
        le_mul_of_one_le_left (by positivity) hm_one
      exact (add_le_add (mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg _))
        ((h_diagram p hs).trans hdp)).trans_eq (by ring)
    · intro p hp
      obtain ⟨hs, -, hmod⟩ := mem_ordinaryPrimesModLifts.1 (mem_filter.1 hp).2
      exact ⟨(p + 1) / m, Nat.add_one_div_spec_of_dvd_sub_or_add_one h_m (h_small p hs).1.two_le hmod⟩
  have h_off : ∑ p ∈ off, loss p * Real.log p ≤ (C + diagramBound) * Real.log X * (1 + Real.log X) := by
    refine Analysis.sum_mul_log_le_of_le_div off loss X hX (by dsimp [C]; positivity) ?_
    intro p hp
    obtain ⟨hs, he, hmod⟩ := mem_ordinaryPrimesOffModLifts.1 (mem_filter.1 hp).2
    obtain ⟨hp_prime, hp_cut⟩ := h_small p hs
    let : Fact p.Prime := ⟨hp_prime⟩
    refine ⟨hp_prime.pos, hp_cut, ?_⟩
    simp only [loss, primeLossByKind, hs, he, dite_true, ite_false]
    have h_start {τ : Φ} {e : ℕ} (hc : ThetaFunction.IsCollision d p places ∅ (partner p) τ e) :
        p.clog m + 1 ≤ e := by
      obtain ⟨h_ne, h_dvd⟩ := h_order hc
      obtain ⟨h_inert, h_odd⟩ :=
        (mem_partnerExponents.1 (mem_positivePartnerExponents.1 hc.1).2).resolve_left h_ne
      by_contra! h_short
      exact he (h_exceptional p h_inert hmod (Odd.of_dvd_nat h_odd h_dvd)
        ((Nat.le_of_dvd h_odd.pos h_dvd).trans (Nat.lt_succ_iff.1 h_short)))
    have h_collision : m * ThetaFunction.collisionSum d p a places ∅ (partner p) ≤ C / p := by
      have h_bound : ThetaFunction.collisionSum d p a places ∅ (partner p) ≤ C / p ^ (p.clog m + 1) :=
        ThetaFunction.collisionSum_le_of_exponent_ge d p ha places ∅ (partner p) h_start
      have hp_ne : (p : ℝ) ≠ 0 := by exact_mod_cast hp_prime.ne_zero
      calc
        _ ≤ m * (C / p ^ (p.clog m + 1)) :=
          mul_le_mul_of_nonneg_left h_bound (Nat.cast_nonneg _)
        _ ≤ (p : ℝ) ^ p.clog m * (C / p ^ (p.clog m + 1)) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_pow_clog hp_prime.one_lt m)
            (by dsimp [C]; positivity)
        _ = C / p := by rw [pow_succ]; field_simp
    exact (add_le_add h_collision (h_diagram p hs)).trans_eq (by ring)
  have h_exc : ∑ p ∈ exc, loss p * Real.log p ≤ (diagramBound + markBound) * Real.log X * (1 + Real.log X) := by
    refine Analysis.sum_mul_log_le_of_le_div exc loss X hX (by positivity) ?_
    intro p hp
    obtain ⟨hs, he⟩ := mem_exceptionalSmallPrimes.1 (mem_filter.1 hp).2
    refine ⟨(h_small p hs).1.pos, (h_small p hs).2, ?_⟩
    simp only [loss, primeLossByKind, hs, he, dite_true, ite_true]
    exact (add_le_add (h_diagram p hs) (h_marked p hs he)).trans_eq (by ring)
  have h_level_total : ∑ p ∈ L, loss p * Real.log p ≤ levelBound := by
    by_cases h : level ∈ U
    · have h_single : L = {level} := by ext p; simp +contextual [L, h]
      simpa only [h_single, sum_singleton, loss, primeLossByKind, h_level_out, dite_false, ite_true] using h_level
    · have h_empty : L = ∅ := filter_eq_empty_iff.2 fun ⦃p⦄ hp he ↦ h (he ▸ hp)
      simpa only [h_empty, sum_empty] using h_level_nonneg
  rw [h_part]
  exact (add_le_add (add_le_add (add_le_add h_on h_off) h_exc) h_level_total).trans_eq (by ring)

end New

namespace Analysis

/-- Each nonnegative summand of an element of a bounded set is bounded
by the supremum of that set. -/
lemma le_csSup_components_of_add_mem {S : Set ℝ} {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (h_bdd : BddAbove S) (h_mem : a + b ∈ S) :
    a ≤ sSup S ∧ b ≤ sSup S := by
  have h_sum : a + b ≤ sSup S := le_csSup h_bdd h_mem
  exact ⟨(le_add_of_nonneg_right hb).trans h_sum, (le_add_of_nonneg_left ha).trans h_sum⟩

end Analysis

namespace Finset

/-- Two maps preserving equality and conjugacy select the same number of first conjugate
images, and an element induces a selected image for either both maps or neither. -/
lemma firstConjugateImage_card_eq_and_mem_iff
    {A B : Type*} [LinearOrder A] [DecidableEq B] [Star B] (source : Finset A)
    {f g : A → B}
    (h_eq : ∀ σ τ, f σ = f τ ↔ g σ = g τ)
    (h_star : ∀ σ τ, f σ = star (f τ) ↔ g σ = star (g τ)) :
    #(source.firstConjugateImage f) = #(source.firstConjugateImage g) ∧
      ∀ τ, f τ ∈ source.firstConjugateImage f ↔ g τ ∈ source.firstConjugateImage g := by
  classical
  have h_index {b c : B} (h : ∀ σ, f σ = b ↔ g σ = c) :
      (source.sort.map f).idxOf b = (source.sort.map g).idxOf c := by
    simp only [List.idxOf, List.findIdx_map]
    congr 1
    funext σ
    apply Bool.eq_iff_iff.2
    simpa only [Function.comp_apply, beq_iff_eq] using (h σ)
  have h_mem (τ : A) :
      f τ ∈ source.firstConjugateImage f ↔ g τ ∈ source.firstConjugateImage g := by
    simp only [firstConjugateImage, mem_filter, mem_image,
      h_index (fun σ ↦ h_eq σ τ), h_index (fun σ ↦ h_star σ τ), h_eq]
  have h_card (u : A → B) :
      #((source.firstConjugateImage u).image (source.sort.map u).idxOf) =
        #(source.firstConjugateImage u) := by
    apply card_image_of_injOn
    intro a ha b _ h
    obtain ⟨σ, hσ, rfl⟩ := mem_image.1 (firstConjugateImage_subset _ _ ha)
    exact (List.idxOf_inj (List.mem_map.2 ⟨σ, (mem_sort _).2 hσ, rfl⟩)).1 h
  refine ⟨(h_card f).symm.trans ((congrArg Finset.card ?_).trans (h_card g)), h_mem⟩
  ext i
  constructor
  · rintro hi
    obtain ⟨w, hw, rfl⟩ := mem_image.1 hi
    obtain ⟨τ, _, rfl⟩ := mem_image.1 (firstConjugateImage_subset _ _ hw)
    exact mem_image.2 ⟨g τ, (h_mem τ).1 hw, (h_index (fun σ ↦ h_eq σ τ)).symm⟩
  · rintro hi
    obtain ⟨w, hw, rfl⟩ := mem_image.1 hi
    obtain ⟨τ, _, rfl⟩ := mem_image.1 (firstConjugateImage_subset _ _ hw)
    exact mem_image.2 ⟨f τ, (h_mem τ).2 hw, h_index (fun σ ↦ h_eq σ τ)⟩

end Finset

namespace New.Data

/-- The column counts `κ(τ, h)` for the initial lifted diagram. -/
abbrev liftColumnCounts {P : Parameters} (D : Data P) : D.Φ → ℕ → ℕ :=
  columnCountsAt D.k D.t D.gap (D.liftWeight 1) (firstRowExcessAt D.aPlaces D.a)

open Finset Real

variable {P : Parameters} (D : Data P)

open Nat in
/-- The diagram comparison of one lift at a small nonsplit prime costs at most `5 f a / (p m)`. -/
private lemma liftDiagramLoss_le {p : ℕ} [q : Fact p.Prime] {j : ℕ}
    (hj : j < D.m) (hp : D.IsSmallNonsplit p) (S : Finset D.Φ) :
    (diagramComparisonLoss P.d p (D.n (j + 1)) D.liftColumnCounts (fun e ↦ Equiv.mulLeft (D.placeOfInt (-p ^ e))) S D.x₁ (D.x ^ 60)) ≤ D.f * (5 * (D.a / p / D.m)) := by
  classical
  let pr (e : ℕ) : Equiv.Perm D.Φ := Equiv.mulLeft (D.placeOfInt (-p ^ e))
  have := D.hasLogUpper_of_le (D.n_mono hj)
  have h_low (τ : D.Φ) := lowColumnsAt_le D.k D.t D.gap D.a D.aPlaces (D.liftWeight 1)
    (D.n (j + 1)) τ (D.weight τ) D.x
    (D.liftWeight_le_weight_add D.nat_le_of_hasLogBound τ) D.le_of_hasLogBound
  have h_lowBox (τ : D.Φ) := lowBoxesAt_le D.k D.t D.gap D.a D.aPlaces (D.liftWeight 1)
    (D.n (j + 1)) τ (D.weight τ) D.x
    (D.liftWeight_le_weight_add D.nat_le_of_hasLogBound τ) D.le_of_hasLogBound
  have h_rank : 1 < D.n (j + 1) := by grind [n_apply]
  have h_columns_at_d (τ : D.Φ) :
      (lowColumnCount D.liftColumnCounts (D.n (j + 1)) τ : ℝ) ≤ D.a / P.d / D.m :=
    (h_low τ).trans D.le_of_hasLogBound
  have h_boxes_at_d (τ : D.Φ) (hτ : τ ∉ D.bPlaces) :
      (lowBoxCount D.liftColumnCounts (D.n (j + 1)) τ : ℝ) ≤ D.a / P.d / D.m :=
    (h_lowBox τ).trans (by simpa [cast_weight, hτ] using D.le_of_hasLogBound)
  have hp_size : D.HasLogUpper p D.logX₁ := D.hasLogUpper_of_le_of_nonneg hp.1.le p.cast_nonneg
  set u : ℝ := D.a / p / D.m with hu
  have hv_le : piPrimeValuation P.d p ≤ 1 := piPrimeValuation_le_one P.d p
  have h_err : piPrimeValuation P.d p * (clog p ⌈D.x₁⌉₊ * (2 * D.x ^ 60)) ≤ u := by
    grw [hv_le, one_mul, clog_le_of_le_pow (Nat.lt_pow_self q.out.one_lt).le,
      Nat.ceil_lt_add_one (HasLogBound.pos D).le]
    exact D.le_of_hasLogBound
  have h_count : D.n (j + 1) ^ 3 * (1 + logb p (max (boxes D.liftColumnCounts (D.n (j + 1))) 1 : ℕ)) ≤
    u := by
    have h_logBudget : 1 + Real.log (D.f * (D.a : ℝ) + D.f * (D.M : ℝ) + 1) /
        (1 / 2) ≤ D.logB ^ 2 := D.le_of_hasLogBound
    have h_log := one_add_logb_boxesAt_le D.k D.t D.gap D.a D.aPlaces (D.liftWeight 1)
      (p := p) (N := D.n (j + 1)) (M := D.M) D.logB h_rank
      (fun τ ↦ (h_lowBox τ).trans D.le_of_hasLogBound) h_logBudget
    grw [h_log]
    exact D.le_of_hasLogBound
  have h_jetError : directionJetFactorialLoss p D.f (D.n (j + 1))
      (boxes D.liftColumnCounts (D.n (j + 1))) ≤ D.f * u := by
    refine (directionJetFactorialLoss_le ..).trans ?_
    calc
      _ = D.f * (D.n (j + 1) ^ 3 * (1 + logb p (max (boxes D.liftColumnCounts (D.n (j + 1))) 1 : ℕ))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h_count (D.f.cast_nonneg (α := ℝ))
  have h_col : gammaPrime P.d p * ∑ τ : D.Φ, (lowColumnCount D.liftColumnCounts (D.n (j + 1)) τ : ℝ) ≤
    D.f * u := by
    have hp_two : (2 : ℝ) ≤ p := mod_cast q.out.two_le
    have hp_one : (1 : ℝ) < p := one_lt_two.trans_le hp_two
    have h_inv : (1 / (p - 1) : ℝ) ≤ 2 / p :=
      (div_le_div_iff₀ (sub_pos.2 hp_one) (zero_lt_one.trans hp_one)).2 (by linarith)
    have h_column (τ : D.Φ) :
        gammaPrime P.d p * lowColumnCount D.liftColumnCounts (D.n (j + 1)) τ ≤ u := calc
      _ ≤ 2 / p * (D.weight τ + D.x ^ 60) := by
        grw [gammaPrime_le_one_div, h_inv, h_low τ]
      _ ≤ u := by
        rw [hu, div_mul_eq_mul_div, div_right_comm]
        exact div_le_div_of_nonneg_right D.le_of_hasLogBound p.cast_nonneg
    rw [Finset.mul_sum]
    simpa [f, Core.numInfPlaces] using sum_le_sum (s := univ) fun τ _ ↦ h_column τ
  have h_ramified :
      (if p = P.d then 1 / 2 * ∑ τ : D.Φ,
        columnBoxOverlapBound p D.liftColumnCounts (D.n (j + 1)) S τ (pr 0 τ) 0 else 0) ≤
      D.f * (2 * u) := by
    split_ifs with h_ram
    · subst p
      have h_terms : (∑ τ : D.Φ, columnBoxOverlapBound P.d D.liftColumnCounts (D.n (j + 1)) S τ
          (pr 0 τ) 0) ≤ D.f * (3 * u) := by
        calc
          _ ≤ ∑ _τ : D.Φ, 3 * u := by
            refine sum_le_sum fun τ _ ↦ ?_
            let τ' := P.partner D.towerExp P.d 0 τ
            have h_class : P.placeClass ⟨towerDeg D.towerExp, rfl⟩ τ' ≠ P.placeClass
                ⟨towerDeg D.towerExp, rfl⟩ τ :=
              fun h_eq ↦ P.ne_d_of_placeClass_eq D.towerExp h_eq rfl
            have h_row :
                (heightOneColumns (eraseHeightOne D.liftColumnCounts S) (D.n (j + 1)) τ : ℝ) = 0 ∨
                (heightOneColumns (eraseHeightOne D.liftColumnCounts S) (D.n (j + 1)) τ' : ℝ) = 0 := by
              obtain h | h : τ ∉ D.aPlaces ∨ τ' ∉ D.aPlaces := by grind [aPlaces]
              · exact .inl (by simp [heightOneColumns_eraseHeightOne_at_rank D.k D.t D.gap D.a D.aPlaces (D.liftWeight 1)
                  h_rank, h])
              · exact .inr (by simp [heightOneColumns_eraseHeightOne_at_rank D.k D.t D.gap D.a D.aPlaces (D.liftWeight 1)
                  h_rank, h])
            have h_box : τ ∉ D.bPlaces ∨ τ' ∉ D.bPlaces := by
              grind [placeClass_of_mem_bPlaces]
            exact columnBoxOverlapBound_zero_le P.d D.liftColumnCounts (D.n (j + 1)) S τ τ'
              (h_columns_at_d τ) (h_columns_at_d τ') h_row
              (h_box.imp (h_boxes_at_d τ) (h_boxes_at_d τ'))
          _ = _ := by simp [f, Core.numInfPlaces]
      have h_nonneg : 0 ≤ (D.f : ℝ) * u := by positivity
      linarith
    · positivity
  have hf : Fintype.card D.Φ = D.f := rfl
  unfold diagramComparisonLoss
  change piPrimeValuation P.d p * Fintype.card D.Φ * _ * _ + _ +
    (if p = P.d then 1 / 2 * ∑ τ : D.Φ,
      columnBoxOverlapBound p D.liftColumnCounts (D.n (j + 1)) S τ (pr 0 τ) 0 else 0) + _ ≤ _
  rw [hf]
  linarith [mul_le_mul_of_nonneg_left h_err (Nat.cast_nonneg (α := ℝ) D.f)]

open scoped Classical in
/-- The neighbor and colength losses for the full mark at a chosen embedding over `p`.
The nonnegative part of the neighbor loss also covers the branch scaled by the collision exponent. -/
def fullMarkLoss (p : ℕ) [Fact p.Prime] [PadicPlace p] : ℝ :=
  let marks :=
    letI := D.cyclotomicPlaceOrder
    D.aPlaces.firstConjugateImage (inducedPlace (p := p))
  max 0 (markedNeighborLoss (E := D.E) marks (placesInducing marks) D.aPlaces
      D.liftColumnCounts (fun j ↦ D.n (j + 1))
      D.m (p.clog D.m) (D.transferExponent p) (D.a / D.x₁)) + D.markedColengthLoss marks

/-- `fullMarkLoss p` at `ι` equals `fullMarkLoss p` at `ι'` when `p` is inert. -/
lemma fullMarkLoss_eq_of_inert {p : ℕ} [hp : Fact p.Prime] (h_inert : chiK P.d p = -1)
    (ι ι' : PadicPlace p) : @fullMarkLoss P D p hp ι = @fullMarkLoss P D p hp ι' := by
  classical
  let _ := D.cyclotomicPlaceOrder
  let f (i : PadicPlace p) (τ : D.Φ) : FinPlace D.E := letI := i; inducedPlace τ
  let M (i : PadicPlace p) := D.aPlaces.firstConjugateImage (f i)
  let S (i : PadicPlace p) : Finset D.Φ := univ.filter fun τ ↦ f i τ ∈ M i
  have h_div (i : PadicPlace p) (σ τ : D.Φ) : f i σ = (σ / τ) • f i τ := by
    let _ : PadicPlace p := i
    exact (by rw [← inducedPlace_mul, mul_div_cancel] : inducedPlace σ = (σ / τ) • inducedPlace τ)
  have h_eq (σ τ : D.Φ) : f ι σ = f ι τ ↔ f ι' σ = f ι' τ := by
    rw [h_div ι σ τ, h_div ι' σ τ, Parameters.smul_eq_self_iff_of_inert
      (@p_mem_inducedPlace P D.towerExp p hp ι τ) h_inert,
      Parameters.smul_eq_self_iff_of_inert (@p_mem_inducedPlace P D.towerExp p hp ι' τ) h_inert]
  have h_star (σ τ : D.Φ) : f ι σ = star (f ι τ) ↔ f ι' σ = star (f ι' τ) := by
    rw [h_div ι σ τ, h_div ι' σ τ, Parameters.smul_eq_star_iff_of_inert
      (@p_mem_inducedPlace P D.towerExp p hp ι τ) h_inert,
      Parameters.smul_eq_star_iff_of_inert (@p_mem_inducedPlace P D.towerExp p hp ι' τ) h_inert]
  obtain ⟨h_card, h_mem⟩ := D.aPlaces.firstConjugateImage_card_eq_and_mem_iff h_eq h_star
  have hS : S ι = S ι' := filter_congr fun τ _ ↦ h_mem τ
  have h_colength (i : PadicPlace p) :
      (letI := i; D.markedColengthLoss (M i)) =
        D.m * (12 * ((D.a * #(D.aPlaces ∩ S i) : ℕ) : ℝ) / (D.m * p) +
          (#(M i) : ℝ) * (1 / (D.m ^ 2 * D.f) * D.collisionExponent p)) := by
    let _ : PadicPlace p := i
    unfold markedColengthLoss
    simp only [sum_add_distrib, ← sum_div, ← mul_sum, sum_const, nsmul_eq_mul,
      ← Nat.cast_sum, sum_heckeScalingExponent, placesInducing, S]
    ring
  have h_cost : (letI := ι; D.markedColengthLoss (M ι)) =
      (letI := ι'; D.markedColengthLoss (M ι')) := by
    rw [h_colength ι, h_colength ι', hS, h_card]
  have h_neighbor :
      markedNeighborLoss (M ι) (S ι) D.aPlaces D.liftColumnCounts
        (fun j ↦ D.n (j + 1)) D.m (p.clog D.m) (D.transferExponent p) (D.a / D.x₁) =
      markedNeighborLoss (M ι') (S ι') D.aPlaces D.liftColumnCounts
        (fun j ↦ D.n (j + 1)) D.m (p.clog D.m) (D.transferExponent p) (D.a / D.x₁) := by
    unfold markedNeighborLoss
    rw [hS, h_card]
  exact congrArg₂ (fun neighbor colength ↦ max 0 neighbor + colength) h_neighbor h_cost

open scoped Classical in
/-- The full mark loss at a chosen embedding, with zero for an empty family. -/
def uniformFullMarkLoss (p : ℕ) [Fact p.Prime] : ℝ :=
  if h : Nonempty (PadicPlace p) then @fullMarkLoss P D p _ (Classical.choice h) else 0

/-- The exceptional loss is the diagram comparison loss plus the full mark loss.
At an inert prime the full mark loss is independent of the chosen embedding. -/
def exceptionalPrimeLoss (p : ℕ) [Fact p.Prime] : ℝ :=
  diagramComparisonLossSum P.d p D.m (fun j ↦ D.n (j + 1)) D.liftColumnCounts
    (fun e ↦ Equiv.mulLeft (D.placeOfInt (-p ^ e))) ∅ D.x₁ (D.x ^ 60) + D.uniformFullMarkLoss p

private lemma uniformFullMarkLoss_eq_of_inert {p : ℕ} [hp : Fact p.Prime]
    (h_inert : chiK P.d p = -1) (ι : PadicPlace p) :
    D.uniformFullMarkLoss p = @fullMarkLoss P D p hp ι := by
  unfold uniformFullMarkLoss
  rw [dite_eq_left (Nonempty.intro ι)]
  exact D.fullMarkLoss_eq_of_inert h_inert _ ι

/-- For inert `p`, the exceptional loss equals the diagram comparison loss plus the full mark
loss computed at any embedding over `p`. -/
lemma exceptionalPrimeLoss_eq_of_inert {p : ℕ} [hp : Fact p.Prime]
    (h_inert : chiK P.d p = -1) (ι : PadicPlace p) :
    D.exceptionalPrimeLoss p =
      diagramComparisonLossSum P.d p D.m (fun j ↦ D.n (j + 1)) D.liftColumnCounts
        (fun e ↦ Equiv.mulLeft (D.placeOfInt (-p ^ e))) ∅ D.x₁ (D.x ^ 60) +
          @fullMarkLoss P D p hp ι := by
  rw [exceptionalPrimeLoss, D.uniformFullMarkLoss_eq_of_inert h_inert ι]

open scoped Classical in
/-- The allowed loss is the indicated local cost at each kind of prime. -/
def allowedLoss (p : ℕ) : ℝ :=
  primeLossByKind D.smallNonsplitPrimes D.IsExceptional D.N
    (fun p ↦ ordinaryPrimeLoss (E := D.E) P.d p D.m (fun j ↦ D.n (j + 1))
      D.liftColumnCounts
      (fun e ↦ Equiv.mulLeft (D.placeOfInt (-p ^ e))) D.x₁ (D.x ^ 60)
      (D.m * ThetaFunction.collisionSum P.d p D.a D.aPlaces ∅ (fun e ↦ D.placeOfInt (-p ^ e))))
    (fun p hp ↦
      letI : Fact p.Prime := ⟨(mem_filter.1 hp).2.1⟩
      D.exceptionalPrimeLoss p)
    D.levelPrimeLoss p

/-- The integer `g_p = ⌊gain_p - err_p⌋`. -/
def gainExponent (p : ℕ) : ℤ :=
  ⌊ThetaFunction.gainAtPrime P.d p D.m D.k D.a D.aPlaces (fun e ↦ D.placeOfInt (-p ^ e)) D.weight
    - D.allowedLoss p⌋

/-- The marked transfer and the low columns together cost at most `2 f a / p` after
crediting the amount at erased a-places. -/
private lemma markedNeighborLoss_le {p : ℕ} [hp : Fact p.Prime] [PadicPlace p]
    {Λ : Finset (FinPlace D.E)} (hΛ : D.IsMarked Λ) :
    markedNeighborLoss (E := D.E) Λ (placesInducing Λ) D.aPlaces D.liftColumnCounts
        (fun j ↦ D.n (j + 1)) D.m (D.ceilLogLifts p) (D.transferExponent p) (D.a / D.x₁) ≤ 2 * D.f * D.a / p := by
  have hm : (D.m : ℝ) ≠ 0 := (HasLogBound.pos D).ne'
  have h_term (j : ℕ) (hj : j < D.m) :
      (#Λ : ℝ) * D.transferExponent p + D.ceilLogLifts p * (∑ σ ∈ placesInducing Λ,
        (lowColumnCount D.liftColumnCounts (D.n (j + 1)) σ : ℝ)) ≤
          2 * D.f * D.a / p / D.m + #(D.aPlaces ∩ placesInducing Λ) * (D.a / D.x₁) := by
    -- The size of `p < x₁`, as an instance for `D.le_of_hasLogBound`.
    have hp_size : D.HasLogUpper p D.logX₁ :=
      D.hasLogUpper_of_le_of_nonneg hΛ.isSmallNonsplit.1.le p.cast_nonneg
    have := D.hasLogUpper_of_le (D.n_mono hj)
    obtain ⟨h_inert, -, h_odd, h_order⟩ := hΛ.isExceptional
    have h_total : (#Λ : ℝ) * D.transferExponent p +
        #(placesInducing Λ) * (D.a / p / D.m) ≤ 2 * D.f * D.a / p / D.m := by
      grw [hΛ.card_le, transferExponent]
      have h_count : #(placesInducing Λ) ≤ D.f := card_le_univ _
      have h_transfer :
          (D.f ^ 2 * D.ceilLogLifts p * (D.n D.m + D.ceilLogLifts p) * p : ℝ) ≤
            D.f * D.a / D.m := D.le_of_hasLogBound
      have h_places : (↑(#(placesInducing Λ)) * D.a / D.m : ℝ) ≤ D.f * D.a / D.m := by
        gcongr
      have h_scaled :
          (D.f ^ 2 * D.ceilLogLifts p * (D.n D.m + D.ceilLogLifts p) * p +
            #(placesInducing Λ) * D.a / D.m : ℝ) ≤ 2 * D.f * D.a / D.m :=
        (add_le_add h_transfer h_places).trans_eq (by ring)
      have hp_ne : (p : ℝ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
      push_cast
      calc
        _ = (D.f ^ 2 * D.ceilLogLifts p * (D.n D.m + D.ceilLogLifts p) * p +
            #(placesInducing Λ) * D.a / D.m : ℝ) / p := by
          field_simp [hp_ne, hm]
        _ ≤ (2 * D.f * D.a / D.m : ℝ) / p :=
          div_le_div_of_nonneg_right h_scaled (Nat.cast_nonneg _)
        _ = _ := by ring
    have h_mark (v : D.Φ) (hv : v ∈ placesInducing Λ) :
        ∃ u ∈ D.aPlaces, inducedPlace (p := p) v = inducedPlace (p := p) u := by
      classical
      have h_image : inducedPlace (p := p) v ∈ D.aPlaces.image (inducedPlace (p := p)) :=
        hΛ.subset_inducedPlaces (by simpa using hv)
      obtain ⟨u, hu, h_eq⟩ := Finset.mem_image.1 h_image
      exact ⟨u, hu, h_eq.symm⟩
    have h_small : (D.ceilLogLifts p : ℝ) * (D.a / D.x₁ + D.x ^ 60) ≤ D.a / D.m / D.m :=
      D.le_of_hasLogBound
    have h_large : D.x ^ 60 ≤ D.a / p / D.m := D.le_of_hasLogBound
    exact card_mul_transfer_add_sum_lowColumnCount_at_markedPlaces_le P (p := p)
      (P.placeClass (P.q₀.dvd_mul_right (towerDeg D.towerExp))) D.k D.t D.gap (D.n (j + 1)) D.m D.a
      D.aPlaces D.bPlaces (placesInducing Λ) D.weight (D.liftWeight 1) D.x D.x₁
      D.nat_le_of_hasLogBound (HasLogBound.pos D) (fun v ↦ by simp [Data.aPlaces]) D.placeClass_of_mem_bPlaces
      h_mark D.cast_weight h_inert h_odd h_order
      (fun v _ ↦ D.liftWeight_le_weight_add D.nat_le_of_hasLogBound v)
      D.le_of_hasLogBound h_small h_large #Λ (D.transferExponent p) _ h_total
  unfold markedNeighborLoss
  apply sub_le_iff_le_add.2
  calc
    _ ≤ ∑ _j ∈ range D.m, (2 * D.f * D.a / p / D.m +
      #(D.aPlaces ∩ placesInducing Λ) * (D.a / D.x₁)) :=
      sum_le_sum fun j hj ↦ h_term j (mem_range.1 hj)
    _ = _ := by simp only [sum_const, card_range, nsmul_eq_mul, mul_add, mul_div_cancel₀ _ hm]

private lemma fullMarkLoss_le {p : ℕ} [Fact p.Prime] [PadicPlace p]
    (hp : D.IsSmallNonsplit p) (he : D.IsExceptional p) :
    D.fullMarkLoss p ≤ 17 * D.f * D.a / (p : ℝ) := by
  classical
  let Λ :=
    letI := D.cyclotomicPlaceOrder
    D.aPlaces.firstConjugateImage (inducedPlace (p := p))
  have h_full : D.IsFullMark Λ := D.fullMark_spec hp.1 he
  have hΛ := h_full.toIsMarked
  have h_psize : D.HasLogUpper p D.logX₁ :=
    D.hasLogUpper_of_le_of_nonneg hp.1.le p.cast_nonneg
  have h_m : (p : ℝ) / D.m ≤ D.f * D.a := D.le_of_hasLogBound
  have h_col : D.markedColengthLoss Λ ≤ 15 * D.f * D.a / p := calc
    _ ≤ (14 * D.f * D.a + (p : ℝ) / D.m) / p := hΛ.markedColengthLoss_le
    _ ≤ _ := by
      have h_coeff : (15 * D.f * D.a : ℝ) = 14 * D.f * D.a + D.f * D.a := by ring
      rw [h_coeff]
      gcongr
  have h_neighbor : max 0 (markedNeighborLoss (E := D.E) Λ
      (placesInducing Λ) D.aPlaces D.liftColumnCounts (fun j ↦ D.n (j + 1))
      D.m (D.ceilLogLifts p) (D.transferExponent p) (D.a / D.x₁)) ≤ 2 * D.f * D.a / p :=
    max_le (by positivity) (markedNeighborLoss_le D hΛ)
  calc
    D.fullMarkLoss p ≤ 2 * D.f * D.a / p + 15 * D.f * D.a / p := add_le_add h_neighbor h_col
    _ = 17 * D.f * D.a / p := by ring

/-! ## Standard data -/

/-- The diagram and marked neighbor losses bound the lift on the marked source module. -/
lemma markedGaugeLoss_le_exceptionalPrimeLoss {p : ℕ} [Fact p.Prime] [ι : PadicPlace p]
    (_hp : D.IsSmallNonsplit p) (he : D.IsExceptional p) :
    diagramComparisonLossSum P.d p D.m (fun j ↦ D.n (j + 1)) D.liftColumnCounts
      (fun e ↦ Equiv.mulLeft (D.placeOfInt (-p ^ e))) ∅ D.x₁ (D.x ^ 60)
      + max 0 (markedNeighborLoss (E := D.E) (D.fullMark (p := p))
      (placesInducing (D.fullMark (p := p))) D.aPlaces D.liftColumnCounts (fun j ↦ D.n (j + 1))
      D.m (D.ceilLogLifts p) (D.transferExponent p) (D.a / D.x₁)) ≤
      D.exceptionalPrimeLoss p := by
  have h_col : 0 ≤ D.markedColengthLoss (D.fullMark (p := p)) := by
    unfold markedColengthLoss
    positivity
  rw [D.exceptionalPrimeLoss_eq_of_inert he.1 ι, fullMarkLoss]
  exact add_le_add le_rfl (le_add_of_nonneg_right h_col)

/-- The allowed exceptional-prime loss also bounds the colength per source dimension. -/
lemma markedColengthLoss_le_exceptionalPrimeLoss {p : ℕ} [Fact p.Prime] [ι : PadicPlace p]
    (_hp : D.IsSmallNonsplit p) (he : D.IsExceptional p) :
    D.markedColengthLoss (D.fullMark (p := p)) ≤ D.exceptionalPrimeLoss p := by
  rw [D.exceptionalPrimeLoss_eq_of_inert he.1 ι]
  have h_diagram := diagramComparisonLossSum_nonneg P.d p D.m
    (fun j ↦ D.n (j + 1)) D.liftColumnCounts
    (fun e ↦ Equiv.mulLeft (D.placeOfInt (-p ^ e))) ∅ (x₁ := D.x₁) (ε := D.x ^ 60)
    (by positivity)
  exact (le_add_of_nonneg_left (le_max_left 0 _)).trans (le_add_of_nonneg_left h_diagram)

/-- The level term and the three small-prime sums together fit in the error budget. -/
lemma sum_allowedLoss_mul_log_le (U : Finset ℕ) :
    ∑ p ∈ U, D.allowedLoss p * log p ≤ D.errorUnit := by
  classical
  let diagram (p : ℕ) :=
    diagramComparisonLossSum P.d p D.m (fun j ↦ D.n (j + 1))
      D.liftColumnCounts
      (fun e ↦ Equiv.mulLeft (D.placeOfInt (-p ^ e))) ∅ D.x₁ (D.x ^ 60)
  let marked (p : ℕ) (hp : p ∈ D.smallNonsplitPrimes) : ℝ :=
    letI : Fact p.Prime := ⟨(mem_filter.1 hp).2.1⟩
    D.uniformFullMarkLoss p
  have h_diagram (p : ℕ) (hp : p ∈ D.smallNonsplitPrimes) : diagram p ≤ 5 * D.f * D.a / p := by
    let : Fact p.Prime := ⟨(mem_filter.1 hp).2.1⟩
    unfold diagram diagramComparisonLossSum
    refine Analysis.sum_range_le_of_le_div (HasLogBound.pos D : (0 : ℝ) < D.m).ne' ?_
    exact fun j hj ↦ (D.liftDiagramLoss_le (mem_range.1 hj)
      (mem_smallNonsplitPrimes_iff_isSmallNonsplit.1 hp) ∅).trans_eq (by ring)
  have h_level : D.N ∉ D.smallNonsplitPrimes := by
    simp [Parameters.chiK_eq_one_of_modEq_one (Parameters.modEq_one_of_q₂_sq (P := P) (s := D.towerExp) D.N_modEq_one_q₂_sq)]
  have h_budget_nonneg : 0 ≤ (2 * D.m * D.f * D.b * log D.N : ℝ) := by
    have : 0 ≤ D.b := (HasLogBound.pos D).le
    positivity
  have h_sum := New.sum_primeLossByKind_mul_log_le U D.smallNonsplitPrimes P.d D.m D.N
    D.IsExceptional D.o₀ D.aPlaces (fun p e ↦ D.placeOfInt (-p ^ e))
    D.x₁ D.a (5 * D.f * D.a) (17 * D.f * D.a) (2 * D.m * D.f * D.b * log D.N)
    D.levelPrimeLoss diagram marked ((by decide : 2 < 10000).trans_le D.ten_thousand_le_m)
    D.le_of_hasLogBound (by positivity) (by positivity) (by positivity) h_budget_nonneg h_level
    (fun p hp ↦
      let : Fact p.Prime := ⟨(mem_filter.1 hp).2.1⟩
      ⟨Fact.out, (mem_smallNonsplitPrimes_iff_isSmallNonsplit.1 hp).1.le⟩)
    (fun hc ↦
      let h := ThetaFunction.IsCollision.ne_and_odd_and_dvd_of_classOne P D.towerExp hc
      ⟨h.1, h.2.2⟩)
    (fun _ hi hmod ho hclog ↦ ⟨hi, hmod, ho, hclog⟩) h_diagram
    (fun p hp he ↦
      let : Fact p.Prime := ⟨(mem_filter.1 hp).2.1⟩
      by
        unfold marked uniformFullMarkLoss
        split_ifs with h
        · let : PadicPlace p := Classical.choice h
          exact D.fullMarkLoss_le (mem_smallNonsplitPrimes_iff_isSmallNonsplit.1 hp) he
        · positivity)
    D.levelPrimeLoss_mul_log_le
  have hf : Fintype.card D.Φ = D.f := rfl
  have h_coeff : (4 * (2 * D.f * D.a + 5 * D.f * D.a) + (2 * D.f * D.a + 5 * D.f * D.a) +
      (5 * D.f * D.a + 17 * D.f * D.a) : ℝ) = 57 * D.f * D.a := by ring
  dsimp only at h_sum
  rw [hf, h_coeff, log_exp] at h_sum
  exact h_sum.trans D.le_of_hasLogBound

end New.Data
