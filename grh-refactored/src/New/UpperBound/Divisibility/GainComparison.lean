module

public import New.NumberTheory.Places.PlaceClasses
public import New.YoungDiagram.Sizes.TruncatedDiagramCounts
public import New.UpperBound.Divisibility.DiagramComparison
public import New.NumberTheory.PrimeSums.NearPairs
public import New.NumberTheory.PrimeSums.PrimeLossBounds

/-!
# A lower bound for the divisibility bound by the gain

Fix a prime `p`. The divisibility bound of stage `j` at `p` measures the `p`-divisibility of a lift;
it depends on a set `S` (also written `ev`) of places whose long rows are removed.

This file defines it and bounds it from below by the gain at `p` when `p < x₁` is non-split. Apart
from an error term, only collisions lose; a collision is a pair `(τ, e)` with `e ∈ I_p` (`e` odd, or
`p = d`) such that `τ` and `(-p ^ e) τ` are `a`-places outside `ev`. In `lowColumnCount` and `lowBoxCount`
a column is a column of a diagram; they count the columns of height below `n_{j+1}` and different
from `1`, and the boxes in them.

## Main definitions and results

* `New.Data.divisibilityBound`: the divisibility bound at `p` of stage `j`, for a set `S` of places.
* `New.Data.le_divisibilityBound`: the lower bound for the divisibility bound by the gain at `p`.

Notions from other files:
* `New.Data.aPlaces`: The `a`-places: the infinite places of `E` whose class in `(ℤ/q₁)ˣ` is `1`
  modulo `q₀`.
* `New.Data.IsExceptional`, `New.Data.ceilLogLifts`: A condition on `p` alone: `(p/d) = -1`,
  `p ≢ ±1` modulo `m`, and the order `o₀` of `-p` modulo `q₀` is odd and at most `𝔯`, the least
  natural number with `m ≤ p^𝔯`.
* `New.Data.placeOfInt`: The infinite place of E named by the class of the integer ν modulo q₁ if ν
  is prime to q₁, and the identity place otherwise.
-/

@[expose] public section

noncomputable section

namespace New.Data

section DivisibilityBound

open Finset Real Nat

variable {P : Parameters} {D : Data P}

/-- The divisibility bound at `p` of stage `j`, for a set `ev` of places. Remove the columns of
height one at the places of `ev` from the diagrams `D.columnCount`, read at heights below
`n = D.n (j + 1)`. The bound is the predicted divisibility of what remains, plus the full gain
`γ_p = gammaPrime P.d p` for each removed box, less `directionJetFactorialLoss p f n B`. Here `B` is the
number of boxes before the removal. -/
noncomputable def divisibilityBound (p j : ℕ) (ev : Finset D.Φ) : ℝ :=
  predictedDivisibility P.d p (P.partner D.towerExp p) (eraseHeightOne D.columnCount ev)
    (D.n (j + 1)) +
    gammaPrime P.d p * (boxes D.columnCount (D.n (j + 1)) - boxes (eraseHeightOne D.columnCount ev)
      (D.n (j + 1))) -
    directionJetFactorialLoss p D.f (D.n (j + 1)) (boxes D.columnCount (D.n (j + 1)))

variable {p : ℕ} [q : Fact p.Prime]
variable {j : ℕ}

/-- Let `j < m`, the number of lifts, let `S` be a set of places, and let
`-τ = P.partner D.towerExp P.d 0 τ` be the product of `τ` with the place named by `-1`. Let
`L τ = a = D.a` at the a-places outside `S` and `L τ = 0` elsewhere. Let `c τ` count the columns
of height below `n_{j+1}` other than `1`, and let `l τ` count the boxes
in these columns. Then `min (L τ) (L (-τ) + c (-τ)) + c τ + min (l τ) (l (-τ))` is at most
`3 a / (d m)`, because `τ` and `-τ` are neither both a-places nor both b-places (class `-1`). -/
lemma min_longRow_add_lowColumns_add_min_lowBoxes_le (hj : j < D.m) (S : Finset D.Φ) (τ : D.Φ) :
    let τ' := P.partner D.towerExp P.d 0 τ
    let r := D.n (j + 1)
    let rows := heightOneColumns (eraseHeightOne D.columnCount S) r
    let columns := lowColumnCount D.columnCount r
    let boxes := lowBoxCount D.columnCount r
    min (rows τ : ℝ) (rows τ' + columns τ') + columns τ +
        min (boxes τ : ℝ) (boxes τ') ≤ 3 * (D.a / P.d / D.m) := by
  dsimp only
  set τ' : D.Φ := P.partner D.towerExp P.d 0 τ
  have h_class : P.placeClass ⟨towerDeg D.towerExp, rfl⟩ τ' ≠ P.placeClass
    ⟨towerDeg D.towerExp, rfl⟩ τ :=
    fun h_eq ↦ D.ne_d_of_placeClass_eq h_eq rfl
  set u : ℝ := D.a / P.d / D.m
  have h_columns (σ : D.Φ) : (lowColumnCount D.columnCount (D.n (j + 1)) σ : ℝ) ≤ u :=
    (lowColumns_le hj σ).trans D.le_of_hasLogBound
  have h_boxes (σ : D.Φ) (hσ : σ ∉ D.bPlaces) : (lowBoxCount D.columnCount (D.n (j + 1)) σ : ℝ) ≤ u :=
    (lowBoxes_le hj σ).trans (by simpa [cast_weight, hσ] using D.le_of_hasLogBound)
  have h_rows : min (heightOneColumns (eraseHeightOne D.columnCount S) (D.n (j + 1)) τ : ℝ)
      (heightOneColumns (eraseHeightOne D.columnCount S) (D.n (j + 1)) τ' +
        lowColumnCount D.columnCount (D.n (j + 1)) τ') ≤ u := by
    obtain h_not | h_not : τ ∉ D.aPlaces ∨ τ' ∉ D.aPlaces := by grind [aPlaces]
    · exact min_le_of_left_le (by simpa [heightOneColumns_eraseHeightOne, h_not] using by positivity)
    · exact min_le_of_right_le (by simpa [heightOneColumns_eraseHeightOne, h_not] using h_columns τ')
  have h_min : min (lowBoxCount D.columnCount (D.n (j + 1)) τ : ℝ)
      (lowBoxCount D.columnCount (D.n (j + 1)) τ') ≤ u := by
    obtain h_not | h_not : τ ∉ D.bPlaces ∨ τ' ∉ D.bPlaces := by grind [placeClass_of_mem_bPlaces]
    · exact min_le_of_left_le (h_boxes τ h_not)
    · exact min_le_of_right_le (h_boxes τ' h_not)
  linarith [h_columns τ]

/-- For `j < D.m` and a place `τ`, the number `γ_p = gammaPrime P.d p` times the number
of columns at `τ` of height below `n_{j+1}` and different from `1` is at most
`D.a / p / D.m`. -/
lemma gammaPrime_mul_lowColumns_le (hj : j < D.m) (τ : D.Φ) :
    gammaPrime P.d p * lowColumnCount D.columnCount (D.n (j + 1)) τ ≤ D.a / p / D.m := by
  have h_inv : (1 / (p - 1) : ℝ) ≤ 2 / p := by
    rw [div_le_div_iff₀] <;> linarith [show (2 : ℝ) ≤ p from mod_cast q.out.two_le]
  calc _ ≤ 2 / p * (D.weight τ + D.x ^ 60) := by
        grw [gammaPrime_le_one_div, h_inv, lowColumns_le hj τ]
    _ ≤ D.a / p / D.m := by
        rw [div_mul_eq_mul_div, div_right_comm]
        exact div_le_div_of_nonneg_right D.le_of_hasLogBound p.cast_nonneg

private lemma diagramWeightBounds_of_data (hj : j < D.m) :
    DiagramWeightBounds D.columnCount D.weight D.aPlaces (D.n (j + 1)) D.k D.a D.x₁ (D.x ^ 60) := by
  refine ⟨?_, fun τ ↦ ⟨(D.weight_mem_Icc τ).1, D.le_of_hasLogBound⟩, lowColumns_le hj,
    fun τ ↦ ⟨mul_weight_le_lowBoxes j τ, lowBoxes_le hj τ⟩⟩
  intro τ
  have h_one : 1 < D.n (j + 1) := by grind [n]
  simp [heightOneColumns, columnCount, h_one]

private lemma diagramComparisonLoss_le_loss_div (hj : j < D.m)
    (hp : D.IsSmallNonsplit p) (S : Finset D.Φ) :
    let pr (e : ℕ) : Equiv.Perm D.Φ := Equiv.mulLeft (D.placeOfInt (-p ^ e))
    diagramComparisonLoss P.d p (D.n (j + 1)) D.columnCount pr S D.x₁ (D.x ^ 60) ≤
      D.loss p / D.m := by
  classical
  let pr (e : ℕ) : Equiv.Perm D.Φ := Equiv.mulLeft (D.placeOfInt (-p ^ e))
  have := D.hasLogUpper_of_le (D.n_mono hj)
  have hp_size : D.HasLogUpper p D.logX₁ := D.hasLogUpper_of_le_of_nonneg hp.1.le p.cast_nonneg
  set u : ℝ := D.a / p / D.m with hu
  have hv_le : piPrimeValuation P.d p ≤ 1 := piPrimeValuation_le_one P.d p
  have h_err : piPrimeValuation P.d p * (clog p ⌈D.x₁⌉₊ * (2 * D.x ^ 60)) ≤ u := by
    grw [hv_le, one_mul, clog_le_of_le_pow (Nat.lt_pow_self q.out.one_lt).le,
      Nat.ceil_lt_add_one (HasLogBound.pos D).le]
    exact D.le_of_hasLogBound
  have h_count : D.n (j + 1) ^ 3 * (1 + logb p (max (boxes D.columnCount (D.n (j + 1))) 1 : ℕ)) ≤
    u := by
    grw [one_add_logb_boxes_le hj]
    exact D.le_of_hasLogBound
  have h_jetError : directionJetFactorialLoss p D.f (D.n (j + 1))
      (boxes D.columnCount (D.n (j + 1))) ≤ D.f * u := by
    refine (directionJetFactorialLoss_le ..).trans ?_
    calc
      _ = D.f * (D.n (j + 1) ^ 3 * (1 + logb p (max (boxes D.columnCount (D.n (j + 1))) 1 : ℕ))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h_count (D.f.cast_nonneg (α := ℝ))
  have h_col : gammaPrime P.d p * ∑ τ : D.Φ, (lowColumnCount D.columnCount (D.n (j + 1)) τ : ℝ) ≤
    D.f * u := by
    rw [Finset.mul_sum]
    simpa [f, Core.numInfPlaces] using sum_le_sum (s := univ)
      fun τ _ ↦ gammaPrime_mul_lowColumns_le (p := p) hj τ
  have h_ramified :
      (if p = P.d then 1 / 2 * ∑ τ : D.Φ,
        columnBoxOverlapBound p D.columnCount (D.n (j + 1)) S τ (pr 0 τ) 0 else 0) ≤
      D.f * (2 * u) := by
    split_ifs with h_ram
    · subst p
      have h_terms : (∑ τ : D.Φ, columnBoxOverlapBound P.d D.columnCount (D.n (j + 1)) S τ
          (pr 0 τ) 0) ≤ D.f * (3 * u) := by
        calc
          _ ≤ ∑ _τ : D.Φ, 3 * u := by
            refine sum_le_sum fun τ _ ↦ ?_
            simpa [columnBoxOverlapBound, pr, Parameters.partner, add_comm] using
              min_longRow_add_lowColumns_add_min_lowBoxes_le hj S τ
          _ = _ := by simp [f, Core.numInfPlaces]
      have h_nonneg : 0 ≤ (D.f : ℝ) * u := by positivity
      linarith
    · positivity
  have hf : Fintype.card D.Φ = D.f := rfl
  have h_exact : diagramComparisonLoss P.d p (D.n (j + 1)) D.columnCount pr S D.x₁ (D.x ^ 60) ≤
      D.f * (5 * u) := by
    unfold diagramComparisonLoss
    rw [hf]
    linarith [mul_le_mul_of_nonneg_left h_err (Nat.cast_nonneg (α := ℝ) D.f)]
  have h_losses : D.f * (5 * u) ≤ D.loss p / D.m := by
    calc D.f * (5 * u) ≤ D.f * D.logB ^ 2 * (D.a / p) / D.m := by
          grw [mul_div_assoc, mul_assoc, ← hu, (D.le_of_hasLogBound : 5 ≤ D.logB ^ 2)]
      _ ≤ D.loss p / D.m := div_le_div_of_nonneg_right (D.le_loss p) (HasLogBound.pos D).le
  exact h_exact.trans h_losses

/-- **Only collisions lose.** Let the prime `p` be below the cut-off `x₁` and non-split in
`K = ℚ(√-d)`, let `j < m`, the number of lifts, and let `S` be any set of infinite places of `E`.
The bound `divisibilityBound p j S` is the predicted divisibility at `p` of the diagrams
`D.columnCount`, read below height `n_{j+1}` and with the columns of height one at `S` removed, plus
`γ_p` for each removed box, less a logarithmic term. It is at least
`gain p / m = ∑_τ s_p(a, τ) + k ∑_σ s_p(w(σ), σ)` (with `τ` an a-place, that is, of class `1` modulo
`q₀`, `σ` any place, `s_p = localPrimeSum p` and `w = D.weight`), less `collisionSum p S`, the sum
of `a / p ^ e` over the pairs `(τ, e)` with `e ∈ I_p` and both `τ` and `(-p ^ e) τ` a-places outside
`S`, plus `v(π_p) a / x₁` for each a-place in `S`, less `f a (log b)² / (m p)`. Here
`v(π_p) = piPrimeValuation P.d p`, `a = x b` is the length of a long row, `log b = D.logB`, and `f`
is the number of infinite places of `E`. -/
lemma le_divisibilityBound (hj : j < D.m) (hp : D.IsSmallNonsplit p) (S : Finset D.Φ) :
    D.gain p / D.m - D.collisionSum p S +
        piPrimeValuation P.d p * #(D.aPlaces ∩ S) * (D.a / D.x₁) -
        D.loss p / D.m ≤
      D.divisibilityBound p j S := by
  classical
  let pr (e : ℕ) : Equiv.Perm D.Φ := Equiv.mulLeft (D.placeOfInt (-p ^ e))
  have h_general := le_divisibilityBound_for_diagrams P.d p (D.n (j + 1)) D.k D.a
    D.columnCount D.weight pr D.aPlaces S D.x₁ (D.x ^ 60) hp.1 hp.2 (by positivity) (diagramWeightBounds_of_data hj)
  have h_weight (y : ℝ) (τ : D.Φ) :
      weightPrimeSum P.d p pr D.weight y τ = D.localPrimeSum p y τ := rfl
  have h_collision : rowCollisionSum P.d p D.a pr D.aPlaces S = D.collisionSum p S := by
    unfold rowCollisionSum collisionSum
    refine sum_congr rfl fun τ _ ↦ tsum_congr fun e ↦ ?_
    have h_iff : (e ∈ positivePartnerExponents P.d p ∧ τ ∈ D.aPlaces \ S ∧ pr e τ ∈ D.aPlaces \ S) ↔
        D.IsCollision p S τ e := Iff.rfl
    exact ite_congr (propext h_iff) (fun _ ↦ rfl) (fun _ ↦ rfl)
  have h_bound : diagramDivisibilityAt P.d p (fun e τ ↦ pr e τ) D.columnCount (D.n (j + 1)) S =
      D.divisibilityBound p j S := by
    have h_pr : (fun e τ ↦ pr e τ) = P.partner D.towerExp p := rfl
    unfold diagramDivisibilityAt divisibilityBound
    rw [h_pr, show Fintype.card D.Φ = D.f from rfl]
  simp only [h_weight, h_collision, h_bound] at h_general
  rw [gain, mul_div_cancel_left₀ _ (HasLogBound.pos D).ne']
  unfold localPrimeSumTotal
  exact (sub_le_sub_left (diagramComparisonLoss_le_loss_div hj hp S) _).trans h_general

end DivisibilityBound

end New.Data

end
