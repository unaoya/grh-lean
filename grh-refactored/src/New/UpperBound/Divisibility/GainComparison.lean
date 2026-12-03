module

public import NumberTheory.CyclotomicTower.NumberTheory.Places.PlaceClasses
public import New.YoungDiagram.Sizes.TruncatedDiagramCounts
public import New.UpperBound.Divisibility.DiagramComparison
public import New.NumberTheory.PrimeSums.NearPairs
public import New.NumberTheory.PrimeSums.PrimeLossBounds

/-!
# A lower bound for the divisibility bound by the gain

Fix a prime `p`. The divisibility bound of stage `j` at `p` measures the `p`-divisibility of a lift;
it depends on a set `S` (also written `ev`) of places whose long rows are removed.

This file bounds it from below by the gain at `p` when `p < x₁` is non-split. Apart
from an error term, only collisions lose; a collision is a pair `(τ, e)` with `e ∈ I_p` (`e` odd, or
`p = d`) such that `τ` and `(-p ^ e) τ` are `a`-places outside `ev`. In `lowColumnCount` and `lowBoxCount`
a column is a column of a diagram; they count the columns of height below `n_{j+1}` and different
from `1`, and the boxes in them.

## Main definitions and results

* `New.diagramDivisibilityAt`: the divisibility bound at `p` of stage `j`, for a set `S` of places.
* `New.Data.le_divisibilityBound_sub_liftDiagramLoss`: the lower bound for one lift at `p`.

Notions from other files:
* `New.Data.aPlaces`: The `a`-places: the infinite places of `E` whose class in `(ℤ/q₁)ˣ` is `1`
  modulo `q₀`.
* `New.Data.IsExceptional`, `New.Data.ceilLogLifts`: A condition on `p` alone: `(p/d) = -1`,
  `p ≢ ±1` modulo `m`, and the order `o₀` of `-p` modulo `q₀` is odd and at most `𝔯`, the least
  natural number with `m ≤ p^𝔯`.
* `New.Data.placeOfInt`: The infinite place of E named by the class of the integer ν modulo q₁ if ν
  is prime to q₁, and the identity place otherwise.
-/

open New Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule ThetaFunction UnitaryGroups Weil

@[expose] public section

noncomputable section

namespace New.Data

section DivisibilityBound

open Finset Real Nat

variable {P : Parameters} {D : Data P}

variable {p : ℕ} [q : Fact p.Prime]
variable {j : ℕ}

/-- The diagram comparison of one lift at a small nonsplit prime costs at most `5 f a / (p m)`. -/
lemma liftDiagramLoss_le (hj : j < D.m) (hp : D.IsSmallNonsplit p) (S : Finset D.Φ) :
    (diagramComparisonLoss P.d p (D.n (j + 1)) D.columnCount (fun e ↦ Equiv.mulLeft (D.placeOfInt (-p ^ e))) S D.x₁ (D.x ^ 60)) ≤ D.f * (5 * (D.a / p / D.m)) := by
  classical
  let pr (e : ℕ) : Equiv.Perm D.Φ := Equiv.mulLeft (D.placeOfInt (-p ^ e))
  have := D.hasLogUpper_of_le (D.n_mono hj)
  have h_columns_at_d (τ : D.Φ) :
      (lowColumnCount D.columnCount (D.n (j + 1)) τ : ℝ) ≤ D.a / P.d / D.m :=
    (lowColumns_le hj τ).trans D.le_of_hasLogBound
  have h_boxes_at_d (τ : D.Φ) (hτ : τ ∉ D.bPlaces) :
      (lowBoxCount D.columnCount (D.n (j + 1)) τ : ℝ) ≤ D.a / P.d / D.m :=
    (lowBoxes_le hj τ).trans (by simpa [cast_weight, hτ] using D.le_of_hasLogBound)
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
    have hp_two : (2 : ℝ) ≤ p := mod_cast q.out.two_le
    have hp_one : (1 : ℝ) < p := one_lt_two.trans_le hp_two
    have h_inv : (1 / (p - 1) : ℝ) ≤ 2 / p :=
      (div_le_div_iff₀ (sub_pos.2 hp_one) (zero_lt_one.trans hp_one)).2 (by linarith)
    have h_column (τ : D.Φ) :
        gammaPrime P.d p * lowColumnCount D.columnCount (D.n (j + 1)) τ ≤ u := calc
      _ ≤ 2 / p * (D.weight τ + D.x ^ 60) := by
        grw [gammaPrime_le_one_div, h_inv, lowColumns_le hj τ]
      _ ≤ u := by
        rw [hu, div_mul_eq_mul_div, div_right_comm]
        exact div_le_div_of_nonneg_right D.le_of_hasLogBound p.cast_nonneg
    rw [Finset.mul_sum]
    simpa [f, Core.numInfPlaces] using sum_le_sum (s := univ) fun τ _ ↦ h_column τ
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
            let τ' := P.partner D.towerExp P.d 0 τ
            have h_class : P.placeClass ⟨towerDeg D.towerExp, rfl⟩ τ' ≠ P.placeClass
                ⟨towerDeg D.towerExp, rfl⟩ τ :=
              fun h_eq ↦ P.ne_d_of_placeClass_eq D.towerExp h_eq rfl
            have h_row :
                (heightOneColumns (eraseHeightOne D.columnCount S) (D.n (j + 1)) τ : ℝ) = 0 ∨
                (heightOneColumns (eraseHeightOne D.columnCount S) (D.n (j + 1)) τ' : ℝ) = 0 := by
              obtain h | h : τ ∉ D.aPlaces ∨ τ' ∉ D.aPlaces := by grind [aPlaces]
              · exact .inl (by simp [heightOneColumns_eraseHeightOne, h])
              · exact .inr (by simp [heightOneColumns_eraseHeightOne, h])
            have h_box : τ ∉ D.bPlaces ∨ τ' ∉ D.bPlaces := by
              grind [placeClass_of_mem_bPlaces]
            exact columnBoxOverlapBound_zero_le P.d D.columnCount (D.n (j + 1)) S τ τ'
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
      columnBoxOverlapBound p D.columnCount (D.n (j + 1)) S τ (pr 0 τ) 0 else 0) + _ ≤ _
  rw [hf]
  linarith [mul_le_mul_of_nonneg_left h_err (Nat.cast_nonneg (α := ℝ) D.f)]

/-- The lower bound for one lift at a small nonsplit prime subtracts the collision sum and
the diagram comparison loss. The restored gain counts the a-places whose rows were erased. -/
lemma le_divisibilityBound_sub_liftDiagramLoss (hj : j < D.m) (hp : D.IsSmallNonsplit p) (S : Finset D.Φ) :
    D.gain p / D.m - D.collisionSum p S +
        piPrimeValuation P.d p * #(D.aPlaces ∩ S) * (D.a / D.x₁) -
        (diagramComparisonLoss P.d p (D.n (j + 1)) D.columnCount (fun e ↦ Equiv.mulLeft (D.placeOfInt (-p ^ e))) S D.x₁ (D.x ^ 60)) ≤
      diagramDivisibilityAt P.d p (P.partner D.towerExp p) D.columnCount (D.n (j + 1)) S := by
  classical
  let pr (e : ℕ) : Equiv.Perm D.Φ := Equiv.mulLeft (D.placeOfInt (-p ^ e))
  have h_diagram : DiagramWeightBounds D.columnCount D.weight D.aPlaces
      (D.n (j + 1)) D.k D.a D.x₁ (D.x ^ 60) := by
    refine ⟨?_, fun τ ↦ ⟨(D.weight_mem_Icc τ).1, D.le_of_hasLogBound⟩, lowColumns_le hj,
      fun τ ↦ ⟨mul_weight_le_lowBoxes j τ, lowBoxes_le hj τ⟩⟩
    intro τ
    have h_rank : 1 < D.n (j + 1) := by grind [n]
    simp [heightOneColumns, columnCount, h_rank]
  have h_general := le_divisibilityBound_for_diagrams P.d p (D.n (j + 1)) D.k D.a
    D.columnCount D.weight pr D.aPlaces S D.x₁ (D.x ^ 60) hp.1 hp.2 (by positivity) h_diagram
  have h_weight (y : ℝ) (τ : D.Φ) :
      weightPrimeSum P.d p pr D.weight y τ = D.localPrimeSum p y τ := rfl
  have h_collision : rowCollisionSum P.d p D.a pr D.aPlaces S = D.collisionSum p S := by
    unfold rowCollisionSum collisionSum
    refine sum_congr rfl fun τ _ ↦ tsum_congr fun e ↦ ?_
    have h_iff : (e ∈ positivePartnerExponents P.d p ∧ τ ∈ D.aPlaces \ S ∧ pr e τ ∈ D.aPlaces \ S) ↔
        D.IsCollision p S τ e := Iff.rfl
    exact ite_congr (propext h_iff) (fun _ ↦ rfl) (fun _ ↦ rfl)
  simp only [h_weight, h_collision] at h_general
  rw [gain, mul_div_cancel_left₀ _ (HasLogBound.pos D).ne']
  unfold localPrimeSumTotal
  exact h_general

end DivisibilityBound

end New.Data

end
