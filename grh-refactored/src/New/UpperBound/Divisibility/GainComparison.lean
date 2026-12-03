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

This file defines it and bounds it from below by the gain at `p` when `p < x₁` is non-split. Apart
from an error term, only collisions lose; a collision is a pair `(τ, e)` with `e ∈ I_p` (`e` odd, or
`p = d`) such that `τ` and `(-p ^ e) τ` are `a`-places outside `ev`. In `lowColumnCount` and `lowBoxCount`
a column is a column of a diagram; they count the columns of height below `n_{j+1}` and different
from `1`, and the boxes in them.

## Main definitions and results

* `New.Data.divisibilityBound`: the divisibility bound at `p` of stage `j`, for a set `S` of places.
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

/-- The diagram comparison loss of lift `j` at `p`, when height-one columns at `S` are erased.
In particular, at `p = d` the comparison includes the overlap at exponent zero. -/
def liftDiagramLoss (p j : ℕ) (S : Finset D.Φ) : ℝ :=
  diagramComparisonLoss P.d p (D.n (j + 1)) D.columnCount
    (fun e ↦ Equiv.mulLeft (D.placeOfInt (-p ^ e))) S D.x₁ (D.x ^ 60)

/-- The sum of the diagram comparison losses of all lifts on the full source diagrams. -/
def chainDiagramLoss (p : ℕ) : ℝ :=
  ∑ j ∈ range D.m, D.liftDiagramLoss p j ∅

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
`D.a / p / D.m`. The coefficient bound uses `γ_p ≤ 1 / (p - 1) ≤ 2 / p`. -/
lemma gammaPrime_mul_lowColumns_le (hj : j < D.m) (τ : D.Φ) :
    gammaPrime P.d p * lowColumnCount D.columnCount (D.n (j + 1)) τ ≤ D.a / p / D.m := by
  have hp_two : (2 : ℝ) ≤ p := mod_cast q.out.two_le
  have hp_one : (1 : ℝ) < p := one_lt_two.trans_le hp_two
  have h_inv : (1 / (p - 1) : ℝ) ≤ 2 / p :=
    (div_le_div_iff₀ (sub_pos.2 hp_one) (zero_lt_one.trans hp_one)).2 (by linarith)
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

/-- The diagram comparison of one lift at a small nonsplit prime costs at most `5 f a / (p m)`. -/
lemma liftDiagramLoss_le (hj : j < D.m) (hp : D.IsSmallNonsplit p) (S : Finset D.Φ) :
    D.liftDiagramLoss p j S ≤ D.f * (5 * (D.a / p / D.m)) := by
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
  unfold liftDiagramLoss diagramComparisonLoss
  change piPrimeValuation P.d p * Fintype.card D.Φ * _ * _ + _ +
    (if p = P.d then 1 / 2 * ∑ τ : D.Φ,
      columnBoxOverlapBound p D.columnCount (D.n (j + 1)) S τ (pr 0 τ) 0 else 0) + _ ≤ _
  rw [hf]
  linarith [mul_le_mul_of_nonneg_left h_err (Nat.cast_nonneg (α := ℝ) D.f)]

/-- Summing the diagram comparison bounds costs at most `5 f a / p`. -/
lemma chainDiagramLoss_le (hp : D.IsSmallNonsplit p) :
    D.chainDiagramLoss p ≤ 5 * D.f * D.a / p := by
  calc
    _ ≤ ∑ _j ∈ range D.m, (D.f : ℝ) * (5 * (D.a / p / D.m)) :=
      sum_le_sum fun j hj ↦ D.liftDiagramLoss_le (mem_range.1 hj) hp ∅
    _ = _ := by
      simp only [sum_const, card_range, nsmul_eq_mul]
      have hm : (D.m : ℝ) ≠ 0 := (HasLogBound.pos D).ne'
      field_simp

/-- Each diagram comparison term is nonnegative at a prime. -/
lemma chainDiagramLoss_nonneg (p : ℕ) [Fact p.Prime] : 0 ≤ D.chainDiagramLoss p := by
  unfold chainDiagramLoss liftDiagramLoss diagramComparisonLoss
  have h_pi : 0 ≤ piPrimeValuation P.d p := by
    unfold piPrimeValuation
    split <;> norm_num
  refine sum_nonneg fun j _ ↦ ?_
  have h_overlap : 0 ≤ if p = P.d then 1 / 2 * ∑ τ : D.Φ,
      columnBoxOverlapBound p D.columnCount (D.n (j + 1)) ∅ τ
        (Equiv.mulLeft (D.placeOfInt (-p ^ 0)) τ) 0 else 0 := by
    split
    · refine mul_nonneg (by norm_num) (sum_nonneg fun τ _ ↦ ?_)
      unfold columnBoxOverlapBound
      positivity
    · exact le_rfl
  have h_gamma := gammaPrime_nonneg P.d p
  unfold directionJetFactorialLoss
  positivity

/-- The lower bound for one lift at a small nonsplit prime subtracts the collision sum and
the diagram comparison loss. The restored gain counts the a-places whose rows were erased. -/
lemma le_divisibilityBound_sub_liftDiagramLoss (hj : j < D.m) (hp : D.IsSmallNonsplit p) (S : Finset D.Φ) :
    D.gain p / D.m - D.collisionSum p S +
        piPrimeValuation P.d p * #(D.aPlaces ∩ S) * (D.a / D.x₁) -
        D.liftDiagramLoss p j S ≤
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
      D.divisibilityBound p j S := rfl
  simp only [h_weight, h_collision, h_bound] at h_general
  rw [gain, mul_div_cancel_left₀ _ (HasLogBound.pos D).ne']
  unfold localPrimeSumTotal
  exact h_general

end DivisibilityBound

end New.Data

end
