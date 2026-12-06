module

public import KeyTheorems.GoodTwists.LocalLoss.Basic

/-!
# Weights of main summands

## Relation to the literature

Source: new. Conditions on the Hodge–Tate jumps of the main summands, defined for this proof.
-/

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction UnitaryGroups Weil

@[expose] public section


open Rows

open GoodTwists

noncomputable section

namespace GoodTwists.Selmer
open CyclotomicTower.Selmer MatrixAlgebra.Selmer NumberFields.Selmer Selmer

section MainSummandWeights

variable {E : Type*} [Field E] [PlaceEmbedding E]

/-- Each jump is low or lies in the high window at the specified lift index. -/
def mainSummandFitsWeight (t m gap : ℕ) (weight : ℕ → NumberField.InfinitePlace E → ℕ)
    (J : (E →+* ℂ) → Multiset ℤ) (j : ℕ) : Prop :=
  ∀ σ : E →+* ℂ, ∀ u ∈ J σ,
    gap ≤ 4 * u.natAbs ∧ u.natAbs ≤ 2 * m * gap ∨
    |cmSign σ * u + weight j (NumberField.InfinitePlace.mk σ)| ≤ t

/-- The conditions on the jumps `J σ` at each embedding `σ` of a main summand of rank `r`
with a character string of length `t`. Each jump is low or close to the signed lift weight.
The small jumps at one embedding and the negative jumps over each infinite place have separate
count bounds. -/
structure IsMainSummandWeights (maxRank maxString liftCount bottomRank halfGap : ℕ)
    (weight : ℕ → NumberField.InfinitePlace E → ℕ) (r t : ℕ)
    (J : (E →+* ℂ) → Multiset ℤ) where
  /-- The rank is positive and at most the ambient rank. -/
  rank_mem : r ∈ Set.Icc 1 maxRank
  /-- The length of the string is at most the longest permitted length. -/
  t_le : t ≤ maxString
  /-- For some `j ≤ liftCount`, each jump at `σ` is low, between `Δ / 4` and `2 liftCount Δ` in
  absolute value with `Δ = 2 halfGap`, or within `maxString` of `-cmSign σ * weight j`. -/
  exists_weightIndex : ∃ j ≤ liftCount, mainSummandFitsWeight maxString liftCount (2 * halfGap) weight J j
  /-- The count of jumps of absolute value at most `2 halfGap²` times `bottomRank` is at most
  `r * liftCount` at each embedding. -/
  card_small_le (σ : E →+* ℂ) :
    (J σ).countP (·.natAbs ≤ 2 * halfGap ^ 2) * bottomRank ≤ r * liftCount
  /-- At most `r` jumps at `σ` and `σ̄` together are negative. -/
  card_neg_le (σ : E →+* ℂ) : (J σ).countP (· < 0) + (J (star σ)).countP (· < 0) ≤ r

end MainSummandWeights

/-- An integer within `t` of the signed weight `-cmSign σ * w` has absolute value greater
than every `B` with `B + t < w`. -/
lemma lt_natAbs_of_abs_add_liftWeight_le {E : Type*} [Field E] [PlaceEmbedding E]
    {B t w : ℕ} {σ : E →+* ℂ} {u : ℤ} (hB : B + t < w)
    (h_near : |cmSign σ * u + w| ≤ t) : B < u.natAbs := by
  rw [abs_le] at h_near
  obtain hσ | hσ := Int.units_eq_one_or (cmSign σ) <;>
    simp only [hσ, Units.val_neg, Units.val_one] at h_near <;> omega

open NumberField in
/-- The sign `cmSign` of a complex embedding (`1` on the CM type, `-1` off it) changes under complex
conjugation. -/
@[simp]
lemma cmSign_star {E : Type*} [Field E] [PlaceEmbedding E] [IsTotallyComplex E] (σ : E →+* ℂ) :
    cmSign (star σ) = -cmSign σ := by
  have hσ : star σ ≠ σ := Variety.conjugate_ne_self σ
  grind [cmSign, neg_neg, Φ_mk_eq_or_star_eq, InfinitePlace.mk_eq_iff]

end GoodTwists.Selmer

end
