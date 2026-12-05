module

public import New.NumberTheory.Marked.ExceptionalPrimeBounds
public import New.AutomorphicForm.SourceForms.HeckeEdgeCoordinates

/-!
# The colength loss attached to a marked Frobenius cycle

The places inducing a marked prime correspond to the even letters of a Frobenius cycle.
The two inverse-power terms in its elementary divisor estimate then give a bound in
terms of the degree at those letters and the number of lifts.

## Relation to the literature

An integrally scaled Hecke operator above p, acting on forms at a-places linked in a circle by
Frobenius and conjugation, has elementary divisors of small mean exponent outside a small share. So
using it once per theta lift, to keep divisibility when the partner of an a-place is an a-place,
costs little colength. Slopes of T_p of at most about k/(p+1) for GL(2) over Q and regular p, and
integral scalings of Hecke operators, are known. Related work: Arsovski, Limiting measures of
supersingularities, 2019; Liu–Truong–Xiao–Zhao, Slopes of modular forms and geometry of eigencurves,
2023; Fakhruddin–Pilloni, Hecke operators and the coherent cohomology of Shimura varieties, 2021.
-/

open Analysis

@[expose] public section

namespace HeckeColength.FrobeniusCycle

open Finset Real

/-- The places above the marked prime are counted by the even letters of its orbit. -/
lemma card_filter_place_eq_card_isEven
    {N : ℕ} [NeZero N] {W R J B : Type} [CommRing W] [IsLocalRing W] [CommRing R]
    [DecidableEq J] [DecidableEq B] [Star B] (T : FrobeniusCycle N W R)
    (S : Finset J) (place : J → B) (v : B) (s : ZMod N → J)
    (h_inj : Function.Injective s)
    (h_range : ∀ x, x ∈ Set.range s ↔ x ∈ S ∧ (place x = v ∨ place x = star v))
    (h_even : ∀ i, T.isEven i = decide (place (s i) = v)) :
    #{x ∈ S | place x = v} = #{i : ZMod N | T.isEven i} := by
  have h_image : {x ∈ S | place x = v} = image s {i : ZMod N | T.isEven i} := by
    ext x
    simp only [mem_filter, mem_image, mem_univ, true_and, h_even, decide_eq_true_eq]
    constructor
    · rintro ⟨hx, h_place⟩
      obtain ⟨i, rfl⟩ : x ∈ Set.range s := (h_range x).2 ⟨hx, .inl h_place⟩
      exact ⟨i, h_place, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨((h_range (s i)).1 ⟨i, rfl⟩).1, hi⟩
  rw [h_image, card_image_of_injective _ h_inj]

/-- The divisor constant of the Frobenius cycle is bounded using the half of its letters
above the marked prime. This is the numerical bound for
`New.Data.IsMarked.isOntoUpToColength_scaledHeckeOperator`. -/
lemma three_mul_divisorConstant_le
    {N : ℕ} [NeZero N] {W R : Type} [CommRing W] [IsLocalRing W] [CommRing R]
    (T : FrobeniusCycle N W R) {m k degree : ℕ}
    (hm : (0 : ℝ) < m) (hk : (0 : ℝ) < k)
    (h_rank : (T.p.clog m ^ 2 * m : ℝ) ≤ k)
    (he_pos : 0 < T.frobExp) (he : T.frobExp ≤ T.p.clog m) :
    3 * divisorConstant N T.P k degree (T.p.clog m) ≤
      12 * (degree * #{i : ZMod N | T.isEven i} : ℕ) / (m * T.p) := by
  let : Fact T.p.Prime := ⟨T.prime⟩
  simpa only [divisorConstant, FrobeniusCycle.P] using
    Analysis.three_mul_card_mul_inverse_powers_le (p := T.p) (m := m) (k := k) (degree := degree)
      hm hk h_rank he_pos he T.card_isEven_add_self

end HeckeColength.FrobeniusCycle

end
