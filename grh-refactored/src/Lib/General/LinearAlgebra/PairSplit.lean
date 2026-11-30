module

public import Lib.General.LinearAlgebra.ValuationPairBasics

/-! # Pair splitting with explicit coefficients -/

@[expose] public section

namespace New

open Submodule

variable {A : Type*} [CommRing A] (R : Subring A)

/-- An idempotent switch and the two coefficients relative to the switched generator.
Rewritten from `New.IsValuationPair`. -/
structure PairStep (a b : A) where
  /-- The idempotent that selects the second input on its component. -/
  e : R
  /-- The coefficient of the first input. -/
  x : R
  /-- The coefficient of the second input. -/
  z : R
  /-- The switch squares to itself. -/
  idem : e * e = e
  /-- The first input is the switched generator times its coefficient. -/
  left_eq : a = (a - (e : A) * (a - b)) * (x : A)
  /-- The second input is the switched generator times its coefficient. -/
  right_eq : b = (a - (e : A) * (a - b)) * (z : A)

/-- A reusable function giving the data for each pair of inputs.
Rewritten from `New.IsValuationPair`. -/
abbrev ValuationPairOps := (a b : A) → PairStep R a b

namespace ValuationPairOps

variable {R}

/-- Forget the coefficients and retain the existing span condition.
Rewritten from `New.IsValuationPair`. -/
lemma isValuationPair (split : ValuationPairOps R) : IsValuationPair R := by
  intro a b
  let s := split a b
  exact ⟨s.e, congrArg Subtype.val s.idem, sup_le
    ((span_singleton_le_iff_mem _ _).2 (mem_span_singleton.2 ⟨s.x, by
      simpa [Subring.smul_def, mul_comm] using s.left_eq.symm⟩))
    ((span_singleton_le_iff_mem _ _).2 (mem_span_singleton.2 ⟨s.z, by
      simpa [Subring.smul_def, mul_comm] using s.right_eq.symm⟩))⟩

/-- Restrict the ambient ring to the coefficient ring.
Rewritten from `New.IsValuationPair.top`. -/
def top (split : ValuationPairOps R) : ValuationPairOps (⊤ : Subring R) :=
  fun a b ↦
    let s := split a.val b.val
    ⟨⟨s.e, trivial⟩, ⟨s.x, trivial⟩, ⟨s.z, trivial⟩, Subtype.ext s.idem,
      Subtype.ext s.left_eq, Subtype.ext s.right_eq⟩

open scoped Classical in
/-- Split in a valuation domain using exact division and a divisibility comparison.
Rewritten from `New.isValuationPair_top`. -/
noncomputable def ofValuationRing [IsDomain A] [ValuationRing A] (quot : A → A → A)
    (exactQuot : ∀ a b : A, b ∣ a → b * quot a b = a) : ValuationPairOps (⊤ : Subring A) :=
  fun a b ↦
    if h : a ∣ b then
      ⟨0, 1, ⟨quot b a, trivial⟩, by simp, by simp, by simpa using (exactQuot b a h).symm⟩
    else
      ⟨1, ⟨quot a b, trivial⟩, 1, by simp,
        by simpa using (exactQuot a b ((ValuationRing.dvd_total a b).resolve_left h)).symm, by simp⟩

/-- Transport the split along a ring homomorphism with a supplied section. The section only
supplies preimages of the two inputs, so it need not preserve ring operations.
Rewritten from `New.Modulus.isValuationPair_residueRing`. -/
def mapToTop {B : Type*} [CommRing B] (split : ValuationPairOps R) (f : A →+* B) (lift : B → A)
    (hlift : Function.RightInverse lift f) : ValuationPairOps (⊤ : Subring B) :=
  fun a b ↦
    let s := split (lift a) (lift b)
    ⟨⟨f s.e, trivial⟩, ⟨f s.x, trivial⟩, ⟨f s.z, trivial⟩,
      Subtype.ext (by simpa using congrArg f (congrArg Subtype.val s.idem)),
      by simpa [hlift a, hlift b] using congrArg f s.left_eq,
      by simpa [hlift a, hlift b] using congrArg f s.right_eq⟩

/-- The equations tested by a finite search for the switch and both coefficients. -/
def validTriple (a b : A) (t : A × A × A) : Prop :=
  t.1 * t.1 = t.1 ∧ a = (a - t.1 * (a - b)) * t.2.1 ∧ b = (a - t.1 * (a - b)) * t.2.2

/-- Test a proposed split with the supplied equality decision procedure. -/
def checkTriple [DecidableEq A] (a b : A) (t : A × A × A) : Bool :=
  decide (t.1 * t.1 = t.1 ∧ a = (a - t.1 * (a - b)) * t.2.1 ∧ b = (a - t.1 * (a - b)) * t.2.2)

/-- A successful test certifies the three equations. -/
lemma checkTriple_spec [DecidableEq A] {a b : A} {t : A × A × A}
    (h : checkTriple a b t) : validTriple a b t := by
  unfold checkTriple at h
  unfold validTriple
  exact of_decide_eq_true h

/-- Search an explicitly ordered list of triples when the search is certified to succeed. -/
def ofSearch [DecidableEq A] (candidates : List (A × A × A))
    (total : ∀ a b : A, (candidates.find? (checkTriple a b)).isSome) :
    ValuationPairOps (⊤ : Subring A) :=
  fun a b ↦
    let t := (candidates.find? (checkTriple a b)).get (total a b)
    have ht : validTriple a b t :=
      checkTriple_spec (List.find?_some (Option.eq_some_of_isSome (total a b)))
    ⟨⟨t.1, trivial⟩, ⟨t.2.1, trivial⟩, ⟨t.2.2, trivial⟩, Subtype.ext ht.1, ht.2.1, ht.2.2⟩

/-- Combine two splits on the full subrings of their ambient rings. -/
def prodTop {B : Type*} [CommRing B] (aSplit : ValuationPairOps (⊤ : Subring A))
    (bSplit : ValuationPairOps (⊤ : Subring B)) : ValuationPairOps (⊤ : Subring (A × B)) :=
  fun a b ↦
    let x := aSplit a.1 b.1
    let y := bSplit a.2 b.2
    ⟨⟨(x.e.val, y.e.val), trivial⟩, ⟨(x.x.val, y.x.val), trivial⟩,
      ⟨(x.z.val, y.z.val), trivial⟩,
      Subtype.ext (Prod.ext (congrArg Subtype.val x.idem) (congrArg Subtype.val y.idem)),
      Prod.ext x.left_eq y.left_eq, Prod.ext x.right_eq y.right_eq⟩

/-- The quotient of inputs in valuation order lies in the valuation subring. -/
lemma quotient_mem {F : Type*} [Field F] (O : ValuationSubring F) {a b : F}
    (h : O.valuation a ≤ O.valuation b) : a / b ∈ O := by
  by_cases hb : b = 0
  · simp [hb]
  · obtain ⟨q, hq⟩ := (O.valuation_le_iff a b).1 h
    rw [← hq, mul_div_cancel_right₀ _ hb]
    exact q.property

/-- Multiplying the quotient recovers the smaller input, including a zero denominator. -/
lemma mul_quotient {F : Type*} [Field F] (O : ValuationSubring F) {a b : F}
    (h : O.valuation a ≤ O.valuation b) : b * (a / b) = a := by
  by_cases hb : b = 0
  · obtain ⟨q, hq⟩ := (O.valuation_le_iff a b).1 h
    simpa [hb, eq_comm] using hq
  · rw [mul_comm, div_mul_cancel₀ _ hb]

open scoped Classical in
/-- Split over a valuation subring of a field by comparing valuations and dividing by the input
of larger multiplicative valuation.
Rewritten from `New.isValuationPair_valuationSubring`. -/
noncomputable def ofValuationSubring {F : Type*} [Field F] (O : ValuationSubring F) :
    ValuationPairOps O.toSubring :=
  fun a b ↦ if h : O.valuation b ≤ O.valuation a then
    ⟨0, 1, ⟨b / a, quotient_mem O h⟩, by simp, by simp,
      by simpa using (mul_quotient O h).symm⟩
  else
    ⟨1, ⟨a / b, quotient_mem O (le_of_not_ge h)⟩, 1, by simp,
      by simpa using (mul_quotient O (le_of_not_ge h)).symm, by simp⟩

end ValuationPairOps

end New
