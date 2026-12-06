module

public import Representations.DiscreteSeries.HarishChandra.BasisOrder

/-!
# Numbering the two signs of a basis

## Main definitions and results

The signed number is `number i` on the positive part and `r - 1 - number i`
on the negative part. It is injective within each sign. The induced
positive-first order reverses the original numbering within each sign.

## Notions from other files

`positiveFirstOrder` places every positive vector before every negative vector.

## Relation to the literature

Source: undetermined.
-/

@[expose] public section


namespace DiscreteSeries

/-- The basis number is `number i` at sign `1` and `r - 1 - number i` at sign `-1`. -/
abbrev signedBasisNumber {I : Type*} {r : ℕ} (s : I → ℤˣ) (number : I ≃ Fin r) (i : I) : ℕ :=
  if s i = 1 then (number i : ℕ) else r - 1 - (number i : ℕ)

/-- Within a sign, equal signed basis numbers `signedBasisNumber s number i` determine equal indices. -/
lemma signedBasisNumber_eq_inj_of_sign_eq {I : Type*} {r : ℕ}
    {s : I → ℤˣ} (number : I ≃ Fin r) {a b : I} (h_sign : s a = s b)
    (h_number : signedBasisNumber s number a = signedBasisNumber s number b) : a = b := by
  apply number.injective
  apply Fin.ext
  have ha := (number a).isLt
  have hb := (number b).isLt
  by_cases h : s b = 1
  · simpa only [signedBasisNumber, h_sign, h, ite_true] using h_number
  · simp only [signedBasisNumber, h_sign, h, ite_false] at h_number
    omega

/-- Within a sign the order `positiveFirstOrder s (signedBasisNumber s number)` reverses
the original basis numbering. -/
lemma positiveFirstOrder_signedBasisNumber_lt_iff {I : Type} {r : ℕ}
    {s : I → ℤˣ} (number : I ≃ Fin r) {a b : I} (h_sign : s a = s b) :
    positiveFirstOrder s (signedBasisNumber s number) a <
        positiveFirstOrder s (signedBasisNumber s number) b ↔ number b < number a := by
  change _ ↔ (number b : ℕ) < (number a : ℕ)
  have ha := (number a).isLt
  have hb := (number b).isLt
  by_cases h : s b = 1
  · simp only [positiveFirstOrder, signedBasisNumber, h_sign, h, ite_true]
    omega
  · simp only [positiveFirstOrder, signedBasisNumber, h_sign, h, ite_false]
    omega

end DiscreteSeries

end
