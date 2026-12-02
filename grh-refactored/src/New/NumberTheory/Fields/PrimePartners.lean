module

public import New.Setting.AdmissibleData

/-! # Partner places at powers of a prime -/

@[expose] public section

open Nat

namespace New.Parameters

/-- The partner `-p ^ e τ` of an infinite place `τ` of `E`. Here `P` fixes the prime `d` and the
modulus `q₀`, and `E = P.E s` is `K = ℚ(√-d)` with a root of unity of order `q₁ = P.q₁ s` adjoined,
`s` being the level in the tower of these fields. The infinite places `P.Φ s` of `E` form the group
`Gal(E/K) = (ℤ/q₁)ˣ`, and the partner is the product of `τ` with `P.placeOfInt s (-p ^ e)`, the
place of the class of `-p ^ e` modulo `q₁` (the identity if this class is not a unit). -/
noncomputable def partner (P : Parameters) (s p e : ℕ) (τ : P.Φ s) : P.Φ s :=
  P.placeOfInt s (-p ^ e) * τ

end New.Parameters

namespace New.Data

open Parameters

variable {P : Parameters}

/-- If the place `-p ^ e σ` has the same class modulo `q₀` as the place `σ`, then `p` is not the
prime `d` with `K = ℚ(√-d)`. The infinite places of `E` form the group `(ℤ/q₁)ˣ`. -/
lemma ne_d_of_placeClass_eq (D : Data P) {p e : ℕ} {σ : D.Φ}
    (h_class :
      P.placeClass (P.q₀.dvd_mul_right (towerDeg D.towerExp)) (D.placeOfInt (-p ^ e) * σ) =
        P.placeClass (P.q₀.dvd_mul_right (towerDeg D.towerExp)) σ) :
    p ≠ P.d := by
  -- For `p = d` the hypothesis says `-d ^ e = 1` modulo `q₀`, which `d_pow_ne_neg_one` excludes.
  rintro rfl
  have h_coprime_d_q₀ : IsCoprime (P.d : ℤ) P.q₀ :=
    (P.coprime_q₁_d 0).coprime_mul_right.symm.cast
  have h_eq_one : ((-(P.d : ℤ) ^ e : ℤ) : ZMod P.q₀) = 1 := by
    simpa [Units.ext_iff, placeClass_placeOfInt h_coprime_d_q₀.pow_left.neg_left] using h_class
  exact d_pow_ne_neg_one e (by simpa [neg_eq_iff_eq_neg] using h_eq_one)

end New.Data
