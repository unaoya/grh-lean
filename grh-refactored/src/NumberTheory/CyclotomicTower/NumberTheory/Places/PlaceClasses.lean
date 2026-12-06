module

public import NumberTheory.CyclotomicTower.Setting.Parameters.FieldsAndPlaces

/-! # Cyclotomic classes of infinite places -/

@[expose] public section


open Nat

namespace CyclotomicTower.Parameters

/-- If the place `-p ^ e σ` has the same class modulo `q₀` as the place `σ`, then `p` is not the
prime `d` with `K = ℚ(√-d)`. The infinite places of `E` form the group `(ℤ/q₁)ˣ`. -/
lemma ne_d_of_placeClass_eq (P : Parameters) (s : ℕ) {p e : ℕ} {σ : P.Φ s}
    (h_class :
      P.placeClass (P.q₀.dvd_mul_right (towerDeg s)) (P.placeOfInt s (-p ^ e) * σ) =
        P.placeClass (P.q₀.dvd_mul_right (towerDeg s)) σ) :
    p ≠ P.d := by
  -- For `p = d` the hypothesis says `-d ^ e = 1` modulo `q₀`, which `d_pow_ne_neg_one` excludes.
  rintro rfl
  have h_coprime_d_q₀ : IsCoprime (P.d : ℤ) P.q₀ :=
    (P.coprime_q₁_d 0).coprime_mul_right.symm.cast
  have h_eq_one : ((-(P.d : ℤ) ^ e : ℤ) : ZMod P.q₀) = 1 := by
    simpa [Units.ext_iff, placeClass_placeOfInt h_coprime_d_q₀.pow_left.neg_left] using h_class
  exact d_pow_ne_neg_one e (by simpa [neg_eq_iff_eq_neg] using h_eq_one)

end CyclotomicTower.Parameters
