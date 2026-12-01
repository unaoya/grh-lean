module

public import New.Determinant.Twist.Statement

/-!
# Height of a twisted value

The height statement for the algebraic twisted value.
-/

@[expose] public section

namespace New.Data

open Finset Exchange

variable {P : Parameters} {D : Data P}

/-- For each pair `ι` of a prime `ℓ` and an isomorphism `ℂ ≃ ℚ̄_ℓ` let `θ ι` be an `m`-fold twist
(`New.Data.MFoldTwist`: a twist whose tame part has nontrivial powers of exponent `1, …, m` at the
places of its modulus, for the number `m = D.m` fixed by the data `D`). Assume that the
family is regular (`New.Data.IsRegularFamily`: small ratios and bounded denominators), so that the
norm of the modulus of `θ ι` is prime to `ℓ`. Height at most `c` (`New.HeightLe`) means that there
are `H ≠ 0`, a real `α` and reals `h ℓ ≥ 0` with `‖σ H‖ ≤ exp α` for every automorphism `σ` of `ℂ`,
with `ℓ`-adic absolute value of `H * y ι` at most `ℓ ^ h ℓ` for every `ι`, and with
`α + ∑ ℓ ∈ T, h ℓ * log ℓ ≤ c` for every finite set `T` of primes. If the family `y` has height at
most `c ≤ c'`, and each `y' ι` is zero or is `y ι` times an integer power of that norm, then `y'`
has height at most `c'`. Only the exponent at the given place enters this formula. -/
lemma IsRegularFamily.heightLe_of_eq_zpow_mul {c c' : ℝ} {y y' : PrimePadicIso → ℂ}
    {θ : PrimePadicIso → D.MFoldTwist} (hθ : D.IsRegularFamily θ) (h_height : HeightLe c y)
    (hc : c ≤ c') (hy : ∀ ι : PrimePadicIso, y' ι ≠ 0 → ∃ k : ℤ, y' ι = (θ ι).normQ ^ k * y ι) :
    HeightLe c' y' := by
  refine h_height.mono hc fun ι ↦ ?_
  by_cases h_zero : y' ι = 0
  · simp [h_zero]
  · obtain ⟨k, hk⟩ := hy ι h_zero
    rw [hk, map_mul, norm_mul, map_zpow₀, map_natCast, norm_zpow,
      (hθ.coprime ι).norm_natCast_eq_one, one_zpow, one_mul]

end New.Data
