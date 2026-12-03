module

public import New.NumberTheory.Twists.TameCharacters

/-!
# Primes in the support of tame twists

A place in `ϑ.Q` contains the norm of the conductor and does not contain the chosen-level modulus.
-/

open New Analysis ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields SchurModule ThetaFunction UnitaryGroups Weil

@[expose] public section

noncomputable section

namespace New.Data

open Ideal

variable {P : Parameters} (D : Data P) (ϑ : D.TameChar) {w : FinPlace D.E}

/-- A place w of the modulus Q of ϑ, or the conjugate of one, divides the product `ϑ.normQ` of
the norms of the places of Q, and divides neither π̄₀π̄₁ (`D.piM`) nor the level N. -/
lemma normQ_mem_and_notMem_of_mem_Q (hw : w ∈ ϑ.Q ∨ star w ∈ ϑ.Q) :
    (ϑ.normQ : NumberField.RingOfIntegers D.E) ∈ w.asIdeal ∧
      D.piM ∉ w.asIdeal ∧
      (D.N : NumberField.RingOfIntegers D.E) ∉ w.asIdeal := by
  -- `w` contains its norm `q w = q (star w)`, a factor of `ϑ.normQ`.
  have h_dvd : w.q ∣ ϑ.normQ := by grind [Finset.dvd_prod_of_mem, q_star]
  have h_mem : (ϑ.normQ : NumberField.RingOfIntegers D.E) ∈ w.asIdeal :=
    mem_of_dvd _ (Nat.cast_dvd_cast h_dvd) (absNorm_mem _)
  -- `ϑ.normQ` is prime to `D.M * D.N`, where `D.M = D.piM * star D.piM`.
  have h_notMem : D.piM * star D.piM * D.N ∉ w.asIdeal := by
    grind [piM_mul_star, w.isPrime.notMem_of_isCoprime_of_mem ϑ.coprime.cast]
  exact ⟨h_mem, fun h ↦ h_notMem (mul_mem_right _ _ (mul_mem_right _ _ h)),
    fun h ↦ h_notMem (mul_mem_left _ _ h)⟩

end New.Data

end
