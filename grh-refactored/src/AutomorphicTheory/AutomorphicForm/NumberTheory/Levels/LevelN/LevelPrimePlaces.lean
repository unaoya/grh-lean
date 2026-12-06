module

public import NumberTheory.CyclotomicTower.NumberTheory.Places.InducedPlaces
public import NumberTheory.CyclotomicTower.NumberTheory.Field.PrimeDecomposition
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelN.MatrixReduction
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelN.SplitPrimeValuations
public import Foundations.LinearAlgebra.General.LinearAlgebra.HermiteAlgorithm

/-!
# Split levels of conjugate induced places

## Relation to the literature

Source: undetermined.
-/

open AutomorphicForm CyclotomicTower MatrixAlgebra NumberFields

@[expose] public section


noncomputable section

namespace CyclotomicTower.Parameters

section LevelPlaces

open Finset IsSplitLevel NumberField

variable (P : Parameters) (s N : ℕ) [Fact N.Prime] [PadicPlace N]

/-- Each conjugate induced place is in the indexed set of conjugates. -/
lemma star_inducedPlace_mem_conjugateInducedPlaces (τ : P.Φ s) :
    star (inducedPlace (p := N) τ) ∈ P.conjugateInducedPlaces s N := by
  classical exact mem_image_of_mem _ (mem_univ τ)

/-- The conjugates of the induced places lie above `N`. -/
lemma natCast_mem_of_mem_conjugateInducedPlaces {w : FinPlace (P.E s)} (hw : w ∈ P.conjugateInducedPlaces s N) :
    ↑N ∈ w.asIdeal := by
  classical
  obtain ⟨τ, -, rfl⟩ := mem_image.mp hw
  simpa [mem_star_place] using p_mem_inducedPlace τ

/-- The set `Σ_N = P.conjugateInducedPlaces s N` is a split level for `N`: it contains exactly one place of
each pair `w, w̄` above `N`, and these places are unramified of degree one. -/
lemma isSplitLevel_conjugateInducedPlaces (h_mod : N ≡ 1 [MOD P.q₁ s * P.d]) :
    IsSplitLevel (P.conjugateInducedPlaces s N) N where
  star_notMem := by
    -- The induced places form one orbit of `Φ`, which contains no conjugate pair as `N` splits.
    have h_ne (τ σ : P.Φ s) : (σ / τ) • inducedPlace τ ≠ star (inducedPlace τ) :=
      P.smul_ne_star h_mod (p_mem_inducedPlace τ)
    simpa [Parameters.conjugateInducedPlaces, ← inducedPlace_mul] using h_ne
  q_eq w hw := P.q_eq_of_modEq_one h_mod (P.natCast_mem_of_mem_conjugateInducedPlaces s N hw)
  v_natCast w hw := Parameters.valuation_natCast_eq_exp_neg_one_of_modEq_one h_mod
    (P.natCast_mem_of_mem_conjugateInducedPlaces s N hw)
  natCast_mem_iff w := by
    refine ⟨fun hw ↦ ?_, ?_⟩
    · -- Every place above `N` is an induced place or the conjugate of one.
      classical
      let := Fintype.ofFinite Gal((P.E s)/ℚ)
      obtain ⟨order, -, h_order⟩ := ValuationPairOps.exists_fullOrder Gal((P.E s)/ℚ)
      let τ := Parameters.primeOrbitPlace order (inducedPlace (p := N) (1 : P.Φ s)) w
      have hτ : τ • inducedPlace (1 : P.Φ s) = w ∨ star (τ • inducedPlace (1 : P.Φ s)) = w :=
        Parameters.primeOrbitPlace_spec order h_order (p_mem_inducedPlace (1 : P.Φ s)) hw
      rw [← inducedPlace_mul, one_mul] at hτ
      rcases hτ with hτ | hτ <;> rw [← hτ] <;> simp [P.star_inducedPlace_mem_conjugateInducedPlaces s N τ]
    · rintro (hw | hw) <;> simpa using P.natCast_mem_of_mem_conjugateInducedPlaces s N hw

end LevelPlaces

end CyclotomicTower.Parameters

end
