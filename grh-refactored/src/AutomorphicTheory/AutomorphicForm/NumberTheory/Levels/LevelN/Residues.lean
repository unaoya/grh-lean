module

public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelN.ResidueTranslations
public import AutomorphicTheory.Weil.DualPair.LevelModulus -- shake: keep
public import New.NumberTheory.Twists.TameCharacters
public import AutomorphicTheory.Weil.TameAndSplittingCharacters.SplitTameCharacters
public import New.NumberTheory.Levels.LevelN.SplitPrimeValuations
public import New.NumberTheory.Levels.LevelN.Size
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelN.MatrixReduction

/-!
# Residues at a split level

The places dividing `D.piN` form a split level at `D.N`. The residue operations describe integrality after translation and identify residues for the glued pair.
-/

open New Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule ThetaFunction UnitaryGroups Weil

@[expose] public section

open Exchange

noncomputable section

section ColumnDefs

open Matrix Finset Subgroup Ideal Fintype NumberField

namespace AutomorphicForm

/-- The finite places dividing a nonzero generator of a principal level ideal. -/
def placesDividingLevelGenerator {E : Type} [Field E] [NumberField E]
    (a : 𝓞 E) (ha : a ≠ 0) : Finset (FinPlace E) :=
  (finite_factors (span_singleton_eq_bot.ne.mpr ha)).toFinset

@[simp] lemma mem_placesDividingLevelGenerator {E : Type} [Field E] [NumberField E]
    {a : 𝓞 E} {ha : a ≠ 0} {w : FinPlace E} :
    w ∈ placesDividingLevelGenerator a ha ↔ a ∈ w.asIdeal := by
  simp [placesDividingLevelGenerator]

section SplitLevelGenerator

variable {P : Parameters} {s N : ℕ} [hN : Fact N.Prime] {a : 𝓞 (P.E s)}

/-- A factor of norm `N` defines a split level when the prime `N` splits completely in the
cyclotomic field. -/
lemma isSplitLevel_placesDividingLevelGenerator
    (h_mod : N ≡ 1 [MOD P.q₁ s * P.d]) (h_norm : a * star a = N) :
    IsSplitLevel (placesDividingLevelGenerator a
      (left_ne_zero_of_mul (h_norm.trans_ne (Nat.cast_ne_zero.mpr hN.out.ne_zero)))) N := by
  let S := placesDividingLevelGenerator a
    (left_ne_zero_of_mul (h_norm.trans_ne (Nat.cast_ne_zero.mpr hN.out.ne_zero)))
  have h_above {w : FinPlace (P.E s)} (hw : w ∈ S) : (N : 𝓞 (P.E s)) ∈ w.asIdeal := by
    have ha := mem_placesDividingLevelGenerator.1 hw
    simpa only [h_norm] using w.asIdeal.mul_mem_right (star a) ha
  have h_star {w : FinPlace (P.E s)} (hw : (N : 𝓞 (P.E s)) ∈ w.asIdeal) :
      star w ∈ S ↔ w ∉ S := by
    simp only [S, mem_placesDividingLevelGenerator, mem_star_place]
    exact P.star_mem_iff_notMem h_mod hw (by simpa using h_norm) N.coprime_one_right
  refine
    { star_notMem := fun w hw hsw ↦ (h_star (h_above hw)).1 hsw hw
      q_eq := fun w hw ↦ P.q_eq_of_modEq_one h_mod (h_above hw)
      v_natCast := fun w hw ↦ ?_
      natCast_mem_iff := fun w ↦
        ⟨fun hw ↦ (em (w ∈ S)).elim Or.inl (fun h ↦ Or.inr ((h_star hw).2 h)), ?_⟩ }
  · simpa [← v_algebraMap_eq_intValuation] using
      Parameters.intValuation_natCast_eq_exp_neg_one (h_above hw)
        (Parameters.not_dvd_q₁_mul_d_of_modEq_one h_mod)
  · exact fun h ↦ h.elim h_above fun hsw ↦ by
      simpa only [mem_star_place, star_natCast] using h_above hsw

/-- The number of finite places dividing a generator of the split level equals the number of
infinite places. -/
lemma card_placesDividingLevelGenerator
    (h_mod : N ≡ 1 [MOD P.q₁ s * P.d]) (h_norm : a * star a = N) :
    #(placesDividingLevelGenerator a
      (left_ne_zero_of_mul (h_norm.trans_ne (Nat.cast_ne_zero.mpr hN.out.ne_zero))))
      = Fintype.card (P.Φ s) := by
  obtain ⟨e⟩ : Nonempty (P.Φ s ≃ {w : FinPlace (P.E s) // a ∈ w.asIdeal ∧ (N : 𝓞 (P.E s)) ∈ w.asIdeal}) :=
    P.nonempty_infinitePlace_equiv_finPlace h_mod (by simpa using h_norm) N.coprime_one_right
  have h_level := isSplitLevel_placesDividingLevelGenerator h_mod h_norm
  have h_mem (w : FinPlace (P.E s)) :
      w ∈ placesDividingLevelGenerator a
        (left_ne_zero_of_mul (h_norm.trans_ne (Nat.cast_ne_zero.mpr hN.out.ne_zero))) ↔
          a ∈ w.asIdeal := mem_placesDividingLevelGenerator
  simpa [-mem_placesDividingLevelGenerator, ← h_mem,
    and_iff_left_of_imp (h_level.natCast_level_mem _)] using
    e.cardinal_eq.symm

end SplitLevelGenerator

end AutomorphicForm

namespace New.Data

open AutomorphicForm

variable {P : Parameters} (D : Data P) (j : ℕ) {w : FinPlace D.E}

/-- The finite set of primes w of E dividing π = `D.piN`, the integer of E with π π̄ = N. -/
abbrev piNPlaces : Finset (FinPlace D.E) :=
  placesDividingLevelGenerator D.piN (left_ne_zero_of_mul (D.piN_mul_star.trans_ne (NeZero.natCast_ne _ _)))

end New.Data
namespace AutomorphicForm
end AutomorphicForm

end ColumnDefs

end
