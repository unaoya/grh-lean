module

public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelN.Residues
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelN.SquarefreeIdeles

/-! # Principal ideles of split prime norm -/

open CyclotomicTower NumberFields NumberField

@[expose] public section

namespace AutomorphicForm.Seesaw

/-- The principal finite idele of an algebraic integer whose norm is a prime.
The former name `New.Data.piNIdele` used the standard level generator. -/
noncomputable def principalIdeleOfNormEq
    {E : Type*} [Field E] [CMType E] {N : ℕ} [Fact N.Prime] {a : 𝓞 E}
    (h_norm : a * star a = N) : (𝔸f E)ˣ :=
  have ha : a ≠ 0 :=
    left_ne_zero_of_mul (h_norm.trans_ne (Nat.cast_ne_zero.mpr (Fact.out : N.Prime).ne_zero))
  principalIdele (Units.mk0 a (by exact_mod_cast ha) : Eˣ)

/-- If the prime norm is split in the tower, the principal idele is a uniformiser at
the places dividing its generator and a unit elsewhere. The former name
`New.Data.isSplitSquarefree_piNIdele` applied this to the standard level. -/
lemma isSplitSquarefree_principalIdeleOfNormEq
    {P : Parameters} {s N : ℕ} [Fact N.Prime] {a : 𝓞 (P.E s)}
    (h_mod : N ≡ 1 [MOD P.q₁ s * P.d]) (h_norm : a * star a = N) :
    IsSplitSquarefree
      (placesDividingLevelGenerator a
        (left_ne_zero_of_mul (h_norm.trans_ne (Nat.cast_ne_zero.mpr (Fact.out : N.Prime).ne_zero))))
      N (principalIdeleOfNormEq h_norm) := by
  refine ⟨?_, fun w ↦ ?_, (isSplitLevel_placesDividingLevelGenerator h_mod h_norm).star_notMem⟩
  · simp [principalIdeleOfNormEq, ← map_mul, ← coe_star_ringOfIntegers, h_norm]
  · have h_val : Valued.v ((principalIdeleOfNormEq h_norm).val w) = w.intValuation a :=
      v_algebraMap_eq_intValuation _
    rw [h_val]
    split_ifs with hw
    · exact Parameters.intValuation_eq_exp_neg_one_of_mul_star_eq_natCast h_mod h_norm
        (mem_placesDividingLevelGenerator.1 hw)
    · simpa using hw

end AutomorphicForm.Seesaw

end
