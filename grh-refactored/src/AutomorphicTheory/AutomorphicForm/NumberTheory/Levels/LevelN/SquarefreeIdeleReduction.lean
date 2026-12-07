module

public import NumberTheory.NumberFields.Adelic.FiniteAdeles.FiniteAdeleIdempotents
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelN.SquarefreeIdeles

/-!
# Reduction at the places of a split squarefree idele
-/

open NumberFields

@[expose] public section


namespace AutomorphicForm.Seesaw.IsSplitSquarefree

open Valued WithZero

variable {E : Type*} [Field E] [CMType E]
  {Q : Finset (FinPlace E)} {N : E} {π : (𝔸f E)ˣ}

/-- An integral finite adele is a multiple of the split squarefree idele if and only if
its reductions vanish at the places where that idele is a uniformiser. -/
lemma mem_span_iff_reduceAt_eq_zero (hπ : IsSplitSquarefree Q N π) (x : Ô E) :
    (x : 𝔸f E) ∈ Ô E ∙ (π : 𝔸f E) ↔ ∀ w ∈ Q, reduceAt w x = 0 := by
  classical
  have h_mul : (x : 𝔸f E) ∈ Ô E ∙ (π : 𝔸f E) ↔
      ∃ y ∈ Ô E, (x : 𝔸f E) = (π : 𝔸f E) * y := by
    simp [Submodule.mem_span_singleton, Subring.smul_def, mul_comm, eq_comm]
  rw [h_mul, exists_eq_mul_iff_v_le]
  simp only [hπ.v_apply, reduceAt_eq_zero]
  have h_discrete (w : FinPlace E) : v (x.val w) < 1 ↔ v (x.val w) ≤ exp (-1) :=
    lt_mul_exp_iff_le (exp_ne_zero (a := -1))
  refine ⟨fun h w hw ↦ (h_discrete w).2 (by simpa only [ite_eq_left hw] using h w), ?_⟩
  intro h w
  by_cases hw : w ∈ Q
  · simpa only [ite_eq_left hw] using (h_discrete w).1 (h w hw)
  · simpa only [ite_eq_right hw] using mem_Ô.1 x.property w

end AutomorphicForm.Seesaw.IsSplitSquarefree
