module

public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelN.Residues
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelN.SquarefreeIdeles

/-! # The principal idele at level N -/

open New Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule ThetaFunction UnitaryGroups Weil

@[expose] public section

noncomputable section

namespace New.Data

open Ideal Seesaw

variable {P : Parameters} (D : Data P)

/-- The principal finite idele of E given by the nonzero element π. -/
def piNIdele : (𝔸f D.E)ˣ :=
  have h_piN : D.piN ≠ 0 := left_ne_zero_of_mul (D.piN_mul_star.trans_ne (NeZero.natCast_ne _ _))
  principalIdele (Units.mk0 D.piN (by exact_mod_cast h_piN) : D.Eˣ)

/-- The principal idele of `π` satisfies `N = π π̄`, is a uniformiser at the places `D.piNPlaces`
that divide `π` and a unit elsewhere, and no place of `D.piNPlaces` has its conjugate there. -/
lemma isSplitSquarefree_piNIdele : IsSplitSquarefree D.piNPlaces D.N D.piNIdele := by
  refine ⟨?_, fun w ↦ ?_, (isSplitLevel_placesDividingLevelGenerator (P := P) (s := D.towerExp) D.N_modEq_one D.piN_mul_star).star_notMem⟩
  · simp [piNIdele, ← map_mul, ← coe_star_ringOfIntegers, piN_mul_star]
  · have h_val : Valued.v (D.piNIdele.val w) = w.intValuation D.piN :=
      v_algebraMap_eq_intValuation _
    rw [h_val]
    split_ifs with hw
    · exact D.intValuation_piN (by simpa [piNPlaces] using hw)
    · simpa [piNPlaces] using hw

end New.Data

end
