module

public import Representations.SchurModule.YoungDiagram.General.TowerWeights

/-! # The target parameter of the lift tower -/

@[expose] public section


namespace SchurModule

/-- The tail of the target parameter starts with the weight of the first lift, with the
sign reversed and half the gap added. The entry at offset `a` uses lift `a + 1`. -/
lemma targetParameterAt_sub_one_add (k κ halfGap a : ℕ) (hk : 0 < k) :
    targetParameterAt k κ halfGap (k - 1 + a) =
      halfGap - liftWeightAt κ halfGap (a + 1) := by
  have h_index : k - 1 + a + 2 - k = a + 1 := by omega
  rw [targetParameterAt_eq, ite_eq_right (by omega), h_index]

end SchurModule

end
