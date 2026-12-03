module

public import Representations.UnitaryGroups.Adelic.UnitaryArithmetic.CongruenceLevels

/-!
# Openness of local congruence subgroups

The standard congruence subgroup at a finite place is open in the local unitary group.
-/

open Analysis ClassField Existence MatrixAlgebra NumberFields UnitaryGroups

@[expose] public section

namespace UnitaryGroups

open Matrix IsLocalRing Valued WithZero

variable {E n : Type*} [Field E] [NumberField E] [Fintype n] [DecidableEq n] {w : FinPlace E}

attribute [local simp] WithZero.exp_neg

/-- The congruence subgroups `UnitaryGroups.localCongruence` n w m are open in GL_n(E_w). -/
lemma isOpen_localCongruence {m : ℕ} : (localCongruence n w m).IsOpen := by
  refine isOpen_congruenceGL (isOpen_integer _) ?_
  -- The level is the closed ball of radius `v (ϖ ^ (m + 1))`, which is open.
  have h_ball : ((v (R := LocField w)).leSubmodule (exp (-(m.succ : ℤ))) : Set (LocField w)) =
      {x | v.restrict x ≤ v.restrict ((uniformizer w ^ m.succ : (LocField w)ˣ) : LocField w)} := by
    ext x
    rw [Set.mem_ofPred_eq, v.restrict_le_iff]
    simp [v_uniformizer, -WithZero.inv_exp]
  rw [h_ball]
  exact isOpen_closedBall _ ((uniformizer w ^ m.succ).isUnit.map v.restrict).ne_zero

end UnitaryGroups

end
