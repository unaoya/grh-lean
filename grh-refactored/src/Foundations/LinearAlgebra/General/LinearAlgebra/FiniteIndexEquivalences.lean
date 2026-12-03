module

public import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Equivalences from finite numberings

## Relation to the literature
Source: known.
-/

@[expose] public section

namespace Equiv

/-- Two disjoint sums with the same total size are equivalent by their given numberings. -/
def sumCongrFinOfAddEq {α β γ δ : Type*} {a b c d : ℕ}
    (eα : α ≃ Fin a) (eβ : β ≃ Fin b) (eγ : γ ≃ Fin c) (eδ : δ ≃ Fin d)
    (h : a + b = c + d) : α ⊕ β ≃ γ ⊕ δ :=
  let left := (eα.sumCongr eβ).trans finSumFinEquiv
  let right := (eγ.sumCongr eδ).trans finSumFinEquiv
  left.trans ((finCongr h).trans right.symm)

end Equiv
