module

public import MainProof.Data.GoodTypes

/-!
# Labels in a good tuple family

Membership of a family implies membership of the tuple at each of the two
level primes.
-/

open CyclotomicTower FiniteGL Fintype NumberFields

@[expose] public section

namespace AdmissibleData

open scoped Classical in
/-- The labels of a good family restricted to one level prime form a good tuple. -/
theorem goodTupleFamily_mem_goodTuples {P : Parameters} (D : AdmissibleData P)
    {c : (i : (k : Fin 2) × D.ChosenPlace k) → Polynomial
      (ResField (FinPlace.ofAbovePrimeDividing D.piM D.levelPrime i))}
    (hc : c ∈ D.goodTupleFamilies) (k : Fin 2) :
    (fun w : D.ChosenPlace k ↦ c ⟨k, w⟩) ∈ goodTuples (P.q₂ D.towerExp) (card D.RowIndex) := by
  rw [goodTupleFamilies] at hc
  exact (mem_piFinset_map_piCurry_symm
    (A := fun i w ↦ Polynomial (ResField (FinPlace.ofAbovePrimeDividing D.piM D.levelPrime ⟨i, w⟩)))
    (fun _ ↦ goodTuples (P.q₂ D.towerExp) (card D.RowIndex)) (c := c)).1 hc k

end AdmissibleData
