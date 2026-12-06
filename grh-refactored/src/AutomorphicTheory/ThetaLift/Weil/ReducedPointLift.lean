module

public import AutomorphicTheory.ThetaLift.Weil.Seesaw
public import AutomorphicTheory.ThetaLift.Grid.PointData
public import AutomorphicTheory.Weil.DualPair.KernelDecay

/-!
# Expansion of a transposed lift with point datum

The point datum is pulled back to the finer residue ring. The associated transposed lift is
then a sum of transposed lifts with individual point data at that modulus.

## Relation to the literature
Source: known.
-/

open AutomorphicForm ClassField Matrix NumberFields NumberField UnitaryGroups Weil

@[expose] public section


open Exchange

namespace ThetaLift

open ThetaLift.Exchange

/-- A transposed theta lift with point datum modulo `M` expands over the matrices modulo `M'`,
with coefficient one exactly when the matrix reduces to `p`. -/
lemma modTransposedLift_eq_sum_reducedPointDatum {E n n' : Type}
    [Field E] [CMType E] [WeilData E] [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
    {s : n → ℤˣ} {s' : n' → ℤˣ} (S : Space E n s) (T : Space E n' s')
    (α : ∀ (N : Type) [Fintype N], AutChar E) {M M' : Modulus E} (h : M'.ideal ≤ M.ideal)
    (p : Matrix n' n M.ResidueRing) (Φ : MvPolynomial (InfinitePlace E × n' × n) ℂ)
    (e' : GInf E s' → ℂ) (e : GInf E s → ℂ) :
    modTransposedLift S T α (𝔪 := M) Φ (Pi.single p 1) e' e =
      ∑ x : Matrix n' n M'.ResidueRing,
        reducedPointDatum (Ideal.Quotient.factor h) p x •
          modTransposedLift S T α (𝔪 := M') Φ (Pi.single x 1) e' e := by
  erw [modTransposedLift, ← modDatum_factor h, modDatum_eq_sum]
  simp only [map_sum, map_smul]
  rfl

end ThetaLift

end
