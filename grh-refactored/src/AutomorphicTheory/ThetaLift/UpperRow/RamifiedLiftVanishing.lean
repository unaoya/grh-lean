module

public import AutomorphicTheory.ThetaLift.Chains.LiftCharacters
public import AutomorphicTheory.ThetaLift.Chains.SchrodingerAtSplitLevel
public import AutomorphicTheory.ThetaLift.Weil.Unramified.HeckeTransfer
public import NumberTheory.ClassField.HeckeL.NormOneEulerProductProperties

/-!
## Relation to the literature

Source: undetermined.

# Unramified characters and equal scalars in the Weil representation

At a split place of the twist modulus, the rank twist is unramified when the
level character is trivial at the place and its conjugate. The diagonal action
of an integral scalar is then trivial in the finite Weil representation.
-/

open AutomorphicForm ClassField NumberFields UnitaryGroups Weil

@[expose] public section


open Exchange

namespace ThetaLift

open scoped NumberField
open NumberField TensorProduct

section Unramified

variable {E : Type} [Field E] [CMType E] [WeilData E]

/-- A rank twist is unramified above a divisor of the twist modulus if the level character
is trivial at the place and its conjugate. -/
lemma charUnramifiedAt_rankTwist_of_natCast_mem {N levelModulus j : ℕ}
    (ϑ : TameChar E levelModulus) {ω : (w : FinPlace E) → MulChar (ResField w) ℂ}
    {ν : AutChar E} {e : NumberField.InfinitePlace E → ℤ}
    (hν : ν.HasWeight e (liftTamePart ω ϑ j)) (n : Type*) [Fintype n]
    {w : FinPlace E} (hN : N ∣ levelModulus) (hw : (N : 𝓞 E) ∈ w.asIdeal)
    (hω : ω w = 1) (hω_star : ω (star w) = 1) :
    CharUnramifiedAt (rankTwist ν n).baseChange.finPart w := by
  have hw_star : (N : 𝓞 E) ∈ (star w).asIdeal := by simpa [mem_star_place] using hw
  exact hν.hasWeight_rankTwist.charUnramifiedAt
    (liftTamePart_eq_one ω ϑ j hω (ϑ.notMem_Q_of_natCast_mem hN hw))
    (liftTamePart_eq_one ω ϑ j hω_star (ϑ.notMem_Q_of_natCast_mem hN hw_star))

/-- At a split place, the pair of equal scalar matrices acts trivially on the finite Weil
representation if both scalars lie in the local maximal compacts and both characters are
unramified there. -/
lemma Seesaw.pairWeilFinite_diagonal_scalarFin_eq_one
    {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
    {a b : AutChar E} {w : FinPlace E} (hw : w.IsSplit)
    (ha : CharUnramifiedAt a.baseChange.finPart w)
    (hb : CharUnramifiedAt b.baseChange.finPart w)
    {z : unitary (𝔸f E)} (hz : scalarFin n z ∈ maxCompactAt n w)
    (hz' : scalarFin n' z ∈ maxCompactAt n' w) :
    pairWeilFinite (stdSpace E n) (stdSpace E n') a b (scalarFin n z, scalarFin n' z) = 1 := by
  simp [Seesaw.pairWeilFinite_scalarFin, Prod.mk_one_one, ha.det_maxCompactAt_eq_one hw hz',
    hb.det_maxCompactAt_eq_one hw hz]

end Unramified

end ThetaLift
