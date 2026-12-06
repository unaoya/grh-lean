module

public import AutomorphicTheory.Weil.DualPair.FiniteAction

/-!
# Scalar matrices in the finite Weil representation

## Main definitions and results

`pairWeilFinite_scalarFin` factors the action of a scalar pair `(ν, ν')` into
its character and the untwisted action of `(1, ν' / ν)`.

## Notions from other files

`pairWeilFinite` is the restriction of the Weil action to finite adelic points.
`scalarFin` embeds norm-one scalars into the finite adelic unitary group.

## Relation to the literature

Source: undetermined.
-/

open ClassField MatrixAlgebra NumberFields UnitaryGroups Weil

@[expose] public section


noncomputable section

namespace ThetaLift.Seesaw

variable {E n n' : Type} [Field E] [CMType E] [WeilData E]
  [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']

open Weil.Seesaw in
/-- Let `ν`, `ν'` be finite adeles of norm one. The Weil action with characters `a`, `b` of the pair
of scalar matrices `(ν, ν')` on the finite part for the standard spaces on `n` and `n'` is the value
of the character `pairChar a b`, `(g, h) ↦ a (det h) * (b (det g))⁻¹`, at this pair, times the
action with trivial characters of the pair of scalar matrices `(1, ν' / ν)`. -/
lemma pairWeilFinite_scalarFin (a b : AutChar E) (ν ν' : unitary (𝔸f E)) :
    pairWeilFinite (stdSpace E n) (stdSpace E n') a b (scalarFin n ν, scalarFin n' ν') =
      pairChar (s := 1) (s' := 1) a b ((1, scalarFin n ν), 1, scalarFin n' ν') •
        pairWeilFinite (stdSpace E n) (stdSpace E n') 1 1 (1, scalarFin n' (ν' / ν)) := by
  -- The characters factor out, and on `Hom` both pairs of scalars act by the scalar `ν' / ν`.
  have h_onHom : G.onHom (s := 1) (s' := 1) ((1, scalarFin n ν), 1, scalarFin n' ν') =
      G.onHom (s := 1) (s' := 1) ((1, (1 : Gf E n)), 1, scalarFin n' (ν' / ν)) := by
    rw [← map_one (scalarFin n), G.onHom_scalarFin, G.onHom_scalarFin, div_one]
  ext v x
  simp [pairWeil, h_onHom]

end ThetaLift.Seesaw

end
