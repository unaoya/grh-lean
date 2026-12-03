module

public import Representations.DiscreteSeries.UnitaryLieActions.SchurOrthogonality
public import Representations.UnitaryGroups.Adelic.Unitary.StandardSpaces

/-!
# The Schur weight representation of a rational unitary group

The rational group `U V.J` acts on the Schur coordinate space `WeylIndex n κ → ℂ`
through its archimedean components and the weight `(κ, e)`.
-/

@[expose] public section

noncomputable section

namespace New

open NumberField Matrix Space

variable {E n : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n]
  (κ : InfinitePlace E → ℕ → ℕ) (e : InfinitePlace E → ℤ) {s : n → ℤˣ}

/-- The representation of the rational unitary group U(J)(E) on coordinate vectors of weight
(κ, e), through its components at the infinite places and `New.conjWeylRep`. A component acts
through its entrywise conjugate, which for signs all 1 is its inverse transpose. -/
@[simps! -isSimp apply]
def Space.weightRep (V : Space E n s) : Representation ℂ (U V.J) (WeylIndex n κ → ℂ) :=
  (conjWeylRep κ e).comp ((MonoidHom.fst (InfinitePlace E → USign s) (Gf E n)).comp V.ratEmbed)

end New

end
