module

public import Representations.UnitaryGroups.Weil.Periods.Grading

/-! # The real points of the Bessel subgroup -/

open NumberFields

@[expose] public section

noncomputable section

namespace UnitaryGroups.Grading

variable {E ι X : Type} [Field E] [CMType E] [Fintype ι] [DecidableEq ι] [Fintype X] [DecidableEq X]
  {s : ℕ} {ε : ι → ℤˣ} {N : E} {V : Space E ι ε} (Y : Grading V N X s)

/-- The group `R(F_∞)` of real points of `R`. -/
def besselReal : Subgroup (GInf E ε) := Y.besselGroup.comap (MonoidHom.inl (GInf E ε) (Gf E ι))

/-- The group `R(F_∞)` of real points of `R` is closed. -/
instance : IsClosed (Y.besselReal : Set (GInf E ε)) :=
  (inferInstance : IsClosed (Y.besselGroup : Set (G E ε))).preimage (Continuous.prodMk_left 1)

end UnitaryGroups.Grading

end
