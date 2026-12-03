module

public import AutomorphicTheory.AutomorphicForm.Adelic.AutomorphicForms.PAdicGauge
public import New.AutomorphicForm.SourceForms.RamificationProjection
public import NumberTheory.ProductFormula.ProductFormula

/-!
# Integral ramified source forms

The integral ramified source consists of those forms whose gauge is at most one
at every prime and every p-adic place.
-/

open New Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section

open ProductFormula

noncomputable section

namespace New.Data

section

variable {P : Parameters} {D : Data P} {p : ℕ} [Fact p.Prime] [PadicPlace p]

/-- The module of integral source forms: the elements of `D.SourceForm` of gauge at most `1`. -/
abbrev IntegralSourceForm : Submodule embValRing D.SourceForm :=
  (IntegralFormAt D.SourceForm 1).comap (D.SourceForm.subtype.restrictScalars embValRing)

end

variable {P : Parameters} (D : Data P)

/-- The ramified source forms that are integral at every `ι`, where `ι` runs over the pairs of a
prime `p` and a `p`-adic place of `ℂ` (`PrimePadicIso`). -/
def integralRamified : Set D.RamifiedSourceForm :=
  {φ : D.RamifiedSourceForm |
    ∀ ι : PrimePadicIso, letI := ι.place; (φ : D.SourceForm) ∈ D.IntegralSourceForm}

end New.Data

end
