module

public import AutomorphicTheory.AutomorphicForm.Adelic.AutomorphicForms.PAdicGauge
public import MainProof.Data.SourceFormSpace
public import MainProof.Data.PrimeLosses

/-!
## Relation to the literature

Source: undetermined.

# Integral source forms for the main proof
-/

open AutomorphicForm CyclotomicTower NumberFields

@[expose] public section

open Selmer

noncomputable section

namespace AdmissibleData

section

variable {P : Parameters} {D : AdmissibleData P} {p : ℕ} [Fact p.Prime] [PadicPlace p]

/-- The module of integral source forms: the elements of `D.SourceForm` of gauge at most `1`. -/
abbrev IntegralSourceForm : Submodule embValRing D.SourceForm :=
  (IntegralFormAt D.SourceForm 1).comap (D.SourceForm.subtype.restrictScalars embValRing)

end

end AdmissibleData

end
