module

public import MainProof.Data.RowIndices

open CyclotomicTower DiscreteSeries Fintype

@[expose] public section


namespace AdmissibleData

variable {P : Parameters} (D : AdmissibleData P)

/-- The standard numbering of the initial row basis is `rowBasisNumber (D.n 0) D.m` with
its range identified with `Fin D.r`. -/
lemma basisNumber_eq_rowBasisNumber :
    D.basisNumber = (rowBasisNumber (D.n 0) D.m).trans (finCongr D.card_rowIndex) :=
  rfl

end AdmissibleData
