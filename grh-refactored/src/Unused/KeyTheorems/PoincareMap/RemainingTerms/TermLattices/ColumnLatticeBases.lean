module

public import KeyTheorems.PoincareMap.RemainingTerms.TermLattices.ColumnLatticeBases
public import NumberTheory.NumberFields.Adelic.Adeles.AdelicPairSplitCore
public import Foundations.LinearAlgebra.General.LinearAlgebra.HermiteAlgorithm
public import KeyTheorems.PoincareMap.SiegelWeil.Mass

section ColumnLatticeBases

open Analysis ClassField CyclotomicTower DiscreteSeries Existence MatrixAlgebra NumberFields ThetaFunction UnitaryGroups Weil

namespace MatrixAlgebra.IsValuationPair
end MatrixAlgebra.IsValuationPair
namespace PoincareMap.Filling
end PoincareMap.Filling

@[expose] public section

open PoincareMap

noncomputable section

namespace PoincareMap
namespace Filling
open MatrixAlgebra.Filling UnitaryGroups.Filling

open NumberField Matrix Module ENNReal

section Columns

variable {A l m n : Type} [CommRing A] {R : Subring A} [Fintype m] [Fintype n]

end Columns

variable {E : Type} [Field E] [NumberField E] [IsCMField E] [HasPrimitiveRoot5040 E]

/-- Let `E` be a CM field with a primitive 5040th root of unity, `𝔸f E` its finite adeles and `Ô E`
the integral ones. If an `Ô E`-submodule `M` of the module `intVectors (Ô E) n` of vectors in
`(𝔸f E) ^ n` with entries in `Ô E` has finite index, then it has a basis: it is the `Ô E`-span
`colLattice` of the columns of a matrix that is invertible over `𝔸f E`. -/
lemma exists_colLattice_eq_of_submoduleIndex_ne_zero {n : Type} [Fintype n] [DecidableEq n]
    {M : Submodule (Ô E) (n → 𝔸f E)} (h_le : M ≤ intVectors (Ô E) n)
    (h_index : submoduleIndex M (intVectors (Ô E) n) ≠ 0) :
    ∃ A : GL n (𝔸f E), colLattice (Ô E) A.val = M := by
  exact ⟨finiteIndexBasis h_le h_index, colLattice_finiteIndexBasis h_le h_index⟩

end Filling
end PoincareMap

end
end

end ColumnLatticeBases
