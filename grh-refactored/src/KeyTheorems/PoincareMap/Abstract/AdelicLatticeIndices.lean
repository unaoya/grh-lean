module

public import KeyTheorems.PoincareMap.Adelic.Reduction.LatticeCovolumes
public import NumberTheory.NumberFields.Adelic.SemilocalAnalysis.LocalFactors

/-!
# Indices of scalar multiples of an adelic lattice

For a unit `c` of the finite adeles lying in `Ô`, the index of `c Ô^ι` in `Ô^ι` is
`[Ô : c Ô] ^ card ι`. Here `genIndex c` is the index `[Ô : c Ô]`.

## Relation to the literature

Source: undetermined. General facts on indices of scalar multiples of adelic lattices; no reference
is recorded here.
-/

open Analysis ClassField Existence MatrixAlgebra NumberFields UnitaryGroups

@[expose] public section

open PoincareMap

namespace PoincareMap.BesselSeriesData

open Fintype Matrix NumberField Pointwise

variable {ι E : Type*} [Fintype ι]
variable [Field E] [NumberField E] [IsCMField E] [HasPrimitiveRoot5040 E] {c : (𝔸f E)ˣ}

/-- The index of `c Ô^ι` in the lattice `intVectors (Ô E) ι = Ô^ι` of integral vectors of finite
adeles is `[Ô : c Ô] ^ card ι` (`genIndex c = [Ô : c Ô]`), for a unit `c` of the finite adeles that
lies in `Ô`. -/
lemma submoduleIndex_smul_intVectors (hc : ↑c ∈ Ô E) :
    submoduleIndex (c • intVectors (Ô E) ι) (intVectors (Ô E) ι) = genIndex c.val ^ card ι := by
  classical
  -- `c Ô^ι` is the lattice spanned by the columns of the scalar matrix `c • 1`, whose determinant
  -- is `c ^ card ι`.
  simpa [colLattice, c.smul_def] using!
    submoduleIndex_colLattice_intVectors (n := ι) (M := c • 1) (.smul hc .one)

omit [Fintype ι] in
/-- For a unit `c` of the finite adeles that lies in `Ô`, the index of `c Ô^ι` in `Ô^ι` is not
zero. -/
lemma submoduleIndex_smul_ne_zero [Finite ι] (hc : (c : 𝔸f E) ∈ Ô E) :
    submoduleIndex (c • intVectors (Ô E) ι) (intVectors (Ô E) ι) ≠ 0 := by
  let : Fintype ι := Fintype.ofFinite ι
  exact_mod_cast (submoduleIndex_smul_intVectors hc).trans_ne (pow_pos (genIndex_pos c) _).ne'

end PoincareMap.BesselSeriesData
