module

public import AutomorphicTheory.ThetaLift.DescentPair.Gluing.ChosenPlaceResidues
public import Foundations.LinearAlgebra.General.LinearAlgebra.RowStabilizers
public import AutomorphicTheory.ThetaLift.DescentPair.PointForms

/-!
# Theta kernels on the two blocks

The theta kernels (`Weil.modKernelStdSpace`) of the space `O.W` of a descent pair `O`
(`ThetaLift.DescentPair`) with the standard definite space `I_m` on the indices `m` are packaged in two
ways.

* `New.Rows.kernelVector`: the vector of conjugate kernels for a basis of polynomials in the columns
  of sign `-1`. It is used for `V°`.
* `New.Rows.kernelClassSum`: the kernel with the polynomial of a vector `y h` in the columns of sign
  `1`, summed over the classes `h` of level `New.Rows.rowFixingLevel`. It is used for `V″`.

`AutomorphicForm.fockLetters` and `AutomorphicForm.letterPoly` substitute for each variable the sum of the variables at the
basis vectors of `O.W` of a given sign and number.

## Relation to the literature

Source: undetermined. The kernel on the first block is summed over the classes fixing
the prescribed residue rows and columns.
-/

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section

open Exchange

noncomputable section

namespace New.Rows
open AutomorphicForm.Rows MatrixAlgebra.Rows ThetaLift.Rows UnitaryGroups.Rows Weil.Rows

section MemberKernels

variable {E r n m : Type} [Field E] [CMType E] [Fintype r] [DecidableEq r] [Fintype n] [Fintype m]
  [DecidableEq m] [WeilData E] (O : DescentPair E r n) (b : AutChar E)

/-- The vector whose i-th coordinate is the conjugate theta kernel of (W, I_m) at (g, h), with
datum Ψ modulo 𝔪 and the basis polynomial `nablaBasis ℂ _ κ i` of weight κ put into the columns of
sign `-1`. The characters `O.charW` and `b` of U(1)(𝔸) are those that the kernel takes for W and for
I_m. -/
def kernelVector (𝔪 : Modulus E) (Ψ : Matrix m r 𝔪.ResidueRing → ℂ)
    (κ : NumberField.InfinitePlace E → ℕ → ℕ) (g : G E O.signs) (h : Gf E m)
    (i : WeylIndex m κ) : ℂ :=
  star (modKernelStdSpace O.W O.charW b 𝔪 Ψ
    (fockLetters O.signs O.numbering (-1) (nablaBasis ℂ _ κ i))
    g h)

/-- At index `i`, the kernel vector evaluates the conjugate theta kernel of the basis polynomial. -/
lemma kernelVector_apply (𝔪 : Modulus E) (Ψ : Matrix m r 𝔪.ResidueRing → ℂ)
    (κ : NumberField.InfinitePlace E → ℕ → ℕ) (g : G E O.signs) (h : Gf E m)
    (i : WeylIndex m κ) :
    kernelVector O b 𝔪 Ψ κ g h i =
      star (modKernelStdSpace O.W O.charW b 𝔪 Ψ
        (fockLetters O.signs O.numbering (-1) (nablaBasis ℂ _ κ i)) g h) := rfl

/-- The level that fixes the rows `w`: the integral points (elements of `stdLevel E m`) whose
reduction modulo `ϖ² Q` has the columns of the identity matrix off `e`, and whose reduction `A`
modulo `ϖ²` satisfies `w A = w`. Here `ϖ` generates the product of the chosen places of `S`, and `Q`
is the product of its twist places. -/
abbrev rowFixingLevel {c : Type} (S : LevelPlaces E) (w : Matrix c m S.chosenModulusSq.ResidueRing)
    (e : r ↪ m) : Subgroup (Gf E m) :=
  (S.levelModulus 2).levelOfSubgroup (Exchange.rowStabilizer reduceToChosenModulusSq w e)

omit [DecidableEq r] [WeilData E] in
/-- A point at the row-fixing level is an integral point whose reduction fixes the prescribed
columns and the prescribed rows. -/
lemma mem_rowFixingLevel_iff {c : Type} (S : LevelPlaces E)
    (w : Matrix c m S.chosenModulusSq.ResidueRing) (e : r ↪ m) {g : Gf E m} :
    g ∈ rowFixingLevel S w e ↔ ∃ k : stdLevel E m,
      Exchange.FixesColsOff e ((S.levelModulus 2).reductionGL k).val ∧
        w * ((S.levelModulus 2).reductionGL k).val.map reduceToChosenModulusSq = w ∧
        (k : Gf E m) = g := by
  constructor
  · rintro ⟨k, ⟨h_cols, h_rows⟩, rfl⟩
    exact ⟨k, h_cols, h_rows, rfl⟩
  · rintro ⟨k, h_cols, h_rows, rfl⟩
    exact ⟨k, ⟨h_cols, h_rows⟩, rfl⟩

/-- The sum, over the classes h of level `New.Rows.rowFixingLevel` for `w` and `e`, of the theta
kernel of (W, I_m) at (g, h), with the characters `O.charW` of W and `b` of I_m. The polynomial is
that of y(h) in the columns of sign `1`. The datum `Exchange.columnDatum` at `σ` modulo `ϖ² Q` is
`χ (det of the rows e of σ)` if `w σ ≡ w (1; 0)` modulo `ϖ²` and `0` otherwise, where `χ`, the
`charOfTamePart`, is the product of the characters `O.tamePart w` of the residue fields at the
places. -/
def kernelClassSum {c : Type} (w : Matrix c m O.chosenModulusSq.ResidueRing) (e : r ↪ m)
    (y : Gf E m → WeylIndex m O.colsPlus → ℂ) (g : G E O.signs) : ℂ :=
  stdClassSum (rowFixingLevel O.toLevelPlaces w e) fun h ↦
    modKernelStdSpace O.W O.charW b (O.levelModulus 2)
      (Exchange.columnDatum (Modulus.charOfTamePart (O.levelModulus 2) O.tamePart) reduceToChosenModulusSq w
        e)
      (letterPoly O.signs O.numbering 1 O.colsPlus (y h)) g h

variable {O} in
/-- Scaling the polynomial coefficients at every class by `c` scales the kernel class sum by `c`. -/
lemma kernelClassSum_smul {a : Type}
    (w : Matrix a m O.chosenModulusSq.ResidueRing) (e : r ↪ m)
    (c : ℂ) (y : Gf E m → WeylIndex m O.colsPlus → ℂ) (g : G E O.signs) :
    kernelClassSum O b w e (fun h : Gf E m ↦ c • y h) g = c * kernelClassSum O b w e y g := by
  simp [kernelClassSum, mul_classSum, ← modKernelBilin_apply]

end MemberKernels

end New.Rows

end
