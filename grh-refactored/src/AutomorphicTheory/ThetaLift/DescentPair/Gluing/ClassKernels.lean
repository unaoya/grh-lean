module

public import AutomorphicTheory.ThetaLift.DescentPair.Gluing.ChosenPlaceResidues
public import Foundations.LinearAlgebra.General.LinearAlgebra.RowStabilizers
public import AutomorphicTheory.ThetaLift.DescentPair.PointForms

/-!
# Theta kernels on the two blocks

The theta kernels (`Weil.modKernelStdSpace`) of the space `O.W` of a descent pair `O`
(`ThetaLift.DescentPair`) with the standard definite space `I_m` on the indices `m` are used in three
forms.

* `ThetaLift.Rows.negativeColumnInclusionKernel`: the linear kernel with an inclusion datum and a
  polynomial in the columns of sign `-1`. For a descent pair, `ThetaLift.DescentPair.secondFactorKernel`
  uses the square of the chosen modulus.
* `ThetaLift.Rows.kernelVector`: the vector of conjugate kernels for a basis of polynomials in the columns
  of sign `-1`. It is used for `V°`.
* `ThetaLift.Rows.kernelClassSum`: the kernel with the polynomial of a vector `y h` in the columns of sign
  `1`, summed over the classes `h` of level `ThetaLift.Rows.rowFixingLevel`. It is used for `V″`.

`AutomorphicForm.fockLetters` and `AutomorphicForm.letterPoly` substitute the sum of the variables at
basis vectors of a given sign and number.

| Symbol | Meaning |
| --- | --- |
| `S`, `I_m` | Source Hermitian space and standard definite target |
| `𝔪`, `z` | Modulus and the embedding giving the inclusion matrix |
| `ord`, `κ` | Source basis numbering and column counts of the target weight |
| `g`, `x` | Source adelic point and target finite-adelic point |

## Relation to the literature

Source: undetermined. The kernel on the first block is summed over the classes fixing
the prescribed residue rows and columns.
-/

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section

open ThetaLift

open Exchange

open Exchange

noncomputable section

namespace ThetaLift.Rows

variable {E r m : Type} [Field E] [CMType E] [Fintype r] [DecidableEq r]
  [Fintype m] [DecidableEq m] [WeilData E] {s : r → ℤˣ}
  (S : Space E r s) (a b : AutChar E) (𝔪 : Modulus E) (z : r ↪ m)
  (ord : r → ℕ) (κ : NumberField.InfinitePlace E → ℕ → ℕ)

/-- The linear map `v ↦ θ[δ_{incl(z)}, letterPoly s ord (-1) κ v](g, x)` for `(S, I_m)`.
The datum is the delta function at the inclusion matrix for `z` modulo `𝔪`. -/
def negativeColumnInclusionKernel (g : G E s) (x : Gf E m) :
    (WeylIndex m κ → ℂ) →ₗ[ℂ] ℂ :=
  modKernelBilin S (stdSpace E m) a b 𝔪 g (1, x)
    (Pi.single (inclMatrix 𝔪.ResidueRing z) 1) ∘ₗ letterPoly s ord (-1) κ

/-- `negativeColumnInclusionKernel S a b 𝔪 z ord κ g x v` evaluates the kernel at the
polynomial in the columns of sign `-1` with Weyl coordinates `v`. -/
@[simp]
lemma negativeColumnInclusionKernel_apply (g : G E s) (x : Gf E m)
    (v : WeylIndex m κ → ℂ) :
    negativeColumnInclusionKernel S a b 𝔪 z ord κ g x v =
      modKernelStdSpace S a b 𝔪 (Pi.single (inclMatrix 𝔪.ResidueRing z) 1)
        (letterPoly s ord (-1) κ v) g x :=
  rfl

end ThetaLift.Rows

namespace ThetaLift.DescentPair

variable {E r n m : Type} [Field E] [CMType E] [Fintype r] [DecidableEq r] [Fintype n]
  [Fintype m] [DecidableEq m] [WeilData E] (O : DescentPair E r n) (b : AutChar E)

/-- The linear map `v ↦ θ[δ_{incl(z)}, letterPoly … v](g, x)` for the pair `(O.W, I_m)`.
The datum is the delta function at the inclusion matrix for `z` modulo `O.chosenModulusSq`,
and the polynomial uses the columns of sign `-1`. -/
def secondFactorKernel (z : r ↪ m) (g : G E O.signs) (x : Gf E m) :
    (WeylIndex m O.colsMinus → ℂ) →ₗ[ℂ] ℂ :=
  Rows.negativeColumnInclusionKernel O.W O.charW b O.chosenModulusSq z O.numbering O.colsMinus g x

/-- `O.secondFactorKernel b z g x v` is the theta kernel evaluated at the polynomial of `v`. -/
@[simp]
lemma secondFactorKernel_apply (z : r ↪ m) (g : G E O.signs) (x : Gf E m)
    (v : WeylIndex m O.colsMinus → ℂ) :
    secondFactorKernel O b z g x v =
      modKernelStdSpace O.W O.charW b O.chosenModulusSq
        (Pi.single (inclMatrix O.chosenModulusSq.ResidueRing z) 1)
        (letterPoly O.signs O.numbering (-1) O.colsMinus v) g x :=
  rfl

end ThetaLift.DescentPair

namespace ThetaLift.Rows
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

/-- The sum, over the classes h of level `ThetaLift.Rows.rowFixingLevel` for `w` and `e`, of the theta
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

end ThetaLift.Rows

end
