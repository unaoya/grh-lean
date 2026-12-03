module

public import New.LowerBound.ChainDeterminants.FirstTriangleLift

/-!
# The lifts and transposed lifts along the triangle

The joint harmonics for the left and reversed pairs give the maps between `(i, n + 1)` and
`(i + 1, n)`. A finite Fourier transform compares their data.
-/

open New Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section

open Exchange

open PoincareMap

noncomputable section

section TriangleArrows

open MeasureTheory Matrix Complex ComplexConjugate Fintype LinearMap

namespace New

open Rows Exchange WeilData Space Modulus SiegelWeil ComplexInnerProductSpace

variable {E N N' : Type} [Field E] [CMType E] [WeilData E] [Fintype N] [DecidableEq N] [Fintype N']
  [DecidableEq N'] {s : N → ℤˣ} {s' : N' → ℤˣ} (S : Space E N s) (T : Space E N' s') {I : Type*}

namespace Data

-- The index type of the node `(i, n + 1)` unfolds to a sum type, and `kernelPair l s false` to
-- `typeKernel l s`; rewriting below has to see through both.
attribute [local implicit_reducible] Data.GridIndex BlockIndex kernelPair

omit [CMType E] [WeilData E] [Fintype N] [DecidableEq N] [Fintype N'] [DecidableEq N'] in
/-- Every polynomial `P` is the signed transpose `flipPoly s t` of the polynomial obtained from some
`Q` by conjugating the coefficients. -/
lemma flipPoly_map_conj_involutive (s : N → ℤˣ) (t : N' → ℤˣ)
    (P : MvPolynomial (NumberField.InfinitePlace E × N × N') ℂ) :
    flipPoly s t (MvPolynomial.map conj (flipPoly t s (P.map conj))) = P := by
  -- The same map with the two sign vectors exchanged undoes it, because the signs square to `1`.
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p v hp =>
    have h_var : flipPoly s t (.map conj (flipPoly t s (.map conj (.X v)))) = .X v := by
      -- `zsmul_eq_mul` is excluded so that the two signs meet in one scalar
      simp [flipPoly, Int.cast_smul_eq_zsmul, pairSign, -zsmul_eq_mul, smul_smul, ← Units.val_mul,
        mul_comm (t _)]
    simp only [map_mul, hp, h_var]

/-! ### Left and reversed pairs, descents and ascents -/

variable {P : Parameters} (D : Data P) (z : Bool) (ϑ : D.MFoldTwist) (i n : ℕ)

/-- The kernels at infinity of the node `(i, n)` of the triangle: that of the parameter `gridParam`
for `b = false`, and that of its negative for `b = true`.
The abbreviation specializes `kernelPair` to the node. Its value at `false` reduces to the type
kernel of `TriangleForm`, and both values can be used directly in the hypotheses of `IsEdgeFamily`. -/
abbrev triangleKernel (b : Bool) : GInf D.E (D.gridSigns z i 0 n) → ℂ :=
  kernelPair (D.gridParam z i 0 n) (D.gridSigns z i 0 n) b

/-- The character of the left pairs that add the block `i + 1`, on a space with index type `M`: the
inverse of the character `gridChar ϑ (!z) (0 + i)` of the first lift `triangleLift z ϑ i 0` of row
`i`, times `upsilonU1` (the splitting character on the norm-one ideles) to the rank of the space. -/
abbrev leftPairChar (M : Type) [Fintype M] : AutChar D.E :=
  oppositeChar (D.gridChar ϑ (!z) (0 + i)) M

/-- The left pair uses the inverse edge character times the rank power of the splitting character. -/
lemma leftPairChar_eq (M : Type) [Fintype M] :
    D.leftPairChar z ϑ i M = (D.gridChar ϑ (!z) (0 + i) M)⁻¹ * upsilonU1 ^ card M :=
  oppositeChar_eq _ _

/-- Polynomial data at infinity for an edge from a node in column `n` to a node in column `n'`. -/
abbrev EdgePoly (n' : ℕ) : Type :=
  MvPolynomial (NumberField.InfinitePlace D.E × D.GridIndex z 0 n' × D.GridIndex z 0 n) ℂ

/-- The polynomial `Φ` makes an edge (`IsEdgeFamily`) along the left pair, from the node
`(i + 1, n)` to the node `(i, n + 1)`, with the characters `leftPairChar` of row `i`. -/
abbrev IsLeftPair (Φ : D.EdgePoly z n (n + 1)) : Prop :=
  IsEdgeFamily (fun ϑ : D.MFoldTwist ↦ D.leftPairChar z ϑ i) (D.triangleKernel z (i + 1) n)
    (D.triangleKernel z i (n + 1)) true Φ

/-- The polynomial `Φ` makes an edge along the reversed pair, from the node `(i, n + 1)` to the
node `(i + 1, n)`, each space with its character in `IsLeftPair`. -/
abbrev IsReversedPair (Φ : D.EdgePoly z (n + 1) n) : Prop :=
  IsEdgeFamily (fun ϑ : D.MFoldTwist ↦ D.leftPairChar z ϑ i) (D.triangleKernel z i (n + 1))
    (D.triangleKernel z (i + 1) n) true Φ

/-- The transposed lift along the left pair, from forms at the node `(i, n + 1)` to forms at the
node `(i + 1, n)`, with polynomial `Φ` and finite datum `Ψ`. -/
def triangleTransposedLift (Φ : D.EdgePoly z n (n + 1)) (Ψ : D.EdgeDatum z ϑ n (n + 1)) :
    D.TriangleForm z i (n + 1) →ₗ[ℂ] D.TriangleForm z (i + 1) n :=
  modTransposedLift (D.gridSpace (i + 1) z 0 n) (D.gridSpace i z 0 (n + 1)) (D.leftPairChar z ϑ i)
    Φ Ψ (typeKernel (D.gridParam z i 0 (n + 1)) (D.gridSigns z i 0 (n + 1)))
    (typeKernel (D.gridParam z (i + 1) 0 n) (D.gridSigns z (i + 1) 0 n))

/-- The left triangle edge uses the transposed theta lift with the indicated source and target. -/
lemma triangleTransposedLift_eq_modTransposedLift
    (Φ : D.EdgePoly z n (n + 1)) (Ψ : D.EdgeDatum z ϑ n (n + 1)) :
    D.triangleTransposedLift z ϑ i n Φ Ψ =
      modTransposedLift (D.gridSpace (i + 1) z 0 n) (D.gridSpace i z 0 (n + 1)) (D.leftPairChar z ϑ i)
        Φ Ψ (typeKernel (D.gridParam z i 0 (n + 1)) (D.gridSigns z i 0 (n + 1)))
        (typeKernel (D.gridParam z (i + 1) 0 n) (D.gridSigns z (i + 1) 0 n)) :=
  rfl

/-- The transposed lift along the reversed pair, from forms at the node `(i + 1, n)` to forms at the
node `(i, n + 1)`, with polynomial `Φ` and finite datum `Ψ`. -/
def triangleReversedLift (Φ : D.EdgePoly z (n + 1) n) (Ψ : D.EdgeDatum z ϑ (n + 1) n) :
    D.TriangleForm z (i + 1) n →ₗ[ℂ] D.TriangleForm z i (n + 1) :=
  modTransposedLift (D.gridSpace i z 0 (n + 1)) (D.gridSpace (i + 1) z 0 n) (D.leftPairChar z ϑ i)
    Φ Ψ (typeKernel (D.gridParam z (i + 1) 0 n) (D.gridSigns z (i + 1) 0 n))
    (typeKernel (D.gridParam z i 0 (n + 1)) (D.gridSigns z i 0 (n + 1)))

/-- The reversed triangle edge uses the transposed theta lift with the indicated source and target. -/
lemma triangleReversedLift_eq_modTransposedLift
    (Φ : D.EdgePoly z (n + 1) n) (Ψ : D.EdgeDatum z ϑ (n + 1) n) :
    D.triangleReversedLift z ϑ i n Φ Ψ =
      modTransposedLift (D.gridSpace i z 0 (n + 1)) (D.gridSpace (i + 1) z 0 n) (D.leftPairChar z ϑ i)
        Φ Ψ (typeKernel (D.gridParam z (i + 1) 0 n) (D.gridSigns z (i + 1) 0 n))
        (typeKernel (D.gridParam z i 0 (n + 1)) (D.gridSigns z i 0 (n + 1))) :=
  rfl

lemma triangleLift_eq_triangleDatumLift :
    D.triangleLift z ϑ i n = D.triangleDatumLift z ϑ i n
      (pointDatum (triangleModulus z ϑ).ResidueRing) :=
  rfl

variable {i n}

/-- The transposed lift `triangleTransposedLift` with finite datum `Ψ` equals the sum, over matrices
`η` modulo `triangleModulus z ϑ`, of `Ψ η` times the lift with the datum `Pi.single η 1`. -/
lemma triangleTransposedLift_eq_sum (Φ : D.EdgePoly z n (n + 1)) (Ψ : D.EdgeDatum z ϑ n (n + 1))
    (y : D.TriangleForm z i (n + 1)) :
    D.triangleTransposedLift z ϑ i n Φ Ψ y =
      ∑ η : Matrix (D.GridIndex z 0 (n + 1)) (D.GridIndex z 0 n) (triangleModulus z ϑ).ResidueRing,
        Ψ η • D.triangleTransposedLift z ϑ i n Φ (Pi.single η 1) y := by
  simp only [triangleTransposedLift_eq_modTransposedLift]
  exact modTransposedLift_eq_sum ..

/-- The reversed lift `triangleReversedLift` with finite datum `Ψ` equals the sum, over matrices `η`
modulo `triangleModulus z ϑ`, of `Ψ η` times the lift with the datum `Pi.single η 1`. -/
lemma triangleReversedLift_eq_sum (Φ : D.EdgePoly z (n + 1) n) (Ψ : D.EdgeDatum z ϑ (n + 1) n)
    (y : D.TriangleForm z (i + 1) n) :
    D.triangleReversedLift z ϑ i n Φ Ψ y =
      ∑ η : Matrix (D.GridIndex z 0 n) (D.GridIndex z 0 (n + 1)) (triangleModulus z ϑ).ResidueRing,
        Ψ η • D.triangleReversedLift z ϑ i n Φ (Pi.single η 1) y := by
  simp only [triangleReversedLift_eq_modTransposedLift]
  exact modTransposedLift_eq_sum ..

/-- The Fourier transform of the complex conjugate of a finite datum, a datum for the edge read
backwards. -/
def fourierDatum {n' : ℕ} (Ψ : D.EdgeDatum z ϑ n n') : D.EdgeDatum z ϑ n' n :=
  matrixFourier (triangleModulus z ϑ).primAddChar (star Ψ)

/-- The reversed datum is obtained by conjugating the finite datum and then applying the
matrix Fourier transform for the primitive character of the triangle modulus. -/
lemma fourierDatum_eq_matrixFourier {n' : ℕ} (Ψ : D.EdgeDatum z ϑ n n') :
    D.fourierDatum z ϑ Ψ = matrixFourier (triangleModulus z ϑ).primAddChar (star Ψ) :=
  rfl

/-- For `i + n < D.m`, the kernels, characters and polynomial of the lift from the node `(i, n)` to
the node `(i, n + 1)` form an edge (`IsEdgeFamily`). -/
lemma isEdgeFamily_triangleKernel (h_lt : i + n < D.m) :
    IsEdgeFamily (fun ϑ : D.MFoldTwist ↦ D.gridChar ϑ (!z) (n + i)) (D.triangleKernel z i n)
      (D.triangleKernel z i (n + 1)) false (D.gridHarmonic i false (!z) (n + i) z 0 n 0 (n + 1)) :=
  isEdgeFamily_of_paramsCorrespond _ false (fun ϑ ↦ gridChar_hasWeight ϑ (!z) (n + i) _)
    (fun ϑ ↦ gridChar_hasWeight ϑ (!z) (n + i) _)
    (D.paramsCorrespond_grid_succ_right z i 0 n D.m.zero_le (by omega) (.inr rfl))

/-- The joint harmonic from `(i + 1, n)` to `(i, n + 1)` uses the negatives of the
two grid parameters in that order and the weights of the opposite character. -/
noncomputable def leftTrianglePair (i n : ℕ) : D.EdgePoly z n (n + 1) :=
  jointHarmonic
    (fun τ : D.Φ ↦ card (D.GridIndex z 0 n) - D.gridWeight (!z) i (D.GridIndex z 0 n) τ)
    (fun τ : D.Φ ↦ card (D.GridIndex z 0 (n + 1)) - D.gridWeight (!z) i (D.GridIndex z 0 (n + 1)) τ)
    (-D.gridParam z (i + 1) 0 n) (-D.gridParam z i 0 (n + 1))
    (D.gridSigns z (i + 1) 0 n) (D.gridSigns z i 0 (n + 1))

/-- The polynomial `leftTrianglePair` satisfies the left edge condition when `i + n < m`. -/
lemma leftTrianglePair_spec (h_lt : i + n < D.m) :
    D.IsLeftPair z i n (D.leftTrianglePair z i n) := by
  have h : D.IsLeftPair z i n _ := isEdgeFamily_of_paramsCorrespond _ true (fun _ ↦ inferInstance)
    (fun _ ↦ inferInstance) (by rw [zero_add]; exact (D.paramsCorrespond_leftPair z h_lt).1)
  simpa only [zero_add, leftTrianglePair, sub_eq_add_neg, Pi.neg_apply, negIf] using h

/-- The joint harmonic from `(i, n + 1)` to `(i + 1, n)` uses the negatives of the
grid parameters in the reversed order, with the corresponding opposite weights. -/
noncomputable def reversedTrianglePair (i n : ℕ) : D.EdgePoly z (n + 1) n :=
  jointHarmonic
    (fun τ : D.Φ ↦ card (D.GridIndex z 0 (n + 1)) - D.gridWeight (!z) i (D.GridIndex z 0 (n + 1)) τ)
    (fun τ : D.Φ ↦ card (D.GridIndex z 0 n) - D.gridWeight (!z) i (D.GridIndex z 0 n) τ)
    (-D.gridParam z i 0 (n + 1)) (-D.gridParam z (i + 1) 0 n)
    (D.gridSigns z i 0 (n + 1)) (D.gridSigns z (i + 1) 0 n)

/-- The polynomial `reversedTrianglePair` satisfies the reversed edge condition. -/
lemma reversedTrianglePair_spec (h_lt : i + n < D.m) :
    D.IsReversedPair z i n (D.reversedTrianglePair z i n) := by
  have h : D.IsReversedPair z i n _ := isEdgeFamily_of_paramsCorrespond _ true (fun _ ↦ inferInstance)
    (fun _ ↦ inferInstance) (by rw [zero_add]; exact (D.paramsCorrespond_leftPair z h_lt).2)
  simpa only [zero_add, reversedTrianglePair, sub_eq_add_neg, Pi.neg_apply, negIf] using h

end Data

end New

end TriangleArrows

end
