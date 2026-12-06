module

public import AutomorphicTheory.AutomorphicForm.Adelic.AutomorphicForms.AutomorphicAsAlgebraic
public import AutomorphicTheory.AutomorphicForm.GLn.Dual
public import AutomorphicTheory.ThetaLift.Weil.Unramified.HeckeTransfer
public import AutomorphicTheory.ThetaLift.DescentPair.LevelResidues

/-!
# Descent pairs and their forms

A descent pair specifies a unitary space W, an embedding of its basis indices into those of the
larger definite space V, split places for the level, column multiplicities, and a character of
U(1)(𝔸). The forms on V carry the action of the residue groups at the chosen places and Hecke
operators at split places away from the level.
-/

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section


open Exchange

open Exchange

open PoincareMap

noncomputable section

namespace ThetaLift

/-!
## Descent pairs, their level and their lifts

Block 0 is the image of the embedding r ↪ n, block 1 the rest (`MatrixAlgebra.rangeParabolic`).

* `ThetaLift.DescentPair.HasLiftHeckePolynomial`: a form on V has the Hecke polynomials of a lift of a
  given eigensystem.
-/

section DescentPair

open Matrix NumberField ComplexConjugate Fintype Subgroup Space WeilData Rows Sum

variable (E r n : Type) [Field E] [CMType E] [Fintype r] [DecidableEq r] [Fintype n] [DecidableEq n]
  [WeilData E]

/-! ### Descent pairs and their forms on V -/

/-- A descent pair: places M and Q, a space W of rank r with an index `numbering` on its basis
vectors, an embedding of indices into n > r, column multiplicities k⁺ and k⁻, and a character
μ = `u1Char` whose tame part is trivial off M and Q. -/
structure DescentPair extends LevelPlaces E where
  /-- The signs of the basis vectors of `W` at the infinite places. -/
  signs : r → ℤˣ
  /-- The hermitian space `W` of rank `r` with the given signs, as a `UnitaryGroups.Space`. -/
  W : Space E r signs
  /-- The embedding of the index set of the basis of `W` in that of `V = I_n`. -/
  incl : r ↪ n
  /-- An index for each basis vector of `W`; under `ThetaLift.DescentPair.FitsParams` it numbers the
  vectors within each sign. -/
  numbering : r → ℕ
  /-- k⁺: the number of columns of height `i` of the partition at `τ` for the sign `1`, as a
  function of `τ` and `i`. -/
  colsPlus : InfinitePlace E → ℕ → ℕ
  /-- k⁻: the number of columns of height `i` of the partition at `τ` for the sign `-1`, as a
  function of `τ` and `i`. -/
  colsMinus : InfinitePlace E → ℕ → ℕ
  /-- The character μ of `U(1)(𝔸)`, trivial on rational points. -/
  u1Char : AutChar E
  /-- The weight of `u1Char`, an integer for each infinite place. -/
  weight : InfinitePlace E → ℤ
  /-- The tame part of `u1Char`, a character ψ_w of the residue field for each finite place w. -/
  tamePart : ∀ w : FinPlace E, MulChar (ResField w) ℂ
  /-- The character `u1Char` has weight `weight` and tame part `tamePart`. -/
  hasWeight : u1Char.HasWeight weight tamePart
  /-- The tame part is trivial at every place other than the chosen places of `M` and `Q`. -/
  tame_eq_one : ∀ w : FinPlace E, w ∉ toLevelPlaces.places → tamePart w = 1
  /-- `W` has smaller rank than `V`: `r < n`. -/
  rank_lt : card r < card n

namespace DescentPair

attribute [instance] hasWeight

variable {E r n} (O : DescentPair E r n)

/-- The level of the descent pair: the elements of K₀ whose reductions modulo the places of M fix
the basis vectors indexed by `incl`, and whose reductions modulo the places of Q preserve the span
of the other basis vectors. -/
abbrev levelGroup : Subgroup (Gf E n) := levelOf O.placeAt
  (descentResidueLevel O.toLevelPlaces O.incl)

open scoped Classical in
/-- The block datum Ψ_bl as a function of families X of residue matrices: it is the product over
w ∈ Q of ψ_w(det of the rows of X_w indexed by `incl`) if X_w is the inclusion matrix of `incl` at
every w in M, else 0. -/
def residueBlockDatum (X : ∀ i : O.ChosenIndex ⊕ O.TwistIndex,
  Matrix n r (ResField (O.placeAt i))) : ℂ :=
  if ∀ i : O.ChosenIndex, X (Sum.inl i) = inclMatrix (ResField (O.placeAt (inl i))) O.incl then
    ∏ i : O.TwistIndex, O.tamePart (O.placeAt (inr i)) ((X (Sum.inr i)).submatrix O.incl id).det
  else 0

/-- The column numbers (τ, i) ↦ k⁺(τ, i) + k⁻(τ, n − i) of the highest weight of the forms on
V = I_n, with n the rank of V. -/
abbrev columnCount : InfinitePlace E → ℕ → ℕ := mixedWeight n O.colsPlus O.colsMinus

/-- For an infinite place τ, the integer −∑_{1 ≤ i < n} k⁻(τ, i), the power of the determinant in
the highest weight of the forms on V. -/
abbrev detExp (τ : InfinitePlace E) : ℤ := -((∑ i ∈ Finset.Ico 1 (card n), O.colsMinus τ i :) : ℤ)

/-- The character of `ThetaLift.descentResidueLevel` sending g to ∏_{w ∈ Q} ψ_w⁻¹(det g_{w,00}). Here
g_{w,00} is the diagonal block of the component of g at w on the basis vectors indexed by `incl`
(block 0 of `MatrixAlgebra.rangeParabolic`). It is multiplicative because these components are block
triangular. -/
def residueLevelChar : descentResidueLevel O.toLevelPlaces O.incl →* ℂ where
  toFun g := ∏ i : O.TwistIndex,
    O.tamePart⁻¹ (O.placeAt (inr i)) ((g.val (Sum.inr i)).val.submatrix O.incl O.incl).det
  -- `elim_inr` would change the residue field in the type of the matrix, so `simp` leaves it out.
  map_one' := by simp [-elim_inr]
  map_mul' g h := by
    -- On the opposite parabolic the first block of a product is the product of the first blocks.
    obtain ⟨-, h_parabolic⟩ := (mem_descentResidueLevel_iff O.toLevelPlaces O.incl).1 g.prop
    simp [submatrix_mul_of_mem_rangeParabolic _ (h_parabolic _), Finset.prod_mul_distrib, -elim_inr]

omit [WeilData E] in
/-- `O.residueLevelChar g` is the product over the places w = `O.placeAt (inr i)` of Q of
`O.tamePart⁻¹` at w, applied to the determinant of the block of the component of g at w on the basis
vectors indexed by `O.incl`. -/
lemma residueLevelChar_apply (g : descentResidueLevel O.toLevelPlaces O.incl) :
    O.residueLevelChar g = ∏ i : O.TwistIndex,
      O.tamePart⁻¹ (O.placeAt (inr i)) ((g.val (Sum.inr i)).val.submatrix O.incl O.incl).det := rfl

omit [WeilData E] in
/-- The character `ThetaLift.DescentPair.residueLevelChar` is invariant under conjugation by the image of
`ThetaLift.firstBlockHom`, as it only reads the components at the places of Q. -/
lemma residueLevelChar_firstBlockHom_conj (s : O.ChosenGL r)
    (x : descentResidueLevel O.toLevelPlaces O.incl) :
    O.residueLevelChar
        ⟨(firstBlockHom O.toLevelPlaces O.incl s)⁻¹ * x * firstBlockHom O.toLevelPlaces O.incl s,
          firstBlockHom_conj_mem_descentResidueLevel O.toLevelPlaces O.incl s x.prop⟩ =
      O.residueLevelChar x := by
  simp only [residueLevelChar_apply, firstBlockHom_conj_apply_inr]

/-- The character of `ThetaLift.DescentPair.levelGroup` obtained by reduction modulo the places of M and Q
followed by `ThetaLift.DescentPair.residueLevelChar`. -/
abbrev levelChar : levelOf O.placeAt (descentResidueLevel O.toLevelPlaces O.incl) →* ℂ :=
  O.residueLevelChar.comp (levelOf.reduction O.placeAt (descentResidueLevel O.toLevelPlaces O.incl))

/-- Analytic forms on the source space `W` of a descent pair, of doubled Harish–Chandra
parameter `l`. -/
abbrev FormW (l : InfinitePlace E → r → ℤ) : Type :=
  O.W.Form (FormKernel.ofHC l O.signs)

/-- Algebraic forms on V = I_n of weight (`O.columnCount`, `O.detExp`) whose level fixes the basis
vectors indexed by `incl` modulo the places of M and the span of the other basis vectors modulo the
places of Q, with character ∏_Q ψ_w⁻¹(det g₀₀), g₀₀ the diagonal block on `incl`. -/
abbrev FormV : Type := O.LevelForm (descentResidueLevel O.toLevelPlaces O.incl) O.residueLevelChar
  O.columnCount O.detExp

/-- The representation of ∏_{w∈M} GL_r(k_w) on the vectors of π on which
`ThetaLift.DescentPair.levelGroup` acts by `ThetaLift.DescentPair.levelChar`. An element g acts by ∏_w ψ_w(det
g_w) times π of a lift of the family equal to diag(g_w, 1) at M and to 1 at Q. -/
def chosenGLRep {W : Type*} [AddCommGroup W] [Module ℂ W] (π : Representation ℂ (Gf E n) W) :
    Representation ℂ (O.ChosenGL r)
      (levelSpace π (levelOf O.placeAt (descentResidueLevel O.toLevelPlaces O.incl)) O.levelChar)
        where
  toFun g := (∏ i : O.ChosenIndex, O.tamePart (O.chosenPlace i) (g i).val.det) •
    levelRep π O.residueLevelChar (firstBlockHom O.toLevelPlaces O.incl)
      (fun s x ↦ ⟨firstBlockHom_conj_mem_descentResidueLevel O.toLevelPlaces O.incl s x.prop,
        O.residueLevelChar_firstBlockHom_conj s x⟩) g
  map_one' := by simp
  map_mul' := by simp [← smul_mul_smul, Finset.prod_mul_distrib]

/-- The representation `ThetaLift.DescentPair.chosenGLRep` on right translation of algebraic forms
(`AutomorphicForm.algFormRep`): the action of ∏_M GL_r(k_w) on the forms on V. -/
def formAction : Representation ℂ (O.ChosenGL r) O.FormV :=
  O.chosenGLRep (algFormRep O.columnCount O.detExp)

/-! ### Splitting characters and the theta kernel -/

/-- The character ν_W of U(1)(𝔸) attached to W: `upsilonU1` raised to the number r₋ of basis
vectors of W with sign −1. It belongs to the standard splitting character υ^{2r₋ − r} of W, with υ
the character of the Weil data. -/
abbrev charW : AutChar E := upsilonU1 ^ Exchange.negCount O.signs

/-- The character ν_V = μ·υ^{⌊n/2⌋} of U(1)(𝔸) attached to V, for μ the character of the descent
pair, υ that of the Weil data and n the rank of V. For even n it belongs to the splitting character
of V that is the base change of μ (`Weil.Exchange.spaceChar_rankTwist`). -/
abbrev charV : AutChar E := rankTwist O.u1Char n

/-- The theta kernel of the pair (W, I_n) of the descent pair, with the characters
`ThetaLift.DescentPair.charW` and `ThetaLift.DescentPair.charV`. -/
abbrev pairThetaKernel : ThetaKernel (𝒮 (O.W.hom (stdSpace E n))) O.W (stdSpace E n) :=
  pairThetaKer O.W (stdSpace E n) O.charW O.charV

/-! ### Hecke polynomials -/

/-- For split w with w, w̄ off M and Q, the operator H_w(X) = ∑_{i≤n} (−X)^i q^{i(i−1)/2} T_{w,i} on
the forms on V, with q the norm of w. -/
def heckePolyOnForms {w : FinPlace E} (hw : star w ≠ w) (hS : w ∉ O.places.conjClosure) (X : ℂ) :
    Module.End ℂ O.FormV :=
  (heckePolyOp (algFormRep O.columnCount O.detExp) hw X).restrict fun y hy ↦ by
    -- `y` is spherical at `w`, so each `T_{w,j}` keeps its level and character.
    have h_sph : y ∈ sphericalAt (algFormRep O.columnCount O.detExp) w :=
      LevelPlaces.LevelForm.mem_sphericalAt ⟨y, hy⟩ hS
    simp [heckePolyOp, heckePolyEval, sum_mem, Submodule.smul_mem,
      heckeSplit_mem_levelSpace hw _ h_sph levelOf_le_stdLevel hy]

omit [WeilData E] in
/-- Let w be split with w, w̄ off M and Q. If a form y on V, viewed as a function on the finite
points, is spherical at w and the Hecke polynomial at each T acts on it by p(T)
(`AutomorphicForm.HasHeckePolynomial`), then `ThetaLift.DescentPair.heckePolyOnForms` at X sends y to p(X) • y. -/
lemma heckePolyOnForms_eq_smul {w : FinPlace E} (hw : star w ≠ w)
    (hS : w ∉ O.places.conjClosure) {y : O.FormV} {p : ℂ → ℂ}
    (hy : HasHeckePolynomial (rightRegular ℂ (Gf E n) (WeylIndex n O.columnCount → ℂ)) hw p
      y.val.val) (X : ℂ) :
    O.heckePolyOnForms hw hS X y = p X • y := by
  obtain ⟨-, h_eigen⟩ := hy
  -- The inclusion of algebraic forms commutes with the Hecke operators.
  have h_incl : (heckePolyOp (algFormRep O.columnCount O.detExp) hw X y.val).val =
      heckePolyOp (rightRegular ℂ (Gf E n) (WeylIndex n O.columnCount → ℂ)) hw X y.val.val :=
    map_heckePolyOp (Submodule.subtype _) X fun _ _ ↦ rfl
  exact Subtype.ext (Subtype.ext (h_incl.trans (h_eigen X)))

/-- The difference of ranks t = n − r = dim V − dim W of the descent pair. -/
abbrev rankDiff (_ : DescentPair E r n) : ℕ := card n - card r

/-- The complex number q^{1−n+r/2} υ(ϖ_w)^{r−2r₋}, with υ the character of the Weil data, q the
norm of w, ϖ_w the chosen uniformiser and r₋ the number of minus signs of W. -/
def liftHeckeRoot (w : FinPlace E) : ℂ := (O.charW.frobValue r w * w.q ^ (O.rankDiff - 1))⁻¹

/-- At each split w with w, w̄ off M and Q, y is spherical with Hecke polynomial
∏_{l<n−r} (1 − q^l νT) · H_{z(w)}(q^{n−r} νT/ν'). Here q is the norm of w, H_{z(w)} is the rank r
polynomial `AutomorphicForm.heckePolyEval` with eigenvalues z(w), and ν, ν' are the `ClassField.AutChar.frobValue` of
the characters `O.charW`, `O.charV` in ranks r, n. -/
def HasLiftHeckePolynomial (y : O.FormV) (z : FinPlace E → ℕ → ℂ) : Prop :=
  ∀ (w : FinPlace E) (hw : star w ≠ w), w ∉ O.places.conjClosure →
    HasHeckePolynomial (rightRegular ℂ (Gf E n) (WeylIndex n O.columnCount → ℂ)) hw
      (fun T : ℂ ↦ SiegelWeil.qPochhammer w.q O.rankDiff (O.charW.frobValue r w * T) *
        heckePolyEval r w (z w) (w.q ^ O.rankDiff * O.charW.frobValue r w / O.charV.frobValue n w *
          T))
      y.val.val

end DescentPair

end DescentPair

end ThetaLift

end
