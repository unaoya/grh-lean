module

public import AutomorphicTheory.ThetaLift.EdgePairs.FiniteZeroTermLattice
public import NumberTheory.NumberFields.Adelic.Adeles.AdelicPairSplitCore
public import Foundations.LinearAlgebra.General.LinearAlgebra.HermiteAlgorithm
public import AutomorphicTheory.Weil.DualPair.TwoEdges
public import AutomorphicTheory.Weil.DualPairIntegrals.AdaptedSplitting
public import AutomorphicTheory.ThetaLift.Weil.Periods.ConstantTerm
public import AutomorphicTheory.ThetaLift.Weil.Seesaw
public import AutomorphicTheory.Weil.TameAndSplittingCharacters.TameModulus
public import Representations.SchurModule.GLn.Branching.IntegralMap
public import AutomorphicTheory.Weil.DualPair.LevelModulus
public import Foundations.LinearAlgebra.General.LinearAlgebra.BlockEmbeddings
public import AutomorphicTheory.ThetaLift.Weil.CompactLift.ThetaKernelDefs
public import Representations.FiniteGL.Shintani.LabelCharacters
public import AutomorphicTheory.Weil.TameAndSplittingCharacters.SplitTameCharacters
public import Foundations.LinearAlgebra.General.LinearAlgebra.TensorChains
public import Representations.UnitaryGroups.Weil.Periods.Grading
public import AutomorphicTheory.AutomorphicForm.Adelic.AutomorphicForms.PAdicGauge
public import Foundations.LinearAlgebra.Adelic.Unitary.NegativeSignCounts
public import NumberTheory.ClassField.HeckeCharacter.AlgebraicValues
public import AutomorphicTheory.Weil.DualPair.WeilAction
public import AutomorphicTheory.ThetaLift.EdgePairs.GradeZeroSplitting
public import Representations.UnitaryGroups.Adelic.HermitianIsometries.IsotropicSplitting

/-!
# Data for two consecutive seesaw lifts

The data identify the grade-zero part of the sum of the outer spaces, with one construction for
an internal pair and one for the last pair.

## Relation to the literature

Source: undetermined.
-/

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields SchurModule ThetaFunction ThetaLift UnitaryGroups Weil

namespace UnitaryGroups.Space
end UnitaryGroups.Space
namespace UnitaryGroups.Space.Splitting
end UnitaryGroups.Space.Splitting
namespace ThetaLift.Seesaw
end ThetaLift.Seesaw
namespace ThetaLift.Seesaw.GradeZeroPart
end ThetaLift.Seesaw.GradeZeroPart

@[expose] public section


open Exchange

noncomputable section

namespace ThetaLift.Seesaw
open AutomorphicForm.Seesaw Weil.Seesaw

section EdgePair

open Matrix Kronecker Space Fintype Function Exchange Grading Splitting

variable {E ι ι' ι'' X X' X'' X₀ q : Type} [Field E] [CMType E] [WeilData E] [Fintype ι]
  [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] [Fintype ι''] [DecidableEq ι''] [Fintype X]
  [DecidableEq X] [Fintype X'] [DecidableEq X'] [Fintype X''] [DecidableEq X''] [Fintype X₀]
  [DecidableEq X₀] [Fintype q] [DecidableEq q] {ε : ι → ℤˣ} {ε' : ι' → ℤˣ} {ε'' : ι'' → ℤˣ}
  {s s' s'' : ℕ} {V : Space E ι ε} {V' : Space E ι' ε'} {V'' : Space E ι'' ε''} {N p : E}
  (Y : Grading V N X s) (Y' : Grading V' N X' s') (Y'' : Grading V'' N X₀ s'')

variable {w : ι → ℤ} (X'' q)

/-! ### Pairs of consecutive edges -/

/-- The adelic map (T*, T') from V' to V⁻ ⊕ V'', where T* is the adjoint of
`T = Y.stringMap Y' : V → V'` and `T' = Y'.stringMap Y'' : V' → V''`. -/
def stackedStringMap : Matrix (ι ⊕ ι'') ι' (𝔸 E) :=
  fromRows (V.formAdjoint V' (Y.stringMap Y')) (Y'.stringMap Y'')

/-- The finite part of `ThetaLift.Seesaw.stackedStringMap`, in the frame coordinates of Hom(V', V⁻ ⊕ V''),
multiplied by α⁻¹. -/
def stackedStringMapFin : (ι ⊕ ι'') × ι' → 𝔸f E :=
  finCoord (V'.homAtPoint (flipSum V V'') (stackedStringMap Y Y' Y''))

omit [WeilData E] in
/-- The map `Y.stringMap Y'` kills `X` and has image in the string, so the groups of `X`, `X'` fix
it. -/
lemma inclX_mul_stringMap_mul_inclX_inv (g : G E (1 : X → ℤˣ)) (g' : G E (1 : X' → ℤˣ)) :
    V'.ratCoordMatrix (Y'.inclX g') * Y.stringMap Y' * V.ratCoordMatrix (Y.inclX g)⁻¹ =
      Y.stringMap Y' := by
  simp [← map_inv, stringMap, reindex_equiv Y.indexEquiv, reindex_equiv Y'.indexEquiv,
    ratCoordMatrix_inclX, ← Matrix.ext_iff, Matrix.mul_apply, Matrix.one_apply]

/-- The strings of `Y`, `Y'`, `Y''` have lengths `s`, `s - 1` and `s - 1 - 1` (truncated
subtraction) with `s` odd, and `Y` and `Y'` have the same constant `genericConst`. -/
structure HasConsecutiveStrings (Y : Grading V N X s) (Y' : Grading V' N X' s')
    (Y'' : Grading V'' N X₀ s'') : Prop where
  /-- The string of `Y` has odd length. -/
  odd_length : Odd s
  /-- The string of `Y'` is one shorter than that of `Y`. -/
  length_middle : s' = s - 1
  /-- The string of `Y''` is one shorter than that of `Y'`, or both are empty. -/
  length_last : s'' = s' - 1
  /-- The gradings `Y` and `Y'` have the same constant for the generic character. -/
  c_eq : Y'.genericConst = Y.genericConst

/-- AdmissibleData for two consecutive lifts Y → Y' → Y'' with consecutive strings
(`ThetaLift.Seesaw.HasConsecutiveStrings`) and `card ι + card ι''` even. It identifies the grade-zero part
of V⁻ ⊕ V'' with X⁻ ⊕ X'' plus q hyperbolic planes, compatibly with U(X) × U(X₀) and with
`stackedStringMap`. -/
structure DoubleLiftData extends HasConsecutiveStrings Y Y' Y'' where
  /-- The part of grade zero of `V⁻ ⊕ V''` is the sum of hyperbolic planes indexed by `q` and of
  `I_X⁻ ⊕ I_{X''}`. -/
  zeroPart : GradeZeroPart (flipSum V V'')
    (hyperbolicSum q (flipSum (stdSpace E X) (stdSpace E X''))) (Y.gradeOf ⊕ᵥ Y''.gradeOf)
  /-- The dimensions of `V` and `V''` have even sum. -/
  even_card_add : Even (card ι + card ι'')
  /-- A homomorphism from the adelic unitary group of `I_{X₀}` to that of `I_{X''}`. -/
  embX : G (n := X₀) E 1 →* G (n := X'') E 1
  /-- The homomorphism preserves determinants. -/
  det_embX (k : G E (1 : X₀ → ℤˣ)) : (embX k).det = k.det
  /-- The inclusion of the part of grade zero intertwines `(g, k)`, acting on `V⁻ ⊕ V''` through `X`
  and `X₀`, with the element that is `1` on the planes, `g` on `X` and the image of `k` under the
  homomorphism on `X''`. -/
  intertwines (g : G E (1 : X → ℤˣ)) (k : G E (1 : X₀ → ℤˣ)) :
    fromBlocks (V.ratCoordMatrix (Y.inclX g)) 0 0 (V''.ratCoordMatrix (Y''.inclX k)) *
        zeroPart.incl.map toAdele = zeroPart.incl.map toAdele *
      (G.sum (s := hyperbolicSigns q) (1, G.sum (g.neg, embX k))).adeleMatrix
  /-- An injection of `q` into the basis indices of `V'` of grade one. -/
  gradeOne : q ↪ {l // Y'.gradeOf l = 1}
  /-- In the rows of grade zero, column `gradeOne k` of `stackedStringMap Y Y' Y''` is
  `Y'.genericConst` times the included second basis vector of the `k`-th plane. The columns outside
  the image of `gradeOne` vanish. -/
  stackedStringMap_apply (a : (q ⊕ q) ⊕ X ⊕ X'') (l : ι') :
    stackedStringMap Y Y' Y'' (zeroPart.index a) l = ∑ k : q, if l = gradeOne k then
      toAdele (zeroPart.incl (zeroPart.index a) (Sum.inl (Sum.inr k)) * Y'.genericConst) else 0

variable {X'' q Y Y' Y''}

variable (Y Y' Y'')

/-! ### The two kinds of pairs -/

/-- The pair data for strings of lengths s (odd, s ≠ 1), s − 1 and s − 2, with
`Y'.genericConst = Y.genericConst` and `card ι + card ι''` even: one hyperbolic plane, spanned by
the middle vectors z of Y and z' of Y'', is removed. -/
def middleDoubleLift (h_string : HasConsecutiveStrings Y Y' Y'') (h_card : Even (card ι + card ι''))
    (hs : s ≠ 1) : DoubleLiftData X₀ Unit Y Y' Y'' :=
  have h_odd : Odd s := h_string.odd_length
  have h_middle : s' = s - 1 := h_string.length_middle
  have h_last : s'' = s' - 1 := h_string.length_last
  have h_const : Y'.genericConst = Y.genericConst := h_string.c_eq
  -- `z` and `z'` are the middle string vectors of `V` and `V''`; `j` lists `X` and `X₀`.
  let z (_ : Unit) : ι ⊕ ι'' := Sum.inl (Y.indexEquiv (Sum.inr ⟨s / 2, by grind⟩))
  let z' (_ : Unit) : ι ⊕ ι'' := Sum.inr (Y''.indexEquiv (Sum.inr ⟨s'' / 2, by grind⟩))
  let j := Sum.map (Y.indexEquiv ∘ Sum.inl) (Y''.indexEquiv ∘ Sum.inl)
  { zeroPart :=
      { index := ⟨z ⊕ᵥ z' ⊕ᵥ j, by simp [j, z, z', Injective]⟩
        mem_range_index := by
          simp [j, z, z', ↓reindex_equiv Y.indexEquiv, ↓reindex_equiv Y''.indexEquiv, Fin.ext_iff,
            ← Embedding.toFun_eq_coe, sub_eq_zero]
          grind
        -- The hyperbolic plane has the basis `(z - z') / (2 N)`, `z + z'`.
        incl := fromCols (fromCols ((2 * N)⁻¹ • (inclMatrix E z - inclMatrix E z'))
          (inclMatrix E z + inclMatrix E z')) (inclMatrix E j)
        incl_eq_zero := by
          simp [j, z, z', ↓reindex_equiv Y.indexEquiv, ↓reindex_equiv Y''.indexEquiv, inclMatrix,
            Matrix.one_apply, sub_eq_zero]
          grind
        -- `z` has norm `N` in `V⁻` and `z'` has norm `-N`.
        gram_incl := by
          simp [j, z, z', Y.gram_eq, Y''.gram_eq, inclMatrix,
            conjTranspose_fromCols_eq_fromRows_conjTranspose, flipSpace, gradedGram, hyperbolicSum,
            ← Matrix.ext_iff, Matrix.mul_apply, Matrix.one_apply]
          grind [Y.N_ne_zero_and_star_eq]
        grade_add_eq_zero := by
          simp [↓reindex_equiv Y.indexEquiv, ↓reindex_equiv Y''.indexEquiv, Y.gram_eq, Y''.gram_eq,
            flipSpace, gradedGram]
          grind }
    toHasConsecutiveStrings := h_string
    even_card_add := h_card
    embX := MonoidHom.id (G E (1 : X₀ → ℤˣ))
    det_embX := by simp
    intertwines := by
      simp [j, z, z', ↓reindex_equiv Y.indexEquiv, ↓reindex_equiv Y''.indexEquiv,
        ratCoordMatrix_inclX, inclMatrix, fromCols_map, ← Matrix.ext_iff, Matrix.mul_apply,
        Matrix.one_apply]
    gradeOne := ⟨fun _ ↦ ⟨Y'.indexEquiv (Sum.inr ⟨s'' / 2, by grind⟩), by grind [gradeOf]⟩,
      by simp [Injective]⟩
    stackedStringMap_apply := by
      simp [j, z, z', ↓reindex_equiv Y'.indexEquiv, ↓Y.formAdjoint_apply Y', apply_ite star,
        stackedStringMap, stringMap, ← Embedding.toFun_eq_coe, inclMatrix, Matrix.one_apply,
        gradedGram, stringReversal]
      grind [Y.N_ne_zero_and_star_eq] }

/-- The pair data for s = 1 (so Y' and Y'' have no string), N = pp̄,
`Y'.genericConst = Y.genericConst` and `card ι + card ι''` even: no plane is removed, and z/p, z the
string vector of Y, is adjoined to X₀ as last basis vector of X''. -/
def lastDoubleLift (h_string : HasConsecutiveStrings Y Y' Y'') (h_card : Even (card ι + card ι''))
    (hp : p * star p = N) (hs : s = 1) : DoubleLiftData (X₀ ⊕ Unit) Empty Y Y' Y'' :=
  have h_middle : s' = s - 1 := h_string.length_middle
  have h_last : s'' = s' - 1 := h_string.length_last
  -- All indices have weight zero here: those of `X`, those of `X₀` and the string vector of `V`.
  let j := isEmptyElim ⊕ᵥ (Sum.inl ∘ Y.indexEquiv ∘ Sum.inl ⊕ᵥ (Sum.inr ∘
    Y''.indexEquiv ∘ Sum.inl ⊕ᵥ fun _ : Unit ↦ Sum.inl (Y.indexEquiv (Sum.inr ⟨0, hs.ge⟩))))
  { zeroPart :=
      { index := ⟨j, by simp [j, Injective]⟩
        mem_range_index := by
          simp [j, ↓reindex_equiv Y.indexEquiv, ↓reindex_equiv Y''.indexEquiv,
            ← Embedding.toFun_eq_coe, sub_eq_zero]
          grind
        incl :=
          of fun a b ↦ if a = j b then if b = Sum.inr (Sum.inr (Sum.inr ())) then p⁻¹ else 1 else 0
        incl_eq_zero := by
          simp [j, ↓reindex_equiv Y.indexEquiv, ↓reindex_equiv Y''.indexEquiv, sub_eq_zero]
          grind
        -- The string vector has norm `N = p * star p` in `V⁻`; divided by `p` it has norm `1`.
        gram_incl := by
          simp [j, Y.gram_eq, Y''.gram_eq, apply_ite star, flipSpace, gradedGram, hyperbolicSum,
            ← Matrix.ext_iff, Matrix.mul_apply, Matrix.one_apply]
          grind [Y.N_ne_zero_and_star_eq]
        grade_add_eq_zero := by
          simp [↓reindex_equiv Y.indexEquiv, ↓reindex_equiv Y''.indexEquiv, Y.gram_eq, Y''.gram_eq,
            flipSpace, gradedGram]
          grind }
    toHasConsecutiveStrings := h_string
    even_card_add := h_card
    -- `k` acts on `X₀` and fixes the last basis vector.
    embX := MonoidHom.comp (G.blockEmb (e := Equiv.refl (X₀ ⊕ Unit)) Sum.elim_one_one.symm)
      (MonoidHom.inl (G E (1 : X₀ → ℤˣ)) (G E (1 : Unit → ℤˣ)))
    det_embX := by simp [G.blockEmb, Subtype.ext_iff]
    intertwines := by
      simp [j, ↓reindex_equiv Y.indexEquiv, ↓reindex_equiv Y''.indexEquiv, Finset.univ_eq_empty,
        ratCoordMatrix_inclX, G.blockEmb, ← Matrix.ext_iff, Matrix.mul_apply, Matrix.one_apply]
    gradeOne := .ofIsEmpty
    stackedStringMap_apply := by
      simp [j, ↓reindex_equiv Y'.indexEquiv, ↓Y.formAdjoint_apply Y', Finset.univ_eq_empty,
        stackedStringMap, stringMap, ← Embedding.toFun_eq_coe, gradedGram, stringReversal]
      grind }

end EdgePair

end ThetaLift.Seesaw

end
