module

public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelN.EmbeddedMatrices

/-!
# Diagonal points at the auxiliary level prime

The local diagonal matrix with last entry `N` specifies the level lattice. The dual lattice
uses the inverse diagonal modification on the complementary places.

## Relation to the literature

Source: undetermined.
-/

open AutomorphicForm NumberFields UnitaryGroups

@[expose] public section


noncomputable section

namespace AutomorphicForm.IsSplitLevel

open Matrix MatrixAlgebra SemilocalField

variable {E : Type} [Field E] [CMType E] {N : ℕ} [Fact N.Prime]
  (P : Finset (FinPlace E)) [IsSplitLevel P N]

/-- Embed the diagonal matrix with last entry `N` at the places of `P` in `S`. -/
abbrev levelDiagonalPoint (n : Type) [Fintype n] [DecidableEq n] (S : Finset (FinPlace E)) :
    Gf E (n ⊕ Unit) :=
  embedGL (diagN (P := P) n S)

/-- Invert the diagonal modification at the places of `P` outside `S`. -/
abbrev dualLevelDiagonalPoint (n : Type) [Fintype n] [DecidableEq n] (S : Finset (FinPlace E)) :
    Gf E (n ⊕ Unit) :=
  levelDiagonalPoint P n S * (levelDiagonalPoint P n P)⁻¹

/-- Conjugate the split-place embedding by the finite adelic point `δ`. -/
def conjugatedLevelEmbedding {n : Type} [Fintype n] [DecidableEq n] (δ : Gf E n) :
    GL n (LocProd P) →* Gf E n :=
  (MulAut.conj δ).toMonoidHom.comp embedGL

omit [Fact N.Prime] in
/-- A local matrix read in the basis given by `δ` acts by conjugation with `δ`. -/
@[simp]
lemma conjugatedLevelEmbedding_apply {n : Type} [Fintype n] [DecidableEq n]
    (δ : Gf E n) (a : GL n (LocProd P)) :
    conjugatedLevelEmbedding P δ a = δ * embedGL a * δ⁻¹ := rfl

open scoped Classical in
/-- The extended embedding reads the diagonal at its place in `P`. The last entry is `N` if
that place belongs to `S` and `1` otherwise. -/
lemma map_adeleExtension_levelDiagonalPoint (n : Type) [Fintype n] [DecidableEq n]
    (S : Finset (FinPlace E)) (ι : E →+* ℂ_[N]) (hι : placeOfEmb ι ∈ P) :
    GeneralLinearGroup.map (adeleExtension ι) (levelDiagonalPoint P n S).val =
      diagGL fun i : n ⊕ Unit ↦ if i.isLeft then 1 else
        if placeOfEmb ι ∈ S then .mk0 ↑N NeZero.out else 1 := by
  let w := placeOfEmb ι
  let φ := placeOfEmbExtension ι
  have h_factor (g : Gf E (n ⊕ Unit)) :
      GeneralLinearGroup.map (adeleExtension ι) g.val =
        GeneralLinearGroup.map φ (g.atPlace w) := rfl
  have h_at : (levelDiagonalPoint P n S).atPlace w = diagGL fun i : n ⊕ Unit ↦
      if i.isLeft then 1 else if w ∈ S then .mk0 (N : LocField w) NeZero.out else 1 :=
    atPlace_embedGL_diagN (n := n) (S := S) ⟨w, hι⟩
  rw [h_factor, h_at, Units.ext_iff]
  by_cases hS : w ∈ S <;> simp [w, hS, apply_ite Units.val, apply_ite φ]

end AutomorphicForm.IsSplitLevel
