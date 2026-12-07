module

public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelM.ChosenIdeles
public import AutomorphicTheory.AutomorphicForm.Spaces.GradedLattices
public import AutomorphicTheory.AutomorphicForm.Spaces.StandardLines
public import NumberTheory.ClassField.SplittingCharacters.WeilArithmeticData
public import Representations.DiscreteSeries.YoungDiagram.General.BlockIndex

/-! # Gradings and lattices in a tower of lifts -/

open AutomorphicForm DiscreteSeries MatrixAlgebra NumberFields UnitaryGroups Weil

@[expose] public section


noncomputable section

namespace DiscreteSeries

/-- Number the initial block by `base` and the following blocks of size `t`
by their position followed by their coordinate within the block. -/
def BlockIndex.equivFin {S : Type} {r t : ℕ} (base : S ≃ Fin r) (m : ℕ) :
    BlockIndex S (Fin t) m ≃ Fin (r + m * t) :=
  ((BlockIndex.equivSum base m).trans
    ((Equiv.refl (Fin r)).sumCongr finProdFinEquiv)).trans finSumFinEquiv

end DiscreteSeries

namespace UnitaryGroups.Grading

open Matrix

/-- A standard space has a grading of length zero with generic character
constant one, for any numbering of its basis. -/
@[simps indexEquiv]
def ofIsStd {E I X : Type} [Field E] [CMType E] [Fintype I] [DecidableEq I]
    [Fintype X] [DecidableEq X] {ε : I → ℤˣ} {V : Space E I ε} {N : E}
    (hV : V.IsStd) (e : X ≃ I) (hN : N ≠ 0 ∧ star N = N) : Grading V N X 0 where
  indexEquiv := (Equiv.sumEmpty X (Fin 0)).trans e
  gram_eq := hV.std_induction (funext₂ (by simp [gradedGram, Matrix.one_apply]))
  N_ne_zero_and_star_eq := hN
  genericConst := ⟨1, by simp⟩

end UnitaryGroups.Grading

namespace NumberFields

open Ideal WeilData Valued
open scoped NumberField

/-- Self-duality of the Weil idele gives the valuation of the inverse different
generator after division by the conjugate generator of the chosen-place modulus. -/
lemma valuation_neg_inv_j_mul_norm_mul_different_eq_divideByStarGeneratorIdele
    {E : Type} [Field E] [CMType E] [WeilArithmeticData E]
    (a δ : 𝓞 E) (ha : a ≠ 0)
    (h_apart : ∀ w : FinPlace E, a ∈ w.asIdeal → a ∉ (star w).asIdeal)
    {M : ℕ} (h_norm : a * star a = (M : 𝓞 E))
    (h_different : differentIdeal ℤ (𝓞 E) = span {δ}) (w : FinPlace E) :
    let b := divideByStarGeneratorIdele a ha h_apart WeilData.α
    v (((-(WeilData.j * (M * δ) : E)⁻¹ : E) : 𝔸f E) w) =
      v ((b.val * star b.val) w) := by
  intro b
  let j : E := WeilData.j
  let α : (𝔸f E)ˣ := WeilData.α
  have h_delta : w.valuation E δ =
      .exp (-multiplicity w.asIdeal (differentIdeal ℤ (𝓞 E))) := by
    rw [w.valuation_of_algebraMap, h_different,
      w.intValuation_eq_exp_neg_multiplicity (ne_zero_of_differentIdeal_eq_span h_different)]
  have h_unit : v ((algebraMap E (𝔸f E) j * α.val * star α.val : 𝔸f E) w) *
      w.valuation E δ = 1 := by
    refine (congrArg₂ HMul.hMul (WeilData.self_dual w) h_delta).trans ?_
    rw [← WithZero.exp_add, add_neg_cancel, WithZero.exp_zero]
  have h_at : (((-(j * (M * δ) : E)⁻¹ : E) : 𝔸f E) w) =
      algebraMap E (LocField w) (-(j * (M * δ) : E)⁻¹) := rfl
  rw [h_at, v_algebraMap_eq_valuation, Valuation.map_neg, map_inv₀, map_mul, map_mul]
  refine inv_eq_of_mul_eq_one_right ?_
  calc
    _ = w.valuation E j * v ((α.val * star α.val : 𝔸f E) w) * w.valuation E δ := by
      rw [valuation_norm_divideByStarGeneratorIdele a ha h_apart α h_norm w]
      simp only [b, α, mul_assoc, mul_comm, mul_left_comm]
    _ = 1 := by simpa [v_algebraMap_eq_valuation, mul_assoc] using h_unit

end NumberFields


namespace UnitaryGroups.Grading

open scoped NumberField

/-- A finite basis given by the graded basis times an integral matrix spans
the corresponding graded lattice. -/
lemma spansLattice_of_intGL_mul
    {E X ι : Type*} [Field E] [CMType E] [DecidableEq X]
    [Fintype ι] [DecidableEq ι] {ε : ι → ℤˣ} {N : E} {s : ℕ} {V : Space E ι ε}
    (Y : Grading V N (X ⊕ Unit) s) (a π : (𝔸f E)ˣ) (u : unitary (𝔸f E))
    (g : intGL ι (Ô E))
    (h_basis : V.xFin.val = AutomorphicForm.gradedLatticeBasis Y.indexEquiv a π u *
      (g : GL ι (𝔸f E)).val) :
    Y.SpansLattice a π u :=
  ⟨g.val, g.prop, h_basis⟩

end UnitaryGroups.Grading

end
