module

public import AutomorphicTheory.ThetaLift.EdgePairs.Evaluation
public import AutomorphicTheory.ThetaLift.EdgePairs.FiniteZeroTermVacuum
public import AutomorphicTheory.ThetaLift.EdgePairs.EvaluatedTensors
public import Representations.DiscreteSeries.YoungDiagram.General.BlockIndex
public import Representations.DiscreteSeries.YoungDiagram.General.ColumnBasis

/-!
# Coordinates and level classes for finite pair evaluation

Coordinate orders on the three stages give the product order used for the
adapted point of a double lift. If the two edge data are invariant under
their successive pairs of levels, `evaluatedPairDatum L a b g' f f'` equals
`evaluatedPairDatum L a b g f f'` whenever the three right level classes agree.

## Relation to the literature

Source: new. These coordinate orders and the compatibility with the finite
level classes are used in the paired evaluations of the lift chain.
-/

open AutomorphicForm ClassField DiscreteSeries NumberFields ThetaLift UnitaryGroups Weil

@[expose] public section


open Exchange

noncomputable section

namespace ThetaLift.Seesaw

/-- Number the initial block by its supplied order and the other coordinates by their
block and position within that block. -/
def blockIndexCoordinateNumber {S : Type} {r : ℕ} (ν : S ≃ Fin r) (t j : ℕ) :
    BlockIndex S (Fin t) j ↪ ℕ :=
  (BlockIndex.equivSum ν j).toEmbedding.trans
    (sumIndexNumber ⟨Fin.val, Fin.val_injective⟩
      (productIndexNumber ⟨Fin.val, Fin.val_injective⟩ ⟨Fin.val, Fin.val_injective⟩))

/-- Number the initial columns by their indices and give the last column its own index. -/
def columnBasisCoordinateNumber (n : ℕ) : ColumnBasisIndex n ↪ ℕ :=
  sumIndexNumber ⟨Fin.val, Fin.val_injective⟩ ⟨fun _ ↦ 0, fun _ _ _ ↦ Subsingleton.elim _ _⟩

/-- Combine the orders of the even stages and then pair their order with that of the odd stage. -/
def pairAmbientCoordinateNumber {S : Type} {r : ℕ} (ν : S ≃ Fin r) (t i : ℕ) :
    ((BlockIndex S (Fin t) (2 * i) ⊕ BlockIndex S (Fin t) (2 * i + 2)) ×
      BlockIndex S (Fin t) (2 * i + 1)) ↪ ℕ :=
  productIndexNumber
    (sumIndexNumber (blockIndexCoordinateNumber ν t (2 * i)) (blockIndexCoordinateNumber ν t (2 * i + 2)))
    (blockIndexCoordinateNumber ν t (2 * i + 1))

open Space Weil.Seesaw
open scoped TensorProduct

/-- Level invariance of the two edge data makes their finite evaluation depend only
on the three right level classes. -/
theorem evaluatedPairDatum_eq_of_levelClasses
    {E ι ι' ι'' n n' n'' : Type} [Field E] [CMType E] [WeilData E]
    [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] [Fintype ι''] [DecidableEq ι'']
    [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] [Fintype n''] [DecidableEq n'']
    {ε : ι → ℤˣ} {ε' : ι' → ℤˣ} {ε'' : ι'' → ℤˣ}
    {δ : n → ℤˣ} {δ' : n' → ℤˣ} {δ'' : n'' → ℤˣ}
    {V : Space E ι ε} {V' : Space E ι' ε'} {V'' : Space E ι'' ε''}
    {U : Space E n δ} {U' : Space E n' δ'} {U'' : Space E n'' δ''}
    (L : 𝒮 (V'.hom (flipSum V V'')) →ₗ[ℂ]
      (U.hom U').finitePart ⊗[ℂ] (U'.hom U'').finitePart)
    (a b : AutChar E) (g g' : Gf E ι × Gf E ι' × Gf E ι'')
    (f : (V.hom V').finitePart) (f' : (V'.hom V'').finitePart)
    {J : Subgroup (Gf E ι)} {J' : Subgroup (Gf E ι')} {J'' : Subgroup (Gf E ι'')}
    (h₀ : (g.1 : Gf E ι ⧸ J) = g'.1) (h₁ : (g.2.1 : Gf E ι' ⧸ J') = g'.2.1)
    (h₂ : (g.2.2 : Gf E ι'' ⧸ J'') = g'.2.2)
    (h_fix : ∀ (u : J) (v : J'), liftWeilFin a (↑u, ↑v) f = f)
    (h_fix' : ∀ (v : J') (w : J''), liftWeilFin b (↑v, ↑w) f' = f') :
    evaluatedPairDatum L a b g' f f' = evaluatedPairDatum L a b g f f' := by
  let u : J := ⟨g.1⁻¹ * g'.1, QuotientGroup.eq.1 h₀⟩
  let v : J' := ⟨g.2.1⁻¹ * g'.2.1, QuotientGroup.eq.1 h₁⟩
  let w : J'' := ⟨g.2.2⁻¹ * g'.2.2, QuotientGroup.eq.1 h₂⟩
  let r : Gf E ι × Gf E ι' × Gf E ι'' := (↑u, ↑v, ↑w)
  have h_mul : g' = g * r := by
    apply Prod.ext
    · simp [r, u]
    · apply Prod.ext
      · simp [r, v]
      · simp [r, w]
  rw [h_mul]
  exact evaluatedPairDatum_mul_of_fixed L a b g r f f' (h_fix u v) (h_fix' v w)

end ThetaLift.Seesaw

end
