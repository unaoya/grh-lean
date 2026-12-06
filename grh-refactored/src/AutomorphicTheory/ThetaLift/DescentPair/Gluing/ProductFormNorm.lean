module

public import AutomorphicTheory.ThetaLift.DescentPair.Gluing.GluedLattices

/-!
# Conjugate Weyl norms of product forms

## Relation to the literature

Source: undetermined.
-/

open AutomorphicForm MatrixAlgebra NumberFields SchurModule ThetaLift UnitaryGroups

@[expose] public section

open ThetaLift

open Exchange

namespace ThetaLift.DescentPair

open AutomorphicForm.Rows LevelPlaces ThetaLift.Rows UnitaryGroups.Rows

variable {E r n N m a : Type} [Field E] [CMType E] [Fintype r] [DecidableEq r]
  [Fintype n] [DecidableEq n] [Fintype N] [DecidableEq N] [Fintype m] [DecidableEq m]
  {O : DescentPair E r n} {z : r ↪ m}

/-- The squared Weyl norm of a product form at any point is bounded by the product of the
squared norms of its two vectors times the squared order of the stabilizer of its support class.
The bound holds after applying any automorphism of `ℂ` to the coordinates. -/
lemma weylNormSq_evalForm_productForm_le
    (V : DividedSplitting N m a O z) (L : DividedLattice O) (h : Gf E N × Gf E m)
    (y : WeylIndex N O.colsPlus → ℂ) (η : WeylIndex m O.colsMinus → ℂ)
    (σ : ℂ ≃+* ℂ) (g : Gf E n) :
    weylNormSq (σ ∘ evalForm g (V.productForm L h y η)) ≤
      (Nat.card (classAut stdEmbFin.range O.levelGroup (U.block V.ε h * L.point)) : ℝ) ^ 2 *
        (weylNormSq (σ ∘ y) * weylNormSq (σ ∘ η)) := by
  obtain ⟨h_plus, h_minus⟩ := V.hasColumnsBelow
  let x := U.block V.ε h * L.point
  have h_map : σ ∘ cartanProduct V.ε 1 y η =
      cartanProduct V.ε 1 (σ ∘ y) (σ ∘ η) :=
    map_cartanProduct h_plus h_minus V.ε y η σ.toRingHom
  calc
    _ ≤ (Nat.card (classAut stdEmbFin.range O.levelGroup x) : ℝ) ^ 2 *
        weylNormSq (σ ∘ cartanProduct V.ε 1 y η) :=
      weylNormSq_deltaForm_le isOfFinOrder_level_char σ x _ g
    _ = _ := by
      rw [h_map, weylNormSq_cartanProduct h_plus h_minus]

end ThetaLift.DescentPair
