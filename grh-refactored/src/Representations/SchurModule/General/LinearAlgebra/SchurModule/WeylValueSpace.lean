module

public import Representations.SchurModule.General.LinearAlgebra.SchurModule.GramMatrix
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Normed.Lp.PiLp

/-!
# Hermitian spaces of Weyl coordinates

## Relation to the literature

Source: undetermined.
-/

@[expose] public section

noncomputable section

namespace SchurModule

variable {Φ : Type} [Fintype Φ] [DecidableEq Φ] (n : Type) [Fintype n] [DecidableEq n] (κ : Φ → ℕ → ℕ)

/-- The complex Weyl coordinates with the Hermitian metric given by the Weyl Gram matrix.
This is the general form of `New.Rows.SecondFactorFormValues`. -/
@[implicit_reducible] def WeylValueSpace : Type := WeylIndex n κ → ℂ

instance : NormedAddCommGroup (WeylValueSpace n κ) :=
  Matrix.toNormedAddCommGroup _ weylGramOver_posDef

instance : InnerProductSpace ℂ (WeylValueSpace n κ) := .ofCore (F := _ → ℂ) _

instance : Module.Finite ℂ (WeylValueSpace n κ) := .pi

variable {n κ}

/-- Sum the squared Weyl norms after applying `σ` to each coordinate of a finite tuple.
This is the general form of `New.Rows.formTupleNormSq`. -/
def WeylValueSpace.mappedNormSqSum {I : Type} [Fintype I]
    (σ : ℂ ≃+* ℂ) (ζ : PiLp 2 fun _ : I ↦ WeylValueSpace n κ) : ℝ :=
  ∑ i : I, weylNormSq (σ ∘ ζ i)

end SchurModule
