module

public import AutomorphicTheory.Weil.HeisenbergRepresentation.HeisenbergModel
public import Foundations.Analysis.General.Analysis.HolomorphicIntegrals
public import NumberTheory.NumberFields.Adelic.FiniteAdeles.Basic
public import NumberTheory.NumberFields.Adelic.AdelicMatrixSpaces.FrameCoordinates
public import Foundations.Analysis.General.Analysis.FourierCharacters

section HeisenbergModel

open Analysis MatrixAlgebra NumberFields

@[expose] public section

noncomputable section

section Heisenberg

open MeasureTheory ComplexConjugate

variable (W : Type*) [AddCommGroup W] [TopologicalSpace W]

namespace Weil.Heisenberg

variable {W} [MeasurableSpace W]
  (H : Heisenberg W) (μ : outParam (Measure W)) (e : outParam (W → ℂ))

end Weil.Heisenberg

end Heisenberg

section HeisenbergBasic

open MeasureTheory Complex

namespace Weil.Heisenberg

variable {W : Type*} [AddCommGroup W] [TopologicalSpace W] {H : Heisenberg W}
  {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  (R : H.Rep X) (x y : W) (w : X) {mW : MeasurableSpace W} {μ : Measure W} {e : W → ℂ}

end Weil.Heisenberg

end HeisenbergBasic

namespace Weil.Heisenberg.Rep

variable {W : Type*} [AddCommGroup W] [TopologicalSpace W]
  {H : Heisenberg W} [MeasurableSpace W]
  {μ : MeasureTheory.Measure W} {e : W → ℂ}
  {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] (R : H.Rep X)
  {G : Type*} [Group G] [TopologicalSpace G] [DistribMulAction G W] [ContinuousSMul G W]
  {c : G → G → ℂ} (A : H.MultiplierAction μ e G c) (g : G)

end Weil.Heisenberg.Rep

section Model

open MeasureTheory ComplexConjugate Subtype LinearMap DFunLike

namespace Weil.Heisenberg

variable {W : Type*} [AddCommGroup W] [TopologicalSpace W]
  (H : Heisenberg W) [MeasurableSpace W] [IsTopologicalAddGroup W] [BorelSpace W]
  [SecondCountableTopology W] {μ : Measure W}
  {e : W → ℂ} [he : IsVacuum H μ e]
  {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y]

variable [μ.IsAddHaarMeasure]

namespace IsVacuum

variable {H} (x : W) (v w : Model H)

section

omit [μ.IsAddHaarMeasure]

end

section

omit [μ.IsAddHaarMeasure]

end

end IsVacuum

variable {H} [CompleteSpace X]
  (R : H.Rep X) (T : X →L[ℂ] Y) (x : W) (v w : IsVacuum.Model H) (f : X) [CompleteSpace Y]

namespace IsVacuum

/-- Schur's lemma for a single form: if W is locally compact, a bounded sesquilinear form B on the
reproducing space that is invariant under all ρ(x) is B(vac, vac) times the inner product. -/
lemma form_eq_mul_modelInner [LocallyCompactSpace W] (B : Model H →L⋆[ℂ] Model H →L[ℂ] ℂ)
    (hB_inv : ∀ (x : W) (f g : Model H), B (heisenbergOp x f) (heisenbergOp x g) = B f g)
    (v w : Model H) : B v w = B vacElem vacElem * modelInner v w := by
  -- A single form is the integral of a constant family against a point mass.
  simpa using integral_form_eq_mul_modelInner (ν := .dirac ()) (fun _ : Unit ↦ B)
    (fun f g ↦ integrable_const (B f g)) (by simpa using hB_inv) v w

end IsVacuum

end Weil.Heisenberg

end Model

end
end

end HeisenbergModel
