module

public import NumberTheory.NumberFields.Adelic.Hecke.Basic
public import Foundations.LinearAlgebra.Base
public import Foundations.Analysis.General.Measure.HaarNormalisation

section Basic

open Analysis MatrixAlgebra

@[expose] public section

noncomputable section

namespace NumberFields.Variety

open MonoidAlgebra Submodule QuotientGroup Representation

variable {G : Type*} (k : Type*) [Group G] [CommRing k]

end NumberFields.Variety

namespace NumberFields

section HeckeDefs

open DoubleCoset MeasureTheory Subgroup IsLocallyConstant

variable (A G W : Type*) [Group G] [CommSemiring A] [AddCommMonoid W] [Module A W]

variable {A G W} (π : Representation A G W) (Γ K H : Subgroup G)

/-- A level vector `y` belongs to the image of the idempotent `P` exactly when `P y = y`. -/
lemma mem_projectedLevelSpace_iff {χ : K →* A} {P : Module.End A (levelSpace π K χ)}
    (hP : IsIdempotentElem P) {y : ↥(levelSpace π K χ)} :
    y ∈ projectedLevelSpace π K χ P hP ↔ P y = y :=
  LinearMap.IsIdempotentElem.mem_range_iff hP

end HeckeDefs

end NumberFields

end
end

end Basic
