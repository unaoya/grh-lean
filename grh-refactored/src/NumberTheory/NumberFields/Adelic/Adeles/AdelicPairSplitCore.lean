module

public import Foundations.LinearAlgebra.General.LinearAlgebra.IntegralLattices
public import NumberTheory.NumberFields.Adelic.FiniteAdeles.FiniteAdeleCompletions

/-! # Explicit pair splitting over valued fields and finite adeles -/

open MatrixAlgebra NumberFields

@[expose] public section

namespace NumberFields
end NumberFields
namespace MatrixAlgebra.ValuationPairOps
open NumberFields

open Valued NumberField RestrictedProduct

variable {E : Type*} [Field E] [NumberField E]

/-- Regard the full product of the local integers as an integral restricted product. -/
noncomputable def integralFamily (f : ∀ w : FinPlace E, LocInt w) : Ô E :=
  ⟨structureMap LocField (fun w ↦ LocInt w) .cofinite f, mem_Ô.2 fun w ↦ (f w).property⟩

/-- Split a pair of finite adeles by applying the field formula at every place. All three
coefficient families are integral at every place and hence define finite adeles. -/
noncomputable def finAdele : ValuationPairOps (Ô E) :=
  fun a b ↦
    let s (w : FinPlace E) := ofValuationSubring (LocInt w) (a w) (b w)
    ⟨integralFamily (fun w ↦ (s w).e), integralFamily (fun w ↦ (s w).x),
      integralFamily (fun w ↦ (s w).z),
      Subtype.ext (DFunLike.ext _ _ fun w ↦ congrArg Subtype.val (s w).idem),
      DFunLike.ext _ _ fun w ↦ (s w).left_eq,
      DFunLike.ext _ _ fun w ↦ (s w).right_eq⟩

end MatrixAlgebra.ValuationPairOps
namespace NumberFields
end NumberFields
