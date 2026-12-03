module

public import NumberTheory.NumberFields.General.Algebra.AdicCompletion

/-! # Derived completeness of modules: adic completion, approximation and products -/

open MatrixAlgebra NumberFields

namespace NumberFields.Variety.IsDerivedComplete
end NumberFields.Variety.IsDerivedComplete

@[expose] public section

namespace Existence.Variety
open NumberFields.Variety

open Function Ideal

variable {W : Type*} [CommRing W] {π : W} {X E F : Type*}
  [AddCommGroup X] [Module W X] [AddCommGroup E] [Module W E]

open NumberFields.Variety.IsDerivedComplete in
/-- A π-adically complete module is derived π-complete. -/
lemma _root_.NumberFields.Variety.IsDerivedComplete.of_isAdicComplete (h_complete : IsAdicComplete (span {π}) X) :
    IsDerivedComplete π X :=
  ⟨Fact.out, Fact.out⟩

open NumberFields.Variety.IsDerivedComplete in
/-- Successive approximation. Let `f : E → X` be a linear map of derived π-complete modules and
`g : F → X` a family whose image lies in `f E + π • g F`. Then the image of `g` lies in `f E`. -/
lemma _root_.NumberFields.Variety.IsDerivedComplete.exists_apply_eq_of_approx (hX : IsDerivedComplete π X)
    (hE : IsDerivedComplete π E) (f : E →ₗ[W] X) (g : F → X)
    (h_approx : ∀ x : F, ∃ (e : E) (y : F), g x = f e + π • g y) (x : F) :
    ∃ e : E, f e = g x :=
  mem_range_of_approx (s := ⟨hE.surjective⟩) (i := ⟨hX.injective⟩) f (fun e ↦ map_smul f π e) g
    h_approx x

open NumberFields.Variety.IsDerivedComplete in
lemma _root_.NumberFields.Variety.IsDerivedComplete.pi {ι : Type*} (h : IsDerivedComplete π X) :
    IsDerivedComplete π (ι → X) :=
  -- `shiftDiff` acts on sequences in `ι → X` coordinate by coordinate
  (swap_bijective.comp h.comp_left).comp swap_bijective

end Existence.Variety
