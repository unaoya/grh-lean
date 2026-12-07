module

public import GaloisRepresentations.PadicHodge.Kisin.FrameTheorem
public import GaloisRepresentations.PadicHodge.Kisin.Modules
public import GaloisRepresentations.PadicHodge.Kisin.PeriodMatrixFrame
public import GaloisRepresentations.PadicHodge.Kisin.RadiusLemma

section FrameTheorem

open Analysis AutomorphicForm ClassField Existence FormalSeries MatrixAlgebra NumberFields PadicHodge ThetaFunction UnitaryGroups

@[expose] public section

section FrameTheorem

namespace PadicHodge.Lift.KummerChart.JumpLattice
open ClassField.Lift NumberFields.Lift

open Period Pointwise Submodule Set FrobGroup Module FaithfulSMul Matrix Algebra MulSemiringAction
  Finset LinearMap TensorProduct algebraMap
open Chart hiding φ

variable {p : ℕ} [ThePrime p] [Γ : GroupOverGp p]
  {k : KummerChart Γ} {O : Coeffs} {L : JumpLattice O}

namespace Frame

end Frame

/-- For a jump lattice `L` (a finite free `O`-module with a `Γ`-action, crystalline over `Γ'` of the
Kummer chart `k`), the Kisin module is free over `S`. This module consists of the x in `kisinAinf`
on which all `Γ'`-equivariant forms take values in the field `valueField 0`. -/
lemma free_kisinModule : Module.Free k.S L.kisinModule := by
  -- The family `v` is linearly independent over `Ainf`, hence over `S`, and spans the module.
  obtain ⟨v, h_span_S, -, h_indep⟩ := exists_span_eq_kisinModule_linearIndependent (L := L)
  rw [← h_span_S]
  exact .of_basis (Basis.span (h_indep.restrict_scalars' k.S))

end PadicHodge.Lift.KummerChart.JumpLattice

end FrameTheorem
end

end FrameTheorem
