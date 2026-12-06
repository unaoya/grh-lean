module

public import AutomorphicTheory.ThetaLift.DescentPair.Gluing.ClassKernels
public import AutomorphicTheory.ThetaLift.Weil.HolomorphicTheta.HolomorphicData

/-!
# Rapid decrease for products with first-factor class sums

## Relation to the literature

Source: undetermined.
-/

open AutomorphicForm ClassField NumberFields SchurModule ThetaLift UnitaryGroups Weil

@[expose] public section


open Exchange

open ThetaLift.Rows Rows

noncomputable section

namespace ThetaLift.Rows
open ThetaLift.Rows Rows

open ThetaLift.Rows Weil.Rows Finset

/-- If `F` is rapidly decreasing and automorphic, so is its product with the
class sum of the first-factor theta kernels. -/
lemma mul_kernelClassSum_mem_rapidAutomorphicForm
    {E r n N a : Type} [Field E] [CMType E] [WeilData E]
    [Fintype r] [DecidableEq r] [Fintype n] [DecidableEq n]
    [Fintype N] [DecidableEq N]
    (O : DescentPair E r n) (b : AutChar E) {e : NumberField.InfinitePlace E → ℤ}
    (hb : b.HasWeight e O.tamePart) (M : Matrix a N O.chosenModulusSq.ResidueRing)
    (z : r ↪ N) (φ : Gf E N → WeylIndex N O.colsPlus → ℂ)
    {F : G E O.signs → ℂ} (hF : F ∈ O.W.RapidAutomorphicForm) :
    F * kernelClassSum O b M z φ ∈ O.W.RapidAutomorphicForm := by
  have h_tame (w : FinPlace E) (hw : w ∉ (O.levelModulus 2).places) :
      O.tamePart w = 1 := O.tame_eq_one w (places_levelModulus.ge.mt hw)
  simp only [kernelClassSum, classSum, finsum_eq_sum_of_fintype, Pi.mul_def,
    Finset.mul_sum, mul_smul_comm, ← Finset.sum_fn]
  refine O.W.RapidAutomorphicForm.toSubmodule.sum_mem fun h _ ↦ ?_
  rw [← Pi.smul_def]
  exact Submodule.smul_of_tower_mem _ _
    (mul_modKernel_mem_rapidAutomorphicForm hb h_tame hF _ _ (1, h.out))

end ThetaLift.Rows

end
