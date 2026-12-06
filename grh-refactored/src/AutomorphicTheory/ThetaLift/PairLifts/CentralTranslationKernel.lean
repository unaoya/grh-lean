module

public import AutomorphicTheory.ThetaLift.PairLifts.CentralTranslationAction
public import AutomorphicTheory.Weil.DualPair.ScalarAction

/-!
# Central translations of the pair-lift kernel

## Main definitions and results

The normalized translation at `z⁻¹` sends the kernel at `g` to the kernel
at `g * z` and fixes the class-sum pair lift. If all class stabilizers are
trivial, summing the translates along class representatives sends a form
orthogonal to the pair lift into the kernel of descent.

## Notions from other files

`LValueData` supplies the kernel, the lift and the descent.
`normalizedCentralOp` is central translation weighted by the kernel character.

## Relation to the literature

Source: undetermined.
-/

open AutomorphicForm ClassField MatrixAlgebra NumberFields UnitaryGroups Weil

@[expose] public section


open Exchange

noncomputable section

namespace ThetaLift.LValueData

open Matrix Submodule Seesaw

variable {E n : Type} [Field E] [CMType E]
  [Fintype n] [DecidableEq n] (Y : LValueData E n)

variable [WeilData E]

/-- For lift data `Y` and `z`, `g` in `Gf E Unit` (the finite adelic `U(1)`), the normalized
translation `normalizedCentralOp` at `z⁻¹` carries the theta kernel at `g`, as a form on `U(n)`
(`kernelForm`), to the kernel at `g * z`. -/
lemma normalizedCentralOp_kernelForm (z g : Gf E Unit) :
    Y.normalizedCentralOp z⁻¹ (Y.kernelForm g) = Y.kernelForm (g * z) := by
  -- `z⁻¹` is the scalar `ν = det z⁻¹`, and the pair of scalars `(ν, ν)` acts in the Weil
  -- representation on `blockDatum` by a number. So translating the kernel by `ν` on `U(n)` amounts
  -- to translating it by `z` on `U(1)`, up to the scalar in `Y.normalizedCentralOp`.
  let ν : unitary (𝔸f E) := U.det (by simp) z⁻¹
  have hν : scalarFin Unit ν = z⁻¹ := by ext; simp [ν, Gf.atPlace, scalarFin, U.det]
  let χ : ℂ := Y.descentPair.charV.val (detFin 1 z⁻¹)
  have h_datum :
      pairWeilFinite (stdSpace E Unit) (stdSpace E n) Y.descentPair.charW Y.descentPair.charV
        (z⁻¹, scalarFin n ν) Y.descentPair.blockDatum = χ⁻¹ • Y.descentPair.blockDatum := by
    simp [← hν, ThetaLift.Seesaw.pairWeilFinite_scalarFin, χ, Prod.mk_one_one]
  refine Subtype.ext ?_
  ext k : 2
  change χ • Y.kernelValue 1 Y.descentPair.blockDatum g (k * scalarFin n ν) =
    Y.kernelValue 1 Y.descentPair.blockDatum (g * z) k
  simpa [χ, kernelValue, ← mul_apply_eq_comp, ← map_mul, eq_inv_smul_iff₀, smul_mulVec] using
    congrArg (fun f ↦ Y.kernelValue 1 f.val (g * z) k) h_datum

/-- The normalized central translations fix `Y.pairLift`, the class-sum normalization of
the theta lift of the constant function `1`. -/
lemma normalizedCentralOp_pairLift (z : Gf E Unit) :
    Y.normalizedCentralOp z Y.pairLift = Y.pairLift :=
  calc Y.normalizedCentralOp z Y.pairLift
      = stdClassSum Y.chosenLevel fun g ↦ Y.normalizedCentralOp z (Y.kernelForm g) :=
        map_classSum _ _
    _ = stdClassSum Y.chosenLevel fun g ↦ Y.kernelForm (g * z⁻¹) := by
        simp [← normalizedCentralOp_kernelForm]
    _ = Y.pairLift := (Y.pairLift_eq_stdClassSum_translate z⁻¹).symm

/-- Let `Y` be data for a theta lift from `U(1)` to the definite `U(n)` over the CM field `E`,
with space of algebraic forms `Y.descentPair.FormV` on `U(n)`, lift `Y.pairLift`, and
`T z = Y.normalizedCentralOp z` the translation by the scalar `z ∈ U(1)(𝔸_f) = Gf E Unit` times
the value of the character `Y.descentPair.charV` at `z`. Let all stabilisers `classAut` of `U(1)` at
the chosen level be trivial, and let `s c` represent the class `c` modulo the rational points `Γf`
and that level. If `y` is orthogonal to `Y.pairLift`, then the descent
`Y.descentPair.normalizedDescent` from `U(n)` to `U(1)`, the adjoint of the lift, kills
`∑ c, T (s c) y`. -/
lemma sum_normalizedCentralOp_mem_ker_normalizedDescent
    (h_aut : ∀ g : Gf E Unit, classAut stdRatPoints Y.chosenLevel g = ⊥)
    {s : StdClasses Y.chosenLevel → Gf E Unit}
    (hs : ∀ c : StdClasses Y.chosenLevel,
      DoubleCoset.mk (stdSpace E Unit).Γf Y.chosenLevel (s c) = c)
    {y : Y.descentPair.FormV} (hy : y ∈ (ℂ ∙ Y.pairLift)ᗮ) :
    ∑ c : StdClasses Y.chosenLevel, Y.normalizedCentralOp (s c) y ∈
      Y.descentPair.normalizedDescent.ker := by
  -- At `(x, g)` the descent is the inner product with `Y.kernelForm g`, and the translates of this
  -- kernel add up to `Y.pairLift`.
  funext ⟨x, g⟩
  have h_lift := Y.pairLift_eq_sum_kernelForm h_aut hs
  have h_translate :
      ∑ c : StdClasses Y.chosenLevel, Y.normalizedCentralOp (s c)⁻¹ (Y.kernelForm g) =
        Y.pairLift := by
    rw [← Y.normalizedCentralOp_pairLift g⁻¹, h_lift, map_sum]
    simp only [normalizedCentralOp_kernelForm, mul_comm' g]
  calc Y.descentPair.normalizedDescent (∑ c, Y.normalizedCentralOp (s c) y) (x, g)
      = inner ℂ (∑ c, Y.normalizedCentralOp (s c)⁻¹ (Y.kernelForm g)) y := by
        simp only [normalizedDescent_eq_inner_kernelForm, inner_sum, sum_inner,
          inner_normalizedCentralOp]
    _ = 0 := by
        rw [h_translate]
        exact mem_orthogonal_singleton_iff_inner_right.1 hy

end ThetaLift.LValueData

end
