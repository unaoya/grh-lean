module

public import AutomorphicTheory.AutomorphicForm.General.LevelTrace
public import AutomorphicTheory.AutomorphicForm.Adelic.AutomorphicForms.RealConvolution
public import AutomorphicTheory.ThetaLift.Weil.Lift

/-!
# Level trace for the form representing a Bessel period

The integral against a form at a smaller level is a sum of Bessel periods
over the cosets of the two levels.

## Relation to the literature

Source: undetermined.
-/

open AutomorphicForm NumberFields SchurModule ThetaLift UnitaryGroups Weil

@[expose] public section


noncomputable section

namespace UnitaryGroups.Grading

open ComplexConjugate MeasureTheory UnitaryGroups.Space

variable {E ι X : Type} [Field E] [CMType E] [WeilData E]
  [Fintype ι] [DecidableEq ι] [Fintype X] [DecidableEq X]
  {s : ℕ} {N : E} {ε : ι → ℤˣ} {V : Space E ι ε}

/-- Pair the form at level `K` that represents the Bessel period of an
algebraic source form with a conjugate form at level `J`. The level trace
expands the pairing into periods indexed by `K / (J ∩ K)`. -/
theorem integral_mul_besselRieszMap
    (Y : Grading V N X s) (hs : Odd s) (J K : Subgroup (Gf E ι))
    [Fintype (K ⧸ J.subgroupOf K)]
    {κ : NumberField.InfinitePlace E → ℕ → ℕ} {e : NumberField.InfinitePlace E → ℤ}
    {e' : GInf E ε → ℂ} [FiniteDimensional ℂ (V.levelFormSubmodule e' K 1)]
    (A : Submodule ℂ (AlgForm (E := E) X κ e))
    (g : GInf E ε) (t : (WeylIndex X κ → ℂ) →ₗ[ℂ] ℂ) (φ : A)
    (z : V.Form (star e')) (hz : HasLevel z J) :
    J.relIndex K * ∫ x : G E ε,
      z x * (Y.besselRieszMap hs A (V.levelFormSubmodule e' K 1) g t φ).val x ∂V.quotMeasure =
      ∑ q : K ⧸ J.subgroupOf K,
        ∫ r : Y.besselGroup, Y.sourceFn t φ.val r * z (r.val * (g, q.out.val)) ∂Y.besselMeasure := by
  let B := Y.besselPeriodOn hs A (V.levelFormSubmodule e' K 1) g t
  let P := Y.besselRieszMap hs A (V.levelFormSubmodule e' K 1) g t φ
  have hTrace : HasLevel (z.levelTrace J K) K := Space.Form.hasLevel_levelTrace K hz
  let y : V.levelFormSubmodule e' K 1 :=
    ⟨conjForm (star_star _).symm (z.levelTrace J K),
      Space.mem_levelSpace_formRep_iff.2 fun u hu x ↦ congrArg star (hTrace u hu x)⟩
  have hy (x : G E ε) : conj (y.val x) = z.levelTrace J K x := Complex.conj_conj _
  have hP : HasLevel P.val K := Space.mem_levelSpace_formRep_iff.1 P.property
  change J.relIndex K * ∫ x : G E ε, z x * P.val x ∂V.quotMeasure = _
  calc
    _ = ∫ x, z.levelTrace J K x * P.val x ∂V.quotMeasure := (z.integral_levelTrace_mul K hP).symm
    _ = ∫ x, conj (y.val x) * P.val x ∂V.quotMeasure := by simp only [hy]
    _ = inner ℂ y P := rfl
    _ = ∫ r, ∑ q : K ⧸ J.subgroupOf K,
        Y.sourceFn t φ.val r * z (r.val * (g, q.out.val)) ∂Y.besselMeasure := by
      rw [show inner ℂ y P = B φ y from inner_rieszMap B φ y]
      change (∫ r : Y.besselGroup, Y.sourceFn t φ.val r * conj (y.val (r.val * (g, 1)))
        ∂Y.besselMeasure) = _
      simp only [hy, Space.Form.levelTrace_apply, Finset.mul_sum, mul_assoc,
        Prod.mk_mul_mk, mul_one, one_mul]
    _ = _ := integral_finsetSum _ fun q _ ↦
      (Y.isEquivariant_sourceFn hs t φ.val).integrable_mul z.2.toIsAutomorphic (g, q.out.val)

end UnitaryGroups.Grading

end

end
