module

public import New.AutomorphicForm.SourceForms.RamificationProjection
public import AutomorphicTheory.AutomorphicForm.General.CyclicAverages

/-!
# Cyclic primitives for the scaling action

On the kernel of the cyclic sum, the explicit primitive writes the form as a
difference of a form and its translate by the scaling generator.
-/

open New Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section

namespace New

open Finset

namespace Data

open Module

/-- Cyclic primitive of a form at the chosen scaling generator. -/
noncomputable def scalingPrimitive {P : Parameters} (D : Data P) {j : ℕ} (w : D.piNPlaces)
    (φ : levelSpace (algFormRep D.columnCount (D.lastEntry j)) (D.levelX j) 1) :
    levelSpace (algFormRep D.columnCount (D.lastEntry j)) (D.levelX j) 1 :=
  orbitPrimitive (algFormCentralRep (D.scalingGenerator w)) (D.N - 1) φ

/-- For admissible data `D`, let `π = D.piN` be the integer of `E` with `π π̄ = N`, the prime `D.N`.
The source forms `D.SourceForm` are the algebraic forms on the unitary group of `X_0`, of the weight
of `X_0`, fixed by the level `D.levelX 0`. For a prime `u` dividing `π` the chosen scaling
`z_u = D.scalingGenerator u` acts on them by right translation by its scalar matrix. Let `φ` be a
ramified source form: for each `u` its translates by `z_u ^ i`, `0 ≤ i < N - 1`, have sum `0`. Then
for each prime `w` dividing `π` there is a source form `ψ` with `φ = ψ - z_w ψ`. -/
lemma scalingPrimitive_spec {P : Parameters} (D : Data P) (w : D.piNPlaces)
    {φ : D.SourceForm} (hφ : φ ∈ D.RamifiedSourceForm) :
    φ.val = (D.scalingPrimitive w φ).val - algFormRep D.columnCount (D.lastEntry 0)
        (scalarFin (D.X 0) (D.scalingGenerator w)) (D.scalingPrimitive w φ).val := by
  have h_sum : (∑ i ∈ range (D.N - 1), D.centralRep (D.scalingGenerator w) ^ i) φ = 0 :=
    (Submodule.mem_iInf _).1 (D.ramifiedSourceForm_eq_iInf_ker ▸ hφ) w
  have h_primitive := (AutomorphicForm.orbitPrimitive_spec (T := D.centralRep (D.scalingGenerator w))
      D.cast_N_sub_one_ne_zero (D.centralRep_scalingGenerator_pow_eq_one w) φ).1
    (by simpa only [LinearMap.sum_apply] using h_sum)
  have h_val := congrArg (fun ψ : D.SourceForm ↦ ψ.val) h_primitive
  simpa only [scalingPrimitive, centralRep, Submodule.coe_sub, coe_algFormCentralRep_apply] using h_val

end Data

end New
