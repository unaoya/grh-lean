module

public import AutomorphicTheory.AutomorphicForm.General.CentralTranslation
public import AutomorphicTheory.AutomorphicForm.General.CyclicAverages

/-! # Cyclic primitives for central translation -/

open NumberField NumberFields UnitaryGroups Weil

@[expose] public section


namespace AutomorphicForm

open Finset

/-- When the cyclic sum vanishes, the underlying form is the explicit primitive minus
its right translate by the scalar matrix. -/
lemma coe_orbitPrimitive_algFormCentralRep
    {E n : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n]
    {κ : InfinitePlace E → ℕ → ℕ} {e : InfinitePlace E → ℤ}
    {J : Subgroup (Gf E n)} {χ : J →* ℂ}
    (z : unitary (𝔸f E)) (r : ℕ) (φ : levelSpace (algFormRep κ e) J χ)
    (hr : (r : ℂ) ≠ 0)
    (h_period : (algFormCentralRep (κ := κ) (e := e) (J := J) (χ := χ) z) ^ r = 1)
    (h_sum : (∑ i ∈ range r, (algFormCentralRep z) ^ i) φ = 0) :
    let ψ := orbitPrimitive (algFormCentralRep z) r φ
    φ.val = ψ.val - algFormRep κ e (scalarFin n z) ψ.val := by
  have h_primitive := (orbitPrimitive_spec hr h_period φ).1
    (by simpa only [LinearMap.sum_apply] using h_sum)
  have h_val := congrArg (fun ψ : levelSpace (algFormRep κ e) J χ ↦ ψ.val) h_primitive
  simpa only [Submodule.coe_sub, coe_algFormCentralRep_apply] using h_val

end AutomorphicForm
