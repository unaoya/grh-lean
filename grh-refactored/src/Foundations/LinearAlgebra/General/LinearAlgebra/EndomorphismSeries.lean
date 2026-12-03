module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
public import Mathlib.Topology.Algebra.InfiniteSum.Constructions

/-!
# Common limits of endomorphism actions

The pairs of actions of one algebra on two finite-dimensional inner product spaces form
a closed subspace when expressed by their matrix coefficients.

## Relation to the literature

Source: undetermined. The proof uses closedness of finite-dimensional subspaces.
-/

open LinearMap Submodule

@[expose] public section

/-- Suppose the matrix coefficients of the same series in two algebra actions converge to
the coefficients of two endomorphisms. The endomorphisms are the actions of a common element. -/
lemma AlgHom.exists_eq_actions_of_hasSum_inner
    {A U V I : Type*} [Semiring A] [Algebra ℂ A]
    [NormedAddCommGroup U] [InnerProductSpace ℂ U] [Module.Finite ℂ U]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [Module.Finite ℂ V]
    (ρ : A →ₐ[ℂ] Module.End ℂ U) (ρ' : A →ₐ[ℂ] Module.End ℂ V)
    (T : I → A) (R : Module.End ℂ U) (R' : Module.End ℂ V)
    (h : ∀ x y : U, HasSum (fun i ↦ inner ℂ x (ρ (T i) y)) (inner ℂ x (R y)))
    (h' : ∀ x y : V, HasSum (fun i ↦ inner ℂ x (ρ' (T i) y)) (inner ℂ x (R' y))) :
    ∃ a : A, ρ a = R ∧ ρ' a = R' := by
  let matrixCoeffU : Module.End ℂ U →ₗ[ℂ] U → U → ℂ :=
    .pi fun x ↦ .pi fun y ↦ innerₛₗ ℂ x ∘ₗ applyₗ y
  let matrixCoeffV : Module.End ℂ V →ₗ[ℂ] V → V → ℂ :=
    .pi fun x ↦ .pi fun y ↦ innerₛₗ ℂ x ∘ₗ applyₗ y
  let actions := ρ.toLinearMap.prod ρ'.toLinearMap
  let coeffs := matrixCoeffU.prodMap matrixCoeffV
  let coeffRange := actions.range.map coeffs
  have : Module.Finite ℂ (Module.End ℂ U) := Module.Finite.linearMap ℂ ℂ _ _
  have : Module.Finite ℂ (Module.End ℂ V) := Module.Finite.linearMap ℂ ℂ _ _
  have : Module.Finite ℂ actions.range := FiniteDimensional.finiteDimensional_submodule _
  have : Module.Finite ℂ coeffRange := Module.Finite.map actions.range _
  have h_term (i : I) : coeffs (actions (T i)) ∈ coeffRange :=
    mem_map.2 ⟨actions (T i), LinearMap.mem_range_self _ _, rfl⟩
  have h_sum : HasSum (fun i ↦ coeffs (actions (T i))) (matrixCoeffU R, matrixCoeffV R') :=
    (Pi.hasSum.2 fun x ↦ Pi.hasSum.2 (h x)).prodMk (Pi.hasSum.2 fun x ↦ Pi.hasSum.2 (h' x))
  have h_mem : (matrixCoeffU R, matrixCoeffV R') ∈ coeffRange :=
    coeffRange.closed_of_finiteDimensional.mem_of_tendsto h_sum
      (.of_forall fun s ↦ sum_mem fun i _ ↦ h_term i)
  obtain ⟨pair, h_pair, h_coeff⟩ := mem_map.1 h_mem
  obtain ⟨a, rfl⟩ := LinearMap.mem_range.1 h_pair
  refine ⟨a, LinearMap.ext fun y ↦ ext_inner_left ℂ fun x ↦ ?_,
    LinearMap.ext fun y ↦ ext_inner_left ℂ fun x ↦ ?_⟩
  · exact congrFun (congrFun (congrArg Prod.fst h_coeff) x) y
  · exact congrFun (congrFun (congrArg Prod.snd h_coeff) x) y
