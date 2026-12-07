module

public import AutomorphicTheory.AutomorphicForm.Adelic.AutomorphicForms.SmoothAlgebraicForms
public import Representations.UnitaryGroups.Adelic.Reduction.DefiniteClassSums
public import AutomorphicTheory.AutomorphicForm.GLn.SchurModule.WeightRepresentation
public import Foundations.LinearAlgebra.General.LinearAlgebra.WeightsAndPolynomials
public import AutomorphicTheory.ThetaFunction.Weil.ThetaExpansions.ThetaJets
public import Representations.UnitaryGroups.Adelic.Unitary.StandardSpaces

section SmoothAlgebraicForms

open Analysis ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields SchurModule ThetaFunction UnitaryGroups Weil

namespace UnitaryGroups.Space
end UnitaryGroups.Space
namespace UnitaryGroups.Space.IsStd
end UnitaryGroups.Space.IsStd
namespace DiscreteSeries.IsHCParam
end DiscreteSeries.IsHCParam

@[expose] public section

noncomputable section

namespace AutomorphicForm

section SmoothForms

variable {G Γ V : Type*} [Group G] [Group Γ] [AddCommGroup V] [Module ℂ V] [TopologicalSpace G]
  [IsTopologicalGroup G] (e : Γ →* G) (ρ : Representation ℂ Γ V)

end SmoothForms

section AlgebraicForms

variable {E n : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n]
  (V : Space E n 1) (κ : Weight E)

end AlgebraicForms

section AlgFormDefs

open NumberField Matrix Space

variable {E n : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n]
  (κ : InfinitePlace E → ℕ → ℕ) (e : InfinitePlace E → ℤ) {s : n → ℤˣ}
  {p : ℕ} [Fact p.Prime] [ι : PadicPlace p]

variable (n p)

end AlgFormDefs

section AlgebraicFormDefs

open NumberField

variable {E n : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n]
  (l : InfinitePlace E → n → ℤ) {κ : InfinitePlace E → ℕ → ℕ} {e : InfinitePlace E → ℤ}

end AlgebraicFormDefs

section SmoothFormPairing

variable {E : Type} {n : Type} [Field E] [CMType E] [Fintype n]
  [DecidableEq n] (V : Space E n 1) (κ : Weight E)

variable {V κ} {σ : ℂ →+* ℂ} {B : (WeylIndex n κ.1 → ℂ) →ₛₗ[σ] (WeylIndex n κ.1 → ℂ) →ₗ[ℂ] ℂ}

end SmoothFormPairing

end AutomorphicForm

section WeightParameter

open MeasureTheory Complex ComplexConjugate Finset Fintype

namespace AutomorphicForm

variable {Φ n : Type} [Fintype Φ] [Fintype n]
  {κ : Φ → ℕ → ℕ} {e : Φ → ℤ} {N : ℕ} {l : Φ → HCParam (n := n) 1}

variable [DecidableEq Φ]

/-- Let each `l w` be injective. For any determinant twist `e`, the highest vector
v⁺ = `DiscreteSeries.highestVector κ l` and its dual ⟨v⁺, ·⟩ for `DiscreteSeries.gramForm` are cyclic under the compact
group (`USign 1` at each place, acting by ρ = `DiscreteSeries.conjWeylRep`): the vectors ρ(x)v⁺ span the
representation, and the linear forms u ↦ ⟨v⁺, ρ(x)u⟩ span its dual. Both facts are consequences of
the irreducibility of the Schur module. -/
lemma highestVector_cyclic [DecidableEq n] (hl : ∀ w : Φ, (l w).Injective) (e : Φ → ℤ) :
    Submodule.span ℂ (Set.range fun x : Φ → USign (1 : n → ℤˣ) ↦
      conjWeylRep κ e x (highestVector κ l)) = ⊤ ∧
    Submodule.span ℂ (Set.range fun x : Φ → USign (1 : n → ℤˣ) ↦
      gramForm (highestVector κ l) ∘ₗ conjWeylRep κ e x) = ⊤ :=
  ⟨span_translate_highestVector_eq_top hl e, span_gramForm_highestVector_comp_eq_top hl e⟩

end AutomorphicForm

end WeightParameter

end
end

end SmoothAlgebraicForms
