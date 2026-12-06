module

public import AutomorphicTheory.ThetaFunction.LeastValuation.CoefficientBounds -- shake: keep

/-!
# Power series in independent copies of the variables

The exponent of a product of renamed series splits into the exponents in each copy, so its
coefficient is the product of the corresponding coefficients. The same renaming commutes with
substitution into a copy of a linear form and p-adic mapping of coefficients.
-/

open Analysis ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields SchurModule ThetaFunction UnitaryGroups Weil

@[expose] public section


open Finset MvPowerSeries Fintype Nat Finsupp

namespace AdmissibleData
end AdmissibleData

namespace ThetaFunction

section copies

/-- The embedding of the variables of one copy as the `b`-th of `k` copies. -/
def copyEmbedding {X : Type*} {k : ℕ} (b : Fin k) : X × Unit ↪ X × Fin k × Unit :=
  ⟨fun x ↦ (x.1, b, ()), fun _ _ h ↦ Prod.ext (Prod.mk.inj h).1 rfl⟩

/-- The embedding inserts `b` as the copy coordinate of `x`. -/
@[simp]
lemma copyEmbedding_apply {X : Type*} {k : ℕ} (b : Fin k) (x : X × Unit) :
    copyEmbedding b x = (x.1, b, ()) := rfl

/-- The exponent in `k` copies of the variables whose part in the `b`-th copy is `α b`. -/
noncomputable def copyExponent {X : Type*} {k : ℕ} (α : Fin k → X × Unit →₀ ℕ) :
    X × Fin k × Unit →₀ ℕ :=
  ∑ b : Fin k, (α b).embDomain (copyEmbedding b)

/-- The part of `copyExponent α` in the `b`-th copy is `α b`. -/
lemma copyExponent_apply {X : Type*} {k : ℕ} (α : Fin k → X × Unit →₀ ℕ) (x : X) (b : Fin k) :
    copyExponent α (x, b, ()) = α b (x, ()) := by
  rw [copyExponent, finsetSum_apply, sum_eq_single_of_mem b (mem_univ b)]
  · exact embDomain_apply_self (copyEmbedding b) (α b) (x, ())
  · exact fun b' _ hb' ↦ embDomain_of_notMem_range _ _ _ (by simp [hb'])

/-- The coefficient at `copyExponent α` of a product of series, each in the variables of its own
copy, is the product of the coefficients at the exponents `α b` of the copies. -/
lemma coeff_prod_rename_copyEmbedding {X R : Type*} [Fintype X] [CommRing R] {k : ℕ}
    (α : Fin k → X × Unit →₀ ℕ) (Ψ : Fin k → MvPowerSeries (X × Unit) R) :
    coeff (copyExponent α) (∏ b : Fin k, rename (copyEmbedding b) (Ψ b)) =
      ∏ b : Fin k, coeff (α b) (Ψ b) := by
  classical
  let β₀ : Fin k →₀ X × Fin k × Unit →₀ ℕ :=
    equivFunOnFinite.symm fun b ↦ (α b).embDomain (copyEmbedding b)
  have hβ₀ : β₀ ∈ finsuppAntidiag univ (copyExponent α) := by simp [β₀, copyExponent]
  rw [coeff_prod, sum_eq_single_of_mem β₀ hβ₀]
  · simp only [β₀, equivFunOnFinite_symm_apply_apply, coeff_embDomain_rename]
  -- In a nonzero term each exponent `β b` lies in copy `b`, so it is the part `α b`.
  intro β hβ h_ne
  by_contra h_prod
  have h_range (b : Fin k) : β b ∈ Set.range (mapDomain (copyEmbedding b)) :=
    by_contra fun hb ↦ h_prod (prod_eq_zero (mem_univ b) (coeff_rename_eq_zero _ _ hb))
  let α' (b : Fin k) : X × Unit →₀ ℕ :=
    comapDomain (copyEmbedding b) (β b) (copyEmbedding b).injective.injOn
  have h_emb (b : Fin k) : (α' b).embDomain (copyEmbedding b) = β b := by
    apply embDomain_comapDomain
    obtain ⟨γ, hγ⟩ := h_range b
    rw [← hγ, ← embDomain_eq_mapDomain, support_embDomain]
    exact Finset.coe_map_subset_range _ _
  have h_exponent : copyExponent α' = copyExponent α := by
    simpa only [copyExponent, h_emb] using (mem_finsuppAntidiag.1 hβ).1
  have h_copy (b : Fin k) : α' b = α b := by
    ext ⟨x, ⟨⟩⟩
    rw [← copyExponent_apply, h_exponent, copyExponent_apply]
  exact h_ne (Finsupp.ext fun b ↦ by
    simp only [β₀, equivFunOnFinite_symm_apply_apply, ← h_copy, h_emb])

end copies

end ThetaFunction
namespace ThetaFunction
section  -- declarations of `AdmissibleData`
open AdmissibleData
open AdmissibleData
open ThetaFunction

open CMLattice Parameters QuadField Pointwise

/-- Substitute the linear form `∑ x, μ x • X_(x, b)` (`linearSeries`) in the variables of copy
`b` into the Taylor series of `f`, and apply `ιₚ : ℂ → ℂ_[p]` to the coefficients. The result is
the series `taylorVia ιₚ f` along the form `ιₚ ∘ μ` of one copy, renamed into copy `b`. -/
lemma _root_.AdmissibleData.map_subst_linearSeries_copy {p : ℕ} [Fact p.Prime] [PadicPlace p] {X : Type} [Fintype X]
    {k : ℕ} (f : ℂ → ℂ) (μ : X → ℂ) (b : Fin k) :
    ((taylorAtZero f).subst
      (linearSeries fun y : X × Fin k × Unit ↦ if y.2 = (b, ()) then μ y.1 else 0)).map ιₚ =
      rename (copyEmbedding b) ((taylorVia ιₚ f).subst
        (linearSeries fun x : X × Unit ↦ (ιₚ (μ x.1) : ℂ_[p]))) := by
  have h_form : (linearSeries fun y : X × Fin k × Unit ↦ if y.2 = (b, ()) then μ y.1 else 0).map
      ιₚ = rename (copyEmbedding b) (linearSeries fun x : X × Unit ↦ (ιₚ (μ x.1) : ℂ_[p])) := by
    simp [linearSeries, sum_prod_type, smul_eq_C_mul]
  -- Both sides are the series of `f` substituted into the linear form in the copy `b`.
  rw [PowerSeries.map_subst (.of_constantCoeff_zero (constantCoeff_linearSeries _)), h_form]
  simp only [rename_eq_subst, PowerSeries.subst]
  rw [subst_comp_subst_apply (PowerSeries.HasSubst.of_constantCoeff_zero
    (constantCoeff_linearSeries _)).const (.X_comp _)]

end
end ThetaFunction
namespace ThetaFunction

end ThetaFunction
