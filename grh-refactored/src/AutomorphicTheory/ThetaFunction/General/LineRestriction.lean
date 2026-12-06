module

public import Foundations.PowerSeries.General.Algebra.IntegralPowerSeries

/-! # Restriction of multivariable formal series to lines -/

open FormalSeries MatrixAlgebra NumberFields

@[expose] public section


namespace ThetaFunction

open MvPowerSeries

/-- Restricting a power series to the line of direction `v` substitutes `v p • X` for each
variable `p`. -/
lemma rename_rescale_eq_subst_line {σ R : Type*} [Fintype σ] [CommRing R]
    (v : σ → R) (S : MvPowerSeries σ R) :
    rename (fun _ : σ ↦ ()) (rescale v S) =
      S.subst (fun p ↦ v p • (PowerSeries.X : PowerSeries R)) := by
  simp [PowerSeries.X, subst_comp_subst_apply, rename_eq_subst, rescale_eq_subst,
    subst_smul, subst_X, hasSubst_of_constantCoeff_zero]

/-- Two power series over `ℂ` in finitely many variables are equal if their restrictions
`rename (fun _ ↦ ()) (rescale v S)` to the line spanned by `v` agree for every vector `v`. -/
lemma mvPowerSeries_eq_of_forall_line {σ : Type*} [Fintype σ] {S T : MvPowerSeries σ ℂ}
    (h_line : ∀ v : σ → ℂ, rename (fun _ : σ ↦ ()) (rescale v S) =
      rename (fun _ : σ ↦ ()) (rescale v T)) : S = T := by
  -- The homogeneous component of degree `|α|`, evaluated at `v`, is a coefficient of the
  -- restriction to the line; a polynomial over `ℂ` is determined by its values.
  classical
  ext α
  let deg : (σ →₀ ℕ) → Unit →₀ ℕ := Finsupp.mapDomain fun _ ↦ ()
  -- The exponents of the same total degree as `α`.
  let A : Finset (σ →₀ ℕ) :=
    (Filter.TendstoCofinite.finite_preimage_singleton deg (deg α)).toFinset
  have hα : α ∈ A := by simp [A]
  have h_eval (v : σ → ℂ) (U : MvPowerSeries σ ℂ) : (U.truncFinset ℂ A).eval v =
      (rename (fun _ : σ ↦ ()) (rescale v U)).coeff (deg α) := by
    simp [A, deg, truncFinset, coeff_rename, MvPolynomial.eval_monomial, mul_comm]
  have h_trunc : S.truncFinset ℂ A = T.truncFinset ℂ A :=
    MvPolynomial.funext fun v ↦ by rw [h_eval, h_eval, h_line]
  rw [← coeff_truncFinset_of_mem S hα, ← coeff_truncFinset_of_mem T hα, h_trunc]

end ThetaFunction

end
