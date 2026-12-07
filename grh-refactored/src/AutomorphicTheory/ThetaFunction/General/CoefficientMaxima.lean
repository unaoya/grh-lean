module

public import Foundations.LinearAlgebra.NumberTheory.General.PadicComplexInt
public import AutomorphicTheory.ThetaFunction.CM.Integrality.IntegralParameter
public import Foundations.PowerSeries.General.Algebra.SeriesBounds

/-! # Coefficient bounds for substitution of integral power series -/

open Analysis ClassField Existence FormalSeries MatrixAlgebra NumberFields ThetaFunction UnitaryGroups Weil

@[expose] public section


section LargestCoefficient

open Finset MvPowerSeries IsUltrametricDist Finsupp

namespace ThetaFunction

variable {p : ℕ} [Fact p.Prime] {I X : Type} [Fintype X]

/-- The monomial exponents of degree at most `n`. -/
noncomputable def boundedMonomials (I : Type) [Finite I] (n : ℕ) : Finset (I →₀ ℕ) :=
  (finite_of_degree_le n).toFinset

@[simp]
lemma mem_boundedMonomials [Finite I] {n : ℕ} {m : I →₀ ℕ} :
    m ∈ boundedMonomials I n ↔ m.degree ≤ n := by
  simp [boundedMonomials]

lemma boundedMonomials_nonempty (I : Type) [Finite I] (n : ℕ) :
    (boundedMonomials I n).Nonempty :=
  ⟨0, by simp⟩

/-- Take the greatest coefficient norm among the monomials of degree at most `|α|`. -/
noncomputable def monomialCoeffMax [Fintype I] (f : I → MvPowerSeries X ℂ_[p])
    (s : MvPowerSeries X ℂ_[p]) (α : X →₀ ℕ) : ℝ :=
  (boundedMonomials I α.degree).sup' (boundedMonomials_nonempty I α.degree) fun m ↦
    ‖coeff α ((∏ i : I, f i ^ m i) * s)‖

omit [Fintype X] in
/-- A uniform upper bound over the bounded monomials bounds their coefficient maximum. -/
lemma monomialCoeffMax_le [Fintype I] (f : I → MvPowerSeries X ℂ_[p])
    (s : MvPowerSeries X ℂ_[p]) (α : X →₀ ℕ) {B : ℝ}
    (h : ∀ m : I →₀ ℕ, m.degree ≤ α.degree →
      ‖coeff α ((∏ i : I, f i ^ m i) * s)‖ ≤ B) :
    monomialCoeffMax f s α ≤ B :=
  Finset.sup'_le _ _ fun m hm ↦ h m (mem_boundedMonomials.1 hm)

/-- Take the first maximizing monomial among the entries of the supplied order
with degree at most `α.degree`. -/
noncomputable def monomialCoeffMaximizer [Fintype I] (order : List (I →₀ ℕ))
    (f : I → MvPowerSeries X ℂ_[p]) (s : MvPowerSeries X ℂ_[p]) (α : X →₀ ℕ) : I →₀ ℕ :=
  ((order.filter fun m ↦ decide (m.degree ≤ α.degree)).argmax fun m ↦
    ‖coeff α ((∏ i : I, f i ^ m i) * s)‖).getD 0

omit [Fintype X] in
/-- A complete order yields a bounded exponent that attains the maximum. -/
lemma monomialCoeffMaximizer_spec [Fintype I] (order : List (I →₀ ℕ))
    (f : I → MvPowerSeries X ℂ_[p]) (s : MvPowerSeries X ℂ_[p]) (α : X →₀ ℕ)
    (h_cover : ∀ m : I →₀ ℕ, m.degree ≤ α.degree → m ∈ order) :
    let e := monomialCoeffMaximizer order f s α
    e.degree ≤ α.degree ∧ monomialCoeffMax f s α = ‖coeff α ((∏ i : I, f i ^ e i) * s)‖ := by
  let candidates := order.filter fun m ↦ decide (m.degree ≤ α.degree)
  let v (m : I →₀ ℕ) := ‖coeff α ((∏ i : I, f i ^ m i) * s)‖
  have h_mem (m : I →₀ ℕ) (hm : m.degree ≤ α.degree) : m ∈ candidates :=
    List.mem_filter.mpr ⟨h_cover m hm, decide_eq_true hm⟩
  cases h_arg : candidates.argmax v with
  | none =>
    have h_zero : (0 : I →₀ ℕ) ∈ candidates := h_mem 0 (by simp)
    rw [List.argmax_eq_none.mp h_arg] at h_zero
    exact False.elim (List.not_mem_nil h_zero)
  | some e =>
    have h_e : e ∈ candidates.argmax v := by simp [h_arg]
    have he_deg : e.degree ≤ α.degree :=
      of_decide_eq_true (List.mem_filter.mp (List.argmax_mem h_e)).2
    have h_value : monomialCoeffMaximizer order f s α = e :=
      congrArg (fun candidate : Option (I →₀ ℕ) ↦ candidate.getD 0) h_arg
    dsimp only
    rw [h_value]
    refine ⟨he_deg, le_antisymm (monomialCoeffMax_le f s α fun m hm ↦ ?_)
      (Finset.le_sup' v (mem_boundedMonomials.2 he_deg))⟩
    exact List.le_of_mem_argmax (f := v) (h_mem m hm) h_e

omit [Fintype X] in
/-- For integral coefficients, substitution into series with zero constant coefficient is bounded
at `α` by the maximum over the contributing monomials. -/
lemma norm_coeff_subst_mul_le_monomialCoeffMax [Finite X] [Fintype I] {f : I → MvPowerSeries X ℂ_[p]}
    (hf : HasSubst f) (s : MvPowerSeries X ℂ_[p]) (α : X →₀ ℕ)
    (G : MvPowerSeries I (PadicComplexInt p)) :
    ‖coeff α ((seriesToCp G).subst f * s)‖ ≤ monomialCoeffMax f s α := by
  let a (d : I →₀ ℕ) : ℂ_[p] := coeff α ((∏ i : I, f i ^ d i) * s)
  have h_nonneg : 0 ≤ monomialCoeffMax f s α :=
    (norm_nonneg (a 0)).trans (le_sup' (fun m ↦ ‖a m‖)
      (show (0 : I →₀ ℕ) ∈ boundedMonomials I α.degree by simp))
  have h_trunc (x : MvPowerSeries X ℂ_[p]) :
      (truncTotal (α.degree + 1) x * truncTotal (α.degree + 1) s).coeff α = coeff α (x * s) :=
    coeff_truncTotal_mul_truncTotal_eq_coeff_mul x s α.degree.lt_add_one
  -- As the `f i` have no constant term, `G` may be cut down to its terms of degree `≤ |α|`.
  have h_sum : coeff α ((seriesToCp G).subst f * s) =
      ∑ d ∈ (finite_of_degree_lt (α.degree + 1)).toFinset, coeff d (seriesToCp G) * a d := by
    rw [← h_trunc, truncTotal_subst_eq_truncTotal_truncTotal_subst
      fun i ↦ (hf.const_coeff i).eq_zero, h_trunc]
    simp [a, subst_coe, truncTotal, truncFinset, Finset.sum_mul, MvPolynomial.aeval_monomial,
      Finsupp.prod_pow, ← Algebra.smul_def]
  rw [h_sum]
  refine norm_sum_le_of_forall_le_of_nonneg h_nonneg fun d hd ↦ ?_
  have hd_deg : d.degree ≤ α.degree := by simpa [Nat.lt_succ_iff] using hd
  have h_coeff : ‖coeff d (seriesToCp G)‖ ≤ 1 :=
    PadicComplexInt.mem_iff_norm_le_one.mp (coeff d G).property
  have h_le : ‖a d‖ ≤ monomialCoeffMax f s α :=
    le_sup' (fun m ↦ ‖a m‖) (mem_boundedMonomials.2 hd_deg)
  simpa only [one_mul] using norm_mul_le_of_le h_coeff h_le

end ThetaFunction

end LargestCoefficient
