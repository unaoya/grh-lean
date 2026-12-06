module

public import AutomorphicTheory.ThetaFunction.CM.Integrality.IntegralParameter
public import Foundations.PowerSeries.General.Algebra.SeriesBounds

/-!
# Exponential and substitution bounds for integral series in a parameter

These bounds apply to the subring of integral series in a given parameter.
They describe substitution into the subring and membership detected by exponentials or powers.
-/

open Analysis ClassField Existence FormalSeries MatrixAlgebra NumberFields ThetaFunction UnitaryGroups Weil

@[expose] public section


open PowerSeries IsUltrametricDist

namespace ThetaFunction

variable {p : ℕ} [Fact p.Prime]

namespace IsSeriesGenerator

/-- Let `B = 𝒪[[T]]` (`IsSeriesGenerator B T`: `T = X + ⋯` and `B` is the ring of all integral
series in `T`), let `f` be a series with integral coefficients (an element of the range of
`seriesToCp`) and `h ∈ B` without constant term. Then `f(h) ∈ B`. -/
lemma subst_mem {B : Subring ℂ_[p]⟦X⟧} {T : ℂ_[p]⟦X⟧} (hB : IsSeriesGenerator B T)
    {f h : ℂ_[p]⟦X⟧} (hf : f ∈ seriesToCp.range) (hh : h ∈ B) (hh_zero : constantCoeff h = 0) :
    f.subst h ∈ B := by
  -- With `Z` inverse to `T`, a series lies in `B` if and only if its value at `Z` is integral.
  obtain ⟨Z, hZ_zero, -, -, h_mem⟩ : ∃ Z : ℂ_[p]⟦X⟧, constantCoeff Z = 0 ∧ T.subst Z = X ∧
      Z.subst T = X ∧ ∀ {u : ℂ_[p]⟦X⟧}, u ∈ B ↔ u.subst Z ∈ seriesToCp.range :=
    hB.exists_subst_inverse
  have hZh_zero : constantCoeff (h.subst Z) = 0 := (constantCoeff_subst_eq hZ_zero).trans hh_zero
  have hZh_int (k : ℕ) : ‖coeff k (h.subst Z)‖ ≤ 1 := mem_range_seriesToCp.1 (h_mem.1 hh) k
  have hf_int (j : ℕ) : ‖coeff j f‖ * 1 ^ j ≤ 1 := by simpa using mem_range_seriesToCp.1 hf j
  rw [h_mem, subst_comp_subst_apply (.of_constantCoeff_zero' hh_zero)
    (.of_constantCoeff_zero' hZ_zero), mem_range_seriesToCp]
  exact fun n ↦ norm_coeff_subst_le_of_lt hZh_zero zero_le_one (fun k _ ↦ hZh_int k) hf_int
    n.lt_succ_self

/-- Let `B = 𝒪[[T]]` (`IsSeriesGenerator B T`), `c ≠ 0`, `v(c) ≥ 1 / (p - 1)`, that is,
`‖c‖ ≤ p ^ (-1 / (p - 1))`, and `g(0) = 0`. If `exp (c g) = 1 + c H` with `H ∈ B`, where `exp` is
`expSubst`, then `g ∈ B`. -/
lemma mem_of_expSubst_smul_eq {B : Subring ℂ_[p]⟦X⟧} {T : ℂ_[p]⟦X⟧}
    (hB : IsSeriesGenerator B T) {c : ℂ_[p]} (hc_ne : c ≠ 0)
    (hc : ‖c‖ ≤ p ^ (-(1 / (p - 1)) : ℝ)) {g H : ℂ_[p]⟦X⟧} (hg_zero : constantCoeff g = 0)
    (hH : H ∈ B) (h_exp : expSubst (c • g) = 1 + c • H) : g ∈ B := by
  -- Taking logarithms gives `g = (log (1 + c X) / c)(H)`, an integral series in `H`.
  have hcg : constantCoeff (c • g) = 0 := by simp [hg_zero]
  have hH_zero : constantCoeff H = 0 := by simpa [h_exp, hc_ne] using constantCoeff_expSubst hcg
  have hs : HasSubst H := .of_constantCoeff_zero' hH_zero
  have h_log : (c⁻¹ • rescale c (log ℂ_[p])).subst H = g :=
    calc _ = c⁻¹ • logOf (1 + c • H) := by
          rw [subst_smul hs, subst_rescale_eq_subst_smul _ hs, logOf_eq, add_sub_cancel_left]
      _ = g := by rw [← h_exp, logOf_expSubst hcg, inv_smul_smul₀ hc_ne]
  rw [← h_log]
  exact hB.subst_mem (inv_smul_rescale_log_mem hc) hH hH_zero

/-- Let `B = 𝒪[[T]]` (`IsSeriesGenerator B T`: `T = X + ⋯` and `B` is the ring of all integral
series in `T`), `m` prime to `p` and `g(0) = 0`. If `(exp g) ^ m ∈ B`, where `exp g` is
`expSubst g`, then `exp g ∈ B`. -/
lemma expSubst_mem_of_pow_mem {B : Subring ℂ_[p]⟦X⟧} {T : ℂ_[p]⟦X⟧}
    (hB : IsSeriesGenerator B T) {m : ℕ} (hm : p.Coprime m) {g : ℂ_[p]⟦X⟧}
    (hg_zero : constantCoeff g = 0) (h_pow : expSubst g ^ m ∈ B) : expSubst g ∈ B := by
  -- If `b(0) = 1` and `b ^ m = 1 + X`, then `exp g` is `b` at `(exp g) ^ m - 1`.
  obtain ⟨b, hb_mem, hb_one, hb_pow⟩ := exists_pow_eq_one_add_X hm
  have hm_ne : m ≠ 0 := fun h ↦ (Fact.out : p.Prime).ne_one (by simpa [h] using hm)
  set u : ℂ_[p]⟦X⟧ := expSubst g ^ m - 1 with hu
  have hu_zero : constantCoeff u = 0 := by simp [hu, constantCoeff_expSubst hg_zero]
  have hs : HasSubst u := .of_constantCoeff_zero' hu_zero
  have h_root : b.subst u = expSubst g := by
    refine eq_of_pow_eq_pow_of_constantCoeff_eq_one hm_ne
      ((constantCoeff_subst_eq hu_zero).trans hb_one)
      (constantCoeff_expSubst hg_zero) ?_
    rw [← subst_pow hs, hb_pow, ← coe_substAlgHom hs, map_add, map_one, substAlgHom_X, hu]
    ring
  rw [← h_root]
  exact hB.subst_mem hb_mem (sub_mem h_pow (one_mem B)) hu_zero

end IsSeriesGenerator

end ThetaFunction
