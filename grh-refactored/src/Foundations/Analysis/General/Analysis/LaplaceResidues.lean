module

public import Foundations.Analysis.General.Analysis.LaplaceAbscissa

/-!
# Landau's lemma

This file applies `Foundations.Analysis.General.Analysis.LaplaceAbscissa` to transforms satisfying
`HasLaplaceResidues`. Assume
a one-sided bound on the error term `E`, and assume that the residues `r x` at real `x > β` have
non-negative real part. Then the part concludes that there is no pole to the right of `β`.
Together with `NumberTheory.DirichletL.EntireLFunction`, these are the analytic tools for passing from a
one-sided bound on an error term to the absence of zeros of L-functions.

## Main definitions and results

* `HasLaplaceResidues.eq_zero_of_eventually_le`: let `β ≥ 0`. If `E v ≤ B e^{(β-1)v}` for all large `v` and `re (r x) ≥ 0`
  for real `x > β`, then `r ρ = 0` for `re ρ > β`.

* `HasLaplaceResidues`: `E` is measurable, `|E v| ≤ C e^v` for
  `v ≥ 0`, and `∫₀^∞ E(v) e^{(1-s)v} dv` continues meromorphically with at most simple poles of
  residue `r ρ` in `re ρ > 0`.

## Relation to the literature

Known result: Landau's lemma on Dirichlet integrals of one sign. It is applied to transforms with
simple poles whose residues at real points have non-negative real part: no pole lies to the right
of the abscissa given by the one-sided bound. Source: Montgomery and Vaughan, Multiplicative
Number Theory I, 2007, Lemma 15.1 (Widder, The Laplace Transform, 1941, II Thm 5b).
-/

open Analysis

@[expose] public section


open Complex Set Filter MeasureTheory Metric ProbabilityTheory
  Nat Topology ComplexOrder AnalyticOnNhd Real


/-- `E` is measurable, `|E v| ≤ C e^v` for all `v ≥ 0`, and its transform
`∫₀^∞ E(v) e^{(1-s)v} dv` continues from `re s > 2` to a meromorphic function on `re s > 0` whose poles are
at most simple; for `re ρ > 0`, `r ρ` is the residue at `ρ`, and `0` where there is
no pole. For `E(v) = R(e^v)` the transform is `∫₁^∞ R(y) y^{-s} dy`. -/
def HasLaplaceResidues (E : ℝ → ℝ) (r : ℂ → ℂ) : Prop :=
  Measurable E ∧
  ∃ (C : ℝ) (Φ : ℂ → ℂ),
    MeromorphicOn Φ {s | 0 < s.re} ∧
    -- (a) exponential growth
    (∀ v ≥ (0 : ℝ), |E v| ≤ C * Real.exp v) ∧
    -- (b) `Φ` is the transform of `E` far to the right
    (∀ s : ℂ, 2 < re s → Φ s = ∫ v : ℝ in Ioi 0, E v * Complex.exp ((1 - s) * v)) ∧
    -- (c) at most simple poles in `re ρ > 0`, with residues `r ρ`
    ∀ ρ : ℂ, 0 < re ρ → Tendsto (fun z ↦ (z - ρ) * Φ z) (𝓝[≠] ρ) (𝓝 (r ρ))

variable {E : ℝ → ℝ} {s : ℂ}

/-- A function continuous at `s` has residue zero there. -/
lemma ContinuousAt.tendsto_sub_mul_nhdsNE {f : ℂ → ℂ} (hf : ContinuousAt f s) :
    Tendsto (fun z : ℂ ↦ (z - s) * f z) (𝓝[≠] s) (𝓝 0) := by
  simpa using ((tendsto_id.sub_const s).mul hf).mono_left nhdsWithin_le_nhds

/-- **No pole to the right of `β`**, by Landau's lemma and the sign of the residues at real points.
Suppose `HasLaplaceResidues E r`: `|E v| ≤ C e^v` for `v ≥ 0` and the transform
`∫₀^∞ E(v) e^{(1-s)v} dv` has a meromorphic continuation with at most simple poles of residue `r ρ`
in `re ρ > 0`. Let `β ≥ 0`. If `E(v) ≤ B e^{(β-1)v}` for all large `v` and the residues at real points
right of `β` have real part `≥ 0`, then there is no pole in `re s > β`, that is, `r ρ = 0`. -/
lemma HasLaplaceResidues.eq_zero_of_eventually_le {r : ℂ → ℂ} (h : HasLaplaceResidues E r) {β B : ℝ} (hβ : 0 ≤ β)
    (hr : ∀ x : ℝ, β < x → 0 ≤ (r x).re) (hE_le : ∀ᶠ v : ℝ in atTop, E v ≤ B * Real.exp ((β - 1) * v))
    {ρ : ℂ} (hρ : β < ρ.re) :
    r ρ = 0 := by
  -- `Ψ(s) = K / (s - β) - Φ(s)` continues the Laplace transform `F` of a measure. Let `a` be the
  -- larger of `β` and the abscissa of convergence of `F`; `Ψ` has no pole in `re s > a`. If
  -- `β < a`, the sign of the residue at `a` makes `F` converge to the left of `a`, which is absurd.
  obtain ⟨hE, C, Φ, hΦ, hE_growth, Φ_eq, Φ_res⟩ := h
  obtain ⟨μ, K, hμ⟩ := ProbabilityTheory.exists_measure_complexMGF_eq hE hE_growth hβ hE_le
  -- `S` is the set of real points where `F` converges.
  let S : Set ℝ := integrableExpSet (fun v ↦ -|v|) μ
  let F : ℂ → ℂ := complexMGF (fun v ↦ -|v|) μ
  let Ψ (s : ℂ) : ℂ := K / (s - β) - Φ s
  have hΨ : MeromorphicOn Ψ {s | 0 < s.re} :=
    (show Meromorphic (fun s : ℂ ↦ (K : ℂ) / (s - β)) by fun_prop).meromorphicOn.sub hΦ
  have far_right (s : ℂ) (hs : β + 2 < s.re) : Ψ s = F s := by
    simp [Ψ, F, hμ s hs, Φ_eq s (by linarith)]
  have Ψ_res (ρ : ℂ) (hρ : β < ρ.re) : Tendsto (fun z ↦ (z - ρ) * Ψ z) (𝓝[≠] ρ) (𝓝 (-r ρ)) := by
    have hK : ContinuousAt (fun s : ℂ ↦ K / (s - β)) ρ := by
      fun_prop (disch := exact sub_ne_zero.2 fun h_eq ↦ by simp [h_eq] at hρ)
    simpa [Ψ, mul_sub] using (ContinuousAt.tendsto_sub_mul_nhdsNE hK).sub (Φ_res ρ (hβ.trans_lt hρ))
  have bdd : BddAbove Sᶜ := ⟨β + 2, fun x hx ↦ le_of_not_gt fun hlt ↦ hx (hμ x hlt).1⟩
  obtain ⟨a, ha⟩ : ∃ a : ℝ, IsLUB (insert β Sᶜ) a := Real.exists_isLUB (by simp) (bdd.insert β)
  have haβ : β ≤ a := ha.1 (mem_insert β Sᶜ)
  have Ioi_subset : Ioi a ⊆ interior S := interior_maximal
    (fun x hx ↦ of_not_not fun hxS ↦ hx.not_ge (ha.1 (mem_insert_of_mem β hxS))) isOpen_Ioi
  have hF : AnalyticOnNhd ℂ F {z | a < z.re} :=
    analyticOnNhd_complexMGF.mono fun _ hz ↦ Ioi_subset hz
  have Ψ_eq {ρ : ℂ} (hρ : a < ρ.re) : Ψ =ᶠ[𝓝[≠] ρ] F := MeromorphicOn.eventuallyEq_nhdsNE_of_eq_of_lt_re
    (hΨ.mono_set fun _ hz ↦ hβ.trans_lt (haβ.trans_lt hz))
    hF.meromorphicOn far_right hρ
  obtain rfl | hβa := haβ.eq_or_lt
  · -- The residue `-r ρ` of `Ψ` is that of the analytic function `F`.
    simpa using tendsto_nhds_unique ((Ψ_res ρ hρ).congr' (Ψ_eq hρ).mul_left)
      (ContinuousAt.tendsto_sub_mul_nhdsNE (hF ρ hρ).continuousAt)
  · have res_nonpos : (-r a).re ≤ 0 := by simpa using hr a hβa
    obtain ⟨b, hba, hb⟩ :=
      ProbabilityTheory.exists_Ioi_subset_integrableExpSet (by fun_prop) (by simp) Ioi_subset
        (hΨ a (by simpa using hβ.trans_lt hβa)) (fun x hx ↦ Ψ_eq hx) res_nonpos (Ψ_res a hβa)
    -- By the choice of `a`, some `σ ∉ S` lies to the right of `β` and `b`.
    obtain ⟨σ, hσ, hσ_gt, -⟩ := ha.exists_between (max_lt hβa hba)
    obtain ⟨hβσ, hbσ⟩ : β < σ ∧ b < σ := max_lt_iff.mp hσ_gt
    exact absurd (hb hbσ) (hσ.resolve_left hβσ.ne')
