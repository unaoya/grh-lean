module

public import New.UpperBound.Divisibility.LevelPrime.LevelPrimeLiftValuation

/-!
# Divisibility of the composite lift at the level prime
-/

open New Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section

namespace New.Data

section ValuationAtLevel

open Real Matrix GeneralLinearGroup IsSplitLevel Function

variable {P : Parameters} (D : Data P) [PadicPlace D.N]

/-- At `N` the gauge of the composite lift is bounded by
`‖ιₚ (D.gluedDoubleLiftChainFactor ϑ)‖ * N ^ directLiftExponentSum D.m D.f D.n`.
The source is ramified, and its image under `Up ^ (D.ϱ + 1)` lies in the source form space
and has gauge at most one at `D.diagPointN 0`. -/
lemma gaugeLe_compositeLift_at_N_mul {ϑ : D.TameChar} {Ψ : D.Translations →₀ ℂ}
    {bound : ℝ} (hΨ : IsChainDatum ϑ Ψ bound)
    {φ : D.SourceForm} (hφ_ramified : φ ∈ D.RamifiedSourceForm)
    (hφ_integral : φ.val ∈ D.UpIntegralForm) :
    GaugeLe (p := D.N) 1
      (‖ιₚ (D.gluedDoubleLiftChainFactor ϑ)‖ * D.N ^ (directLiftExponentSum D.m D.f D.n))
      (compositeLift ϑ Ψ φ) := by
  let ψ₀ : D.FormX 0 := (upOperator (D.formRepAtN 0) ^ (D.ϱ + 1)) φ
  obtain ⟨h_source, h_integral⟩ : ψ₀ ∈ D.SourceForm ∧ GaugeLe (D.diagPointN 0) 1 ψ₀ := hφ_integral
  let ψ : D.SourceForm := ⟨ψ₀, h_source⟩
  let direct (x : D.Translations) (j : ℕ) : (D.homX j).finitePart :=
    D.schrodingerOpAtN ϑ j directDatum (D.translateDatum x j)
  -- All lifts become direct, at the cost of a scalar `c` and of replacing `φ` by `ψ`.
  let c := D.gluedDoubleLiftChainFactor ϑ
  have h_chain := (D.gluedDoubleLiftChainFactor_spec ϑ).2
  have h_term (x : D.Translations) (hx : x ∈ Ψ.support) :
      chainOfTensor ϑ φ (D.gluedVacuum x) =
        c • chain (D.liftKernel ϑ) (direct x) (2 * (D.ϱ + 1)) ψ := by
    rw [← h_chain (D.translateDatum x) φ hφ_ramified,
      funext (D.vacuumProjFinPart_translateDatum ϑ (hΨ.mem_admissibleTranslations hx))]
    exact TensorChain.lift_pure ..
  have h_sum : chainOfTensor ϑ φ (gluedTensor Ψ) =
      c • chainCombination ϑ Ψ direct (2 * (D.ϱ + 1)) ψ := by
    simp +contextual only [gluedTensor, Finsupp.sum, map_sum, map_smul, LinearMap.sum_apply,
      LinearMap.smul_apply, Finset.smul_sum, smul_comm c, h_term]
  have h_compositeLift_eq :
      compositeLift ϑ Ψ φ = D.restrictToY (c • chainCombination ϑ Ψ direct D.m ψ) := by
    rw [compositeLift, h_sum]
    exact restrictToYOfEq_apply (l := 2 * (D.ϱ + 1)) _ fun j ↦ c • chainCombination ϑ Ψ direct j ψ
  -- The `j`-th direct lift loses `2 f n_{j+1} n_j` powers of `N`.
  have h_direct : GaugeLe (D.diagPointN D.m) (D.N ^ (directLiftExponentSum D.m D.f D.n))
      (chainCombination ϑ Ψ direct D.m ψ) := by
    unfold directLiftExponentSum
    exact
      hΨ.isWeakChainDatum.gaugeLe_chain ϑ.coprime.coprime_mul_left
        (fun j ↦ D.schrodingerOpAtN ϑ j directDatum)
        (fun j _ _ a b hb ↦ D.omega_schrodingerOpAtN_directDatum ϑ j _ a ⟨b, hb⟩) D.diagPointN
        (fun x _ j _ ↦ by
          simpa only [rpow_natCast] using D.schrodingerOpAtN_directDatum_mem_raises ϑ x (j := j))
        h_integral
  -- A bound at `D.diagPointN D.m` gives the same bound for the restriction at `1`: the change of
  -- lattice cancels the normalising division in the restriction map.
  rw [h_compositeLift_eq]
  refine GaugeLe.restrictToY_of_diag D (D.map_adeleExtension_diagPoint _ _) fun g ↦ ?_
  calc _ = ‖ιₚ c‖ * weylGauge _ (D.lastEntry D.m) (g * D.diagPointN D.m)
          ((chainCombination ϑ Ψ direct D.m ψ).1 g) := weylGauge_smul ..
    _ ≤ _ := mul_le_mul_of_nonneg_left (h_direct g) (norm_nonneg _)

/-- **The prime `N`, valuation.** Let `m` be the number of lifts, `f` the number of infinite places
of `E`, `b` the weight and `M` the principal level of the data `D`. Let `ϑ` be a twist, a character
of `U(1)` of weight `0` whose tame part is non-trivial exactly on the finite set `ϑ.Q` of places,
and let `q` be the product of their norms. Let `Ψ` be a chain datum for `ϑ`: a finitely supported
function on the tuples of finite adelic matrices by which the integral vacua of the
`Hom (X_j, X_{j+1})` are translated, supported on admissible tuples that vanish at the places prime
to `M q`, with values integral away from `q` (and bounded in size if `ϑ.Q` is empty), whose glued
tensor is fixed by the levels of `X_0, …, X_{m-1}`. Let `φ` be a ramified source form on `X_0` in
`UpIntegralForm`: `Up ^ (m / 2) φ`, for the operator `Up = upOperator`, is a source form with
values integral for the lattice `L_0`. The composite lift of `φ` is the chain of double lifts by the
glued tensor of `Ψ`, restricted from `X_m` to `Y_m`. Then at every point `g` its value, moved by
`g⁻¹`, has coordinates of `N`-adic absolute value at most `N ^ (2 m f b)`. -/
lemma gaugeLe_compositeLift_at_N {ϑ : D.TameChar} {Ψ : D.Translations →₀ ℂ}
    {bound : ℝ} (hΨ : IsChainDatum ϑ Ψ bound)
    {φ : D.SourceForm} (hφ_ramified : φ ∈ D.RamifiedSourceForm)
    (hφ_integral : φ.val ∈ D.UpIntegralForm) :
    GaugeLe (p := D.N) 1 (D.N ^ D.levelPrimeLossAt) (compositeLift ϑ Ψ φ) := by
  intro g
  refine (D.gaugeLe_compositeLift_at_N_mul hΨ hφ_ramified hφ_integral g).trans ?_
  rw [levelPrimeLossAt, rpow_add (Nat.cast_pos.2 D.N_prime.pos), rpow_natCast]
  exact mul_le_mul_of_nonneg_right (D.gluedDoubleLiftChainFactor_spec ϑ).1 (by positivity)

end ValuationAtLevel

end New.Data
