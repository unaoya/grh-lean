module

import AutomorphicTheory.AutomorphicForm.General.GaugeBounds
public import New.UpperBound.Divisibility.LevelPrime.LevelPrimeLiftValuation
import AutomorphicTheory.ThetaLift.Chains.ChainGauge
public import AutomorphicTheory.ThetaLift.Chains.EndomorphismTransport

/-!
# Divisibility of the composite lift at the level prime
-/

open New Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section

namespace New.Data

section ValuationAtLevel

open Real Matrix GeneralLinearGroup IsSplitLevel Function

variable {P : Parameters} (D : Data P) [PadicPlace D.N]

/-- **The prime `N`, valuation.** Let `m` be the number of lifts and `M` the principal level
of the data `D`. Let `ϑ` be a twist, a character
of `U(1)` of weight `0` whose tame part is non-trivial exactly on the finite set `ϑ.Q` of places,
and let `q` be the product of their norms. Let `Ψ` be a chain datum for `ϑ`: a finitely supported
function on the tuples of finite adelic matrices by which the integral vacua of the
`Hom (X_j, X_{j+1})` are translated, supported on admissible tuples that vanish at the places prime
to `M q`, with values integral away from `q` (and bounded in size if `ϑ.Q` is empty), whose glued
tensor is fixed by the levels of `X_0, …, X_{m-1}`. Let `φ` be a ramified source form on `X_0` in
`UpIntegralForm`: `Up ^ (m / 2) φ`, for the operator `Up = upOperator`, is a source form with
values integral for the lattice `L_0`. The chain of double lifts by the glued tensor of `Ψ`
ends at `X_m`. At the diagonal base point for `X_m`, its gauge is at most
`N ^ D.levelPrimeLossAt`. This
exponent is the sum of the glued scalar exponent at the chosen embedding and the exponents of
the Fourier denominators. -/
lemma gaugeLe_terminalChain_at_N {ϑ : D.TameChar} {Ψ : D.Translations →₀ ℂ}
    {bound : ℝ} (hΨ : IsChainDatum ϑ Ψ bound)
    {φ : D.SourceForm} (hφ_ramified : φ ∈ D.RamifiedSourceForm)
    (hφ_integral : φ.val ∈ D.UpIntegralForm) :
    GaugeLe (p := D.N) (κ := D.columnCount) (e := D.lastEntry D.m)
      (D.diagPointN D.m) (D.N ^ D.levelPrimeLossAt)
      (cast (congrArg (fun j : ℕ ↦ ↥(D.FormX j)) D.m_eq_two_mul_varrho_add_two.symm)
        (chainOfTensor ϑ φ (gluedTensor Ψ))) := by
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
    rw [← h_chain (D.translateDatum x) φ hφ_ramified]
    simp only [D.vacuumProjFinPart_translateDatum ϑ (hΨ.mem_admissibleTranslations hx)]
    exact TensorChain.lift_pure ..
  have h_sum : chainOfTensor ϑ φ (gluedTensor Ψ) =
      c • chainCombination ϑ Ψ direct (2 * (D.ϱ + 1)) ψ := by
    simp +contextual only [gluedTensor, Finsupp.sum, map_sum, map_smul, LinearMap.sum_apply,
      LinearMap.smul_apply, Finset.smul_sum, smul_comm c, h_term]
  have h_terminal_eq :
      cast (congrArg (fun j : ℕ ↦ ↥(D.FormX j)) D.m_eq_two_mul_varrho_add_two.symm)
        (chainOfTensor ϑ φ (gluedTensor Ψ)) = c • chainCombination ϑ Ψ direct D.m ψ := by
    have h_cast {l : ℕ} (hl : D.m = l) (f : ∀ j, D.FormX j) :
        cast (congrArg (fun j : ℕ ↦ ↥(D.FormX j)) hl.symm) (f l) = f D.m := by
      subst l
      rfl
    rw [h_sum]
    exact h_cast D.m_eq_two_mul_varrho_add_two fun j ↦ c • chainCombination ϑ Ψ direct j ψ
  -- The `j`-th direct lift loses `2 f n_{j+1} n_j` powers of `N`.
  have h_direct : GaugeLe (D.diagPointN D.m) (D.N ^ (directLiftExponentSum D.m D.f D.n))
      (chainCombination ϑ Ψ direct D.m ψ) := by
    unfold directLiftExponentSum
    have h_inv := ThetaLift.IsJointlyInvariant.map_commuting (D.liftKernel ϑ)
      hΨ.isWeakChainDatum.isJointlyInvariant
      (fun j ↦ D.schrodingerOpAtN ϑ j directDatum)
      (fun j _ _ a b ↦ D.omega_schrodingerOpAtN_directDatum ϑ j _ a b)
    refine ThetaLift.gaugeLe_weightedChainSum (D.liftKernel ϑ) ?_ h_inv
      (fun x _ ↦ by simpa using
        hΨ.isWeakChainDatum.integral x D.N ϑ.coprime.coprime_mul_left ιₚ) D.diagPointN
      (fun x _ j _ ↦ by
        simpa only [rpow_natCast] using D.schrodingerOpAtN_directDatum_mem_raises ϑ x (j := j))
      ψ.prop h_integral
    intro j hj
    apply D.classAut_eq_bot_of_le_chosenLevel inf_le_left
    rw [card_X]
    have hjm := D.n_mono hj.le
    omega
  rw [h_terminal_eq]
  intro g
  refine ((h_direct.smul c) g).trans ?_
  rw [levelPrimeLossAt, rpow_add (Nat.cast_pos.2 D.N_prime.pos), rpow_natCast]
  exact mul_le_mul_of_nonneg_right (D.gluedDoubleLiftChainFactor_spec ϑ).1 (by positivity)

end ValuationAtLevel

end New.Data
