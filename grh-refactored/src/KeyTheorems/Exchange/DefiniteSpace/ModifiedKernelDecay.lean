module

public import AutomorphicTheory.Weil.DualPair.KernelDecay
public import AutomorphicTheory.Weil.DualPair.KernelLaws
public import Representations.UnitaryGroups.Adelic.Reduction.LatticeTransference

/-!
# Rapid decay and integration of the modified kernel

When a datum modulo a nontrivial ideal is supported on matrices with a left inverse, the
modified kernel has rapid decay. Its integral over the rational quotient of one unitary
group is linear in the polynomial datum.

## Relation to the literature

Source: undetermined. Rapid decay of theta kernels for data supported on matrices with a left
inverse; no reference is recorded here.
-/

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields SchurModule ThetaFunction UnitaryGroups Weil

@[expose] public section

open Weil

open Exchange Analysis.Exchange DiscreteSeries.Exchange MatrixAlgebra.Exchange NumberFields.Exchange UnitaryGroups.Exchange Weil.Exchange

noncomputable section

namespace Exchange
open Analysis.Exchange DiscreteSeries.Exchange MatrixAlgebra.Exchange NumberFields.Exchange UnitaryGroups.Exchange Weil.Exchange

open NumberField Matrix Finset MeasureTheory Ideal.Quotient Rows Subgroup IsLevel Fock Space

variable {E n b : Type} [Field E] [CMType E] [WeilData E] [Fintype n] [DecidableEq n] [Fintype b]
  [DecidableEq b]

/-- Let `S` and `V` be hermitian spaces with signs `s` and `t` at the infinite places. If some place
divides the modulus `𝔪` and the function `Ψ` on matrices modulo `𝔪` is supported on matrices with a
left inverse, the theta kernel `modKernel` of `(S, V)` for `Ψ`, the polynomial `P` and the twisting
characters `a`, `β` has rapid decay in the adelic point `g` of `U(S)`: its product with any power of
the height is bounded. -/
lemma isRapid_modKernel {s : n → ℤˣ} {t : b → ℤˣ} {𝔪 : Modulus E} (S : Space E n s)
    (V : Space E b t) (a β : AutChar E) (h𝔪 : Nonempty 𝔪.places)
    {Ψ : Matrix b n 𝔪.ResidueRing → ℂ}
    (hΨ : ∀ y : Matrix b n 𝔪.ResidueRing, Ψ y ≠ 0 → HasLeftInv y)
    (P : MvPolynomial (NumberField.InfinitePlace E × b × n) ℂ) (h : G E t) :
    S.IsRapid fun g : G E s ↦ modKernel S V a β 𝔪 Ψ P g h := by
  intro M
  -- `decay`: |θ(g, h)| ht(g)^M ≤ C · (N-th moment of the Fock vector) · ht(h)^B, for all `g`
  obtain ⟨B, N, C, decay⟩ := pairTheta_modDatum_decay S V a β h𝔪 hΨ M
  exact ⟨_, fun g ↦ decay _ h g (Fock.fockMoment_polyVector_ne_top N P)⟩

/-- For a nontrivial modulus and a datum `Ψ` supported on matrices with a left inverse,
integrating the modified kernel over the rational quotient of `U(S)` is linear in the
polynomial datum. The point `g` of `U(T)` is fixed. -/
noncomputable def modKernelIntegralForm {s : b → ℤˣ} {t : n → ℤˣ} (S : Space E b s)
    (T : Space E n t) (α β : AutChar E) {𝔪 : Modulus E} (h𝔪 : Nonempty 𝔪.places)
    {Ψ : Matrix n b 𝔪.ResidueRing → ℂ}
    (hΨ : ∀ y : Matrix n b 𝔪.ResidueRing, Ψ y ≠ 0 → HasLeftInv y) (g : G E t) :
    MvPolynomial (InfinitePlace E × n × b) ℂ →ₗ[ℂ] ℂ :=
  have h_int (Q : MvPolynomial (InfinitePlace E × n × b) ℂ) :
      Integrable (fun x : G E s ↦ modKernelBilin S T α β 𝔪 x g Ψ Q) S.quotMeasure :=
    (isRapid_modKernel S T α β h𝔪 hΨ Q g).integrable (by fun_prop [modKernel])
  { toFun Q := ∫ x : G E s, modKernelBilin S T α β 𝔪 x g Ψ Q ∂S.quotMeasure
    map_add' Q Q' := by simp only [map_add, integral_add (h_int Q) (h_int Q')]
    map_smul' c Q := by simp [integral_const_mul] }

/-- Evaluating the linear form at `Q` gives the integral of the modified kernel with polynomial
datum `Q` over the rational quotient of `U(S)`. -/
lemma modKernelIntegralForm_spec {s : b → ℤˣ} {t : n → ℤˣ} (S : Space E b s)
    (T : Space E n t) (α β : AutChar E) {𝔪 : Modulus E} (h𝔪 : Nonempty 𝔪.places)
    {Ψ : Matrix n b 𝔪.ResidueRing → ℂ}
    (hΨ : ∀ y : Matrix n b 𝔪.ResidueRing, Ψ y ≠ 0 → HasLeftInv y) (g : G E t)
    (Q : MvPolynomial (InfinitePlace E × n × b) ℂ) :
    modKernelIntegralForm S T α β h𝔪 hΨ g Q =
      ∫ x : G E s, modKernel S T α β 𝔪 Ψ Q x g ∂S.quotMeasure :=
  rfl

end Exchange

end
