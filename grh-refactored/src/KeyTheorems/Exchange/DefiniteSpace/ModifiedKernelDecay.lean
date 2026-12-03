module

public import Lib.Weil.DualPair.KernelDecay

/-!
# Rapid decay of the modified kernel

The modified kernel from the explicit matching has rapid decay.

## Relation to the literature

Source: undetermined. Rapid decay of theta kernels for data supported on matrices with a left
inverse; no reference is recorded here.
-/

@[expose] public section

open New Exchange New.Exchange

noncomputable section

namespace Exchange
open New.Exchange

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

end Exchange

end
