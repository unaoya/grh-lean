module

public import Foundations.PowerSeries.General.Algebra.PolynomialOperators
public import AutomorphicTheory.Weil.DualPair.KernelLaws
public import AutomorphicTheory.AutomorphicForm.GLn.SchurModule.SchurNorm
public import AutomorphicTheory.Weil.TameAndSplittingCharacters.SplitTameCharacters
public import New.NumberTheory.Twists.TameCharacters -- shake: keep
public import Representations.SchurModule.YoungDiagram.General.DeterminantProducts.Substitutions

/-! # Rational translation of the theta kernel on a standard space -/

open New Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields SchurModule ThetaFunction UnitaryGroups Weil

namespace ThetaLift.Rows
end ThetaLift.Rows

@[expose] public section

open PoincareMap

noncomputable section

namespace ThetaLift.Rows
open MatrixAlgebra.Rows SchurModule.Rows UnitaryGroups.Rows Weil.Rows

open Matrix MvPolynomial Real Fintype Finset Space Parameters RingHom NeZero
open NumberField (InfinitePlace)

variable {E L N : Type} [Field E] [CMType E] [WeilData E] [Fintype L] [DecidableEq L] [Fintype N]
  [DecidableEq N]

/-- Let `a`, `b` be automorphic characters of `U(1)` (`AutChar`) with exponents `e`, `e'` at the
infinite places and residue characters `ψ`, `ψ'`. Translating the finite adelic points `g`, `h` by
the finite parts (`embFin`) of rational points `γ`, `γ'` substitutes
`x_τ ↦ (Φ τ γ'⁻¹)ᵀ x_τ (Φ τ γ)ᵀ` in `Q` (`twoSidedSubst`) and multiplies the kernel by
`∏ τ, Φ τ (det γ') ^ (-e τ) * Φ τ (det γ) ^ e' τ`. Here `(1, g)` has trivial real part, and `Φ τ` is
the complex embedding of `E` that the CM type chooses at the place `τ`. -/
lemma modKernelStdSpace_embFin_mul {a b : AutChar E} {e e' : InfinitePlace E → ℤ}
    {ψ ψ' : (w : FinPlace E) → MulChar (ResField w) ℂ} (ha : a.HasWeight e ψ)
    (hb : b.HasWeight e' ψ') (𝔪 : Modulus E) (Ψ : Matrix N L 𝔪.ResidueRing → ℂ)
    (Q : MvPolynomial (InfinitePlace E × N × L) ℂ) (γ : U (stdSpace E L).J)
    (γ' : U (stdSpace E N).J) (g : Gf E L) (h : Gf E N) :
    modKernelStdSpace (stdSpace E L) a b 𝔪 Ψ Q
        (1, (stdSpace E L).embFin γ * g) ((stdSpace E N).embFin γ' * h) =
      (∏ τ : InfinitePlace E,
          Φ τ (γ' : Matrix N N E).det ^ (-e τ) * Φ τ (γ : Matrix L L E).det ^ e' τ) *
        modKernelStdSpace (stdSpace E L) a b 𝔪 Ψ
          (twoSidedSubst (fun τ : InfinitePlace E ↦ (↑γ'⁻¹ : Matrix N N E).map (Φ τ))
            (fun τ : InfinitePlace E ↦ (γ : Matrix L L E).map (Φ τ)) Q) (1, g) h := by
  -- The kernel is invariant under the rational points `γ⁻¹`, `γ'⁻¹`. They cancel the finite
  -- translations and leave the real point `(x, y)`, which lies in the maximal compact
  -- subgroups (the spaces are definite) and acts on the Fock vector by substitution and a scalar.
  let S : Space E L 1 := stdSpace E L
  let T : Space E N 1 := stdSpace E N
  let x : GInf E (1 : L → ℤˣ) := (S.ratEmbed γ⁻¹).1
  let y : GInf E (1 : N → ℤˣ) := (T.ratEmbed γ'⁻¹).1
  have hx : S.ratEmbed γ⁻¹ * (1, S.embFin γ * g) = (x, g) := by ext1 <;> simp [x, embFin]
  have hy : T.ratEmbed γ'⁻¹ * (1, T.embFin γ' * h) = (y, h) := by ext1 <;> simp [y, embFin]
  have h_inv (f : 𝒮 (S.hom T)) : pairTheta S T a b f ((x, g), y, h) =
      pairTheta S T a b f ((1, S.embFin γ * g), 1, T.embFin γ' * h) := by
    rw [← hx, ← hy]
    exact (pairThetaKer S T a b).rat_mul ⟨γ⁻¹, rfl⟩ ⟨γ'⁻¹, rfl⟩ ..
  -- All signs are `1`: every matrix is block diagonal, and the principal minors are `det` or `1`.
  -- At the place `τ` the points `x`, `y` and `x⁻¹` are the images of `γ⁻¹`, `γ'⁻¹` and `γ`.
  have hx_inv (τ : InfinitePlace E) : (↑(x τ)⁻¹ : GL L ℂ) = (Φ τ).mapMatrix (γ : Matrix L L E) := by
    simp [← stdSpace_ratEmbed_apply γ τ, x, S]
  have h_real : realPairWeil e e' (x, y) (Fock.polyVector (realSigns E (homSigns 1 1)) Q) =
      (∏ τ, Φ τ (γ' : Matrix N N E).det ^ (-e τ) * Φ τ (γ : Matrix L L E).det ^ e' τ) •
        Fock.polyVector _ (twoSidedSubst (fun τ ↦ (↑γ'⁻¹ : Matrix N N E).map (Φ τ))
          (fun τ ↦ (γ : Matrix L L E).map (Φ τ)) Q) := by
    rw [realPairWeil_polyVector e e' (x := x) (y := y) (by simp) (by simp)]
    simp only [hx_inv, x, y, S, T, stdSpace_ratEmbed_apply]
    simp [← map_det, ← mapMatrix_apply, principalMinor_of_forall,
      DiscreteSeries.principalMinor_of_forall_not]
  rw [modKernelStdSpace, modKernel, ← h_inv, pairTheta, modDatum, pairWeil_integrated_all, h_real]
  simp [modKernel, pairTheta, modDatum, pairWeil_integrated_fin, S, T]


end ThetaLift.Rows

end

end
