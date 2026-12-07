module

public import Foundations.Analysis.Adelic.QuotientMeasure.UnfoldingInStages
public import AutomorphicTheory.Weil.DualPairIntegrals.AdaptedSplitting
public import AutomorphicTheory.Weil.DualPairIntegrals.ThetaIntegrals
public import AutomorphicTheory.Weil.MixedModel.AdelicInvolutions

/-!
# Vanishing of theta descents

`ThetaLift.SiegelWeil.DescentsVanish` says the theta descents of a function vanish for data that are
vacua above given places. The predicate is preserved by the group operations used in the descent.

## Relation to the literature

Source: undetermined.
-/

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields SchurModule ThetaFunction UnitaryGroups Weil

namespace MatrixAlgebra.U
end MatrixAlgebra.U
namespace UnitaryGroups.Space
end UnitaryGroups.Space
namespace ThetaLift.SiegelWeil
end ThetaLift.SiegelWeil

@[expose] public section


open Exchange

namespace ThetaLift.SiegelWeil
open UnitaryGroups.SiegelWeil Weil.SiegelWeil

open Space Fock

variable {E n m : Type} [Field E] [CMType E] [WeilData E] [Fintype n] [DecidableEq n] [Fintype m]
  [DecidableEq m] {s : n → ℤˣ} {t : m → ℤˣ}

/-- All descents of `Y` from `U(V)` to `U(W)` vanish, for the data that are vacua above the places
of `S` and their conjugates: for every datum `f` on `Hom(W, V)` fixed by the projection `projOn S`,
the function `g ↦ ∫ θ_f(g, h) Y(h) dh` on `U(W)(𝔸)` is zero. The integral is over the adelic
quotient `[U(V)]`, and `θ_f` is the theta kernel of the pair twisted by `a (det h)`, for the
character `a` of `U(1)`. No twist in `g` is taken: it would only multiply a descent by a character
of `det g`. -/
def DescentsVanish (W : Space E n s) (V : Space E m t) (a : AutChar E) (S : Set (FinPlace E))
    (Y : G E t → ℂ) : Prop :=
  ∀ f : 𝒮 (W.hom V), projOn (W.hom V) S f = f → lift (pairThetaKer W V a 1).swap f Y = 0

variable {W : Space E n s} {a : AutChar E}

/-- Translations: let `Y` be an automorphic function on `U(V)(𝔸)` whose descents to `U(W)` vanish
for data that are vacua above `S`. If `h₀` is integral (lies in `localIntGL m w`) at every place `w`
of `S`, then the descents of the right translate of `Y` by `h₀` vanish as well. -/
lemma DescentsVanish.comp_mul_right {V : Space E m t} {S : Set (FinPlace E)} {Y : G E t → ℂ}
    (h_vanish : DescentsVanish W V a S Y) (hY : V.IsAutomorphic Y) {h₀ : G E t}
    (hh₀ : ∀ w ∈ S, h₀.2.atPlace w ∈ localIntGL m w) :
    DescentsVanish W V a S fun h : G E t ↦ Y (h * h₀) := by
  intro f hf
  -- The descent of the translate by `f` is the descent of `Y` by `ω(1, h₀⁻¹) f`.
  have h_move : lift (pairThetaKer W V a 1).swap f (fun h ↦ Y (h * h₀)) =
      lift (pairThetaKer W V a 1).swap (pairWeil W V a 1 (1, h₀⁻¹) f) Y := by
    simpa using ((pairThetaKer W V a 1).swap.lift_omega_left hY h₀⁻¹ (φ := f)).symm
  -- The datum `ω(1, h₀⁻¹) f` is again vacuum above `S`, as `h₀` is integral there.
  rw [h_move]
  exact h_vanish _ (projOn_pairWeil hf (1, h₀⁻¹) fun w hw ↦
    G.onHom_atPlace_mem (by simp) (by simpa using inv_mem (hh₀ w hw)))

/-- To show that all descents of `Y` by data that are vacua off a set `Σ` of places vanish, it is
enough to test special data. Here `V` is definite, `A` is a set of finite places disjoint from its
conjugate, and `Σ = A.conjClosure` consists of the places of `A` and their conjugates. For a
Schwartz–Bruhat function `Ψ` above `A`, the operator `schrodingerOp A Ψ` is the combination of
finite Heisenberg operators with which `Ψ` acts on the data. The special datum of `(P, Ψ)` applies
it to the vacuum `vacElem` of `Hom(W, V)`, and then integrates (`integrated`) the real Heisenberg
operators against the Fock vector `polyVector _ P` of the polynomial `P`, with the signs
`realSigns E (homSigns s 1)` of the coordinates at infinity. -/
lemma DescentsVanish.of_schrodingerOp {V : Space E m 1} {A : Set (FinPlace E)}
    (hA : A.IsConjDisjoint) {Y : G E 1 → ℂ} (hY : V.IsAutomorphic Y)
    (h_special : ∀ (P : MvPolynomial (NumberField.InfinitePlace E × m × n) ℂ)
      (Ψ : (m × n → 𝔸f E) → ℂ) [IsSchwartzBruhat A Ψ],
      lift (pairThetaKer W V a 1).swap
        (integrated (W.hom V) (polyVector (realSigns E (homSigns s 1)) P)
          (schrodingerOp (W.hom V) A Ψ (vacElem (W.hom V)))) Y = 0) :
    DescentsVanish W V a A.conjClosureᶜ Y := by
  intro f hf
  funext g
  -- The descent at `g` is a bounded functional `L g` of the datum, so it suffices to test the data
  -- `v_P ⊗ ρ(x) vacElem` with `x` finite and supported on `Σ`.
  let L := (pairThetaKer W V a 1).swap.liftFunctional Y
  have hL : ∀ (φ : 𝒮 (W.hom V)) (k : G E s), lift (pairThetaKer W V a 1).swap φ Y k = L k φ :=
    (pairThetaKer W V a 1).swap.liftFunctional_apply (hY.mem_rapidAutomorphicForm fun _ _ ↦ rfl)
  rw [hL, Pi.zero_apply]
  refine map_eq_zero_of_map_integrated_eq_zero (W.hom V) hf fun P x hx ↦ ?_
  -- `ρ(x) vacElem` is a multiple of the image of `vacElem` under an operator `schrodingerOp A Ψ`.
  have hx_idem : idem A.conjClosure • x = x := by aesop (add simp idem_apply)
  have h_multiple : (W.hom V).finHeisenbergOp x (vacElem (W.hom V)) = stdLattice.semichar x •
      schrodingerOp (W.hom V) A (schrodingerAct A x (boxIndicator (m × n) A))
        (vacElem (W.hom V)) := by
    simp [schrodingerOp_schrodingerAct_boxIndicator hA, hx_idem, finHeisenbergOp]
  rw [h_multiple, map_smul, map_smul, ← hL, h_special, Pi.zero_apply, smul_zero]

end ThetaLift.SiegelWeil
