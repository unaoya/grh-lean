module

public import AutomorphicTheory.ThetaLift.Weil.Periods.BesselUnfoldingChain
public import Representations.UnitaryGroups.Weil.Periods.GradedLattice

/-!
# Propagation of lattice bounds in Bessel unfolding

A nonzero Bessel integral has a point where the preceding function and the
constant term are nonzero. This carries a bound for the finite Bessel orbit
through the chain.

## Relation to the literature

Source: undetermined.
-/

open AutomorphicForm ClassField NumberFields SchurModule UnitaryGroups Weil

@[expose] public section


open Exchange

namespace ThetaLift.Seesaw

open MeasureTheory UnitaryGroups.Space

variable {E : Type} [Field E] [CMType E] [WeilData E]
  {I X : ℕ → Type} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
  [∀ j, Fintype (X j)] [∀ j, DecidableEq (X j)]
  {ε : ∀ j, I j → ℤˣ} {V : ∀ j, Space E (I j) (ε j)} {N : E} {m : ℕ}
  {κ : NumberField.InfinitePlace E → ℕ → ℕ} {e : NumberField.InfinitePlace E → ℤ}

/-- Starting from bounded finite Bessel orbits, propagate lattice bounds to
each graded lattice in the orbit of a nonzero unfolded value. The step
hypothesis uses the unshifted datum at the translated source point. -/
theorem hasLatticeBounds_of_unfoldBesselStageFromForm_ne_zero
    (Y : ∀ j, j ≤ m → Grading (V j) N (X j) (m - j))
    (α : ℕ → AutChar E) (datum : ∀ j, 𝒮 ((V j).hom (V (j + 1))))
    (t : (WeylIndex (X 0) κ → ℂ) →ₗ[ℂ] ℂ) (φ : AlgForm (E := E) (X 0) κ e)
    (g : ∀ j, G E (ε j)) (q : (𝔸f E)ˣ)
    (hInitial : ∀ γ : (Y 0 (Nat.zero_le m)).besselGroup,
      (Y 0 (Nat.zero_le m)).HasBoundedOrbit q.val 0 (γ.val * g 0).2)
    (hStep : ∀ j (hj : j + 1 ≤ m),
      let Y₀ := Y j (Nat.le_of_succ_le hj)
      let Y₁ := Y (j + 1) hj
      ∀ (γ : Y₀.besselGroup) (z : G E (ε (j + 1))),
        Y₀.HasBoundedOrbit q.val j (γ.val * g j).2 →
        Y₀.constTermAtStringMap Y₁ (rankTwist (α j)) (datum j) (γ.val * g j) z ≠ 0 →
        unfoldBesselStageFromForm Y α datum t φ g j (Nat.le_of_succ_le hj) Y₁ z ≠ 0 →
        ∀ r ∈ Y₁.besselFin, Y₁.IsGraded ((V (j + 1)).lattice (r * z.2)) →
          Y₁.HasLatticeBounds q.val (j + 1) (r * z.2))
    (j : ℕ) (hj : j + 1 ≤ m) (z : G E (ε (j + 1)))
    (hne : unfoldBesselStageFromForm Y α datum t φ g j (Nat.le_of_succ_le hj) (Y (j + 1) hj) z ≠ 0)
    (r : Gf E (I (j + 1))) (hr : r ∈ (Y (j + 1) hj).besselFin)
    (hgraded : (Y (j + 1) hj).IsGraded ((V (j + 1)).lattice (r * z.2))) :
    (Y (j + 1) hj).HasLatticeBounds q.val (j + 1) (r * z.2) := by
  induction j with
  | zero =>
    obtain ⟨γ, hγ⟩ := exists_ne_zero_of_integral_ne_zero hne
    refine hStep 0 hj γ z (hInitial γ) ?_ hne r hr hgraded
    simpa only [Grading.constTermAtStringMap, Analysis.rep_apply_apply, Prod.mk_mul_mk, mul_one]
      using right_ne_zero_of_mul hγ
  | succ j ih =>
    obtain ⟨γ, hγ⟩ := exists_ne_zero_of_integral_ne_zero hne
    refine hStep (j + 1) hj γ z ?_ ?_ hne r hr hgraded
    · exact .of_forall (ih (Nat.le_of_succ_le hj) (γ.val * g (j + 1)) (left_ne_zero_of_mul hγ))
    · simpa only [Grading.constTermAtStringMap, Analysis.rep_apply_apply, Prod.mk_mul_mk, mul_one]
        using right_ne_zero_of_mul hγ

end ThetaLift.Seesaw

end
