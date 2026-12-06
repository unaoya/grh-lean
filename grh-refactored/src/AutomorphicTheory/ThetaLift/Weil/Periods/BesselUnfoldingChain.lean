module

public import AutomorphicTheory.ThetaLift.Weil.Periods.ConstantTerm

/-!
# Successive unfolding of Bessel periods

For each adjacent pair of graded spaces, apply the Bessel unfolding operator to the
function from the preceding stage, and translate the result at the new outer point.

## Relation to the literature

Source: undetermined.
-/

open AutomorphicForm ClassField NumberFields SchurModule UnitaryGroups Weil

@[expose] public section


open Exchange

noncomputable section

namespace UnitaryGroups.Grading

open UnitaryGroups.Space

variable {E ι ι' X X' : Type} [Field E] [CMType E] [WeilData E]
  [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']
  [Fintype X] [DecidableEq X] [Fintype X'] [DecidableEq X']
  {s s' : ℕ} {N : E} {ε : ι → ℤˣ} {ε' : ι' → ℤˣ}
  {V : Space E ι ε} {V' : Space E ι' ε'}
  (Y : Grading V N X s) (Y' : Grading V' N X' s')
  (α : (n : Type) → [Fintype n] → AutChar E) (f : 𝒮 (V.hom V'))

omit [Fintype X] [Fintype X'] in
/-- A target translation of the point of evaluation can be transferred to the datum
along with its source translation. -/
theorem constTermAtStringMap_targetTranslate (g b : G E ε) (h a : G E ε') :
    Y.constTermAtStringMap Y' α (twistedPairWeil α (b, 1) f) g (h * a) =
      Y.constTermAtStringMap Y' α (twistedPairWeil α (b, a) f) g h := by
  simp only [constTermAtStringMap, Analysis.rep_apply_apply, Prod.mk_mul_mk, mul_one]

end UnitaryGroups.Grading

namespace ThetaLift.Seesaw

open Function UnitaryGroups.Space

variable {E : Type} [Field E] [CMType E] [WeilData E]
  {I X : ℕ → Type} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
  [∀ j, Fintype (X j)] [∀ j, DecidableEq (X j)]
  {ε : ∀ j, I j → ℤˣ} {V : ∀ j, Space E (I j) (ε j)} {N : E} {m : ℕ}
  (Y : ∀ j, j ≤ m → Grading (V j) N (X j) (m - j))
  (α : ℕ → AutChar E) (datum : ∀ j, 𝒮 ((V j).hom (V (j + 1))))
  (W : (Y 0 (Nat.zero_le m)).besselGroup → ℂ)

/-- The function on the Bessel group at stage `j`. Each step moves the datum by
the previous outer point and evaluates the unfolded function at the new outer point. -/
def unfoldBesselChain (g : ∀ j, G E (ε j)) :
    ∀ j (hj : j ≤ m), (Y j hj).besselGroup → ℂ
  | 0, _ => W
  | j + 1, hj => fun r ↦
    (Y j (Nat.le_of_succ_le hj)).unfoldStep (Y (j + 1) hj) (rankTwist (α j))
      (twistedPairWeil (rankTwist (α j)) (g j, 1) (datum j))
      (unfoldBesselChain g j (Nat.le_of_succ_le hj)) (r.val * g (j + 1))

omit [∀ j, Fintype (X j)] in
/-- The unfolded function up to stage `j` only uses the outer points up to that stage. -/
theorem unfoldBesselChain_eq_of_eqOn
    {g g' : ∀ j, G E (ε j)} (j : ℕ) (hj : j ≤ m) (h : ∀ i ≤ j, g i = g' i) :
    unfoldBesselChain Y α datum W g j hj = unfoldBesselChain Y α datum W g' j hj := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have hPrev : ∀ i ≤ j, g i = g' i := fun i hi ↦ h i (hi.trans (Nat.le_succ j))
    simp only [unfoldBesselChain, ih (Nat.le_of_succ_le hj) hPrev, h j (Nat.le_succ _), h (j + 1) le_rfl]

private theorem isEquivariant_unfoldStep_of_length_eq
    {ι ι' X X' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']
    [Fintype X] [DecidableEq X] [Fintype X'] [DecidableEq X']
    {ε : ι → ℤˣ} {ε' : ι' → ℤˣ} {V : Space E ι ε} {V' : Space E ι' ε'}
    {N : E} {s s' : ℕ} {Y : Grading V N X s} {Y' : Grading V' N X' s'}
    {α : (n : Type) → [Fintype n] → AutChar E} {f : 𝒮 (V.hom V')}
    {W : Y.besselGroup → ℂ} (hLength : s' = s - 1)
    (hW : Y.IsEquivariant W) (hConst : Y'.genericConst = Y.genericConst) (g : G E ε') :
    Y'.IsEquivariant (fun r : Y'.besselGroup ↦ Y.unfoldStep Y' α f W (r.val * g)) := by
  subst s'
  exact Grading.isEquivariant_unfoldStep hW hConst g

/-- Bessel equivariance persists along the chain when the adjacent gradings use
the same unipotent character parameter. -/
theorem isEquivariant_unfoldBesselChain (g : ∀ j, G E (ε j))
    (hW : (Y 0 (Nat.zero_le m)).IsEquivariant W)
    (hConst : ∀ j (hj : j + 1 ≤ m),
      (Y (j + 1) hj).genericConst = (Y j (Nat.le_of_succ_le hj)).genericConst)
    (j : ℕ) (hj : j ≤ m) :
    (Y j hj).IsEquivariant (unfoldBesselChain Y α datum W g j hj) := by
  induction j with
  | zero => exact hW
  | succ j ih =>
    exact isEquivariant_unfoldStep_of_length_eq (by omega)
      (ih (Nat.le_of_succ_le hj)) (hConst j hj) (g (j + 1))

section SourceForm

variable {κ : NumberField.InfinitePlace E → ℕ → ℕ} {e : NumberField.InfinitePlace E → ℤ}
  (t : (WeylIndex (X 0) κ → ℂ) →ₗ[ℂ] ℂ)
  (φ : AlgForm (E := E) (X 0) κ e)

/-- The chain of Bessel functions starting from the coefficient of a source
algebraic form at the supplied linear functional. -/
def unfoldBesselChainFromForm (g : ∀ j, G E (ε j)) :
    ∀ j (hj : j ≤ m), (Y j hj).besselGroup → ℂ :=
  unfoldBesselChain Y α datum ((Y 0 (Nat.zero_le m)).sourceFn t φ) g

/-- The function on the next adelic unitary group after one more Bessel
unfolding, before translating by the next outer point. -/
def unfoldBesselStageFromForm (g : ∀ j, G E (ε j)) (j : ℕ) (hj : j ≤ m)
    {X' : Type} {s' : ℕ} [Fintype X'] [DecidableEq X']
    (Y' : Grading (V (j + 1)) N X' s') : G E (ε (j + 1)) → ℂ :=
  (Y j hj).unfoldStep Y' (rankTwist (α j))
    (twistedPairWeil (rankTwist (α j)) (g j, 1) (datum j))
    (unfoldBesselChainFromForm Y α datum t φ g j hj)

/-- At the next Bessel stage, evaluate the unfolded function at the Bessel element
times the next outer point. -/
theorem unfoldBesselChainFromForm_succ (g : ∀ j, G E (ε j))
    (j : ℕ) (hj : j + 1 ≤ m) (r : (Y (j + 1) hj).besselGroup) :
    unfoldBesselChainFromForm Y α datum t φ g (j + 1) hj r =
      unfoldBesselStageFromForm Y α datum t φ g j (Nat.le_of_succ_le hj)
        (Y (j + 1) hj) (r.val * g (j + 1)) := rfl

/-- The unfolded function on the next group uses only the outer points through stage `j`. -/
theorem unfoldBesselStageFromForm_eq_of_eqOn
    {g g' : ∀ j, G E (ε j)} (j : ℕ) (hj : j ≤ m)
    {X' : Type} {s' : ℕ} [Fintype X'] [DecidableEq X']
    (Y' : Grading (V (j + 1)) N X' s') (h : ∀ i ≤ j, g i = g' i) :
    unfoldBesselStageFromForm Y α datum t φ g j hj Y' =
      unfoldBesselStageFromForm Y α datum t φ g' j hj Y' := by
  have h_chain := unfoldBesselChain_eq_of_eqOn Y α datum
    ((Y 0 (Nat.zero_le m)).sourceFn t φ) j hj h
  simp only [unfoldBesselStageFromForm, unfoldBesselChainFromForm, h_chain, h j le_rfl]

/-- Updating a later outer point, in its real and finite components, leaves the
unfolded function on the next group unchanged. -/
theorem unfoldBesselStageFromForm_update
    (ξ : ∀ j, GInf E (ε j)) (y : ∀ j, Gf E (I j))
    {l : ℕ} (a : GInf E (ε l)) (b : Gf E (I l))
    (j : ℕ) (hj : j ≤ m) (hjl : j < l)
    {X' : Type} {s' : ℕ} [Fintype X'] [DecidableEq X']
    (Y' : Grading (V (j + 1)) N X' s') :
    unfoldBesselStageFromForm Y α datum t φ
        (fun i ↦ (update ξ l a i, update y l b i)) j hj Y' =
      unfoldBesselStageFromForm Y α datum t φ (fun i ↦ (ξ i, y i)) j hj Y' := by
  apply unfoldBesselStageFromForm_eq_of_eqOn
  intro i hi
  simp only [update_of_ne (hi.trans_lt hjl).ne]

/-- Starting from a source form on an odd string, adjacent gradings with the
same generic character parameter preserve Bessel equivariance. -/
theorem isEquivariant_unfoldBesselChainFromForm (g : ∀ j, G E (ε j))
    (hOdd : Odd m)
    (hConst : ∀ j (hj : j + 1 ≤ m),
      (Y (j + 1) hj).genericConst = (Y j (Nat.le_of_succ_le hj)).genericConst)
    (j : ℕ) (hj : j ≤ m) :
    (Y j hj).IsEquivariant (unfoldBesselChainFromForm Y α datum t φ g j hj) :=
  isEquivariant_unfoldBesselChain Y α datum _ g
    ((Y 0 (Nat.zero_le m)).isEquivariant_sourceFn hOdd t φ) hConst j hj

end SourceForm

end ThetaLift.Seesaw

end
