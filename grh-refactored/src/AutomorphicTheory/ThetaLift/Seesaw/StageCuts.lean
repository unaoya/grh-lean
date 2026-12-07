module

public import AutomorphicTheory.ThetaLift.Seesaw.SeesawIdentity

/-!
# Finite cuts of the stages of a seesaw

The local congruence conditions give a finite cut at each positive stage.
The compact subgroup at the initial stage gives the first cut.
-/

open NumberField NumberFields UnitaryGroups AutomorphicForm Gf Weil
open scoped BigOperators NumberField

@[expose] public section

namespace ThetaLift.Seesaw

/-- Construct the positive-stage cuts from the local congruence conditions. -/
theorem exists_positiveStageCuts_of_localCongruence
    {E : Type} [Field E] [CMType E] [WeilData E]
    {I X : ℕ → Type} [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    {ε : ∀ i, I i → ℤˣ} {V : ∀ i, Space E (I i) (ε i)} {N : E} {m : ℕ}
    (Y : ∀ i, i ≤ m → Grading (V i) N (X i) (m - i))
    (J : ∀ i, Subgroup (Gf E (I i))) [∀ i, IsLevel (J i)]
    (hJ : ∀ i, J i ≤ stdLevel E (I i))
    (Q : Finset (FinPlace E)) (a : (𝔸f E)ˣ)
    (hUnit : ∀ w : FinPlace E, w ∉ Q → Valued.v (a.val w) = 1)
    (hNorm : ∀ w : FinPlace E, w ∈ Q ∨ star w ∈ Q → ↑(∏ v ∈ Q, v.q) ∈ w.asIdeal)
    (hRed : ∀ i, ∀ u ∈ J i, ∀ w ∈ Q, u.atPlace w ∈ localCongruence (I i) w 0) :
    ∃ T : PositiveStageCuts J m, ∀ j hj,
      (Y (j + 1) hj).IsIntegralBoundedOrbitCover (J (j + 1)) Q a (j + 1) (T j hj) := by
  have h_exists (j : ℕ) (hj : j + 1 ≤ m) :=
    (Y (j + 1) hj).exists_integralBoundedOrbitCover_of_localCongruence
      (J (j + 1)) (hJ (j + 1)) Q a (j + 1) hUnit hNorm (hRed (j + 1))
  choose T hT using h_exists
  exact ⟨T, hT⟩

/-- The first cut consists of the cosets in the compact initial level. The positive
cuts are the given cuts of the corresponding graded orbits. -/
noncomputable def PositiveStageCuts.points
    {E : Type} [Field E] [CMType E]
    {I : ℕ → Type} [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)] {m : ℕ}
    {J : ∀ i, Subgroup (Gf E (I i))} (T : PositiveStageCuts J m)
    (H : Subgroup (Gf E (I 0))) [IsLevel (J 0)] [IsLevel H] :
    ∀ i, i < m + 1 → Finset (Gf E (I i) ⧸ J i) :=
  fun i ↦ Nat.casesOn (motive := fun j ↦ j < m + 1 → Finset (Gf E (I j) ⧸ J j)) i
    (fun _ ↦ QuotientGroup.compactSubgroupCosets
      (IsLevel.isOpen (K := J 0)) (IsLevel.isCompact (K := H)))
    (fun j hj ↦ T j (Nat.le_of_lt_succ hj))

/-- The first cut has weight one. At a positive stage the weight counts the
translates of the cut that cover the coset. -/
noncomputable def PositiveStageCuts.multiplicity
    {E : Type} [Field E] [CMType E] [WeilData E]
    {I X : ℕ → Type} [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    {ε : ∀ i, I i → ℤˣ} {V : ∀ i, Space E (I i) (ε i)} {N : E} {m : ℕ}
    (Y : ∀ i, i ≤ m → Grading (V i) N (X i) (m - i))
    {J : ∀ i, Subgroup (Gf E (I i))} (T : PositiveStageCuts J m) :
    ∀ i, i < m + 1 → (Gf E (I i) ⧸ J i) → ℕ :=
  fun i ↦ Nat.casesOn (motive := fun j ↦ j < m + 1 → (Gf E (I j) ⧸ J j) → ℕ) i
    (fun _ _ ↦ 1)
    (fun j hj ↦ AutomorphicForm.Seesaw.coverMultiplicity
      (Y (j + 1) (Nat.le_of_lt_succ hj)).besselFin (stdLevel E (I (j + 1)))
      (T j (Nat.le_of_lt_succ hj)))

end ThetaLift.Seesaw
