module

public import AutomorphicTheory.ThetaLift.Chains.AdmissibleCombinations
public import AutomorphicTheory.ThetaLift.Chains.GluingTranslations

/-!
# Coefficients of the expansion by gluing classes

The gluing classes of a chain add finite adelic translations in pairs. Collating the resulting
translations gives a finitely supported coefficient function, with size controlled by the number
of gluing classes.

## Relation to the literature

Source: undetermined.
-/

open NumberFields UnitaryGroups

@[expose] public section

noncomputable section

namespace ThetaLift.Seesaw

variable {E : Type} [Field E] [CMType E]
  (I : ℕ → Type) (P : Finset (FinPlace E)) (N m : ℕ)
  [Fintype (GluingClasses I P N m)]

open scoped Classical in
/-- Each gluing class contributes one to the coefficient at its translation plus the original tuple.
Classes with equal resulting translations contribute to the same coefficient. -/
noncomputable def gluingClassCoeffs (t : ∀ j : ℕ, (I (j + 1) ⊕ Unit) × (I j ⊕ Unit) → 𝔸f E) :
    (∀ j : ℕ, (I (j + 1) ⊕ Unit) × (I j ⊕ Unit) → 𝔸f E) →₀ ℂ :=
  IsAdmissibleCombination.bindCoeffs
    (Finsupp.indicator (Finset.univ : Finset (GluingClasses I P N m)) fun _ _ ↦ (1 : ℂ))
    fun y ↦ Finsupp.single (t + gluingTuple I y) 1

open scoped Classical in
/-- The translated gluing classes give admissible coefficients of denominator one, with their
number as the bound for the sum of the conjugate norms. Evaluation gives the sum over the original
classes. -/
lemma gluingClassCoeffs_spec {Z : Type*} [AddCommGroup Z] [Module ℂ Z]
    (v : (∀ j : ℕ, (I (j + 1) ⊕ Unit) × (I j ⊕ Unit) → 𝔸f E) → Z)
    {A : Set (∀ j : ℕ, (I (j + 1) ⊕ Unit) × (I j ⊕ Unit) → 𝔸f E)} {q : ℕ} {p : Prop}
    {t : ∀ j : ℕ, (I (j + 1) ⊕ Unit) × (I j ⊕ Unit) → 𝔸f E}
    (h_mem : ∀ y : GluingClasses I P N m, t + gluingTuple I y ∈ A) :
    IsAdmissibleCoeffs A q 1 p (Fintype.card (GluingClasses I P N m))
      (gluingClassCoeffs I P N m t) ∧
      (∑ y : GluingClasses I P N m, v (t + gluingTuple I y)) =
        Finsupp.linearCombination ℂ v (gluingClassCoeffs I P N m t) := by
  classical
  let c := Finsupp.indicator (Finset.univ : Finset (GluingClasses I P N m)) fun _ _ ↦ (1 : ℂ)
  let r (y : GluingClasses I P N m) := Finsupp.single (t + gluingTuple I y) (1 : ℂ)
  have h_sum := IsAdmissibleCombination.sumCoeffs_spec (n := q) (d := 1) (p := p)
    (c := fun _ ↦ (1 : ℂ)) (s := (Finset.univ : Finset (GluingClasses I P N m)))
    (v := fun y ↦ v (t + gluingTuple I y))
    (B := (Fintype.card (GluingClasses I P N m) : ℝ))
    (by intro i hi; simp) (by intro hp σ; simp)
  have h_single (y : GluingClasses I P N m) := IsAdmissibleCombination.singleCoeffs_spec
    (v := v) (c := 1) (n := q) (d := 1) (p := p) (h_mem y) (by simp) (by simp)
  have h_bind := IsAdmissibleCombination.bindCoeffs_spec (r := r) (c := c)
    (v := fun y ↦ v (t + gluingTuple I y)) (v' := v) h_sum.1
    (fun y _ ↦ (h_single y).1) (fun y _ ↦ by simp [r])
    (e := 1) (by simp) (C := (Fintype.card (GluingClasses I P N m) : ℝ)) (by simp)
  refine ⟨h_bind.1, ?_⟩
  simpa only [one_smul, Pi.one_apply, gluingClassCoeffs, c, r] using h_sum.2.trans h_bind.2

end ThetaLift.Seesaw

end
