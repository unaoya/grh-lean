module

public import AutomorphicTheory.ThetaLift.Chains.AdmissibleCombinations
public import AutomorphicTheory.ThetaLift.Chains.GluingTranslations
public import AutomorphicTheory.ThetaLift.Chains.LiftChains
public import AutomorphicTheory.ThetaLift.EdgePairs.GluedVacuumTensors

/-!
# Coefficients of the expansion by gluing classes

The gluing classes of a chain add finite adelic translations in pairs. Collating the resulting
translations gives a finitely supported coefficient function, with size controlled by the number
of gluing classes.

## Relation to the literature

Source: undetermined.
-/

open AutomorphicForm MatrixAlgebra NumberFields UnitaryGroups Weil

@[expose] public section


open Exchange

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
/-- Expand a coefficient function by adding each gluing class to every translation in its support,
then combine the coefficients of each resulting translation. -/
noncomputable def expandGluedChainDatum
    (Ψ : (∀ j : ℕ, (I (j + 1) ⊕ Unit) × (I j ⊕ Unit) → 𝔸f E) →₀ ℂ) :
    (∀ j : ℕ, (I (j + 1) ⊕ Unit) × (I j ⊕ Unit) → 𝔸f E) →₀ ℂ :=
  IsAdmissibleCombination.bindCoeffs Ψ (gluingClassCoeffs I P N m)

open scoped Classical in
lemma expandGluedChainDatum_eq_bindCoeffs
    (Ψ : (∀ j : ℕ, (I (j + 1) ⊕ Unit) × (I j ⊕ Unit) → 𝔸f E) →₀ ℂ) :
    expandGluedChainDatum I P N m Ψ =
      IsAdmissibleCombination.bindCoeffs Ψ (gluingClassCoeffs I P N m) := rfl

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

namespace ThetaLift.Seesaw

open TensorChain TensorProduct Space

variable {E : Type} [Field E] [CMType E] [WeilData E]
  (I : ℕ → Type) [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
  (P : Finset (FinPlace E)) (N : ℕ) [Fact N.Prime]

open scoped Classical in
/-- When the original translation vanishes at the gluing places and their conjugates, gluing
adds each class translation to it and sums the resulting tensors. -/
lemma gluedScaledVacuumTensor_eq_sum_gluingTranslations (z : ℂ) (m : ℕ)
    {t : ∀ j : ℕ, (I (j + 1) ⊕ Unit) × (I j ⊕ Unit) → 𝔸f E}
    (ht : ∀ j k w, w ∈ (P : Set (FinPlace E)).conjClosure → t j k w = 0) :
    let V (j : ℕ) := stdSpace E (I j ⊕ Unit)
    gluedScaledVacuumTensor V (doubleLiftGluingAt I P N) z m t =
      ∑ y : GluingClasses I P N m, ungluedScaledVacuumTensor V z m (t + gluingTuple I y) := by
  intro V
  let vac (j : ℕ) : ((V j).hom (V (j + 1))).finitePart :=
    edgeVacuumPower V z j • ⟨_, ((V j).hom (V (j + 1))).vacElem_mem_finitePart⟩
  have h_vac (s : ∀ j : ℕ, (I (j + 1) ⊕ Unit) × (I j ⊕ Unit) → 𝔸f E) (j : ℕ) :
      translatedScaledVacuum V z j (s j) =
        ((V j).hom (V (j + 1))).heisenbergFinPart (s j) (vac j) := rfl
  have h_pair (i : ℕ) :
      doubleLiftGluingAt I P N i
          (translatedScaledVacuum V z (2 * i) (t (2 * i)) ⊗ₜ
            translatedScaledVacuum V z (2 * i + 1) (t (2 * i + 1))) =
        ∑ y : (I (2 * i + 1) ⊕ Unit) → P → ZMod N,
          ((V (2 * i)).hom (V (2 * i + 1))).heisenbergFinPart
              (poleColumn (I (2 * i)) y + t (2 * i)) (vac (2 * i)) ⊗ₜ
            ((V (2 * i + 1)).hom (V (2 * i + 2))).heisenbergFinPart
              (poleRow (I (2 * i + 1 + 1)) y + t (2 * i + 1)) (vac (2 * i + 1)) := by
    rw [doubleLiftGluingAt, h_vac t (2 * i), h_vac t (2 * i + 1)]
    exact doubleLiftGluing_heisenbergFinPart_of_disjointPlaces (ht (2 * i)) (ht (2 * i + 1)) _ _
  simp only [ungluedScaledVacuumTensor, gluedScaledVacuumTensor, LinearMap.id_apply]
  rw [pure_congr fun i _ ↦ h_pair i]
  refine pure_sum _ _ fun y i ↦ ?_
  rw [h_vac, h_vac _ (2 * i + 1), add_comm t, Pi.add_apply, Pi.add_apply,
    gluingTuple_two_mul, gluingTuple_two_mul_add_one]

open scoped Classical in
/-- Expanding the gluing classes in the coefficient function preserves the tensor if every
translation in its support vanishes at the gluing places and their conjugates. -/
lemma gluedScaledVacuumTensorSum_eq_unglued_expanded (z : ℂ) (m : ℕ)
    (Ψ : (∀ j : ℕ, (I (j + 1) ⊕ Unit) × (I j ⊕ Unit) → 𝔸f E) →₀ ℂ)
    (hΨ : ∀ t ∈ Ψ.support, ∀ j k w, w ∈ (P : Set (FinPlace E)).conjClosure → t j k w = 0) :
    let V (j : ℕ) := stdSpace E (I j ⊕ Unit)
    gluedScaledVacuumTensorSum V (doubleLiftGluingAt I P N) z m Ψ =
      ungluedScaledVacuumTensorSum V z m (expandGluedChainDatum I P N m Ψ) := by
  intro V
  let v := ungluedScaledVacuumTensor V z m
  calc
    gluedScaledVacuumTensorSum V (doubleLiftGluingAt I P N) z m Ψ =
        Finsupp.linearCombination ℂ (Finsupp.linearCombination ℂ v ∘ gluingClassCoeffs I P N m)
          Ψ := by
      simp only [gluedScaledVacuumTensorSum, Finsupp.linearCombination_apply,
        Finsupp.sum, Function.comp_apply]
      refine Finset.sum_congr rfl fun x hx ↦ congrArg (Ψ x • ·) ?_
      have h_coeff := gluingClassCoeffs_spec I P N m v
        (A := Set.univ) (q := 1) (p := False) (t := x) (fun _ ↦ Set.mem_univ _)
      exact (gluedScaledVacuumTensor_eq_sum_gluingTranslations I P N z m (hΨ x hx)).trans
        h_coeff.2
    _ = ungluedScaledVacuumTensorSum V z m (expandGluedChainDatum I P N m Ψ) :=
      (Finsupp.apply_linearCombination ℂ (Finsupp.linearCombination ℂ v)
        (gluingClassCoeffs I P N m) Ψ).symm

variable
  {κ : NumberField.InfinitePlace E → ℕ → ℕ}
  {e : ℕ → NumberField.InfinitePlace E → ℤ}
  {K : (j : ℕ) → Subgroup (Gf E (I j ⊕ Unit))} [∀ j, IsLevel (K j)]

open scoped Classical in
/-- The lift of the glued vacuum tensor is the weighted sum of the single-lift chains indexed
by the expanded coefficients, before any restriction of the terminal form. -/
lemma pairedTensorLift_gluedScaledVacuumTensorSum (z : ℂ) (m : ℕ)
    (k : ∀ j : ℕ, Kernel (I j ⊕ Unit) (I (j + 1) ⊕ Unit) κ (e j) (e (j + 1)) (K j)
      ((stdSpace E (I j ⊕ Unit)).hom (stdSpace E (I (j + 1) ⊕ Unit))).finitePart)
    (φ : AlgForm (I 0 ⊕ Unit) κ (e 0))
    (Ψ : (∀ j : ℕ, (I (j + 1) ⊕ Unit) × (I j ⊕ Unit) → 𝔸f E) →₀ ℂ)
    (hΨ : ∀ t ∈ Ψ.support, ∀ j a w, w ∈ (P : Set (FinPlace E)).conjClosure → t j a w = 0) :
    let V (j : ℕ) := stdSpace E (I j ⊕ Unit)
    pairedTensorLift k m φ (gluedScaledVacuumTensorSum V (doubleLiftGluingAt I P N) z m Ψ) =
      weightedChainSum k (expandGluedChainDatum I P N m Ψ)
        (fun t j ↦ translatedScaledVacuum V z j (t j)) (2 * m) φ := by
  intro V
  rw [gluedScaledVacuumTensorSum_eq_unglued_expanded I P N z m Ψ hΨ]
  simpa only [ungluedScaledVacuumTensorSum, ungluedScaledVacuumTensor, gluedScaledVacuumTensor,
    LinearMap.id_apply] using
    pairedTensorLift_sum_pure k m φ (expandGluedChainDatum I P N m Ψ)
      (fun t j ↦ translatedScaledVacuum V z j (t j))

end ThetaLift.Seesaw

end
