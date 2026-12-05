module

public import AutomorphicTheory.ThetaLift.EdgePairs.PairDenominators
public import AutomorphicTheory.ThetaLift.EdgePairs.GluedVacuumTensors
public import AutomorphicTheory.ThetaLift.EdgePairs.EvaluatedTensors
public import AutomorphicTheory.ThetaLift.Weil.LevelCutAdmissibility

public import New.NumberTheory.Sizes.LevelPrimes
public import New.NumberTheory.Levels.LevelN.Idele
public import New.ThetaLift.UpperRow.FlipScaleOfData
public import AutomorphicTheory.ThetaFunction.SpaceTheta.VacuumLattice
public import AutomorphicTheory.ThetaFunction.SpaceTheta.StandardDataStability
public import AutomorphicTheory.ThetaLift.EdgePairs.AdmissibleEvaluation
public import AutomorphicTheory.ThetaLift.EdgePairs.NeighbourVacuum
public import New.ThetaLift.LowerRow.RowChain
public import AutomorphicTheory.ThetaLift.Chains.CoefficientBounds
public import AutomorphicTheory.ThetaLift.EdgePairs.EvaluationCoordinates
public import AutomorphicTheory.ThetaLift.Weil.Periods.GradedLiftLevels

/-!
# Evaluated data as admissible combinations of glued translates of the vacuum

Two admissible arrow data can be joined and evaluated as a combination of glued translates.
The evaluation uses the scale of the pair and the denominators of its row translations.
The standard application to the whole chain is in `New.UpperBound.Seesaw.SeesawIdentity`.

`IsAdmissibleCombination v A q d p B z` expresses `z` as a finite combination of the `v x`
for `x ∈ A`. The coefficients multiplied by `d` are integral away from `q`. Under `p`,
the sum of the absolute values of their images under any automorphism of ℂ is at most `B`.

## Relation to the literature

See `New.UpperBound.Seesaw.SeesawIdentity` for the unfolding and the references. Here the
pairwise reconstruction gives a separate integrality estimate away from the conductor.
In the standard application the finite denominator is a power of the residue matrix bound.
-/

/-! ## Scaling factors and the evaluation of a pair of edges -/

open New Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section

namespace ThetaLift.Seesaw

open Valued TensorProduct Weil.Seesaw
open scoped NumberField

variable {E X X'' : Type} [Field E] [CMType E]

/-- Identity scaling preserves both row lattices when the level conditions on `β` and `δ` hold. -/
lemma IsScalingAtM.one {N : ℕ} {β : Ô E} {δ : unitary (𝔸f E)}
    (hδN : ∀ w : FinPlace E, ↑N ∈ w.asIdeal → δ.val w = 1)
    (hβN : ∀ w : FinPlace E, ↑N ∈ w.asIdeal → v ((β : 𝔸f E) w) = 1) :
    IsScalingAtM N β δ.val (1 : PairIndex X X'' → 𝔸f E) := by
  have hβ := SetLike.coe_mem β
  have h_star := star_mem_Ô hβ
  refine ⟨Unitary.mul_star_self_of_mem δ.property, hδN, hβN, fun _ ↦ .inl rfl,
    fun _ ↦ by simpa only [Pi.one_apply, mul_one] using h_star, ?_⟩
  rintro (a | b)
  · simp [selfOrConj]
  · simpa [selfOrConj] using h_star

/-- The last target row can be scaled by `δ` when it is integral after multiplication by `β̄`. -/
lemma IsScalingAtM.lastScaling {N : ℕ} {β : Ô E} {δ : unitary (𝔸f E)}
    (hδN : ∀ w : FinPlace E, ↑N ∈ w.asIdeal → δ.val w = 1)
    (hβN : ∀ w : FinPlace E, ↑N ∈ w.asIdeal → v ((β : 𝔸f E) w) = 1)
    (hβδ : star (β : 𝔸f E) * δ.val ∈ Ô E) :
    IsScalingAtM N β δ.val (ThetaLift.Seesaw.lastScaling X X'' δ.val) := by
  refine of_one_on_source hδN hβN hβδ ?_ fun a ↦ by simp [ThetaLift.Seesaw.lastScaling]
  rintro (a | b | c) <;> simp [ThetaLift.Seesaw.lastScaling]

/-- The identity and the scaling of the last target row by the quotient of the generator
idele and its conjugate preserve the row lattices when the generator is a unit at the
places dividing `N` and their conjugates. -/
theorem IsScalingAtM.one_and_lastScaling_of_generatorIdele {E : Type} [Field E] [CMType E]
    {N : ℕ} (a : 𝓞 E) (ha : a ≠ 0)
    (apart : ∀ w : FinPlace E, a ∈ w.asIdeal → a ∉ (star w).asIdeal)
    (h_level : ∀ w : FinPlace E, ↑N ∈ w.asIdeal → a ∉ w.asIdeal ∧ a ∉ (star w).asIdeal) :
    let β := algebraMap (𝓞 E) (Ô E) a
    let δ := divStar (NumberFields.generatorIdele a ha apart)
    ∀ X X'' : Type,
      IsScalingAtM N β δ.val (1 : PairIndex X X'' → 𝔸f E) ∧
      IsScalingAtM N β δ.val (ThetaLift.Seesaw.lastScaling X X'' δ.val) := by
  let β := algebraMap (𝓞 E) (Ô E) a
  let δ := divStar (NumberFields.generatorIdele a ha apart)
  have hδN (w : FinPlace E) (hw : ↑N ∈ w.asIdeal) : δ.val w = 1 :=
    NumberFields.divStar_generatorIdele_apply_eq_one_of_not_mem a ha apart
      (h_level w hw).1 (h_level w hw).2
  have hβN (w : FinPlace E) (hw : ↑N ∈ w.asIdeal) : v ((β : 𝔸f E) w) = 1 :=
    NumberFields.v_algebraMap_eq_one (h_level w hw).1
  have hβδ : star (β : 𝔸f E) * δ.val ∈ Ô E :=
    mem_Ô.2 fun w ↦
      (NumberFields.valuation_star_mul_divStar_generatorIdele a ha apart w).trans_le
        (mem_Ô.1 (SetLike.coe_mem β) w)
  exact fun _ _ ↦ ⟨IsScalingAtM.one hδN hβN, IsScalingAtM.lastScaling hδN hβN hβδ⟩

/-- Combining two admissible arrows and evaluating their product multiplies the two
denominators by the denominator of the evaluation. The bound of one for conjugate
coefficient sums is preserved. -/
lemma isAdmissibleCombination_eval_arrowProduct
    {E I₀ I₁ I₂ X₀ X₁ X₂ : Type} [Field E] [CMType E] [WeilData E]
    [Fintype I₀] [DecidableEq I₀] [Fintype I₁] [DecidableEq I₁] [Fintype I₂] [DecidableEq I₂]
    [Fintype X₀] [DecidableEq X₀] [Fintype X₁] [DecidableEq X₁] [Fintype X₂] [DecidableEq X₂]
    {ε₀ : I₀ → ℤˣ} {ε₁ : I₁ → ℤˣ} {ε₂ : I₂ → ℤˣ}
    {V₀ : Space E I₀ ε₀} {V₁ : Space E I₁ ε₁} {V₂ : Space E I₂ ε₂}
    {N q d₁ d₂ denom : ℕ} [Fact N.Prime] {S : Finset (FinPlace E)} {β : Ô E}
    {C : ℂ} {bounded : Prop} {f₁ : 𝒮 (V₀.hom V₁)} {f₂ : 𝒮 (V₁.hom V₂)}
    (F : 𝒮 (V₁.hom (flipSum V₀ V₂)) →ₗ[ℂ]
      ((stdSpace E (X₀ ⊕ Unit)).hom (stdSpace E X₁)).finitePart ⊗[ℂ]
        ((stdSpace E X₁).hom (stdSpace E (X₂ ⊕ Unit))).finitePart)
    (h_eval : IsAdmissibleEval N S β F (selfOrConj β) C) (h_coprime : N.Coprime q)
    (h₁ : IsAdmissibleCombination (fun x ↦ (V₀.hom V₁).finHeisenbergOp x (V₀.hom V₁).vacElem)
      (translations (I₁ × I₀) q (star (β : 𝔸f E))) q d₁ bounded 1 f₁)
    (h₂ : IsAdmissibleCombination (fun x ↦ (V₁.hom V₂).finHeisenbergOp x (V₁.hom V₂).vacElem)
      (translations (I₂ × I₁) q (star (β : 𝔸f E))) q d₂ bounded 1 f₂)
    (h_div : d₁ * d₂ * Nat.card (PairIndex X₀ X₂ × X₁ → Ô E ⧸ Ideal.span {β}) ∣ denom) :
    IsAdmissibleCombination
      (fun x : (X₁ × (X₀ ⊕ Unit) → 𝔸f E) × ((X₂ ⊕ Unit) × X₁ → 𝔸f E) ↦
        C • gluedTranslate N S x)
      (translations (X₁ × (X₀ ⊕ Unit)) q (star (β : 𝔸f E)) ×ˢ
        translations ((X₂ ⊕ Unit) × X₁) q (star (β : 𝔸f E)))
      q denom bounded 1 (F (arrowProduct f₁ f₂)) := by
  have h_join := isAdmissibleCombination_arrowProduct (β := β) h₁ h₂
  rw [abs_one, mul_one] at h_join
  exact (h_join.map F).bind _ 1 (h_eval q bounded h_coprime) h_div fun _ ↦ by simp

/-- A bound on the six basis ranks controls the denominator after
joining and evaluating the lower arrows. The denominator is the
fourth power of the count of square matrices at the given rank. -/
lemma isAdmissibleCombination_eval_arrowProduct_of_rankBound
    {E I₀ I₁ I₂ X₀ X₁ X₂ : Type} [Field E] [CMType E] [WeilData E]
    [Fintype I₀] [DecidableEq I₀] [Fintype I₁] [DecidableEq I₁] [Fintype I₂] [DecidableEq I₂]
    [Fintype X₀] [DecidableEq X₀] [Fintype X₁] [DecidableEq X₁] [Fintype X₂] [DecidableEq X₂]
    {ε₀ : I₀ → ℤˣ} {ε₁ : I₁ → ℤˣ} {ε₂ : I₂ → ℤˣ}
    {V₀ : Space E I₀ ε₀} {V₁ : Space E I₁ ε₁} {V₂ : Space E I₂ ε₂}
    {N q : ℕ} [Fact N.Prime] {S : Finset (FinPlace E)} {C : ℂ} {bounded : Prop}
    {f₁ : 𝒮 (V₀.hom V₁)} {f₂ : 𝒮 (V₁.hom V₂)}
    (β : 𝓞 E) (hβ : β ≠ 0) (r : ℕ)
    (hI₀ : Fintype.card I₀ ≤ r) (hI₁ : Fintype.card I₁ ≤ r) (hI₂ : Fintype.card I₂ ≤ r)
    (hX₀ : Fintype.card (X₀ ⊕ Unit) ≤ r) (hX₁ : Fintype.card X₁ ≤ r) (hX₂ : Fintype.card (X₂ ⊕ Unit) ≤ r)
    (F : 𝒮 (V₁.hom (flipSum V₀ V₂)) →ₗ[ℂ]
      ((stdSpace E (X₀ ⊕ Unit)).hom (stdSpace E X₁)).finitePart ⊗[ℂ]
        ((stdSpace E X₁).hom (stdSpace E (X₂ ⊕ Unit))).finitePart) :
    let betaIntegral := algebraMap (𝓞 E) (Ô E) β
    let B := Ideal.absNorm (Ideal.span {β})
    ∀ (_h_eval : IsAdmissibleEval N S betaIntegral F (selfOrConj betaIntegral) C) (_h_coprime : N.Coprime q)
      (_h₁ : IsAdmissibleCombination
        (fun x ↦ (V₀.hom V₁).finHeisenbergOp x (V₀.hom V₁).vacElem)
        (translations (I₁ × I₀) q (star (β : 𝔸f E))) q (B ^ Fintype.card (I₁ × I₀)) bounded 1 f₁)
      (_h₂ : IsAdmissibleCombination
        (fun x ↦ (V₁.hom V₂).finHeisenbergOp x (V₁.hom V₂).vacElem)
        (translations (I₂ × I₁) q (star (β : 𝔸f E))) q (B ^ Fintype.card (I₂ × I₁)) bounded 1 f₂),
      IsAdmissibleCombination
        (fun x : (X₁ × (X₀ ⊕ Unit) → 𝔸f E) × ((X₂ ⊕ Unit) × X₁ → 𝔸f E) ↦
          C • gluedTranslate N S x)
        (translations (X₁ × (X₀ ⊕ Unit)) q (star (β : 𝔸f E)) ×ˢ
          translations ((X₂ ⊕ Unit) × X₁) q (star (β : 𝔸f E)))
        q ((B ^ r ^ 2) ^ 4) bounded 1 (F (arrowProduct f₁ f₂)) := by
  intro betaIntegral B h_eval h_coprime h₁ h₂
  have h_div := matrixCounts_pair_dvd_fourth_power
    β hβ r hI₀ hI₁ hI₂ hX₀ hX₁ hX₂
  simpa only [betaIntegral, coe_algebraMap_Ô] using
    isAdmissibleCombination_eval_arrowProduct F h_eval h_coprime
      (by simpa only [betaIntegral, coe_algebraMap_Ô] using h₁)
      (by simpa only [betaIntegral, coe_algebraMap_Ô] using h₂) h_div

end ThetaLift.Seesaw

end
