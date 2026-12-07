module

public import AutomorphicTheory.AutomorphicForm.General.LocalCongruenceConjugation
public import AutomorphicTheory.ThetaLift.Chains.CoefficientBounds
public import AutomorphicTheory.ThetaLift.EdgePairs.EvaluatedTensors
public import AutomorphicTheory.ThetaLift.EdgePairs.GluedVacuumTensors
public import AutomorphicTheory.ThetaLift.EdgePairs.NeighbourVacuum
public import AutomorphicTheory.ThetaLift.Weil.IteratedCutIntegrals
public import AutomorphicTheory.ThetaLift.Weil.LevelCutAdmissibility
public import AutomorphicTheory.ThetaLift.Weil.Periods.GradedTestForms
public import AutomorphicTheory.ThetaLift.Weil.Periods.IntegratedBesselCoefficients
public import AutomorphicTheory.ThetaLift.Weil.Periods.PairedBesselCoefficients
public import AutomorphicTheory.ThetaLift.Weil.Periods.UnfoldedCutPeriod
public import AutomorphicTheory.ThetaLift.Weil.SeesawNormalization

/-!
# Seesaw identity from paired coefficients and Bessel periods

Unfolding the lower chain in pairs expresses the terminal period through
coefficients of the upper chain. Finite cuts assemble these coefficients into
an admissible tensor, whose normalization gives a common seesaw scale.

## Relation to the literature

Source: undetermined.
-/

open Analysis AutomorphicForm ClassField DiscreteSeries MatrixAlgebra NumberFields SchurModule ThetaLift UnitaryGroups Weil

@[expose] public section

open Weil


open Exchange

noncomputable section

namespace ThetaLift.Seesaw

/-- The component at pair `i` is the middle value for `i < last`, the last
value for `i = last`, and zero past the last pair. -/
def pairComponent {A : Type*} [Zero A] (i last : ℕ)
    (middle : i < last → A) (final : last = i → A) : A :=
  if h : i < last then middle h else if h : last = i then final h else 0

lemma pairComponent_of_lt {A : Type*} [Zero A] {i last : ℕ}
    (middle : i < last → A) (final : last = i → A) (h : i < last) :
    pairComponent i last middle final = middle h :=
  dite_eq_left h

lemma pairComponent_of_eq {A : Type*} [Zero A] {i last : ℕ}
    (middle : i < last → A) (final : last = i → A) (h : last = i) :
    pairComponent i last middle final = final h :=
  (dite_eq_right (not_lt_of_ge h.le)).trans (dite_eq_left h)

open Space in
/-- The finite evaluation and the scale choose the same branch at each pair up to
the last. An admissible evaluation in each branch gives one for the selected pair. -/
theorem isAdmissibleEval_pairComponent
    {E : Type} [Field E] [CMType E] [WeilData E]
    {I₀ I₁ I₂ X₀ X₁ X₂ : Type}
    [Fintype I₀] [DecidableEq I₀] [Fintype I₁] [DecidableEq I₁] [Fintype I₂] [DecidableEq I₂]
    [Fintype X₀] [DecidableEq X₀] [Fintype X₁] [DecidableEq X₁] [Fintype X₂] [DecidableEq X₂]
    {ε₀ : I₀ → ℤˣ} {ε₁ : I₁ → ℤˣ} {ε₂ : I₂ → ℤˣ}
    {V₀ : Space E I₀ ε₀} {V₁ : Space E I₁ ε₁} {V₂ : Space E I₂ ε₂}
    {n : ℕ} [Fact n.Prime] (P : Finset (FinPlace E)) (β : Ô E) (d : I₀ ⊕ I₂ → 𝔸f E)
    {i last : ℕ} (hi : i ≤ last) :
    let Eval := 𝒮 (V₁.hom (Weil.Seesaw.flipSum V₀ V₂)) →ₗ[ℂ]
      TensorProduct ℂ ((stdSpace E (X₀ ⊕ Unit)).hom (stdSpace E X₁)).finitePart
        ((stdSpace E X₁).hom (stdSpace E (X₂ ⊕ Unit))).finitePart
    let admissible (L : Eval) (c : ℂ) :=
      IsAdmissibleEval (V := V₀) (V' := V₁) (V'' := V₂) (X := X₀) (X' := X₁) (X'' := X₂) n P β L d c
    ∀ (middle : i < last → Eval) (final : last = i → Eval)
      (middleScale : i < last → ℂ) (finalScale : last = i → ℂ),
      (∀ h, admissible (middle h) (middleScale h)) →
      (∀ h, admissible (final h) (finalScale h)) →
      admissible (pairComponent i last middle final) (pairComponent i last middleScale finalScale) := by
  intro Eval admissible middle final middleScale finalScale h_middle h_final
  rcases lt_or_eq_of_le hi with h | rfl
  · rw [pairComponent_of_lt middle final h, pairComponent_of_lt middleScale finalScale h]
    exact h_middle h
  · rw [pairComponent_of_eq middle final rfl, pairComponent_of_eq middleScale finalScale rfl]
    exact h_final rfl

end ThetaLift.Seesaw

namespace ThetaLift.Seesaw

open Fock Space Grading Weil.Seesaw TensorChain in
/-- If the Bessel function entering pair `i` is a source coefficient, its
double unfolding against integrated data is a coefficient of the paired lift.
For fixed real Weil vectors the new coefficient functional is uniform in the
finite vectors and the source algebraic form. -/
theorem DoubleLiftData.exists_unfoldBesselStageFromForm_eq_algFormCoeff_of_integrated
    {E : Type} [Field E] [CMType E] [WeilData E]
    {I X : ℕ → Type} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
    [∀ j, Fintype (X j)] [∀ j, DecidableEq (X j)]
    {ε : ∀ j, I j → ℤˣ} {V : ∀ j, Space E (I j) (ε j)} {N : E} {m i : ℕ}
    (Y : ∀ j, j ≤ m → Grading (V j) N (X j) (m - j)) (hi : 2 * i + 1 ≤ m)
    {U q : Type} [Fintype U] [DecidableEq U] [Fintype q] [DecidableEq q] {s : ℕ}
    {Y' : Grading (V (2 * i + 2)) N U s}
    (R : DoubleLiftData (X (2 * i + 2)) q (Y (2 * i) (Nat.le_of_succ_le hi)) (Y (2 * i + 1) hi) Y')
    {κ : NumberField.InfinitePlace E → ℕ → ℕ} {e : ℕ → NumberField.InfinitePlace E → ℤ} {O : Type*}
    (α : O → ℕ → AutChar E) (datum : O → ∀ j, 𝒮 ((V j).hom (V (j + 1))))
    (K : O → ∀ j, ↥((stdSpace E (X j)).hom (stdSpace E (X (j + 1)))).finitePart →ₗ[ℂ]
      ↥(AlgForm (X j) κ (e j)) →ₗ[ℂ] ↥(AlgForm (X (j + 1)) κ (e (j + 1))))
    (hK₀ : IsThetaLift κ (e (2 * i)) (e (2 * i + 1))
      (fun o ↦ rankTwist (α o (2 * i))) (fun o ↦ K o (2 * i)))
    (hK₁ : IsThetaLift κ (e (2 * i + 1)) (e (2 * i + 2))
      (fun o ↦ rankTwist (α o (2 * i + 1))) (fun o ↦ K o (2 * i + 1)))
    (gₐ : UnitaryGroups.G E (homSigns (ε (2 * i + 1)) (Sum.elim (-ε (2 * i)) (ε (2 * i + 2)))))
    (hₐ : R.splitting.IsAdapted gₐ 1)
    (v : Heisenberg.IsVacuum.Model (realHeisenberg (realSigns E (homSigns (ε (2 * i)) (ε (2 * i + 1))))))
    (v' : Heisenberg.IsVacuum.Model (realHeisenberg (realSigns E (homSigns (ε (2 * i + 1)) (ε (2 * i + 2))))))
    (t : (WeylIndex (X (2 * i)) κ → ℂ) →ₗ[ℂ] ℂ) :
    ∃ t' : (WeylIndex (X (2 * i + 2)) κ → ℂ) →ₗ[ℂ] ℂ,
      ∀ (o : O) (g : ∀ j, UnitaryGroups.G E (ε j))
        (g₂ : UnitaryGroups.G E (ε (2 * i + 2)))
        (t₀ : (WeylIndex (X 0) κ → ℂ) →ₗ[ℂ] ℂ) (φ : AlgForm (E := E) (X 0) κ (e 0))
        (ψ : AlgForm (E := E) (X (2 * i)) κ (e (2 * i)))
        (w : ((V (2 * i)).hom (V (2 * i + 1))).finitePart)
        (w' : ((V (2 * i + 1)).hom (V (2 * i + 2))).finitePart),
      unfoldBesselChainFromForm Y (α o) (datum o) t₀ φ g (2 * i) (Nat.le_of_succ_le hi) =
        (Y (2 * i) (Nat.le_of_succ_le hi)).sourceFn t ψ →
      twistedPairWeil (rankTwist (α o (2 * i))) (g (2 * i), g (2 * i + 1)) (datum o (2 * i)) =
        ((V (2 * i)).hom (V (2 * i + 1))).integrated v w.val →
      twistedPairWeil (rankTwist (α o (2 * i + 1))) (g (2 * i + 1), g₂) (datum o (2 * i + 1)) =
        ((V (2 * i + 1)).hom (V (2 * i + 2))).integrated v' w'.val →
      ∀ x : UnitaryGroups.G E (1 : U → ℤˣ),
        unfoldBesselStageFromForm Y (α o) (datum o) t₀ φ g (2 * i + 1) hi Y' (Y'.inclX x * g₂) =
          algFormCoeff 1 t'
            (liftInPairs
              (S := fun j ↦ ((stdSpace E (X j)).hom (stdSpace E (X (j + 1)))).finitePart)
              (M := fun j ↦ AlgForm (X j) κ (e j))
              (K o) i (R.finEval gₐ (arrowProduct w.val w'.val)) ψ) (R.embX x) := by
  obtain ⟨t', ht⟩ := R.exists_unfoldStep_unfoldStep_eq_algFormCoeff_of_integrated
    hK₀ hK₁ gₐ hₐ v v' t
  refine ⟨t', fun o g g₂ t₀ φ ψ w w' h_source h₀ h₁ x ↦ ?_⟩
  have h_pair := ht o (datum o (2 * i)) (datum o (2 * i + 1))
    (g (2 * i)) (g (2 * i + 1)) g₂ w w' ψ h₀ h₁ x
  rw [← h_source] at h_pair
  exact h_pair

end ThetaLift.Seesaw

namespace ThetaLift.Seesaw

open Fock Space Grading Weil.Seesaw TensorChain
open scoped TensorProduct

/-- An even Bessel stage gives the source function of the first `j` paired lifts.
The translated real vectors are fixed across inputs, so the coefficient
functional at each stage is common to the entire family of inputs. -/
theorem exists_unfoldBesselChainFromForm_even_eq_sourceFn_of_integrated
    {E : Type} [Field E] [CMType E] [WeilData E]
    {I X q : ℕ → Type} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
    [∀ j, Fintype (X j)] [∀ j, DecidableEq (X j)]
    [∀ j, Fintype (q j)] [∀ j, DecidableEq (q j)]
    {ε : ∀ j, I j → ℤˣ} {V : ∀ j, Space E (I j) (ε j)} {N : E} {r : ℕ}
    (Y : ∀ j, j ≤ 2 * r + 1 → Grading (V j) N (X j) (2 * r + 1 - j))
    (hConst : ∀ j (hj : j + 1 ≤ 2 * r + 1),
      (Y (j + 1) hj).genericConst = (Y j (Nat.le_of_succ_le hj)).genericConst)
    (R : ∀ j (hj : 2 * j + 2 ≤ 2 * r + 1), DoubleLiftData (X (2 * j + 2)) (q j)
      (Y (2 * j) (by omega)) (Y (2 * j + 1) (Nat.le_of_succ_le hj)) (Y (2 * j + 2) hj))
    (gₐ : ∀ j (_ : 2 * j + 2 ≤ 2 * r + 1),
      UnitaryGroups.G E (homSigns (ε (2 * j + 1)) (Sum.elim (-ε (2 * j)) (ε (2 * j + 2)))))
    (hAdapted : ∀ j hj, (R j hj).splitting.IsAdapted (gₐ j hj) 1)
    (hEmb : ∀ j hj (x : UnitaryGroups.G E (1 : X (2 * j + 2) → ℤˣ)), (R j hj).embX x = x)
    (F : ∀ j, 𝒮 ((V (2 * j + 1)).hom (flipSum (V (2 * j)) (V (2 * j + 2)))) →ₗ[ℂ]
      ((stdSpace E (X (2 * j))).hom (stdSpace E (X (2 * j + 1)))).finitePart ⊗[ℂ]
        ((stdSpace E (X (2 * j + 1))).hom (stdSpace E (X (2 * j + 2)))).finitePart)
    (hF : ∀ j hj, F j = (R j hj).finEval (gₐ j hj))
    {κ : NumberField.InfinitePlace E → ℕ → ℕ} {e : ℕ → NumberField.InfinitePlace E → ℤ} {O : Type*}
    (α : O → ℕ → AutChar E) (datum : O → ∀ j, 𝒮 ((V j).hom (V (j + 1))))
    (K : O → ∀ j, ↥((stdSpace E (X j)).hom (stdSpace E (X (j + 1)))).finitePart →ₗ[ℂ]
      ↥(AlgForm (X j) κ (e j)) →ₗ[ℂ] ↥(AlgForm (X (j + 1)) κ (e (j + 1))))
    (hK : ∀ j, IsThetaLift κ (e j) (e (j + 1)) (fun o ↦ rankTwist (α o j)) (fun o ↦ K o j))
    (g : O → ∀ j, UnitaryGroups.G E (ε j))
    (v : ∀ j, Heisenberg.IsVacuum.Model (realHeisenberg (realSigns E (homSigns (ε j) (ε (j + 1))))))
    (w : O → ∀ j, ((V j).hom (V (j + 1))).finitePart)
    (hIntegrated : ∀ o j, twistedPairWeil (rankTwist (α o j)) (g o j, g o (j + 1)) (datum o j) =
      ((V j).hom (V (j + 1))).integrated (v j) (w o j).val)
    (φ : O → AlgForm (E := E) (X 0) κ (e 0)) (t₀ : (WeylIndex (X 0) κ → ℂ) →ₗ[ℂ] ℂ) :
    let form (j : ℕ) (o : O) :=
      compUpTo (M := fun j ↦ AlgForm (X (2 * j)) κ (e (2 * j)))
        (fun j ↦ liftInPairs
          (S := fun j ↦ ((stdSpace E (X j)).hom (stdSpace E (X (j + 1)))).finitePart)
          (M := fun j ↦ AlgForm (X j) κ (e j)) (K o) j
          (F j (arrowProduct (w o (2 * j)).val (w o (2 * j + 1)).val))) j (φ o)
    ∀ j (hj : 2 * j ≤ 2 * r + 1),
      ∃ t : (WeylIndex (X (2 * j)) κ → ℂ) →ₗ[ℂ] ℂ, ∀ o,
        unfoldBesselChainFromForm Y (α o) (datum o) t₀ (φ o) (g o) (2 * j) hj =
          (Y (2 * j) hj).sourceFn t (form j o) := by
  intro form j hj
  let Yₑ (k : ℕ) (_ : k ≤ r) := Y (2 * k) (by omega)
  let W (k : ℕ) (_ : k ≤ r) (o : O) :=
    unfoldBesselChainFromForm Y (α o) (datum o) t₀ (φ o) (g o) (2 * k) (by omega)
  have h_equiv (k : ℕ) (hk : k ≤ r) (o : O) : (Yₑ k hk).IsEquivariant (W k hk o) :=
    isEquivariant_unfoldBesselChainFromForm Y (α o) (datum o) t₀ (φ o) (g o)
      (odd_two_mul_add_one r) hConst (2 * k) (by omega)
  obtain ⟨t, ht⟩ := exists_sourceFn_chain_of_blockCoefficients
    (I := fun k ↦ I (2 * k)) (X := fun k ↦ X (2 * k))
    (V := fun k ↦ V (2 * k)) Yₑ W form
    (fun k hk ↦ ⟨r - k, by omega⟩) h_equiv t₀ (fun _ ↦ rfl) (by
      intro k hk t
      have h₂ : 2 * k + 2 ≤ 2 * r + 1 := by omega
      obtain ⟨t', ht'⟩ := DoubleLiftData.exists_unfoldBesselStageFromForm_eq_algFormCoeff_of_integrated
        Y (Nat.le_of_succ_le h₂) (R k h₂) α datum K (hK (2 * k)) (hK (2 * k + 1))
        (gₐ k h₂) (hAdapted k h₂) (v (2 * k)) (v (2 * k + 1)) t
      refine ⟨t', fun o h_src x ↦ ?_⟩
      have h_pair := ht' o (g o) (g o (2 * k + 2)) t₀ (φ o) (form k o)
        (w o (2 * k)) (w o (2 * k + 1)) h_src (hIntegrated o (2 * k)) (hIntegrated o (2 * k + 1)) x
      rw [hEmb k h₂, ← hF k h₂] at h_pair
      exact h_pair) j (by omega)
  exact ⟨t, ht⟩

end ThetaLift.Seesaw

open Finset Ideal NumberField Seesaw Space TensorChain in
open scoped Pointwise in
/-- Glue the admissible data of each pair and sum their tensors over finite
level cuts. The pair denominators multiply, and the cut contributes the
power of the residue matrix count to the bound for the empty twist. -/
theorem isAdmissibleCombination_seesawDatum_of_pairCombinations
    {E : Type} [Field E] [CMType E] [WeilData E]
    {X I : ℕ → Type} [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
    {ε : ∀ i, X i → ℤˣ} (V : ∀ i, Space E (X i) (ε i))
    (J : ∀ i, Subgroup (Gf E (I i))) (glue : ∀ i, Module.End ℂ (PairFinitePart V i))
    (z : ℂ) (hz : z ≠ 0) (edgeScale : ℕ → ℂ) (r rank : ℕ)
    (Q : Finset (FinPlace E)) (β : 𝓞 E) (hβ : β ≠ 0)
    (points : ∀ i, i < 2 * r → Finset (Gf E (I i) ⧸ J i))
    (μ : ∀ i, i < 2 * r → Gf E (I i) ⧸ J i → ℕ)
    (datum : (∀ i, Gf E (I i)) → ∀ j, PairFinitePart V j)
    (hDatum : ∀ y y' : ∀ i, Gf E (I i),
      (∀ i, (y i : Gf E (I i) ⧸ J i) = (y' i : Gf E (I i) ⧸ J i)) → datum y' = datum y)
    (hRank : ∀ i < 2 * r, Fintype.card (I i) ≤ rank)
    (hLevel : ∀ i < 2 * r, Q = ∅ → principalLevel (I i) β ≤ J i)
    (hIntegral : ∀ i hi (x : Gf E (I i)), ↑x ∈ points i hi →
      x ∈ localLevel (I i) {w : FinPlace E | ↑(∏ v ∈ Q, v.q) ∉ w.asIdeal})
    (hDivides : ∀ i hi (x : Gf E (I i)), ↑x ∈ points i hi →
      μ i hi x ∣ (∏ v ∈ Q, v.q) ^ divisorPowerExponent (μ i hi x))
    (hPair : ∀ (y : ∀ i, localLevel (I i) {w : FinPlace E | ↑(∏ v ∈ Q, v.q) ∉ w.asIdeal}) j,
      j < r → IsAdmissibleCombination (fun t ↦ edgeScale j • gluedVacuumPair V glue j t)
        (translations (X (2 * j + 1) × X (2 * j)) (∏ v ∈ Q, v.q) (star (β : 𝔸f E)) ×ˢ
          translations (X (2 * j + 1 + 1) × X (2 * j + 1)) (∏ v ∈ Q, v.q) (star (β : 𝔸f E)))
        (∏ v ∈ Q, v.q) (residueMatrixCardBound (absNorm (span {β})) 1 rank ^ 4) (Q = ∅) 1
        (datum (fun i ↦ (y i).val) j)) :
    IsAdmissibleCombination
      (fun x ↦ gluedScaledVacuumScale V z edgeScale r • gluedScaledVacuumTensor V glue z r x)
      (weightedChainTranslations X (∏ v ∈ Q, v.q) (star (β : 𝔸f E))) (∏ v ∈ Q, v.q)
      ((residueMatrixCardBound (absNorm (span {β})) 1 rank ^ 4) ^ r) (Q = ∅)
      (residueMatrixCardBound (absNorm (span {β})) 1 rank ^ (2 * r))
      (seesawDatum V J datum r points μ) := by
  let q := ∏ w ∈ Q, w.q
  let B := residueMatrixCardBound (absNorm (span {β})) 1 rank
  let places := {w : FinPlace E | ↑q ∉ w.asIdeal}
  let admissible (j : ℕ) := translations (X (j + 1) × X j) q (star (β : 𝔸f E))
  let evaluate := evaluatedTensorAtLevelClasses V J datum r
  have h_value (y : ∀ i, localLevel (I i) places) :
      IsAdmissibleCombination
        (fun x ↦ gluedScaledVacuumScale V z edgeScale r • gluedScaledVacuumTensor V glue z r x)
        (weightedChainTranslations X q (star (β : 𝔸f E))) q ((B ^ 4) ^ r) (Q = ∅) 1
        (evaluate fun i ↦ ↑(y i).val) := by
    have h := isAdmissibleCombination_gluedScaledVacuumTensor V glue z hz edgeScale
      r (B ^ 4) q (Q = ∅) admissible (datum (fun i ↦ (y i).val)) (hPair y)
    simpa only [evaluate, evaluatedTensorAtLevelClasses_mk V J datum hDatum,
      weightedChainTranslations, admissible] using h
  have h_cuts := isAdmissibleCombination_weightedLevelCuts J Q β hβ rank
    hRank hLevel points μ hIntegral hDivides _ le_rfl evaluate
  have hB : B = absNorm (span {β}) ^ rank ^ 2 := by simp [B, residueMatrixCardBound]
  rw [← hB] at h_cuts
  exact h_cuts.bind _ 1 (fun y _ ↦ h_value y) (one_mul _).dvd (by
    intro _
    simpa only [abs_one, mul_one] using (le_rfl : (B : ℝ) ^ (2 * r) ≤ (B : ℝ) ^ (2 * r)))

open MeasureTheory Function Finset MulAction
open scoped ProbabilityTheory

namespace ThetaLift.Seesaw

open AutomorphicForm.Seesaw Grading Space

/-- The period of the unfolded Bessel stage against a graded conjugate test form. -/
def gradedBesselStagePeriod
    {E : Type} [Field E] [CMType E] [WeilData E]
    {I X : ℕ → Type} [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    {ε : ∀ i, I i → ℤˣ} {V : ∀ i, Space E (I i) (ε i)} {N : E} {m : ℕ}
    {κ : NumberField.InfinitePlace E → ℕ → ℕ} {e : NumberField.InfinitePlace E → ℤ}
    (Y : ∀ i, i ≤ m → Grading (V i) N (X i) (m - i))
    (α : ℕ → AutChar E) (datum : ∀ i, 𝒮 ((V i).hom (V (i + 1))))
    (t : (WeylIndex (X 0) κ → ℂ) →ₗ[ℂ] ℂ) (φ : AlgForm (E := E) (X 0) κ e)
    (i : ℕ) (hi : i ≤ m) {kernel : GInf E (ε (i + 1)) → ℂ}
    (z : GradedConjugateForm (V (i + 1)) N (m - (i + 1)) kernel)
    (ξ : ∀ j, GInf E (ε j)) (y : ∀ j, Gf E (I j)) : ℂ :=
  let := z.indexFintype
  let := z.indexDecidableEq
  z.grading.ratBessel.quotMeasure[
    unfoldBesselStageFromForm Y α datum t φ (fun j ↦ (ξ j, y j)) i hi z.grading * z.form.val]

/-- If the terminal Bessel period factors as `a ξ * S [y]`, then pairing with the
lifted form gives the iterated archimedean cut integral of `a` times the weighted
finite sum of `S`. At each step the transposed form is integrated over the
bounded Bessel orbits in the support. -/
theorem pairing_eq_iteratedCutIntegral_mul_weightedCutSum_of_besselPeriods
    {E : Type} [Field E] [CMType E] [WeilData E]
    {I X : ℕ → Type} [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    {ε : ∀ i, I i → ℤˣ} {V : ∀ i, Space E (I i) (ε i)} {N : E} {m : ℕ}
    {κ : NumberField.InfinitePlace E → ℕ → ℕ} {e : NumberField.InfinitePlace E → ℤ}
    (Y : ∀ i, i ≤ m → Grading (V i) N (X i) (m - i))
    (α : ℕ → AutChar E) (datum : ∀ i, 𝒮 ((V i).hom (V (i + 1))))
    (t : (WeylIndex (X 0) κ → ℂ) →ₗ[ℂ] ℂ) (φ : AlgForm (E := E) (X 0) κ e)
    (g₀ : GInf E (ε 0)) (kernel : ∀ i, GInf E (ε i) → ℂ)
    (K : ∀ i, Subgroup (Gf E (I i))) [∀ i, IsLevel (K i)]
    (H : Subgroup (Gf E (I 0))) [IsLevel H] (h_level : K 0 ≤ H)
    (Q : Finset (FinPlace E)) (q : (𝔸f E)ˣ)
    (β : ∀ i, i ≤ m → G E (ε i) → ENNReal)
    (hβ : ∀ i (hi : i ≤ m), IsCutoff (Measure.haar : Measure (Y i hi).besselGroup) (β i hi))
    (points : ∀ i, i < m + 1 → Finset (Gf E (I i) ⧸ K i))
    (μ : ∀ i, i < m + 1 → (Gf E (I i) ⧸ K i) → ℕ)
    (hZero : points 0 (Nat.zero_lt_succ _) =
      QuotientGroup.compactSubgroupCosets (IsLevel.isOpen (K := K 0)) (IsLevel.isCompact (K := H)))
    (hZeroWeight : μ 0 (Nat.zero_lt_succ _) = fun _ ↦ 1)
    (hCover : ∀ i (hi : i + 1 < m + 1), (Y (i + 1) (Nat.le_of_lt_succ hi)).IsIntegralBoundedOrbitCover
      (K (i + 1)) Q q (i + 1) (points (i + 1) hi))
    (hCoverWeight : ∀ i (hi : i + 1 < m + 1), μ (i + 1) hi =
      coverMultiplicity (Y (i + 1) (Nat.le_of_lt_succ hi)).besselFin (stdLevel E (I (i + 1)))
        (points (i + 1) hi))
    (pairing : ∀ i, GradedConjugateForm (V (i + 1)) N (m - (i + 1)) (kernel (i + 1)) → ℂ)
    (transposed : ∀ i, (V (i + 1 + 1)).Form (star (kernel (i + 1 + 1))) →
      (V (i + 1)).Form (star (kernel (i + 1))))
    (hFirst : ∀ z, pairing 0 z = stdLevelIndex H *
      ∑ c ∈ QuotientGroup.compactSubgroupCosets (IsLevel.isOpen (K := K 0)) (IsLevel.isCompact (K := H)),
        gradedBesselStagePeriod Y α datum t φ 0 (Nat.zero_le m) z (update 1 0 g₀) (update 1 0 c.out))
    (hPair : ∀ i (hi : i + 1 ≤ m) z, pairing (i + 1) z =
      pairing i { index := X (i + 1), grading := Y (i + 1) hi, form := transposed i z.form })
    (hNext : ∀ i (hi : i + 1 ≤ m)
        (z : GradedConjugateForm (V (i + 1 + 1)) N (m - (i + 1 + 1)) (kernel (i + 1 + 1)))
        ξ y (x : UnitaryGroups.G E (ε (i + 1))),
      ∫ r : (Y (i + 1) hi).besselGroup,
        unfoldBesselStageFromForm Y α datum t φ (fun j ↦ (ξ j, y j)) i (Nat.le_of_succ_le hi)
            (Y (i + 1) hi) (r.val * x) * transposed i z.form (r.val * x) ∂(Y (i + 1) hi).besselMeasure =
        stdLevelIndex (K (i + 1)) *
          gradedBesselStagePeriod Y α datum t φ (i + 1) hi z (update ξ (i + 1) x.1) (update y (i + 1) x.2))
    (hRapid : ∀ i (_ : i + 1 ≤ m)
        (z : GradedConjugateForm (V (i + 1 + 1)) N (m - (i + 1 + 1)) (kernel (i + 1 + 1))),
      (V (i + 1)).IsRapid (transposed i z.form))
    (hEquiv : ∀ i (hi : i ≤ m) (ξ : ∀ j, GInf E (ε j)) (y : ∀ j, Gf E (I j)),
      (Y i hi).IsEquivariant (unfoldBesselChainFromForm Y α datum t φ (fun j ↦ (ξ j, y j)) i hi))
    (hSupport : ∀ i (hi : i + 1 ≤ m) (ξ : ∀ j, GInf E (ε j)) (y : ∀ j, Gf E (I j))
        (x : UnitaryGroups.G E (ε (i + 1))), y 0 ∈ H →
      unfoldBesselStageFromForm Y α datum t φ (fun j ↦ (ξ j, y j)) i (Nat.le_of_succ_le hi)
          (Y (i + 1) hi) x ≠ 0 →
        (Y (i + 1) hi).HasBoundedOrbit q.val (i + 1) (Prod.snd x))
    (k : ℕ) (hk : k ≤ m) {U : Type} [Fintype U] [DecidableEq U] {s : ℕ}
    (Y' : Grading (V (k + 1)) N U s) (hs : s = m - (k + 1))
    (z : (V (k + 1)).Form (star (kernel (k + 1))))
    (a : (∀ j, GInf E (ε j)) → ℂ) (S : (∀ j, Gf E (I j) ⧸ K j) → ℂ)
    (hFactor : ∀ (ξ : ∀ j, GInf E (ε j)) (y : ∀ j, Gf E (I j)), y 0 ∈ H → y (m + 1) = 1 →
      Y'.ratBessel.quotMeasure[
        unfoldBesselStageFromForm Y α datum t φ (fun j ↦ (ξ j, y j)) k hk Y' * z.val] =
        a ξ * S (fun i ↦ y i)) :
    pairing k { index := U, grading := hs ▸ Y', form := z } =
      iteratedCutIntegral (m := m + 1) (update 1 0 g₀) (stdLevelIndex H)
        (fun i hi ↦ (Y i (Nat.le_of_lt_succ hi)).cutIntegral (stdLevel E (I i)) (β i (Nat.le_of_lt_succ hi)))
        k (Nat.lt_succ_of_le hk) a *
      weightedCutSum (fun i ↦ ↑(1 : Gf E (I i))) points μ (k + 1) (Nat.succ_le_succ hk) S := by
  let Test (i : ℕ) := GradedConjugateForm (V (i + 1)) N (m - (i + 1)) (kernel (i + 1))
  let stage (i : ℕ) (hi : i ≤ m) {U : Type} [Fintype U] [DecidableEq U]
      (Y' : Grading (V (i + 1)) N U (m - (i + 1)))
      (ξ : ∀ j, GInf E (ε j)) (y : ∀ j, Gf E (I j)) :=
    unfoldBesselStageFromForm Y α datum t φ (fun j ↦ (ξ j, y j)) i hi Y'
  let period (i : ℕ) (hi : i ≤ m) (z : Test i) :=
    gradedBesselStagePeriod Y α datum t φ i hi z
  let transpose (i : ℕ) (hi : i + 1 ≤ m) (z : Test (i + 1)) : Test i :=
    { index := X (i + 1), grading := Y (i + 1) hi, form := transposed i z.form }
  subst s
  let test : Test k := { index := U, grading := Y', form := z }
  let Factors (i : ℕ) (hi : i < m + 1) (z : Test i)
      (a : (∀ j, GInf E (ε j)) → ℂ) (S : (∀ j, Gf E (I j) ⧸ K j) → ℂ) :=
    ∀ (ξ : ∀ j, GInf E (ε j)) (y : ∀ j, Gf E (I j)), y 0 ∈ H → y (m + 1) = 1 → period i (Nat.le_of_lt_succ hi) z ξ y = a ξ * S (fun j ↦ y j)
  have mk_update (y : ∀ i, Gf E (I i)) (j : ℕ) (x : Gf E (I j)) :
      (fun i ↦ (update y j x i : Gf E (I i) ⧸ K i)) = update (fun i ↦ ↑(y i)) j ↑x :=
    funext (apply_update (fun i ↦ QuotientGroup.mk (s := K i)) y j x)
  refine pairing_eq_iteratedCutIntegral_mul_weightedCutSum
    (m := m + 1) (Z := fun i _ ↦ Test i) (ξ₀ := update 1 0 g₀) (q₀ := fun i ↦ ↑(1 : Gf E (I i)))
    (c₀ := stdLevelIndex H)
    (integrate := fun i hi ↦ (Y i (Nat.le_of_lt_succ hi)).cutIntegral (stdLevel E (I i)) (β i (Nat.le_of_lt_succ hi)))
    (points := points) (μ := μ) (pairing := fun i _ ↦ pairing i) (Factors := Factors)
    (transpose := fun i hi ↦ transpose i (Nat.le_of_lt_succ hi))
    k (Nat.lt_succ_of_le hk) ?_ (fun i hi z ↦ hPair i (hi.trans hk) z) ?_ test a S hFactor
  · intro z a S h_period
    have h_term (c : Gf E (I 0) ⧸ K 0)
        (hc : c ∈ QuotientGroup.compactSubgroupCosets (IsLevel.isOpen (K := K 0))
          (IsLevel.isCompact (K := H))) :
        period 0 (Nat.zero_le _) z (update 1 0 g₀) (update 1 0 c.out) =
          a (update 1 0 g₀) * (μ 0 (Nat.zero_lt_succ _) c : ℂ)⁻¹ •
            S (update (fun j : ℕ ↦ ↑(1 : Gf E (I j))) 0 c) := by
      have hChosen : c.out ∈ H :=
        (QuotientGroup.mk_mem_compactSubgroupCosets (IsLevel.isOpen (K := K 0))
          (IsLevel.isCompact (K := H)) h_level).1 (by rwa [QuotientGroup.out_eq'])
      rw [h_period _ _ (by simpa only [update_self] using hChosen) rfl, mk_update, QuotientGroup.out_eq']
      simp [hZeroWeight]
    refine (hFirst z).trans ?_
    rw [mul_assoc, weightedCutSumAt, hZero, mul_sum _ _ (a _)]
    exact congrArg _ (sum_congr rfl h_term)
  · intro i hi z a S h_period ξ y hy_zero hy_top
    have hPos : i + 1 < m + 1 := hi.trans_lt (Nat.lt_succ_of_le hk)
    have hj : i + 1 ≤ m := Nat.le_of_lt_succ hPos
    let U := Y (i + 1) hj
    let z' := transposed i z.form
    have h_bounded (x : UnitaryGroups.G E (ε (i + 1)))
        (hx : stage i (Nat.le_of_succ_le hj) U ξ y x * z' x ≠ 0) :
        U.HasBoundedOrbit q.val (i + 1) x.2 :=
      hSupport i hj ξ y x hy_zero (left_ne_zero_of_mul hx)
    have h_step (x : UnitaryGroups.G E (ε (i + 1))) :
        ∫ r : U.besselGroup, stage i (Nat.le_of_succ_le hj) U ξ y (r.val * x) *
          z' (r.val * x) ∂U.besselMeasure =
          stdLevelIndex (K (i + 1)) *
            (a (update ξ (i + 1) x.1) * S (update (fun j : ℕ ↦ ↑(y j)) (i + 1) ↑x.2)) := by
      have h_next := h_period (update ξ (i + 1) x.1) (update y (i + 1) x.2)
        (by rwa [update_of_ne (by omega)]) (by rwa [update_of_ne (by omega)])
      rw [← mk_update, ← h_next]
      exact hNext i hj z ξ y x
    rw [hCoverWeight i hPos]
    exact Grading.integral_unfoldStep_mul_form_eq_cutIntegral (Y := Y i (Nat.le_of_succ_le hj)) U
      (rankTwist (α i)) (twistedPairWeil (rankTwist (α i)) ((ξ i, y i), 1) (datum i))
      (hEquiv i (Nat.le_of_succ_le hj) ξ y) z' (hRapid i hj z) (β (i + 1) hj) (hβ _ hj)
      (hCover i hPos) (fun x ↦ a (update ξ (i + 1) x))
      (fun c ↦ S (update (fun j : ℕ ↦ ↑(y j)) (i + 1) c)) h_bounded (fun x _ ↦ h_step x)

end ThetaLift.Seesaw

namespace UnitaryGroups.Grading

open Gf NumberField
open scoped NumberField

/-- The finite Bessel cut exists for an integral level whose elements reduce to
the identity on the twist places. Deep enough powers of an element of this
level stay integral after conjugation by a candidate orbit representative. -/
theorem exists_integralBoundedOrbitCover_of_localCongruence
    {E ι X : Type} [Field E] [CMType E] [WeilData E]
    [Fintype ι] [DecidableEq ι] [Fintype X] [DecidableEq X]
    {ε : ι → ℤˣ} {V : Space E ι ε} {N : E} {s : ℕ}
    (Y : Grading V N X s) (J : Subgroup (Gf E ι)) [IsLevel J]
    (hJ : J ≤ stdLevel E ι) (Q : Finset (FinPlace E)) (a : (𝔸f E)ˣ) (k : ℕ)
    (hUnit : ∀ w : FinPlace E, w ∉ Q → Valued.v (a.val w) = 1)
    (hNorm : ∀ w : FinPlace E, w ∈ Q ∨ star w ∈ Q → ↑(∏ v ∈ Q, v.q) ∈ w.asIdeal)
    (hRed : ∀ u ∈ J, ∀ w ∈ Q, u.atPlace w ∈ localCongruence ι w 0) :
    ∃ T, Y.IsIntegralBoundedOrbitCover J Q a k T := by
  refine Y.exists_integralBoundedOrbitCover J hJ Q a k hUnit hNorm ?_
  intro x hx
  obtain ⟨e, h_conj⟩ := (eventually_conj_localCongruence_le Q x).exists
  exact ⟨e, fun u hu ↦ conjPow_mem_stdLevel_of_localCongruence hx (hJ hu)
    (fun w hw ↦ hNorm w (.inl hw)) (hRed u hu) h_conj⟩

end UnitaryGroups.Grading

open Finset MulAction Seesaw in
/-- Combine the cosets of the initial compact subgroup and the positive-stage
Bessel cuts. The resulting representatives are integral off the twist norm,
their multiplicities satisfy the divisibility bound, and the included
source actions preserve the cuts and their weights. -/
theorem initialCosets_and_besselCuts_spec
    {E : Type} [Field E] [CMType E] [WeilData E]
    {I X : ℕ → Type} [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] {m : ℕ}
    {ε : ∀ i, I i → ℤˣ} {V : ∀ i, Space E (I i) (ε i)} {N : E} {r : ℕ → ℕ}
    (Y : ∀ i, i ≤ m → Grading (V i) N (X i) (r i))
    (K : ∀ i, Subgroup (Gf E (I i))) [IsLevel (K 0)]
    (H : Subgroup (Gf E (I 0))) [IsLevel H]
    (hK : K 0 ≤ H) (hH : H ≤ stdLevel E (I 0))
    (Q : Finset (FinPlace E)) (a : (𝔸f E)ˣ)
    (A : ℕ → Type) (act : ∀ i, i ≤ m → A i → Gf E (I i))
    (hZero : ∀ (hi : 0 ≤ m) b, act 0 hi b ∈ H)
    (hBessel : ∀ j hj b, act (j + 1) hj b ∈ (Y (j + 1) hj).besselFin)
    (hStd : ∀ j hj b, act (j + 1) hj b ∈ stdLevel E (I (j + 1)))
    (points : ∀ i, i < m + 1 → Finset (Gf E (I i) ⧸ K i))
    (μ : ∀ i, i < m + 1 → (Gf E (I i) ⧸ K i) → ℕ)
    (hInitial : ∀ hi, points 0 hi =
      QuotientGroup.compactSubgroupCosets (IsLevel.isOpen (K := K 0)) (IsLevel.isCompact (K := H)))
    (hCuts : ∀ j hi, (Y (j + 1) (Nat.le_of_lt_succ hi)).IsIntegralBoundedOrbitCover
      (K (j + 1)) Q a (j + 1) (points (j + 1) hi))
    (hWeightInitial : ∀ hi c, μ 0 hi c = 1)
    (hWeightPositive : ∀ j hi, μ (j + 1) hi =
      coverMultiplicity (Y (j + 1) (Nat.le_of_lt_succ hi)).besselFin
        (stdLevel E (I (j + 1))) (points (j + 1) hi)) :
    let q := ∏ w ∈ Q, w.q
    (∀ i hi (x : Gf E (I i)), ↑x ∈ points i hi →
      x ∈ localLevel (I i) {w : FinPlace E | ↑q ∉ w.asIdeal} ∧
        μ i hi x ∣ q ^ divisorPowerExponent (μ i hi x)) ∧
    (∀ i hi (b : A i) (c : Gf E (I i) ⧸ K i),
      (c ∈ points i hi ↔ act i (Nat.le_of_lt_succ hi) b • c ∈ points i hi) ∧
        μ i hi (act i (Nat.le_of_lt_succ hi) b • c) = μ i hi c) := by
  intro q
  constructor
  · intro i hi x hx
    cases i with
    | zero =>
      rw [hInitial] at hx
      have hxH := (QuotientGroup.mk_mem_compactSubgroupCosets IsLevel.isOpen IsLevel.isCompact hK).1 hx
      rw [hWeightInitial]
      exact ⟨mem_localLevel.2 fun w _ ↦ mem_stdLevel_iff.1 (hH hxH) w, one_dvd _⟩
    | succ j =>
      rw [hWeightPositive]
      exact ⟨(hCuts j hi).integral x hx,
        (hCuts j hi).multiplicity_dvd_explicit_pow x hx⟩
  · intro i hi b c
    cases i with
    | zero =>
      refine ⟨?_, by simp only [hWeightInitial]⟩
      induction c using QuotientGroup.induction_on with | H x =>
      simp only [Quotient.smul_mk, hInitial,
        QuotientGroup.mk_mem_compactSubgroupCosets IsLevel.isOpen IsLevel.isCompact hK]
      exact (mul_mem_cancel_left (hZero _ b)).symm
    | succ j =>
      let u : (Y (j + 1) (Nat.le_of_lt_succ hi)).besselFin := ⟨_, hBessel j _ b⟩
      rw [hWeightPositive]
      exact ⟨(hCuts j hi).mem_iff_smul_mem u (hStd j _ b) c,
        coverMultiplicity_smul _ u c⟩

open Finset MulAction Seesaw Space TensorChain in
open scoped TensorProduct in
/-- Equivariance on representatives gives invariance of the tensor obtained
by summing over the finite cuts with their multiplicities. -/
theorem isPairedTensorInvariant_seesawDatum
    {E : Type} [Field E] [CMType E] [WeilData E]
    {X Y : ℕ → Type} [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    [∀ i, Fintype (Y i)] [∀ i, DecidableEq (Y i)]
    {ε : ∀ i, X i → ℤˣ}
    (V : ∀ i, Space E (X i) (ε i)) (J : ∀ i, Subgroup (Gf E (Y i)))
    {κ : NumberField.InfinitePlace E → ℕ → ℕ} {e : ℕ → NumberField.InfinitePlace E → ℤ}
    {K : ∀ i, Subgroup (Gf E (X i))} [∀ i, IsLevel (K i)]
    (kernels : ∀ i, Kernel (X i) (X (i + 1)) κ (e i) (e (i + 1)) (K i)
      ((V i).hom (V (i + 1))).finitePart)
    (datum : (∀ i, Gf E (Y i)) → ∀ j,
      ((V (2 * j)).hom (V (2 * j + 1))).finitePart ⊗[ℂ]
        ((V (2 * j + 1)).hom (V (2 * j + 2))).finitePart)
    (hDatum : ∀ y y' : ∀ i, Gf E (Y i),
      (∀ i, (y i : Gf E (Y i) ⧸ J i) = (y' i : Gf E (Y i) ⧸ J i)) → datum y' = datum y)
    (r : ℕ) (points : ∀ i, i < 2 * r → Finset (Gf E (Y i) ⧸ J i))
    (μ : ∀ i, i < 2 * r → Gf E (Y i) ⧸ J i → ℕ)
    (act : (∀ i, K i) → ∀ i, Gf E (Y i))
    (hMem : ∀ b i (hi : i < 2 * r) c, c ∈ points i hi ↔ act b i • c ∈ points i hi)
    (hWeight : ∀ b i (hi : i < 2 * r) c, μ i hi (act b i • c) = μ i hi c)
    (hHigh : ∀ b i, 2 * r ≤ i → act b i = 1)
    (hEdge : ∀ (b : ∀ i, K i), b (2 * r) = 1 → ∀ (y : ∀ i, Gf E (Y i)) j, j < r →
      datum (fun i ↦ act b i * y i) j =
        twoKernelAction kernels (fun i ↦ ↑(b i)) j (datum y j)) :
    IsPairedTensorInvariant kernels r (seesawDatum V J datum r points μ) := by
  intro b hb
  let evaluate := evaluatedTensorAtLevelClasses V J datum r
  have h_eval (y : ∀ i, Gf E (Y i)) : evaluate (fun i ↦ ↑(y i)) = pure (datum y) r :=
    evaluatedTensorAtLevelClasses_mk V J datum hDatum r y
  refine map_weightedCutSum_eq_of_equivariant (fun i ↦ ↑(1 : Gf E (Y i)))
    points μ (2 * r) le_rfl evaluate
    (TensorChain.map (twoKernelAction kernels fun i ↦ ↑(b i)) r) (act b)
    (fun i hi c ↦ (hMem b i hi c).symm) (fun i hi c _ ↦ hWeight b i hi c) (hHigh b) ?_
  intro c
  let y (i : ℕ) := (c i).out
  have hy : (fun i ↦ (y i : Gf E (Y i) ⧸ J i)) = c :=
    funext fun i ↦ QuotientGroup.out_eq' (c i)
  have h_eval_out := h_eval y
  rw [hy] at h_eval_out
  simp only [h_eval_out, ← Quotient.mk_smul_out, h_eval, TensorChain.map_pure]
  exact (pure_congr fun j hj ↦ hEdge b hb y j hj).symm

namespace ThetaLift.Seesaw

open Space TensorChain

open Finset MulAction in
open scoped TensorProduct in
/-- A stage action preserving the cuts and their multiplicities gives an invariant paired tensor
when the induced action fixes the endpoint and intertwines the paired evaluations. -/
theorem isPairedTensorInvariant_seesawDatum_of_boundedAction
    {E : Type} [Field E] [CMType E] [WeilData E]
    {X Y : ℕ → Type} [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    [∀ i, Fintype (Y i)] [∀ i, DecidableEq (Y i)]
    {ε : ∀ i, X i → ℤˣ}
    (V : ∀ i, Space E (X i) (ε i)) (J : ∀ i, Subgroup (Gf E (Y i)))
    {κ : NumberField.InfinitePlace E → ℕ → ℕ} {e : ℕ → NumberField.InfinitePlace E → ℤ}
    {K : ∀ i, Subgroup (Gf E (X i))} [∀ i, IsLevel (K i)]
    (kernels : ∀ i, Kernel (X i) (X (i + 1)) κ (e i) (e (i + 1)) (K i)
      ((V i).hom (V (i + 1))).finitePart)
    (datum : (∀ i, Gf E (Y i)) → ∀ j,
      ((V (2 * j)).hom (V (2 * j + 1))).finitePart ⊗[ℂ]
        ((V (2 * j + 1)).hom (V (2 * j + 2))).finitePart)
    (hDatum : ∀ y y' : ∀ i, Gf E (Y i),
      (∀ i, (y i : Gf E (Y i) ⧸ J i) = (y' i : Gf E (Y i) ⧸ J i)) → datum y' = datum y)
    (r : ℕ) (points : ∀ i, i < 2 * r → Finset (Gf E (Y i) ⧸ J i))
    (μ : ∀ i, i < 2 * r → Gf E (Y i) ⧸ J i → ℕ)
    (stageAction : ∀ i, i < 2 * r → K i → Gf E (Y i))
    (hCut : ∀ i hi b c,
      (c ∈ points i hi ↔ stageAction i hi b • c ∈ points i hi) ∧
      μ i hi (stageAction i hi b • c) = μ i hi c)
    (hEdge :
      let act (b : ∀ i, K i) (i : ℕ) :=
        if hi : i < 2 * r then stageAction i hi (b i) else 1
      ∀ (b : ∀ i, K i), b (2 * r) = 1 → ∀ (y : ∀ i, Gf E (Y i)) j, j < r →
        datum (fun i ↦ act b i * y i) j =
          twoKernelAction kernels (fun i ↦ ↑(b i)) j (datum y j)) :
    IsPairedTensorInvariant kernels r (seesawDatum V J datum r points μ) := by
  let act (b : ∀ i, K i) (i : ℕ) := if hi : i < 2 * r then stageAction i hi (b i) else 1
  refine isPairedTensorInvariant_seesawDatum V J kernels datum hDatum r points μ act ?_ ?_ ?_ hEdge
  · intro b i hi c
    simpa only [act, dite_eq_left hi] using (hCut i hi (b i) c).1
  · intro b i hi c
    simpa only [act, dite_eq_left hi] using (hCut i hi (b i) c).2
  · intro b i hi
    exact dite_eq_right hi.not_gt

/-- When the terminal periods of the lower chain are the weighted cut periods
of the paired upper chain with a common factor `a`, the admissible cut tensors
give one normalized seesaw scale for all twists. The map `finish` reads the
terminal automorphic forms in the space used for the seesaw equality. -/
theorem seesaw_identity
    {E : Type} [Field E] [CMType E] [WeilData E]
    {X Y : ℕ → Type} [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    [∀ i, Fintype (Y i)] [∀ i, DecidableEq (Y i)]
    {ε : ∀ i, X i → ℤˣ} {V : ∀ i, Space E (X i) (ε i)}
    {Twist Translation Source LowerStart LowerEnd H : Type*}
    [AddCommMonoid Source] [Module ℂ Source] [AddCommMonoid LowerStart] [Module ℂ LowerStart]
    [AddCommMonoid LowerEnd] [Module ℂ LowerEnd] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {κ : NumberField.InfinitePlace E → ℕ → ℕ} {e : ℕ → NumberField.InfinitePlace E → ℤ}
    {K : Twist → ∀ i, Subgroup (Gf E (X i))} [∀ θ i, IsLevel (K θ i)]
    {kernels : ∀ θ i, Kernel (X i) (X (i + 1)) κ (e i) (e (i + 1)) (K θ i)
      ((V i).hom (V (i + 1))).finitePart}
    {J : Twist → ∀ i, Subgroup (Gf E (Y i))}
    {datum : Twist → (∀ i, Gf E (Y i)) → ∀ j, PairFinitePart V j} {r : ℕ}
    (cuts : ∀ θ i, i < 2 * r → Finset (Gf E (Y i) ⧸ J θ i))
    (weights : ∀ θ i, i < 2 * r → (Gf E (Y i) ⧸ J θ i) → ℕ)
    (source : Source →ₗ[ℂ] AlgForm (X 0) κ (e 0))
    {poincare : Source →ₗ[ℂ] LowerStart} {lower : Twist → LowerStart →ₗ[ℂ] LowerEnd}
    {restrict : AlgForm (X (2 * r)) κ (e (2 * r)) →ₗ[ℂ] LowerEnd}
    {analytic : Twist → Source → H} {res : AlgForm (X (2 * r)) κ (e (2 * r)) →ₗ[ℂ] H}
    {finish : H →ₗ[ℂ] LowerEnd}
    {vac : Translation → TensorChain (PairFinitePart V) r} {A A' : Twist → Set Translation}
    {n : Twist → ℕ} {bounded : Twist → Prop} {B : Twist → ℝ} {a C : ℂ} {d : ℕ}
    {datumOK : Twist → (Translation →₀ ℂ) → Prop}
    (hd : d ≠ 0)
    (hDatum : ∀ θ Ψ, IsAdmissibleCoeffs (A' θ) (n θ) 1 (bounded θ) (d * B θ) Ψ →
      IsPairedTensorInvariant (kernels θ) r (Ψ.sum fun x c ↦ c • vac x) → datumOK θ Ψ)
    (hComb : ∀ θ, IsAdmissibleCombination (fun x ↦ C • vac x) (A θ) (n θ) d (bounded θ) (B θ)
      (seesawDatum V (J θ) (datum θ) r (cuts θ) (weights θ)))
    (hSupport : ∀ θ x, x ∈ A θ →
      ∃ ζ : ℂ, IsOfFinOrder ζ ∧ ∃ y ∈ A' θ, vac x = ζ • vac y)
    (hInv : ∀ θ, IsPairedTensorInvariant (kernels θ) r
      (seesawDatum V (J θ) (datum θ) r (cuts θ) (weights θ)))
    (hLower : ∀ θ φ, lower θ (poincare φ) = finish (analytic θ φ))
    (hRestrict : ∀ ψ, finish (res ψ) = restrict ψ)
    (hPeriod : ∀ θ φ x, inner ℂ x (analytic θ φ) =
      a * weightedCutSum (fun i ↦ ↑(1 : Gf E (Y i))) (cuts θ) (weights θ) (2 * r) le_rfl
        (fun q ↦ inner ℂ x (res (pairedTensorLift (kernels θ) r (source φ)
          (evaluatedTensorAtLevelClasses V (J θ) (datum θ) r q))))) :
    ∃ scale : ℂˣ, SeesawScale poincare lower
      (fun θ Ψ φ ↦ pairedTensorLift (kernels θ) r (source φ) (Ψ.sum fun x c ↦ c • vac x)) restrict
      datumOK scale := by
  refine ⟨(normUnit (a * C / d))⁻¹,
    seesawScale_of_admissibleTensors hd hDatum hComb hSupport ?_ ?_⟩
  · intro θ b hb
    simp only [map_smul, hInv θ b hb]
  · intro θ φ
    have h := eq_smul_map_weightedCutSum_of_inner le_rfl
      (fun i ↦ ↑(1 : Gf E (Y i))) (cuts θ) (weights θ)
      (evaluatedTensorAtLevelClasses V (J θ) (datum θ) r)
      (res ∘ₗ pairedTensorLift (kernels θ) r (source φ)) (hPeriod θ φ)
    rw [hLower, h, map_smul, LinearMap.comp_apply, hRestrict]
    rfl

end ThetaLift.Seesaw

end
