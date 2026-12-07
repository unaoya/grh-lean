module

public import AutomorphicTheory.AutomorphicForm.General.LevelTrace
public import AutomorphicTheory.ThetaLift.Weil.Lift
public import AutomorphicTheory.ThetaLift.Seesaw.StageCuts
public import AutomorphicTheory.ThetaLift.Seesaw.UnfoldingStages
public import AutomorphicTheory.ThetaLift.Weil.Periods.BesselOrbitBounds
public import AutomorphicTheory.ThetaLift.Weil.Periods.FirstLiftPeriod
public import AutomorphicTheory.ThetaLift.LowerRow.RowChain

/-!
# The terminal period of a theta lift chain

The first lift starts from the Bessel Riesz representative. Adjacent
periods are related by the transposed lift and bounded finite orbits.
-/

@[expose] public section

open Analysis AutomorphicForm ClassField Function MeasureTheory NumberField NumberFields SchurModule
  ThetaLift MatrixAlgebra TensorChain UnitaryGroups UnitaryGroups.Grading Weil Weil.Seesaw
open scoped BigOperators NumberField ProbabilityTheory

namespace ThetaLift.Seesaw

section

variable {E : Type} [Field E] [CMType E] [WeilData E]
  {I X : ℕ → Type} [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)] [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
  {ε : ∀ i, I i → ℤˣ} {V : ∀ i, Space E (I i) (ε i)} {N : E} {m : ℕ}
  {κ : InfinitePlace E → ℕ → ℕ} {e : InfinitePlace E → ℤ}
  (Y : ∀ i, i ≤ m → Grading (V i) N (X i) (m - i))
  (hm : Odd m) (hm_pos : 0 < m)
  (α : ℕ → AutChar E) (datum : ∀ i, 𝒮 ((V i).hom (V (i + 1))))
  (A : Submodule ℂ (AlgForm (E := E) (X 0) κ e))
  (g₀ : GInf E (ε 0)) (t : (WeylIndex (X 0) κ → ℂ) →ₗ[ℂ] ℂ) (φ : A)
  (kernel : ∀ i, GInf E (ε i) → ℂ)
  (J : ∀ i, Subgroup (Gf E (I i))) [∀ i, IsLevel (J i)]
  (H : Subgroup (Gf E (I 0))) [IsLevel H] [FiniteDimensional ℂ (Space.levelFormSubmodule (V 0) (kernel 0) H 1)]

local notation "θ(" i ")" =>
  pairThetaKer (V i) (V (i + 1)) (rankTwist (α i) (I i)) (rankTwist (α i) (I (i + 1)))
local notation "lowerLift" =>
  (fun i ↦ formLiftWithLevelIndex θ(i) (kernel i) (kernel (i + 1)) (J i) (datum i))
local notation "source" =>
  (rieszMap (Grading.besselPeriodOn (Y 0 (Nat.zero_le m)) hm A (Space.levelFormSubmodule (V 0) (kernel 0) H 1) g₀ t) φ)
local notation "stage(" ξ "," y "," i "," hi "," Y' ")" =>
  unfoldBesselStageFromForm Y α datum t φ.val (fun l ↦ (ξ l, y l)) i hi Y'

/-- The terminal pairing of a theta lift chain is the product of the
iterated real cut integral and the weighted finite cut sum. -/
theorem pairing_eq_iteratedCutIntegral_mul_weightedCutSum_of_thetaLiftChain
    (hJ : J 0 ≤ H) (hH : H ≤ stdLevel E (I 0))
    (hConst : ∀ i (hi : i + 1 ≤ m),
      (Y (i + 1) hi).genericConst = (Y i (Nat.le_of_succ_le hi)).genericConst)
    (hUp : ∀ i, i ≤ m → IsArrow θ(i) (kernel i) (kernel (i + 1)) (datum i))
    (hDown : ∀ i, i ≤ m → IsArrow θ(i).swap (star (kernel (i + 1))) (star (kernel i)) (datum i))
    (v₀ : PairFock E (ε 0) (ε 1)) (f₀ : 𝒮 ((V 0).hom (V 1)))
    (hDatum₀ : datum 0 = ((V 0).hom (V 1)).integrated v₀ f₀)
    (hFin : ∀ u ∈ J 0, pairWeil (V 0) (V 1) (rankTwist (α 0) (I 0)) (rankTwist (α 0) (I 1))
      ((1, u), 1, 1) f₀ = f₀)
    (Q : Finset (FinPlace E)) (q : (𝔸f E)ˣ)
    (β : ∀ i, i ≤ m → G E (ε i) → ENNReal)
    (hβ : ∀ i (hi : i ≤ m), IsCutoff (Measure.haar : Measure (Y i hi).besselGroup) (β i hi))
    (T : PositiveStageCuts J m)
    (hT : ∀ j hj, (Y (j + 1) hj).IsIntegralBoundedOrbitCover (J (j + 1)) Q q (j + 1) (T j hj))
    (hInitial : ∀ (ξ : ∀ j, GInf E (ε j)) (y : ∀ j, Gf E (I j)), y 0 ∈ H →
      ∀ γ : (Y 0 (Nat.zero_le m)).besselGroup,
        (Y 0 (Nat.zero_le m)).HasBoundedOrbit q.val 0 (γ.val * (ξ 0, y 0)).2)
    (hStep : ∀ (ξ : ∀ j, GInf E (ε j)) (y : ∀ j, Gf E (I j)) (j : ℕ) (hj : j + 1 ≤ m),
      ∀ (γ : (Y j (Nat.le_of_succ_le hj)).besselGroup) (z : G E (ε (j + 1))),
        (Y j (Nat.le_of_succ_le hj)).HasBoundedOrbit q.val j (γ.val * (ξ j, y j)).2 →
        (Y j (Nat.le_of_succ_le hj)).constTermAtStringMap (Y (j + 1) hj) (rankTwist (α j))
          (datum j) (γ.val * (ξ j, y j)) z ≠ 0 →
        stage(ξ,y,j,(Nat.le_of_succ_le hj),(Y (j + 1) hj)) z ≠ 0 →
        ∀ r ∈ (Y (j + 1) hj).besselFin, (Y (j + 1) hj).IsGraded ((V (j + 1)).lattice (r * z.2)) →
          (Y (j + 1) hj).HasLatticeBounds q.val (j + 1) (r * z.2))
    {U : Type} [DecidableEq U] (Y' : Grading (V (m + 1)) N U 0)
    (z : (V (m + 1)).Form (star (kernel (m + 1))))
    (a : (∀ j, GInf E (ε j)) → ℂ) (S : (∀ j, Gf E (I j) ⧸ J j) → ℂ)
    (hFactor : ∀ (ξ : ∀ j, GInf E (ε j)) (y : ∀ j, Gf E (I j)), y 0 ∈ H → y (m + 1) = 1 →
      Y'.ratBessel.quotMeasure[stage(ξ,y,m,le_rfl,Y') * z.val] = a ξ * S (fun i ↦ y i)) :
    (∫ h : G E (ε (m + 1)), z h * compUpTo lowerLift (m + 1) (source).val h ∂(V (m + 1)).quotMeasure) =
      iteratedCutIntegral (m := m + 1) (update 1 0 g₀) (stdLevelIndex H)
        (fun i hi ↦ (Y i (Nat.le_of_lt_succ hi)).cutIntegral (stdLevel E (I i)) (β i (Nat.le_of_lt_succ hi)))
        m (Nat.lt_succ_self m) a *
      weightedCutSum (fun i ↦ ↑(1 : Gf E (I i))) (T.points H) (T.multiplicity Y) (m + 1) le_rfl S := by
  let : Fintype U := Fintype.ofInjective (Y'.indexEquiv ∘ Sum.inl)
    (Y'.indexEquiv.injective.comp Sum.inl_injective)
  let Test (i : ℕ) := GradedConjugateForm (V (i + 1)) N (m - (i + 1)) (kernel (i + 1))
  let pairing (i : ℕ) (z : Test i) : ℂ :=
    ∫ h : G E (ε (i + 1)), z.form h * compUpTo lowerLift (i + 1) (source).val h ∂(V (i + 1)).quotMeasure
  let lowerTranspose (i : ℕ) :=
    transposedFormLiftWithLevelIndex θ(i) (kernel i) (kernel (i + 1)) (J i) (datum i)
  have hEquiv (i : ℕ) (hi : i ≤ m) (ξ : ∀ j, GInf E (ε j)) (y : ∀ j, Gf E (I j)) :=
    isEquivariant_unfoldBesselChainFromForm Y α datum t φ.val (fun j ↦ (ξ j, y j)) hm hConst i hi
  refine pairing_eq_iteratedCutIntegral_mul_weightedCutSum_of_besselPeriods
    Y α datum t φ.val g₀ kernel J H hJ Q q β hβ (T.points H) (T.multiplicity Y) rfl rfl
    (fun j hj ↦ hT j (Nat.le_of_lt_succ hj)) (fun _ _ ↦ rfl)
    pairing (fun i ↦ lowerTranspose (i + 1)) ?_ ?_ ?_ ?_ hEquiv ?_
    m le_rfl Y' (by omega) z a S hFactor
  · intro z₀
    let := z₀.indexDecidableEq
    have hArrow := hDown 0 (Nat.zero_le m)
    rw [hDatum₀] at hArrow
    have hLevel : HasLevel (lowerTranspose 0 z₀.form) (J 0) := by
      simpa only [lowerTranspose, transposedFormLiftWithLevelIndex, hDatum₀] using
        hasLevel_smul_formLift_swap_of_fin_invariant (V 0) (V 1)
          (rankTwist (α 0) (I 0)) (rankTwist (α 0) (I 1)) (J 0) v₀ f₀ hFin
          (stdLevelIndex (J 0) : ℂ) hArrow z₀.form
    exact (Y 0 (Nat.zero_le m)).integral_mul_firstLift_besselRieszMap z₀.grading hm (J 0) H hJ hH
      A g₀ t φ (rankTwist (α 0)) (datum 0) (hUp 0 (Nat.zero_le m)) (hDown 0 (Nat.zero_le m)) z₀.form hLevel
  · intro i hi z
    dsimp only [pairing, lowerTranspose]
    rw [compUpTo_succ_apply]
    simp only [formLiftWithLevelIndex, transposedFormLiftWithLevelIndex]
    convert congrArg ((stdLevelIndex (J (i + 1)) : ℂ) * ·)
      ((hUp (i + 1) hi).integral_mul_formLift_swap (hDown (i + 1) hi)
        (compUpTo lowerLift (i + 1) (source).val) z.form) using 1 <;>
      rw [← integral_const_mul] <;> congr 1 <;> funext h <;>
      simp only [LinearMap.smul_apply, Space.Form.smul_apply] <;> ac_rfl
  · intro i hi z ξ y x
    let := z.indexDecidableEq
    exact integral_unfoldBesselStageFromForm_mul_transposedFormLift
      Y α datum t φ.val ξ y i hi x (J (i + 1)) z.grading z.form
      (hEquiv (i + 1) hi (update ξ (i + 1) x.1) (update y (i + 1) x.2)) (hDown (i + 1) hi)
  · intro i hi z
    obtain ⟨⟨-, h_rapid⟩, -⟩ := (hDown i (Nat.le_of_succ_le hi)) (lowerTranspose (i + 1) z.form)
    exact h_rapid
  · intro i hi ξ y x hy h_ne
    exact .of_forall fun r hr hgraded ↦
      hasLatticeBounds_of_unfoldBesselStageFromForm_ne_zero Y α datum t φ.val
        (fun j ↦ (ξ j, y j)) q (hInitial ξ y hy) (hStep ξ y) i hi x h_ne r hr hgraded

end

end ThetaLift.Seesaw
