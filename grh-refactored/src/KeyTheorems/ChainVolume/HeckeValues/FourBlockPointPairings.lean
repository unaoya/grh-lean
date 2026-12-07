module

public import AutomorphicTheory.ThetaLift.SingleLifts.DescentPairOfData
public import AutomorphicTheory.ThetaLift.DescentPair.TestFormMultiplier
public import AutomorphicTheory.ThetaLift.DescentPair.TestFormColumns
public import Foundations.LinearAlgebra.General.Groups.FiniteProductCancellation
public import AutomorphicTheory.ThetaFunction.IntegralVacuum
public import AutomorphicTheory.ThetaLift.PairLifts.MonomialWeylCoefficients
public import AutomorphicTheory.ThetaFunction.JetEstimates.Sharpness.AdmissibleData
public import KeyTheorems.Exchange.DefiniteSpace.CarrierClassSumIntegrals
public import KeyTheorems.Exchange.DefiniteSpace.CarrierHeckeIndices
public import KeyTheorems.Exchange.DefiniteClassSums
public import KeyTheorems.Exchange.DefiniteSpace.ClassSumConjugation
public import NumberTheory.ClassField.NumberTheory.Twists.TrivialTwist
public import NumberTheory.ClassField.NumberTheory.Twists.LValues.CriticalPairRatios
public import KeyTheorems.GoodTwists.RegularFamily.Statement
public import AutomorphicTheory.ThetaLift.PairLifts.CharacterLiftNorm
public import AutomorphicTheory.ThetaLift.DescentPair.PointForms
public import AutomorphicTheory.ThetaLift.DescentPair.FalseLifts
public import Representations.FiniteGL.Shintani.LabelCharacters
public import AutomorphicTheory.ThetaLift.DescentPair.AuxiliaryPair
public import AutomorphicTheory.ThetaLift.DescentPair.EmptyRowPair
public import NumberTheory.ProductFormula.PrimePadicIso
public import AutomorphicTheory.ThetaFunction.NumberTheory.PrimeSums.PrimeSumBounds
public import AutomorphicTheory.ThetaLift.DescentPair.FalseLifts.PeriodVanishing
public import AutomorphicTheory.ThetaLift.PairLifts.AlgebraicPartJetBounds
public import AutomorphicTheory.ThetaLift.PairLifts.UntwistedPairNorm
public import AutomorphicTheory.ThetaLift.PairLifts.AlgebraicPartIntegrality
public import AutomorphicTheory.ThetaLift.PairLifts.AlgebraicPart
public import NumberTheory.ClassField.NumberTheory.Twists.LValues.LValueRatios
public import KeyTheorems.Exchange.SiegelWeil.Tower.FiniteTateIntegral
public import AutomorphicTheory.ThetaLift.PairLifts.CentralTranslationKernel
public import AutomorphicTheory.AutomorphicForm.General.StandardLevelBlocks
public import AutomorphicTheory.ThetaLift.DescentPair.ProjectionDenominators
public import AutomorphicTheory.AutomorphicForm.General.ChosenPlaceLevel
public import AutomorphicTheory.AutomorphicForm.Levels.ChosenLevel
public import AutomorphicTheory.AutomorphicForm.FormSpaces.ClassNumberBounds

import all KeyTheorems.ChainVolume.HeckeValues.FlatLiftClassSums
public import Representations.SchurModule.General.LinearAlgebra.SchurModule.DeterminantTwistedSchur

/-! # Pairings of four-block point forms -/

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil ThetaLift Weil

@[expose] public section


open Exchange

open Exchange

open ThetaLift.Rows

open ThetaLift.Rows

open Exchange


noncomputable section

open Matrix Fintype Real Finset IsUltrametricDist Rows ThetaLift.LValueData Submodule AutChar

namespace ThetaLift

section Seesaw

/-- Embed the selected basis vector into the second of the four blocks of `RankOneIndex z`.
Its image lies in the block that carries the twist. -/
def secondBlockBasisEmbedding (z : ℕ) : Unit ↪ RankOneIndex z :=
  arbitraryIndexEmbedding.trans (.trans .inl (.trans .inr .inl))

/-- At row length zero the kernel can be read at a modulus whose ideal is
contained in the ideal of the level modulus. -/
private lemma kernelForm_eq_modKernelStdSpace_of_rowLength_eq_zero
    {E n : Type} [Field E] [CMType E] [WeilData E] [Fintype n] [DecidableEq n]
    (Y : LValueData E n) (h_flat : Y.rowLength = 0) {𝔪 : Modulus E}
    (h_le : 𝔪.ideal ≤ (Y.levelModulus 2).ideal) (g : Gf E Unit) (h : Gf E n)
    (i : WeylIndex n Y.descentPair.columnCount) :
    Y.kernelForm g h i =
      modKernelStdSpace (stdSpace E Unit) 1 Y.descentPair.charV 𝔪
        (fun T : Matrix n Unit 𝔪.ResidueRing ↦
          Y.descentPair.residueBlockDatum fun w ↦
            (T.map (Ideal.Quotient.factor h_le)).map (levelResidueAt w)) 1 (1, g) h := by
  rw [kernelForm_of_rowLength_eq_zero _ _ _ h_flat, ← modKernel_factor h_le]

end Seesaw

seal Finset.univ in
open MvPolynomial Ideal.Quotient Selmer Nat LevelPlaces in
/-- When the four lifts are built from the same chosen places, the local
datum of the point form factors over the four blocks. The twist belongs
to the second block and the three auxiliary lifts have empty rows. -/
private theorem inner_pointForm_kernelForm_of_common_chosenPlaces
    {E I : Type} [Field E] [CMType E] [WeilData E] [Fintype I]
    {allowed : Set (FinPlace E)} {pointUpper levelModulus : ℕ} {weightUpper : ℝ}
    {mainPair q₁ q₂ q₃ : ClassField.CriticalPair E allowed pointUpper weightUpper}
    (h_main : mainPair.HasLiftRank (RankOneIndex mainPair.z))
    (hq₁ : q₁.HasEmptyRow (Fin (2 * mainPair.z - 20)))
    (hq₂ : q₂.HasEmptyRow (Fin 4)) (hq₃ : q₃.HasEmptyRow (Fin 4))
    (ϑ : ClassField.TameChar E levelModulus) (chosen : I → FinPlace E)
    (h_allowed : allowed ⊆ Set.range chosen)
    (h_apart : IsConjApart (Sum.elim chosen (Subtype.val : ϑ.Q → FinPlace E)))
    (h_apart₀ : let u : ClassField.TameChar E levelModulus := .one
      IsConjApart (Sum.elim chosen (Subtype.val : u.Q → FinPlace E)))
    {α : NumberField.InfinitePlace E × Fin 12 × Unit →₀ ℕ} {χ : AutChar E} {a : ℂ} :
    let u : ClassField.TameChar E levelModulus := .one
    let lift {n : Type} [Fintype n] (p : ClassField.CriticalPair E allowed pointUpper weightUpper)
        (H : p.HasLiftRank n) (ψ : ClassField.TameChar E levelModulus)
        (h_sep : IsConjApart (Sum.elim chosen (Subtype.val : ψ.Q → FinPlace E))) :=
      let places := LevelPlaces.ofFamilyAndFinset chosen ψ.Q h_sep
      ClassField.CriticalPair.lValueData H ψ places
        (ClassField.CriticalPair.mul_tamePart_eq_one_of_subset ψ places h_allowed)
    let X := lift mainPair h_main ϑ h_apart
    let Y₁ := lift q₁ hq₁.hasLiftRank u h_apart₀
    let Y₂ := lift q₂ hq₂.hasLiftRank ϑ h_apart
    let Y₃ := lift q₃ hq₃.hasLiftRank u h_apart₀
    ∀ (x₀ : Matrix (Fin 12) Unit (X.levelModulus 1 false).ResidueRing)
      (c : WeylIndex (RankOneIndex mainPair.z) X.descentPair.columnCount → ℤ),
      X.descentPair.fockPoly (star ((↑) ∘ c)) =
        a • renameRowsCols (Function.Embedding.trans .inl .inl : Fin 12 ↪ RankOneIndex mainPair.z) id
          (monomial α 1) →
      χ * (Y₂.descentPair.charV * Y₃.descentPair.charV) * Y₁.descentPair.charV = X.descentPair.charV →
      ∀ (g : Gf E Unit) (h₁ : Gf E (Fin (2 * mainPair.z - 20))) (h₂ h₃ : Gf E (Fin 4))
        (i₁ : WeylIndex (Fin (2 * mainPair.z - 20)) Y₁.descentPair.columnCount)
        (i₂ : WeylIndex (Fin 4) Y₂.descentPair.columnCount)
        (i₃ : WeylIndex (Fin 4) Y₃.descentPair.columnCount),
      innerSLFlip ℂ (X.kernelForm g)
          (pointForm (U.blockSumOne (U.blockSumOne (1, U.blockSumOne (h₂, h₃)), h₁))
            (stackWithBasisColumns_injective X.toLevelPlaces Y₁.descentPair.incl x₀)
            (secondBlockBasisEmbedding mainPair.z) ((↑) ∘ c)) =
        a * (modKernel (stdSpace E Unit) (stdSpace E (Fin 12)) 1 χ (X.levelModulus 1 false)
            (Pi.single x₀ 1) (monomial α 1) (1, g) (1, 1) *
          Y₂.kernelForm g h₂ i₂ * Y₃.kernelForm g h₃ i₃ * Y₁.kernelForm g h₁ i₁) := by
  classical
  intro u lift X Y₁ Y₂ Y₃ x₀ c h_pol h_char g h₁ h₂ h₃ i₁ i₂ i₃
  -- The three auxiliary rows are empty, and the twist places lie outside the chosen set.
  have h_deg₁ : Y₁.rowLength = 0 := funext fun τ ↦ by simp [Y₁, lift, hq₁.1 τ]
  have h_deg₂ : Y₂.rowLength = 0 := funext fun τ ↦ by simp [Y₂, lift, hq₂.1 τ]
  have h_deg₃ : Y₃.rowLength = 0 := funext fun τ ↦ by simp [Y₃, lift, hq₃.1 τ]
  have h_not_allowed (i : X.TwistIndex) : X.twistPlace i ∉ allowed := by
    intro hi
    obtain ⟨j, hj⟩ := h_allowed hi
    have h_eq : Sum.elim chosen (Subtype.val : ϑ.Q → FinPlace E) (.inl j) =
        Sum.elim chosen (Subtype.val : ϑ.Q → FinPlace E) (.inr i) := hj
    exact Sum.inl_ne_inr (h_apart.injective h_eq)
  have h_no_twist : IsEmpty Y₁.TwistIndex := ⟨nofun⟩
  -- Read the data of the four blocks modulo the same `𝔪`.
  let 𝔪 : Modulus E := X.levelModulus 2
  have h_first : 𝔪.ideal ≤ (X.levelModulus 1 false).ideal := by
    simp [𝔪, AutomorphicForm.LevelPlaces.levelModulus, sq, Ideal.mul_le_left.trans]
  have h_untwisted : 𝔪.ideal ≤ (Y₁.levelModulus 2).ideal := by
    simp +instances [𝔪, AutomorphicForm.LevelPlaces.levelModulus,
      LevelPlaces.ofFamilyAndFinset, X, Y₁, lift, u, ↓prod_of_isEmpty, Ideal.mul_le_left.trans]
  let Ψ₀ (T : Matrix (Fin 12) Unit 𝔪.ResidueRing) : ℂ :=
    Pi.single (M := fun _ ↦ ℂ) x₀ 1 (T.map (Ideal.Quotient.factor h_first))
  let Ψ₂ (T : Matrix (Fin 4) Unit 𝔪.ResidueRing) : ℂ :=
    Y₂.descentPair.residueBlockDatum fun w ↦
      (T.map (Ideal.Quotient.factor le_rfl)).map (levelResidueAt w)
  let Ψ₃ (T : Matrix (Fin 4) Unit 𝔪.ResidueRing) : ℂ :=
    Y₃.descentPair.residueBlockDatum fun w ↦
      (T.map (Ideal.Quotient.factor h_untwisted)).map (levelResidueAt w)
  let Ψ₁ (T : Matrix (Fin (2 * mainPair.z - 20)) Unit 𝔪.ResidueRing) : ℂ :=
    Y₁.descentPair.residueBlockDatum fun w ↦
      (T.map (Ideal.Quotient.factor h_untwisted)).map (levelResidueAt w)
  -- The datum of the point form is the product of the data of the four blocks.
  have h_datum (T : Matrix (RankOneIndex mainPair.z) Unit 𝔪.ResidueRing) :
      pointFormDatum (O := X.descentPair)
          (stackWithBasisColumns X.toLevelPlaces Y₁.descentPair.incl x₀)
          (secondBlockBasisEmbedding mainPair.z)
          (fun i ↦ T.map (levelResidueAt i)) =
        Ψ₀ (T.submatrix (.inl ∘ .inl) id) *
          (Ψ₂ (T.submatrix ((.inl ∘ .inr) ∘ .inl) id) *
            Ψ₃ (T.submatrix ((.inl ∘ .inr) ∘ .inr) id)) *
          Ψ₁ (T.submatrix .inr id) := by
    obtain ⟨T, rfl⟩ := mk_surjective.comp_left.comp_left T
    -- Both sides are the same product over the twist places under a condition, block by block.
    simp [Modulus.matrix_eq_iff_map_modulusResidue_eq X.isConjApart_chosenPlace.injective
      X.ideal_levelModulus_one_false, ← ext_iff, DescentPair.residueBlockDatum, pointFormDatum, X, Y₁, Y₂, Y₃, lift, u,
      𝔪, Ψ₀, Ψ₁, Ψ₂, Ψ₃, Pi.single_apply, stackWithBasisColumns, secondBlockBasisEmbedding,
      ClassField.CriticalPair.tamePart_eq_one, h_not_allowed, univ_eq_empty,
      forall_and, ← ite_and]
    congr! 1
    tauto
  rw [innerSLFlip_apply_apply, ← inner_conj_symm, ← X.normalizedDescent_eq_inner_kernelForm 1]
  -- Specialize the descent formula to the same level before splitting its four blocks.
  have h_descent := normalizedDescent_pointForm (O := X.descentPair)
    (U.blockSumOne (U.blockSumOne (1, U.blockSumOne (h₂, h₃)), h₁))
    (stackWithBasisColumns_injective X.toLevelPlaces Y₁.descentPair.incl x₀)
    (secondBlockBasisEmbedding mainPair.z) ((↑) ∘ c) (1, g)
  rw [h_descent, h_pol, ← modKernelBilin_apply]
  rw [mul_assoc (modKernel ..), ← h_char, ← modKernel_factor h_first,
    kernelForm_eq_modKernelStdSpace_of_rowLength_eq_zero Y₂ h_deg₂ (𝔪 := 𝔪) le_rfl,
    kernelForm_eq_modKernelStdSpace_of_rowLength_eq_zero Y₃ h_deg₃ h_untwisted,
    kernelForm_eq_modKernelStdSpace_of_rowLength_eq_zero Y₁ h_deg₁ h_untwisted]
  -- Join the four kernels by the seesaw identity.
  simp_rw [← modKernelStdSpace_block (.refl _)]
  rw [Complex.conj_conj, map_smul, smul_eq_mul, modKernelBilin_apply]
  congr! 3
  · simp [DescentPair.charW]
  · exact h_datum _
  · simp only [map_one, mul_one, rename_rename]
    rfl

seal Finset.sum Finset.prod Finset.univ in
open MvPolynomial Ideal.Quotient Selmer Nat LevelPlaces in
/-- Summing the four-block point forms against a flat lift gives an integral
test form. The common chosen places also identify the level of the period
sum in the last block. -/
private theorem isTestForm_flatPairLiftClassSum_pointForm
    {E I : Type} [Field E] [CMType E] [WeilData E] [Fintype I]
    {allowed : Set (FinPlace E)} {pointUpper levelModulus : ℕ} {weightUpper : ℝ}
    {mainPair q : ClassField.CriticalPair E allowed pointUpper weightUpper}
    (h_main : mainPair.HasLiftRank (RankOneIndex mainPair.z))
    (hq : q.HasEmptyRow (Fin (2 * mainPair.z - 20)))
    (ϑ : ClassField.TameChar E levelModulus) (chosen : I → FinPlace E)
    (h_allowed : allowed ⊆ Set.range chosen)
    (h_apart : IsConjApart (Sum.elim chosen (Subtype.val : ϑ.Q → FinPlace E)))
    (h_apart₀ : let u : ClassField.TameChar E levelModulus := .one
      IsConjApart (Sum.elim chosen (Subtype.val : u.Q → FinPlace E)))
    (h_chosen : ∀ i, mainPair.tamePart (chosen i) * ϑ.tamePart (chosen i) ≠ 1)
    (h_twistNontrivial : ∀ i : ϑ.Q, ϑ.tamePart i ≠ 1)
    (h_large : 45 < 2 * mainPair.z) {p : ℕ} [Fact p.Prime]
    (groupOrder den : ℕ) (vacuum : ℂ) :
    let u : ClassField.TameChar E levelModulus := .one
    let L := LevelPlaces.ofFamilyAndFinset chosen ϑ.Q h_apart
    let L₀ := LevelPlaces.ofFamilyAndFinset chosen u.Q h_apart₀
    let X := ClassField.CriticalPair.lValueData h_main ϑ L
      (ClassField.CriticalPair.mul_tamePart_eq_one_of_subset ϑ L h_allowed)
    let Y := ClassField.CriticalPair.lValueData hq.hasLiftRank u L₀
      (ClassField.CriticalPair.mul_tamePart_eq_one_of_subset u L₀ h_allowed)
    ∀ (_h_order : ∀ g, Nat.card (classAut stdRatPoints Y.descentPair.levelGroup g) ∣ groupOrder)
      (_h_lift : ∀ v : PadicPlace p, (den : ℂ) • (vacuum • Y.pairLift) ∈ LevelForm.IntegralForm v)
      (x₀ : Matrix (Fin 12) Unit (X.levelModulus 1 false).ResidueRing)
      (c : WeylIndex (RankOneIndex mainPair.z) X.descentPair.columnCount → ℤ),
      (∀ {R : Type} [Field R] [CharZero R] {g : NumberField.InfinitePlace E → GL (RankOneIndex mainPair.z) R},
        (∀ (τ : NumberField.InfinitePlace E) (a : Fin 12) (b : RankOneIndex mainPair.z),
          (g τ).val b (.inl (.inl a)) = if b = .inl (.inl a) then 1 else 0) →
        weylRep X.descentPair.columnCount X.descentPair.detExp g *ᵥ ((↑) ∘ c) = (↑) ∘ c) →
      ∀ h₂ h₃ : Gf E (Fin 4),
        let F (h₁ : Gf E (Fin (2 * mainPair.z - 20))) :=
          fourBlockPointForm X.descentPair Y.descentPair.incl
            (secondBlockBasisEmbedding mainPair.z) x₀ c h₁ h₂ h₃
        X.descentPair.IsTestForm p
          (groupOrder • stdClassSum Y.descentPair.levelGroup (fun h₁ ↦
            ((den : ℂ) * gramForm 1 ((den : ℂ) • (vacuum • Y.pairLift) h₁)) • F h₁)) := by
  classical
  intro u L L₀ X Y h_order h_lift x₀ c h_fix h₂ h₃ F
  -- At a twist place only the main twist contributes to the tame character.
  have h_twist_univ : (Finset.univ : Finset L₀.TwistIndex) = ∅ := by
    let _ : IsEmpty L₀.TwistIndex := ⟨nofun⟩
    exact Finset.univ_eq_empty
  have h_empty : Y.rowLength = 0 := funext fun τ ↦ by simp [Y, hq.1 τ]
  have h_not_allowed (i : X.TwistIndex) : X.twistPlace i ∉ allowed := by
    intro hi
    obtain ⟨j, hj⟩ := h_allowed hi
    have h_eq : Sum.elim chosen (Subtype.val : ϑ.Q → FinPlace E) (.inl j) =
        Sum.elim chosen (Subtype.val : ϑ.Q → FinPlace E) (.inr i) := hj
    exact Sum.inl_ne_inr (h_apart.injective h_eq)
  have h_twist (i : X.TwistIndex) : X.tamePart (X.twistPlace i) ≠ 1 := by
    let w : FinPlace E := Subtype.val (p := fun w ↦ w ∈ ϑ.Q) i
    have h_tame : mainPair.tamePart w = 1 := mainPair.tamePart_eq_one _ (h_not_allowed i)
    have h_eq : X.tamePart (X.twistPlace i) = mainPair.tamePart w * ϑ.tamePart w := rfl
    rw [h_eq, h_tame, one_mul]
    exact h_twistNontrivial i
  have h_inj (i : X.ChosenIndex) :
      (stackWithBasisColumns X.toLevelPlaces Y.descentPair.incl x₀ i).mulVec.Injective :=
    stackWithBasisColumns_injective X.toLevelPlaces Y.descentPair.incl x₀ i
  let e : Unit ↪ RankOneIndex mainPair.z := secondBlockBasisEmbedding mainPair.z
  -- `F` is integral: the point is `1` on the first block, so it fixes the integral vector `c`.
  have h_int (v : PadicPlace p) (h₁ : Gf E (Fin (2 * mainPair.z - 20))) :
      F h₁ ∈ LevelForm.IntegralForm v := by
    refine pointForm_mem_integralForm v ?_
    -- the coefficients are rational integers, and the point fixes them
    have h_cast : v.ιₚ ∘ Int.cast ∘ c = Int.cast ∘ c := funext fun i ↦ map_intCast v.ιₚ (c i)
    erw [weylGauge, h_cast, h_fix]
    · simp [pi_norm_le_iff_of_nonneg, norm_intCast_le_one]
    · simp [← map_inv, U.sum, Matrix.one_apply]
  refine ⟨?_, fun w hw hS y hy ↦ inner_eq_zero_symm.1 ?_⟩
  · intro v
    let _ : PadicPlace p := v
    simpa only [Nat.cast_one, one_pow, div_one] using flatPairLiftClassSum_mem
      (Y := Y) (vacuum • Y.pairLift) groupOrder den 1 h_empty
      (Nat.coprime_one_right p) h_order (h_lift v) (h_int v)
  -- Pair the sum with a `y` in the image of the idempotent that the Hecke polynomial and the
  -- descent kill.
  -- Expanding the class sum of `Y.pairLift` over `U(1)` gives periods that vanish.
  obtain ⟨⟨⟨y₀, h_good⟩, h_hecke⟩, h_theta⟩ := hy
  have h_period (g : Gf E Unit) :
      stdClassSum Y.descentPair.levelGroup (fun x ↦
        starRingEnd ℂ (gramForm 1 (evalForm x (Y.kernelForm g))) *
          innerSLFlip ℂ y (F x)) = 0 := by
    refine stdClassSum_period_eq_zero X.fitsParams_descentPair h_twist
        (fun i v hv ↦ ?_) h_theta
      h_hecke (by simpa using by omega) (.refl _) h_inj
      (.toSpanSingleton _ _ ((↑) ∘ c) ∘ₛₗ (gramForm (κ := Y.descentPair.columnCount)).flip 1)
      (fun g g' ζ hg ↦ ?_) (b := Y.descentPair.charV) (𝔪 := Y.levelModulus 2) ?_ (e' := e)
      (Ψ := fun T ↦ Y.descentPair.residueBlockDatum fun i ↦ T.map (Rows.levelResidueAt i))
        (g := (1, g))
      (h₁ := U.blockSumOne (1, U.blockSumOne (h₂, h₃))) (one_mem _) (fun x ↦ ?_) rfl fun k hk ↦ ?_
    · -- `y` is killed by the hyperplane sums, since a main pair is ramified at the chosen places
      exact hyperplaneSum_apply_eq_zero_of_rank_one h_chosen ⟨y₀, h_good⟩ i v hv
    · -- equivariance: `g` fixes `c`, and `g'` acts trivially in weight zero
      suffices h_triv : gramForm ζ 1 = gramForm (conjWeylRep Y.descentPair.columnCount 0 g' ζ) 1 by
        simp [conjWeylRep, X, h_fix, hg, Matrix.one_apply, h_triv]
      simp [conjWeylRep, weylRep, schur_eq_one, h_empty]
    · simp [places_levelModulus, X, Y, L, L₀, u, LevelPlaces.ofFamilyAndFinset]
    · -- in weight zero every coordinate of `kernelForm` is the same theta constant
      simp [kernelForm_of_rowLength_eq_zero, kernelVector, nablaBasis_eq_one, h_empty,
        gramForm_apply, ← apply_eq_evalForm, dot_mulVec_eq_sum_sum, ← mul_sum,
        ← sum_mul, DescentPair.charW]
      have h_block (a : Gf E (Fin 12 ⊕ Fin 4 ⊕ Fin 4)) :
          U.blockSumOne (a, x) = U.block (.refl _) (a, x) := rfl
      unfold F fourBlockPointForm
      rw [h_block]
      ring
    · -- an element of the level fixes the unit column at the chosen places, hence both data
      have h_col (i : Y.descentPair.ChosenIndex) :
          (stdLevel.reduceFamily Y.descentPair.placeAt k (.inl i)).1 * inclMatrix _
            Y.descentPair.incl =
            inclMatrix _ Y.descentPair.incl :=
        mem_stabilizer_col_iff.1 ((mem_levelOf.1 hk).2 (.inl i) ⟨⟩)
      refine ⟨?_, by simpa using block_mem_stdLevel _ 1 k, fun i ↦ ?_⟩
      · simp [Y, DescentPair.residueBlockDatum, ↓Matrix.map_mul, ↓reductionGL_map_modulusResidue,
          inv_mul_eq_iff_eq_mul_of_invertible, h_twist_univ, -Sum.elim_inl]
        intro T
        congr! 3
        exact h_col _
      · simp
        erw [map_stdLevel_block _ _ 1 k, fromBlocks_mul_fromRows]
        simpa +instances [stackWithBasisColumns, fromRows_ext_iff] using! h_col i
  -- Pull out the scalars and exchange the two class sums; the inner sums are the periods.
  simp [apply_eq_evalForm, LValueData.pairLift, map_classSum, mul_assoc,
    ← mul_classSum, classSum_comm (K' := levelOf _ ⊥), ← innerSLFlip_apply_apply]
  simp only [h_period]
  simp [classSum]

seal Finset.sum Finset.prod Finset.univ in
open MvPolynomial Ideal.Quotient Selmer Nat LevelPlaces Rows in
/-- Pair the monomial point form averaged against the three empty-row lifts with the
kernel of the main pair. The common chosen places give the four-block pairing, and
the three class sums turn its last three factors into normalized squared norms. -/
private theorem monomialPointClassSum_inner_of_common_chosenPlaces
    {E I : Type} [Field E] [CMType E] [WeilData E] [Fintype I]
    {allowed : Set (FinPlace E)} {pointUpper levelModulus : ℕ} {weightUpper : ℝ}
    {mainPair q₁ q₂ q₃ : ClassField.CriticalPair E allowed pointUpper weightUpper}
    (h_main : mainPair.HasLiftRank (RankOneIndex mainPair.z))
    (hq₁ : q₁.HasEmptyRow (Fin (2 * mainPair.z - 20)))
    (hq₂ : q₂.HasEmptyRow (Fin 4)) (hq₃ : q₃.HasEmptyRow (Fin 4))
    (ϑ : ClassField.TameChar E levelModulus) (chosen : I → FinPlace E)
    (h_allowed : allowed ⊆ Set.range chosen)
    (h_apart : IsConjApart (Sum.elim chosen (Subtype.val : ϑ.Q → FinPlace E)))
    (h_apart₀ : let u : ClassField.TameChar E levelModulus := .one
      IsConjApart (Sum.elim chosen (Subtype.val : u.Q → FinPlace E)))
    (groupOrder den₁ den₂ den₃ : ℕ) (vacuum : ℂ) :
    let u : ClassField.TameChar E levelModulus := .one
    let lift {n : Type} [Fintype n] (p : ClassField.CriticalPair E allowed pointUpper weightUpper)
        (H : p.HasLiftRank n) (ψ : ClassField.TameChar E levelModulus)
        (h_sep : IsConjApart (Sum.elim chosen (Subtype.val : ψ.Q → FinPlace E))) :=
      let places := LevelPlaces.ofFamilyAndFinset chosen ψ.Q h_sep
      ClassField.CriticalPair.lValueData H ψ places
        (ClassField.CriticalPair.mul_tamePart_eq_one_of_subset ψ places h_allowed)
    let X := lift mainPair h_main ϑ h_apart
    let Y₁ := lift q₁ hq₁.hasLiftRank u h_apart₀
    let Y₂ := lift q₂ hq₂.hasLiftRank ϑ h_apart
    let Y₃ := lift q₃ hq₃.hasLiftRank u h_apart₀
    ∀ (x₀ : Matrix (Fin 12) Unit (X.levelModulus 1 false).ResidueRing)
      (α : NumberField.InfinitePlace E × Fin 12 × Unit →₀ ℕ)
      (_hα : ∀ τ, ∑ i : Fin 12, α (τ, i, ()) = X.rowLength τ) {χ : AutChar E},
      χ * (Y₂.descentPair.charV * Y₃.descentPair.charV) * Y₁.descentPair.charV = X.descentPair.charV →
      ∀ g : Gf E Unit,
      let c := integralWeylCoefficients X (.trans .inl .inl) α
      let F := fourBlockPointForm X.descentPair Y₁.descentPair.incl
        (secondBlockBasisEmbedding mainPair.z) x₀ c
      let φ₁ := vacuum ^ (2 * mainPair.z - 20) • Y₁.pairLift
      let φ₂ := vacuum ^ 4 • Y₂.pairLift
      let φ₃ := vacuum ^ 4 • Y₃.pairLift
      let weighted {m : ℕ} (Y : LValueData E (Fin m)) (form : Y.descentPair.FormV)
          (den modulusNorm : ℕ) (f : Gf E (Fin m) → X.descentPair.FormV) :=
        groupOrder • stdClassSum Y.descentPair.levelGroup (fun h ↦
          (den / modulusNorm ^ (m - 1) * gramForm 1 ((den : ℂ) • form h)) • f h)
      let part {m : ℕ} (Y : LValueData E (Fin m)) (form : Y.descentPair.FormV)
          (den modulusNorm : ℕ) : ℂ :=
        ((groupOrder * den ^ 2 : ℕ) : ℂ) * ((‖form‖ : ℂ) ^ 2 / modulusNorm ^ (m - 1))
      let scale {m : ℕ} (Y : LValueData E (Fin m)) : ℂ := stdClassSum Y.chosenLevel 1 * vacuum ^ m
      let B :=
        (∏ τ, (X.rowLength τ)! : ℕ) / α.prod (fun _ k ↦ (k ! : ℂ)) *
          modKernel (stdSpace E Unit) (stdSpace E (Fin 12)) 1 χ (X.levelModulus 1 false)
            (Pi.single x₀ 1) (monomial α 1) (1, g) (1, 1)
      let Ξ := weighted Y₂ φ₂ den₂ ϑ.normQ (fun h₂ ↦
        weighted Y₃ φ₃ den₃ u.normQ (fun h₃ ↦ weighted Y₁ φ₁ den₁ u.normQ (fun h₁ ↦ F h₁ h₂ h₃)))
      ((scale Y₂ * (scale Y₃ * scale Y₁)) • innerSLFlip ℂ (X.kernelForm g)) Ξ =
        B * part Y₂ φ₂ den₂ ϑ.normQ * part Y₃ φ₃ den₃ u.normQ * part Y₁ φ₁ den₁ u.normQ := by
  intro u lift X Y₁ Y₂ Y₃ x₀ α hα χ h_char g c F φ₁ φ₂ φ₃ weighted part scale B Ξ
  have h_pol := (integralWeylCoefficients_spec X (.trans .inl .inl) hα).1
  exact smul_apply_three_pairLiftClassSums Y₁ Y₂ Y₃ φ₁ φ₂ φ₃
    groupOrder den₁ den₂ den₃ u.normQ ϑ.normQ u.normQ vacuum rfl rfl rfl g
    F (innerSLFlip ℂ (X.kernelForm g)) B (by
      intro h₁ h₂ h₃ i₁ i₂ i₃
      simpa only [B, F, fourBlockPointForm, mul_assoc] using!
        ThetaLift.inner_pointForm_kernelForm_of_common_chosenPlaces h_main hq₁ hq₂ hq₃
          ϑ chosen h_allowed h_apart h_apart₀
          (α := α) (χ := χ) x₀ c h_pol h_char g h₁ h₂ h₃ i₁ i₂ i₃)

end ThetaLift

end
