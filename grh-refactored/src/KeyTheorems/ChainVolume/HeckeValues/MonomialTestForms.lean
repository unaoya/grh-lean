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
public import KeyTheorems.Exchange.DefiniteSpace.DeterminantKernels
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

public import KeyTheorems.ChainVolume.HeckeValues.FourBlockPointPairings
import all KeyTheorems.ChainVolume.HeckeValues.FlatLiftClassSums
import all KeyTheorems.ChainVolume.HeckeValues.FourBlockPointPairings

/-! # Monomial test forms at a common chosen level -/

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil ThetaLift Weil

@[expose] public section


open Exchange

open Exchange

open ThetaLift.Rows

open ThetaLift.Rows

/-- The stabilizer `classAut stdRatPoints K g` is trivial when the reduction at the
selected subfamily is trivial and its common residue cardinality exceeds the squared rank bound. -/
theorem _root_.AutomorphicForm.classAut_eq_bot_along_restricted_level_family
    {E n I J : Type} [Field E] [CMType E] [Nontrivial (NumberField.InfinitePlace E)]
    [Fintype n] [DecidableEq n] [Fintype I] [Fintype J]
    (w : I → FinPlace E) (e : J → I) (h_inj : Function.Injective (w ∘ e))
    (h_card : Fintype.card J = Core.numInfPlaces E) {p : ℕ} (h_q : ∀ i, (w (e i)).q = p)
    {K : Subgroup (Gf E n)} (h_level : K ≤ levelOf w ⊥)
    (h_rank : (2 * Fintype.card n) ^ 2 < p) (g : Gf E n) :
    classAut stdRatPoints K g = ⊥ := by
  refine AutomorphicForm.classAut_eq_bot_of_sq_lt_common_residueCard h_inj h_card h_q h_rank ?_ g
  intro u hu
  obtain ⟨h_int, h_red⟩ := mem_levelOf.1 (h_level hu)
  exact mem_levelOf.2 ⟨h_int, Subgroup.mem_bot.2
    (funext fun i ↦ congrFun (Subgroup.mem_bot.1 h_red) (e i))⟩

open Exchange

open PoincareMap

noncomputable section

open Matrix Fintype Real Finset IsUltrametricDist Rows ThetaLift.LValueData Submodule AutChar

namespace ClassField.CriticalPair

open NumberField in
/-- For an empty row, the derivative normalization drops out of the integral lift.
The remaining scale is the vacuum scale raised to the rank of the lift. -/
private theorem liftDenominator_smul_flatPairLiftAtLevel_mem_integralForm
    {P : Parameters} {s m levelModulus pointUpper : ℕ} {weightUpper : ℝ}
    {allowed : Set (FinPlace (P.E s))}
    {pair : ClassField.CriticalPair (P.E s) allowed pointUpper weightUpper}
    (H : pair.HasEmptyRow (Fin m)) (ϑ : ClassField.TameChar (P.E s) levelModulus)
    (places : LevelPlaces (P.E s))
    (h_unram : ∀ w ∉ places.places, pair.tamePart w * ϑ.tamePart w = 1)
    (scaleGenerator : 𝓞 P.K) (M : ℕ) (hM : M ≠ 0)
    (h_mod : ((ϑ.normQ * M : ℕ) : 𝓞 (P.E s)) ∈ (places.levelModulus 1).ideal)
    {p : ℕ} [Fact p.Prime] (v : PadicPlace p) (hp : p.Coprime ϑ.normQ)
    (h_source : ∀ g : Gf (P.E s) Unit,
      classAut stdRatPoints (ClassField.CriticalPair.lValueData H.hasLiftRank ϑ places h_unram).chosenLevel g = ⊥) :
    (pair.liftDenominator M (Core.numInfPlaces (P.E s)) P.d : ℂ) •
      ((P.vacuumScale s ^ m) • (ClassField.CriticalPair.lValueData H.hasLiftRank ϑ places h_unram).pairLift) ∈
        LevelPlaces.LevelForm.IntegralForm v := by
  let _ : PadicPlace p := v
  have h_flat : pair.rowLengthSum = 0 := by
    simp [ClassField.CriticalPair.rowLengthSum, H.1]
  have h_int := ClassField.CriticalPair.liftDenominator_smul_normalizedPairLiftAtLevel_mem_integralForm
    H.hasLiftRank ϑ places h_unram (scaleGenerator : ℂ) M hM h_mod v hp
    (norm_padic_star_le_one_of_isIntegral (a := (scaleGenerator : ℂ)) scaleGenerator.prop.algebraMap) h_source
  simpa only [ClassField.CriticalPair.normalizedPairLiftAtLevel_eq_scale_smul, h_flat,
    Fintype.card_fin, pow_zero, mul_one] using h_int

end ClassField.CriticalPair

namespace ThetaLift

seal Finset.sum Finset.prod Finset.univ in
open MvPolynomial Ideal Ideal.Quotient Selmer Nat LevelPlaces Rows NumberField in
/-- The monomial point form weighted by the three empty-row lifts is an integral test
form. A subfamily of chosen places gives the rank bound for the class stabilizers,
and the level divisibility and integral normalization give the weights at each prime. -/
private theorem monomialPointClassSum_isTestForm_of_common_chosenPlaces
    {P : Parameters} {s : ℕ} {I J : Type} [Fintype I] [Fintype J]
    [Nontrivial (NumberField.InfinitePlace (P.E s))]
    {allowed : Set (FinPlace (P.E s))} {pointUpper levelModulus : ℕ} {weightUpper : ℝ}
    {mainPair q₁ q₂ q₃ : ClassField.CriticalPair (P.E s) allowed pointUpper weightUpper}
    (h_main : mainPair.HasLiftRank (RankOneIndex mainPair.z))
    (hq₁ : q₁.HasEmptyRow (Fin (2 * mainPair.z - 20)))
    (hq₂ : q₂.HasEmptyRow (Fin 4)) (hq₃ : q₃.HasEmptyRow (Fin 4))
    (ϑ : ClassField.TameChar (P.E s) levelModulus) (chosen : I → FinPlace (P.E s))
    (h_allowed : allowed ⊆ Set.range chosen)
    (h_apart : IsConjApart (Sum.elim chosen (Subtype.val : ϑ.Q → FinPlace (P.E s))))
    (h_apart₀ : let u : ClassField.TameChar (P.E s) levelModulus := .one
      IsConjApart (Sum.elim chosen (Subtype.val : u.Q → FinPlace (P.E s))))
    (h_chosen : ∀ i, mainPair.tamePart (chosen i) * ϑ.tamePart (chosen i) ≠ 1)
    (h_twistNontrivial : ∀ i : ϑ.Q, ϑ.tamePart i ≠ 1)
    (h_large : 45 < 2 * mainPair.z) (subfamily : J → I)
    (h_inj : Function.Injective (chosen ∘ subfamily))
    (h_card : Fintype.card J = Core.numInfPlaces (P.E s)) {residueCard rank ambientRank : ℕ}
    (h_q : ∀ i, (chosen (subfamily i)).q = residueCard)
    (h_size : (2 * rank) ^ 2 < residueCard) (h_ambient : rank ≤ ambientRank)
    (h_last : 2 * mainPair.z - 20 ≤ rank) (h_four : 4 ≤ rank)
    (scaleGenerator : 𝓞 P.K) (M : ℕ) (hM : M ≠ 0)
    (h_M_mem : (↑M : 𝓞 (P.E s)) ∈ ∏ i, (chosen i).asIdeal)
    {p : ℕ} [Fact p.Prime] [PadicPlace p] (hp : p.Coprime ϑ.normQ) :
    let u : ClassField.TameChar (P.E s) levelModulus := .one
    let lift {n : Type} [Fintype n]
        (pair : ClassField.CriticalPair (P.E s) allowed pointUpper weightUpper)
        (H : pair.HasLiftRank n) (ψ : ClassField.TameChar (P.E s) levelModulus)
        (h_sep : IsConjApart (Sum.elim chosen (Subtype.val : ψ.Q → FinPlace (P.E s)))) :=
      let places := LevelPlaces.ofFamilyAndFinset chosen ψ.Q h_sep
      ClassField.CriticalPair.lValueData H ψ places
        (ClassField.CriticalPair.mul_tamePart_eq_one_of_subset ψ places h_allowed)
    let X := lift mainPair h_main ϑ h_apart
    let Y₁ := lift q₁ hq₁.hasLiftRank u h_apart₀
    let Y₂ := lift q₂ hq₂.hasLiftRank ϑ h_apart
    let Y₃ := lift q₃ hq₃.hasLiftRank u h_apart₀
    let groupOrder := NumberFields.residueLinearGroupOrder chosen ambientRank
    let den₁ := q₁.liftDenominator M (Core.numInfPlaces (P.E s)) P.d
    let den₂ := q₂.liftDenominator M (Core.numInfPlaces (P.E s)) P.d
    let den₃ := q₃.liftDenominator M (Core.numInfPlaces (P.E s)) P.d
    let φ₁ := P.vacuumScale s ^ (2 * mainPair.z - 20) • Y₁.pairLift
    let φ₂ := P.vacuumScale s ^ 4 • Y₂.pairLift
    let φ₃ := P.vacuumScale s ^ 4 • Y₃.pairLift
    ∀ (x₀ : Matrix (Fin 12) Unit (X.levelModulus 1 false).ResidueRing)
      (α : NumberField.InfinitePlace (P.E s) × Fin 12 × Unit →₀ ℕ)
      (_hα : ∀ τ, ∑ i : Fin 12, α (τ, i, ()) = X.rowLength τ),
      let c := integralWeylCoefficients X (.trans .inl .inl) α
      let F := fourBlockPointForm X.descentPair Y₁.descentPair.incl
        (secondBlockBasisEmbedding mainPair.z) x₀ c
      let weighted {m : ℕ} (Y : LValueData (P.E s) (Fin m)) (form : Y.descentPair.FormV)
          (den modulusNorm : ℕ) (f : Gf (P.E s) (Fin m) → X.descentPair.FormV) :=
        groupOrder • stdClassSum Y.descentPair.levelGroup (fun h ↦
          (den / modulusNorm ^ (m - 1) * gramForm 1 ((den : ℂ) • form h)) • f h)
      X.descentPair.IsTestForm p
        (weighted Y₂ φ₂ den₂ ϑ.normQ (fun h₂ ↦
          weighted Y₃ φ₃ den₃ u.normQ (fun h₃ ↦ weighted Y₁ φ₁ den₁ u.normQ (fun h₁ ↦ F h₁ h₂ h₃)))) := by
  classical
  intro u lift X Y₁ Y₂ Y₃ groupOrder den₁ den₂ den₃ φ₁ φ₂ φ₃ x₀ α hα c F weighted
  obtain ⟨_, h_fix⟩ := integralWeylCoefficients_spec X (.trans .inl .inl) hα
  have h_unit : u.normQ = 1 := by simp [u, ClassField.TameChar.normQ]
  have hp₀ : p.Coprime u.normQ := h_unit.symm ▸ Nat.coprime_one_right p
  -- Trivial stabilizers on the subfamily give a common denominator for the class weights.
  have h_free {n : Type} [Fintype n] [DecidableEq n] (hn : Fintype.card n ≤ rank)
      (g : Gf (P.E s) n) :
      classAut stdRatPoints (levelOf (n := n) chosen ⊥) g = ⊥ := by
    exact AutomorphicForm.classAut_eq_bot_along_restricted_level_family
      chosen subfamily h_inj h_card h_q le_rfl
      ((by gcongr : (2 * Fintype.card n) ^ 2 ≤ (2 * rank) ^ 2).trans_lt h_size) g
  have h_order {n : Type} [Fintype n] [DecidableEq n] (hn : Fintype.card n ≤ rank)
      {K : Subgroup (Gf (P.E s) n)} (hK : K ≤ stdLevel (P.E s) n) (g : Gf (P.E s) n) :
      Nat.card (classAut stdRatPoints K g) ∣ groupOrder :=
    (AutomorphicForm.card_classAut_dvd_card_reduceFamily_of_free chosen hK g (h_free hn g)).trans
      (NumberFields.card_GL_dvd_residueLinearGroupOrder chosen (hn.trans h_ambient))
  have h_unit_rank : Fintype.card Unit ≤ rank := by
    rw [Fintype.card_unit]
    omega
  have h_source (g : Gf (P.E s) Unit) : classAut stdRatPoints (levelOf (n := Unit) chosen ⊥) g = ⊥ :=
    h_free h_unit_rank g
  -- The level ideal contains the twist norm times the chosen-place factor.
  have h_mod (ψ : ClassField.TameChar (P.E s) levelModulus)
      (h_sep : IsConjApart (Sum.elim chosen (Subtype.val : ψ.Q → FinPlace (P.E s)))) :
      ((ψ.normQ * M : ℕ) : 𝓞 (P.E s)) ∈ ((LevelPlaces.ofFamilyAndFinset chosen ψ.Q h_sep).levelModulus 1).ideal := by
    simp only [ClassField.TameChar.normQ, ClassField.TameChar.normQ_eq_prod_places, Nat.cast_mul, Nat.cast_prod]
    exact Ideal.mul_mem_mul_rev (by simpa only [pow_one] using! h_M_mem)
      (prod_mem_prod fun w _ ↦ absNorm_mem w.1.1)
  have h_lift {m : ℕ} {pair : ClassField.CriticalPair (P.E s) allowed pointUpper weightUpper}
      (H : pair.HasEmptyRow (Fin m)) (ψ : ClassField.TameChar (P.E s) levelModulus)
      (h_sep : IsConjApart (Sum.elim chosen (Subtype.val : ψ.Q → FinPlace (P.E s))))
      (hprime : p.Coprime ψ.normQ) (v : PadicPlace p) :
      (pair.liftDenominator M (Core.numInfPlaces (P.E s)) P.d : ℂ) •
        ((P.vacuumScale s ^ m) • (lift pair H.hasLiftRank ψ h_sep).pairLift) ∈
        LevelPlaces.LevelForm.IntegralForm v :=
    ClassField.CriticalPair.liftDenominator_smul_flatPairLiftAtLevel_mem_integralForm
      H ψ (LevelPlaces.ofFamilyAndFinset chosen ψ.Q h_sep) _ scaleGenerator M hM (h_mod ψ h_sep) v hprime h_source
  have h_last_rank : Fintype.card (Fin (2 * mainPair.z - 20)) ≤ rank := by simpa using h_last
  have h_four_rank : Fintype.card (Fin 4) ≤ rank := by simpa using h_four
  -- Apply the class-sum test-form criterion in the order of the three auxiliary blocks.
  refine flatPairLiftClassSum_isTestForm φ₂ groupOrder den₂ ϑ.normQ
    (funext fun τ ↦ by simp [Y₂, lift, hq₂.1 τ]) hp
    (h_order h_four_rank levelOf_le_stdLevel) (h_lift hq₂ ϑ h_apart hp) fun h₂ ↦ ?_
  refine flatPairLiftClassSum_isTestForm φ₃ groupOrder den₃ u.normQ
    (funext fun τ ↦ by simp [Y₃, lift, hq₃.1 τ]) hp₀
    (h_order h_four_rank levelOf_le_stdLevel) (h_lift hq₃ u h_apart₀ hp₀) fun h₃ ↦ ?_
  simp only [weighted, h_unit, Nat.cast_one, one_pow, div_one]
  exact ThetaLift.isTestForm_flatPairLiftClassSum_pointForm h_main hq₁ ϑ chosen
    h_allowed h_apart h_apart₀ h_chosen h_twistNontrivial
    h_large (p := p) groupOrder den₁ (P.vacuumScale s ^ (2 * mainPair.z - 20))
    (h_order h_last_rank levelOf_le_stdLevel) (h_lift hq₁ u h_apart₀ hp₀) x₀ c h_fix h₂ h₃

seal Finset.sum Finset.prod Finset.univ in
open MvPolynomial Ideal Ideal.Quotient Selmer Nat LevelPlaces Rows NumberField in
/-- The monomial point form weighted by the three empty-row lifts is a test form,
and its kernel pairing is the product of the monomial kernel and the three integral
algebraic parts. The same class sum supplies both conclusions. -/
private theorem exists_monomialTestForm_of_common_chosenPlaces
    {P : Parameters} {s : ℕ} {I J : Type} [Fintype I] [Fintype J]
    [Nontrivial (NumberField.InfinitePlace (P.E s))]
    {allowed : Set (FinPlace (P.E s))} {pointUpper levelModulus : ℕ} {weightUpper : ℝ}
    {mainPair q₁ q₂ q₃ : ClassField.CriticalPair (P.E s) allowed pointUpper weightUpper}
    (h_main : mainPair.HasLiftRank (RankOneIndex mainPair.z))
    (hq₁ : q₁.HasEmptyRow (Fin (2 * mainPair.z - 20)))
    (hq₂ : q₂.HasEmptyRow (Fin 4)) (hq₃ : q₃.HasEmptyRow (Fin 4))
    (ϑ : ClassField.TameChar (P.E s) levelModulus) (chosen : I → FinPlace (P.E s))
    (h_allowed : allowed ⊆ Set.range chosen)
    (h_apart : IsConjApart (Sum.elim chosen (Subtype.val : ϑ.Q → FinPlace (P.E s))))
    (h_apart₀ : let u : ClassField.TameChar (P.E s) levelModulus := .one
      IsConjApart (Sum.elim chosen (Subtype.val : u.Q → FinPlace (P.E s))))
    (h_chosen : ∀ i, mainPair.tamePart (chosen i) * ϑ.tamePart (chosen i) ≠ 1)
    (h_twistNontrivial : ∀ i : ϑ.Q, ϑ.tamePart i ≠ 1)
    (h_large : 45 < 2 * mainPair.z) (subfamily : J → I)
    (h_inj : Function.Injective (chosen ∘ subfamily))
    (h_card : Fintype.card J = Core.numInfPlaces (P.E s)) {residueCard rank ambientRank : ℕ}
    (h_q : ∀ i, (chosen (subfamily i)).q = residueCard)
    (h_size : (2 * rank) ^ 2 < residueCard) (h_ambient : rank ≤ ambientRank)
    (h_last : 2 * mainPair.z - 20 ≤ rank) (h_four : 4 ≤ rank)
    (scaleGenerator : 𝓞 P.K) (M : ℕ) (hM : M ≠ 0)
    (h_M_mem : (↑M : 𝓞 (P.E s)) ∈ ∏ i, (chosen i).asIdeal)
    {p : ℕ} [Fact p.Prime] [PadicPlace p] (hp : p.Coprime ϑ.normQ) :
    let u : ClassField.TameChar (P.E s) levelModulus := .one
    let lift {n : Type} [Fintype n]
        (pair : ClassField.CriticalPair (P.E s) allowed pointUpper weightUpper)
        (H : pair.HasLiftRank n) (ψ : ClassField.TameChar (P.E s) levelModulus)
        (h_sep : IsConjApart (Sum.elim chosen (Subtype.val : ψ.Q → FinPlace (P.E s)))) :=
      let places := LevelPlaces.ofFamilyAndFinset chosen ψ.Q h_sep
      ClassField.CriticalPair.lValueData H ψ places
        (ClassField.CriticalPair.mul_tamePart_eq_one_of_subset ψ places h_allowed)
    let X := lift mainPair h_main ϑ h_apart
    let Y₁ := lift q₁ hq₁.hasLiftRank u h_apart₀
    let Y₂ := lift q₂ hq₂.hasLiftRank ϑ h_apart
    let Y₃ := lift q₃ hq₃.hasLiftRank u h_apart₀
    let groupOrder := NumberFields.residueLinearGroupOrder chosen ambientRank
    let part {n : Type} [Fintype n] [DecidableEq n]
        (pair : ClassField.CriticalPair (P.E s) allowed pointUpper weightUpper)
        (H : pair.HasLiftRank n) (ψ : ClassField.TameChar (P.E s) levelModulus)
        (h_sep : IsConjApart (Sum.elim chosen (Subtype.val : ψ.Q → FinPlace (P.E s)))) :=
      let Y := lift pair H ψ h_sep
      pair.integralAlgebraicPartAtLevel H ψ Y.toLevelPlaces Y.unramified
        (scaleGenerator : ℂ) M (Core.numInfPlaces (P.E s)) groupOrder
    ∀ (x₀ : Matrix (Fin 12) Unit (X.levelModulus 1 false).ResidueRing)
      (α : NumberField.InfinitePlace (P.E s) × Fin 12 × Unit →₀ ℕ)
      (_hα : ∀ τ, ∑ i : Fin 12, α (τ, i, ()) = X.rowLength τ) (χ : AutChar (P.E s)),
      χ * (Y₂.descentPair.charV * Y₃.descentPair.charV) * Y₁.descentPair.charV = X.descentPair.charV →
      ∃ Ξ : X.descentPair.FormV, X.descentPair.IsTestForm p Ξ ∧ ∀ g : Gf (P.E s) Unit,
        inner ℂ Ξ (X.kernelForm g) *
            (stdClassSum X.chosenLevel 1 ^ 3 * P.vacuumScale s ^ (2 * mainPair.z - 20 + 8)) =
          (∏ τ, (X.rowLength τ)! : ℕ) / α.prod (fun _ k ↦ (k ! : ℂ)) *
            part q₁ hq₁.hasLiftRank u h_apart₀ * part q₃ hq₃.hasLiftRank u h_apart₀ *
            part q₂ hq₂.hasLiftRank ϑ h_apart *
            modKernel (stdSpace (P.E s) Unit) (stdSpace (P.E s) (Fin 12)) 1 χ (X.levelModulus 1 false)
              (Pi.single x₀ 1) (monomial α 1) (1, g) (1, 1) := by
  classical
  intro u lift X Y₁ Y₂ Y₃ groupOrder part x₀ α hα χ h_char
  let den₁ := q₁.liftDenominator M (Core.numInfPlaces (P.E s)) P.d
  let den₂ := q₂.liftDenominator M (Core.numInfPlaces (P.E s)) P.d
  let den₃ := q₃.liftDenominator M (Core.numInfPlaces (P.E s)) P.d
  have h_test := ThetaLift.monomialPointClassSum_isTestForm_of_common_chosenPlaces
    h_main hq₁ hq₂ hq₃ ϑ chosen h_allowed h_apart h_apart₀ h_chosen h_twistNontrivial h_large
    subfamily h_inj h_card h_q h_size h_ambient h_last h_four scaleGenerator M hM h_M_mem hp x₀ α hα
  dsimp only at h_test
  refine ⟨_, h_test, fun g ↦ ?_⟩
  have h_pair := ThetaLift.monomialPointClassSum_inner_of_common_chosenPlaces
    h_main hq₁ hq₂ hq₃ ϑ chosen h_allowed h_apart h_apart₀
    groupOrder den₁ den₂ den₃ (P.vacuumScale s) x₀ α hα (χ := χ) h_char g
  dsimp only at h_pair
  have h_flat₁ : q₁.rowLengthSum = 0 := by simp [ClassField.CriticalPair.rowLengthSum, hq₁.1]
  have h_flat₂ : q₂.rowLengthSum = 0 := by simp [ClassField.CriticalPair.rowLengthSum, hq₂.1]
  have h_flat₃ : q₃.rowLengthSum = 0 := by simp [ClassField.CriticalPair.rowLengthSum, hq₃.1]
  convert h_pair using 1
  · simp [X, lift, groupOrder, den₁, den₂, den₃,
      _root_.smul_apply, innerSLFlip_apply_apply, pow_add, -classSum_mul]
    ring!
  · simp only [part, ClassField.CriticalPair.integralAlgebraicPartAtLevel,
      ClassField.CriticalPair.algPartAtLevel_eq_norm_sq_div,
      ClassField.CriticalPair.normalizedPairLiftAtLevel_eq_scale_smul,
      h_flat₁, h_flat₂, h_flat₃, Fintype.card_fin, pow_zero, mul_one]
    ring!

end ThetaLift

end
