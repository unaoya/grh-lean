module

public import MainProof.LowerBound.NormalizedChainVolume.ComparisonResidueCardinality
public import MainProof.Data.RegularTwistBounds
public import MainProof.LowerBound.NormalizedChainVolume.TestFormPairings
public import MainProof.Data.CharacterLiftNorm
public import MainProof.Data.ChosenPlaces
public import MainProof.Data.CriticalPairs
public import MainProof.Data.Defs
public import MainProof.Data.NearPairs
public import MainProof.Data.Sizes.LiftIndices

/-!
# Bounds for the main-pair test coefficient at the vacuum point

The coefficient is nonzero. Its conjugates and the finite-place test forms
give the bounds used by the normalized volume reciprocal.
-/

open AutomorphicForm ClassField CyclotomicTower NumberFields ProductFormula Real ThetaLift Weil

@[expose] public section

namespace AdmissibleData

variable {P : Parameters} {D : AdmissibleData P}

open ThetaLift UnitaryGroups NumberField ComplexConjugate Matrix Function DescentPair Rows
  LinearMap Space _root_.Exchange GoodTwists.Selmer _root_.Selmer in
open scoped ComplexOrder NumberFields.HasFiniteType in
/-- The coefficient at the given vacuum point is nonzero and has the standard
archimedean and finite test-form bounds for a main pair. -/
lemma mainPairTestCoefficient_bounds {j : D.LiftIndex} {mainPair q₂ : D.CriticalPair}
    (hMain : mainPair.IsMainPair j) (hq₂ : q₂.HasEmptyRow (Fin 4))
    (y₀ : Fin 12 × Unit → 𝔸f D.E)
    (hy₀ : P.intVacuum (ThetaFunction.V₁₂ P D.towerExp) (finVec y₀) ≠ 0) :
    mainPairTestCoefficient hMain hq₂ y₀ ≠ 0 ∧
      (∀ σ : ℂ ≃+* ℂ, ‖σ (mainPairTestCoefficient hMain hq₂ y₀)‖ ≤
        exp (D.f * D.m / D.k * D.b + 3 * D.x ^ 34)) ∧
      ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p]
        (ϑ : ClassField.Twist D.E (D.M * D.N)), p.Coprime ϑ.normQ →
        ∃ Ξ : (mainPair.lValueData hMain.hasLiftRank ϑ.toTameChar).descentPair.FormV,
          (mainPair.lValueData hMain.hasLiftRank ϑ.toTameChar).descentPair.IsTestForm p Ξ ∧
          ‖ιₚ (mainPairTestCoefficient hMain hq₂ y₀ * q₂.ratio ϑ.toTameChar)‖ *
            (p : ℝ) ^ (-(ThetaFunction.localPrimeSumTotal P.d p
              (fun e ↦ D.placeOfInt (-p ^ e)) D.weight)) ≤
            ‖ιₚ (inner ℂ Ξ (D.regularMainPairLift ϑ.toTameChar j ⟨mainPair, hMain⟩))‖ := by
  let chosen := FinPlace.ofAbovePrimeDividing D.piM D.levelPrime
  let firstPrimePlace (w : D.ChosenPlace 0) : (i : Fin 2) × D.ChosenPlace i := ⟨0, w⟩
  have h_family := chosenPlaces_isCommonResidueCardSubfamily (D := D) 0
  let h_last := mainPairLastBlockRank_le_t hMain
  obtain ⟨h_nonzero, h_arch, h_local⟩ := ThetaLift.mainPairTestCoefficientAtLevel_spec
    (P := P) (s := D.towerExp) (M := D.M) (k := D.k) (h := D.lossFactorCount)
    (R := ⌈6 * D.f * D.b⌉₊) (levelModulus := D.M * D.N)
    hMain.hasLiftRank hq₂ D.t_le_four_mul_b h_last chosen D.range_chosenPlace
    (fun χ ↦ (D.levelPlaces χ).apart) (mainPair_tamePart_ne_one_at_chosenPlace hMain)
    (fortyFive_lt_two_mul_mainPair_z hMain)
    firstPrimePlace h_family.injective h_family.card_eq
    (residueCard := D.levelPrime 0) (rank := 2 * D.n D.m) (ambientRank := D.r * D.t)
    h_family.residueCard_eq D.sq_four_mul_finalRank_lt_levelPrime_zero
    D.two_mul_finalRank_le_rowCount_mul_t (h_last.trans D.t_le_two_mul_finalRank)
    D.piMBar D.isSharpnessLevel_piMBar D.range_chosenPlace D.intValuation_piM D.weight
    D.mainPairTestLevelFrame_le (mainPairTestTripleDegree_le hMain)
    (mainPairTestHasSharpnessCouplings hMain) y₀ hy₀
  exact ⟨h_nonzero, fun σ ↦ (h_arch σ).trans (mainPairTestConjugateBounds_le_exp hMain), h_local⟩

/-- The main-pair test coefficient at a nonvanishing vacuum point is nonzero. -/
lemma mainPairTestCoefficient_ne_zero {j : D.LiftIndex} {mainPair q₂ : D.CriticalPair}
    (hMain : mainPair.IsMainPair j) (hq₂ : q₂.HasEmptyRow (Fin 4))
    (y₀ : Fin 12 × Unit → 𝔸f D.E)
    (hy₀ : P.intVacuum (ThetaFunction.V₁₂ P D.towerExp) (finVec y₀) ≠ 0) :
    mainPairTestCoefficient hMain hq₂ y₀ ≠ 0 :=
  (mainPairTestCoefficient_bounds hMain hq₂ y₀ hy₀).1

/-- The conjugate norm of the main-pair test coefficient is bounded by the standard budget. -/
lemma norm_mainPairTestCoefficient_conjugate_le {j : D.LiftIndex} {mainPair q₂ : D.CriticalPair}
    (hMain : mainPair.IsMainPair j) (hq₂ : q₂.HasEmptyRow (Fin 4))
    (y₀ : Fin 12 × Unit → 𝔸f D.E)
    (hy₀ : P.intVacuum (ThetaFunction.V₁₂ P D.towerExp) (finVec y₀) ≠ 0)
    (σ : ℂ ≃+* ℂ) : ‖σ (mainPairTestCoefficient hMain hq₂ y₀)‖ ≤
      exp (D.f * D.m / D.k * D.b + 3 * D.x ^ 34) :=
  (mainPairTestCoefficient_bounds hMain hq₂ y₀ hy₀).2.1 σ

open scoped ComplexOrder NumberFields.HasFiniteType in
/-- At a prime coprime to the twist norm, a test form gives the finite-place bound. -/
lemma exists_mainPairTestForm_at_prime {j : D.LiftIndex} {mainPair q₂ : D.CriticalPair}
    (hMain : mainPair.IsMainPair j) (hq₂ : q₂.HasEmptyRow (Fin 4))
    (y₀ : Fin 12 × Unit → 𝔸f D.E)
    (hy₀ : P.intVacuum (ThetaFunction.V₁₂ P D.towerExp) (finVec y₀) ≠ 0)
    (p : ℕ) [Fact p.Prime] [PadicPlace p]
    (ϑ : ClassField.Twist D.E (D.M * D.N)) (hp : p.Coprime ϑ.normQ) :
    ∃ Ξ : (mainPair.lValueData hMain.hasLiftRank ϑ.toTameChar).descentPair.FormV,
      (mainPair.lValueData hMain.hasLiftRank ϑ.toTameChar).descentPair.IsTestForm p Ξ ∧
      ‖ιₚ (mainPairTestCoefficient hMain hq₂ y₀ * q₂.ratio ϑ.toTameChar)‖ *
        (p : ℝ) ^ (-(ThetaFunction.localPrimeSumTotal P.d p
          (fun e ↦ D.placeOfInt (-p ^ e)) D.weight)) ≤
        ‖ιₚ (inner ℂ Ξ (D.regularMainPairLift ϑ.toTameChar j ⟨mainPair, hMain⟩))‖ :=
  (mainPairTestCoefficient_bounds hMain hq₂ y₀ hy₀).2.2 p ϑ hp

end AdmissibleData
