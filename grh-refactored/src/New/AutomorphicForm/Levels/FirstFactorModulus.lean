module

public import New.NumberTheory.Levels.LevelM.ChosenPlaceIdeal
public import New.NumberTheory.Twists.TwistConductorPlaces
public import New.NumberTheory.Levels.LevelM.ChosenIdeles
public import New.YoungDiagram.Grids.TargetParameter
public import New.AutomorphicForm.Levels.TwistLevels
public import New.AutomorphicForm.Spaces.GradedLiftSpaces
public import AutomorphicTheory.ThetaLift.Weil.Seesaw
public import New.YoungDiagram.Indices.RowIndices
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelN.Residues
public import New.YoungDiagram.Indices.LiftRanks
public import New.AutomorphicForm.Levels.SourceLevel
public import New.AutomorphicForm.Levels.SourceForms
public import GaloisRepresentations.Selmer.GaloisRep.LocalGlobal.HeckeBaseChange
public import AutomorphicTheory.Weil.TameAndSplittingCharacters.TameModulus
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelN.ScalarFinAtPlace
public import Representations.SchurModule.GLn.Branching.IntegralMap
public import AutomorphicTheory.Weil.DualPair.LevelModulus
public import New.AutomorphicForm.Levels.ChosenLevel
public import New.NumberTheory.Levels.LevelM.ChosenResidueGroupOrders
public import New.Setting.Sizes.ResidueCharacterOrder
public import New.NumberTheory.Levels.LevelN.SplitPrimeValuations
public import Foundations.LinearAlgebra.General.LinearAlgebra.BlockEmbeddings
public import GaloisRepresentations.Existence.Shimura.HeckeTower.HeckeData
public import AutomorphicTheory.ThetaLift.Weil.CompactLift.ThetaKernelDefs
public import New.NumberTheory.Sizes.ArithmeticScaleBounds
public import New.Setting.Sizes.ScaleAndTowerBounds
public import New.NumberTheory.Twists.TameCharacters
public import New.NumberTheory.Levels.LevelM.ChosenPlaceFamily
public import Representations.FiniteGL.Shintani.LabelCharacters
public import AutomorphicTheory.Weil.TameAndSplittingCharacters.SplitTameCharacters
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelN.MatrixReduction
public import Foundations.LinearAlgebra.General.LinearAlgebra.TensorChains
public import New.YoungDiagram.Weights.Weights
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelN.SquarefreeIdeles
public import AutomorphicTheory.AutomorphicForm.Spaces.GradedLattices
public import Representations.UnitaryGroups.Weil.Periods.Grading
public import AutomorphicTheory.AutomorphicForm.Adelic.AutomorphicForms.PAdicGauge
public import Foundations.LinearAlgebra.Adelic.Unitary.NegativeSignCounts
public import NumberTheory.ClassField.HeckeCharacter.AlgebraicValues
public import AutomorphicTheory.Weil.DualPair.WeilAction
public import New.YoungDiagram.Grids.Parameters

/-!
# Level modulus bound for the first factors

A norm multiple lies in the level modulus used by the comparison operator.

| Notation | Meaning |
|---|---|
| `a` | Integral generator selecting the places above the two split primes |
| `p` | The two rational split primes |
| `Q` | The finite support of the twist |
| `c` | Power of the product of the chosen places in the level modulus |
-/

open New Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section

noncomputable section

namespace AutomorphicForm.LevelPlaces

open NumberField Ideal Finset Fintype

/-- `↑((∏ w ∈ Q, w.q) * (p 0 * p 1) ^ c) ∈ (S.levelModulus c).ideal`, where `S`
combines the places of the two split primes dividing `a` with the twist support `Q`. -/
lemma mul_twistNorm_mem_levelModulus_of_splitDivisors
    {P : CyclotomicTower.Parameters} {s : ℕ} {a : 𝓞 (P.E s)}
    (p : Fin 2 → ℕ) [∀ i, Fact (p i).Prime]
    (h_inj : Function.Injective p) (ha : a ≠ 0)
    (h_norm : a * star a = (p 0 * p 1 : ℕ))
    (h_split : ∀ i, p i ≡ 1 [MOD P.q₁ s * P.d])
    (Q : Finset (FinPlace (P.E s)))
    (apart : IsConjApart (Sum.elim (FinPlace.ofAbovePrimeDividing a p)
      (Subtype.val : ↥Q → FinPlace (P.E s)))) (c : ℕ) :
    (↑((∏ w ∈ Q, w.q) * (p 0 * p 1) ^ c) : 𝓞 (P.E s)) ∈
      ((ofFamilyAndFinset (FinPlace.ofAbovePrimeDividing a p) Q apart).levelModulus c).ideal := by
  let w := FinPlace.ofAbovePrimeDividing a p
  have h_prime (i : Fin 2) : (p i).Prime := Fact.out
  have h_factors := NumberFields.mul_star_eq_prime_mul_coprime h_norm h_prime h_inj
  have h_distinct := CyclotomicTower.Parameters.isConjApart_ofAbovePrimeDividing h_split h_factors h_inj
  have hM : (↑(p 0 * p 1) : 𝓞 (P.E s)) ∈ ∏ i, (w i).asIdeal := by
    rw [← NumberFields.span_singleton_eq_prod_asIdeal w ha
      (FinPlace.range_ofAbovePrimeDividing h_norm) h_distinct.injective
      (fun hv ↦ CyclotomicTower.Parameters.intValuation_eq_exp_neg_one_of_mem h_split h_factors hv),
      mem_span_singleton]
    exact Dvd.intro _ h_norm
  rw [← Q.prod_coe_sort FinPlace.q]
  simp only [levelModulus, ofFamilyAndFinset, ite_true, Nat.cast_mul, Nat.cast_pow, Nat.cast_prod]
  rw [Nat.cast_mul] at hM
  exact mul_mem_mul_rev (Ideal.pow_mem_pow hM c) (prod_mem_prod fun u _ ↦ absNorm_mem u.1.asIdeal)

end AutomorphicForm.LevelPlaces

/-! ## Standard data -/

namespace New.Data

open Real Matrix Finset Rows MvPolynomial Ideal ComplexConjugate Sum Fintype NeZero RingHom

variable {P : Parameters} {D : Data P} {ϑ : (ClassField.TameChar D.E (D.M * D.N))}

/-- With `M = D.M`, the integer `ϑ.normQ * M ^ c` lies in the ideal of the modulus
`D.twistModulus ϑ c`: the `c`-th power of the product of the chosen places (the places
`(FinPlace.ofAbovePrimeDividing D.piM D.levelPrime)` of the data) times the product of the places in `ϑ.Q`. -/
lemma normQ_mul_M_pow_mem_modulus {c : ℕ} :
    ↑(ϑ.normQ * D.M ^ c) ∈ (D.twistModulus ϑ c).ideal :=
  LevelPlaces.mul_twistNorm_mem_levelModulus_of_splitDivisors D.levelPrime
    D.levelPrime_injective D.piM_ne_zero D.piM_mul_star D.levelPrime_modEq_one
    ϑ.Q (D.levelPlaces ϑ).apart c

end New.Data

end
