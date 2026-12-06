module

public import AutomorphicTheory.Weil.YoungDiagram.Grids.DescentCentres
public import MainProof.Data.GridCentres
public import MainProof.LowerBound.NormalizedChainVolume.IndexCounts
public import MainProof.Data.PrincipalForms
public import MainProof.Data.TwistLevelPlaces
public import MainProof.Data.GradedLiftSpaces
public import AutomorphicTheory.ThetaLift.DescentPair.AuxiliaryPair
public import AutomorphicTheory.ThetaLift.SingleLifts.SignedBlockDescentPair
public import AutomorphicTheory.ThetaLift.SingleLifts.DescentPairOfData
public import Representations.SchurModule.YoungDiagram.Weights.Weights
public import AutomorphicTheory.ThetaLift.SiegelWeil.RallisInner.Reproduction
public import KeyTheorems.Exchange.DefiniteSpace.CarrierClassSumIntegrals
public import KeyTheorems.ChainVolume.CarrierForms.ClassSumExchanges
public import KeyTheorems.Exchange.DefiniteSpace.CarrierHeckeIndices
public import KeyTheorems.ChainVolume.CarrierForms.ExchangePairBounds
public import KeyTheorems.Exchange.DefiniteSpace.DeterminantKernels
public import KeyTheorems.Exchange.DefiniteClassSums
public import KeyTheorems.Exchange.DefiniteSpace.ClassSumConjugation
public import KeyTheorems.ChainVolume.CarrierForms.FirstFactorBounds
public import MainProof.Data.CriticalPairs
public import MainProof.Data.ComparisonData

/-!
# Three exchanges for the comparison operator

Successive exchanges identify the comparison integral with the carrier form.
-/

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil ThetaLift ChainVolume

@[expose] public section

open Selmer

open Exchange

open Exchange

open ThetaLift.Rows Rows

open ThetaLift.Rows

open Exchange

open PoincareMap

noncomputable section

namespace ThetaLift.Rows
open ThetaLift.Rows Rows

/-- A form of cuspidal type that is fixed by the kernel of reduction at a family of
places is rapid at any principal level whose generator lies in every ideal of
the family. -/
private lemma mem_rapidOfLevel_of_isCuspKernel {E n I : Type} [Field E] [CMType E]
    [Fintype n] [DecidableEq n] {s : n → ℤˣ} {V : Space E n s}
    {F : UnitaryGroups.G E s → ℂ} {e : GInf E s → ℂ} {B : ℕ}
    (he : IsCuspKernel B e) (hF : V.IsForm e F)
    (w : I → FinPlace E) (h_level : HasLevel F (levelOf (n := n) w ⊥))
    {π a : NumberField.RingOfIntegers E} (hπ : ∀ i, π ∈ (w i).asIdeal) (ha : π ∣ a) :
    F ∈ rapidOfLevel V a := by
  exact ⟨hF.mem_rapidAutomorphicForm he,
    fun k ↦ funext (h_level k (principalLevel_le_levelOf_of_dvd hπ ha k.prop))⟩

end ThetaLift.Rows

/-!
## Pairs (ν, z) of the three exchanges and the products Γ_j of Hecke values

A pair (`AdmissibleData.CriticalPair`) consists of a character `ν` of `U(1)(𝔸)` of weight `-c` whose tame
part `ψ` is trivial off the chosen places, and an integer `1 ≤ z ≤ t`, with `z ≤ c v ≤ 4 b` at every
infinite place `v`.
-/

namespace AdmissibleData

open WeilData

variable {P : Parameters} {D : AdmissibleData P} (j : D.LiftIndex)

/-- For `pair := D.exchangePair j`, the points are `(pair none).z = mainPairPoint D.m D.k`
and `(pair (some s)).z = signPoint D.m s`. The negated weights at `v` are
`D.liftWeight j v - (j + (D.t - 11 * D.m - 1) / 2)` at `none` and `signPoint D.m s`
at `some s`. The point and weight bounds come from the standard parameters. -/
noncomputable abbrev exchangePair : Option ℤˣ → D.CriticalPair :=
  have hk := D.hundred_mul_m_le_k
  have ht := (Nat.add_le_add_right D.k_le_r 6).trans D.r_add_six_le_t
  have hm : 10000 ≤ D.m := D.ten_thousand_le_m
  have h_weight (v : D.Φ) : D.k + D.t + 1 ≤ D.liftWeight j v := by
    grind [D.liftWeight_eq, D.k_add_t_add_one_le_halfGap]
  threeExchangeCriticalPair D.m D.k j (weight := D.liftWeight j)
    (lift := ThetaLift.untwistedLiftChar D.chiZero D.chiM D.gap j)
    (by
      simpa only [← D.liftWeight_add 0, Nat.zero_add] using
        ThetaLift.untwistedLiftChar_hasWeight D.chiZero_hasWeight D.chiM_hasWeight D.gap j)
    D.chiM_hasWeight (fun _ hw ↦ D.chiMLocal_eq_one_of_not_isChosen hw)
    (by omega) (by unfold mainPairPoint; omega)
    (fun v ↦ by
      have hj := j.2.2
      have hv := h_weight v
      simp only [mainPairPoint]
      omega)
    (fun v ↦ by
      have hb : 0 < D.b := Real.exp_pos D.logB
      linarith [D.liftWeight_le_two_mul_b (j := j) (by grind) v])

/-- The product of the Hecke values for the three pairs `(ν, z)` of `exchangePair j`,
twisted by `ϑ`. A twist consists of a character `ϑ.toAutChar` of U(1)(𝔸) with a tame part that is
non-trivial at every place of its finite set of places `ϑ.Q`. The factor of a pair is the real
number `Exchange.lValueProd` for the set of the chosen places and the places of `ϑ.Q`, the
character `(ν χ')⁻¹` and the integer `z`. Here `χ'` is `ϑ.toAutChar` for the pair `none` and
`ϑ.toAutChar ^ s` for the pair of sign `s`. -/
noncomputable abbrev heckeValueProd (ϑ : ClassField.Twist D.E (D.M * D.N)) : ℂ :=
  Exchange.twistedThreePairHeckeProduct (allowed := {w : FinPlace D.E | w.Divides D.piM})
    (exchangePair j) ϑ.Q ϑ.toAutChar

end AdmissibleData

namespace AdmissibleData

/-!
## The third exchange

The exchange identity for the spaces `W = E^{3m} ⊕ W'`, `V″` and `S`, summed over the classes of
`E^{3m}`, equates a double class sum of kernels with the function `𝖥_i = traceDatumCarrierPeriod j i`, up to a
number whose modulus depends on the twist only through Hecke values and norms. Here `V″` is the
standard definite space on `(FirstFactorIndex D.RowIndex D.m j)`. The characters are `χ' = twistedChiMPow ϑ j`,
`ν″ = firstFactorChar (D.liftChar ϑ j) D.t D.k j` and `ν♭ υ ^ m = carrierChar D.chiZero D.m D.t D.k D.gap j`, where `ν♭ = ν″ / χ'` does not depend on
the twist.

The datum of the left side becomes a product at a smaller level. This is stated for rows `w` modulo
`ϖ²` of which the rows of `Λ` are combinations. For the rows of `Λ` stacked above `ϖ • 1`, the
level `rowFixingLevel` is `J_Λ` and `columnDatum` is the datum `Ψ_Λ` on `W_j`.
-/


section LineIdentity

open Function Fintype Matrix Rows WeilData Sum Additive Exchange
variable {P : Parameters} {D : AdmissibleData P}

open NumberField (InfinitePlace)

variable (ϑ : (ClassField.Twist D.E (D.M * D.N))) (j : D.LiftIndex)

/-- The theta kernel of `(W, V″)` in the third exchange: `W = E^{3m} ⊕ W'`, and `V″` is the standard
definite space on `(FirstFactorIndex D.RowIndex D.m j)`. The characters are `twistedChiMPow ϑ j * carrierChar D.chiZero D.m D.t D.k D.gap j` and
`ν″ = firstFactorChar (D.liftChar ϑ j) D.t D.k j`, the character of the `j`-th lift times a power of υ; here
`carrierChar D.chiZero D.m D.t D.k D.gap j` is `ν″ υ ^ m / twistedChiMPow ϑ j`, which is free of the twist. The datum is `Ψ`,
and the polynomial is `stackedDetProd` of the constant rows `constantRows` of `i`, read through the
bijection `(Exchange.positiveColumnEquiv D.basisNumber D.m j (D.posRank j) (rowRank_add_stage_eq_posRank_add_chainLength j))` between its column indices and the positive part of the basis. It is taken at
the point `(h', g, 1, 1, h♭)` of `U(W)` and the point `h` of `U(V″)`. -/
abbrev thirdExchangeKernel (bases : (Exchange.ShortRowBases D.m D.piM)) (i : (Exchange.ChoiceIndex D.RowIndex D.m j D.reducedHalfGap D.piM (D.untwistedModulus 2))) (g : UnitaryGroups.G D.E (D.signsW j))
    (Ψ : Matrix (FirstFactorIndex D.RowIndex D.m j) ((CarrierIndex D.m) ⊕ (FirstFactorIndex D.RowIndex D.m j))
      (D.twistModulus ϑ 2).ResidueRing → ℂ)
    (h' : Gf D.E (CarrierIndex D.m)) (h : Gf D.E (FirstFactorIndex D.RowIndex D.m j)) : ℂ :=
  Exchange.thirdExchangeKernel (D.spaceW j) D.m j
    (ClassField.AutChar.twistedPower D.chiM j ϑ.toTameChar *
      carrierChar D.chiZero D.m D.t D.k D.gap j)
    (firstFactorChar (ThetaLift.liftChar D.chiZero D.chiM D.gap ϑ.toTameChar j) D.t D.k j)
    (D.twistModulus ϑ 2) Ψ
    (renameRowsCols id ((signedBasisEquiv D.basisNumber D.m j (D.posRank j) j.2.2
        (rowRank_add_stage_eq_posRank_add_chainLength D.r D.k D.m j D.r_add_one D.k_pos)) ∘ inl)
      (stackedDetProd ((Exchange.positiveColumnEquiv D.basisNumber D.m j (D.posRank j) (Exchange.rowRank_add_stage_eq_posRank_add_chainLength D.r D.k D.m j D.r_add_one D.k_pos))) (Exchange.constantRows D.m j (D.posRank j) (untwistedDescentPair j).colsPlus (Exchange.RowChoice.rows i.rowChoice) (UnitaryGroups.Space.classBasisRows bases i.rowChoice.1))))
    g i.rowChoice.classRep h' h

/-- The left side of the third exchange: the class sum over `U(V″)` of the kernel with the datum
`(x' x″) ↦ χ' (det x″) ψ^inv_Λ (x″⁻¹ x')`, summed over the classes `h'` of `E^{3m}` against the
coefficients `carrierCoeff` at `h'`. -/
abbrev thirdExchangeLeftSide (bases : (Exchange.ShortRowBases D.m D.piM)) (i : (Exchange.ChoiceIndex D.RowIndex D.m j D.reducedHalfGap D.piM (D.untwistedModulus 2))) (g : UnitaryGroups.G D.E (D.signsW j)) : ℂ :=
  Exchange.thirdExchangeLeftSide D.m j
    (ClassField.AutChar.twistedPower D.chiM j ϑ.toTameChar)
    (D.twistModulus ϑ 2) (D.untwistedModulus 2)
    (ThetaLift.Rows.reduceToChosenModulusSq (S := D.levelPlaces ϑ.toTameChar))
    (liftResidueChar (D.twistModulus ϑ 2) D.chiMLocal ϑ.toTameChar j)
    i.matrix (thirdExchangeKernel (bases := bases) ϑ j i g)

end LineIdentity

/-!
## Rapid decay at the chosen level
-/

section GoodFormRapidDecay

open Matrix Rows Function Exchange
open NumberField (InfinitePlace)
variable {P : Parameters} {D : AdmissibleData P} {j : D.LiftIndex}

/-- A good form `F` on `W_j`, as a function on `U(W_j)`, lies in `ThetaLift.Rows.rapidOfLevel` for every
level `a` divisible by `AdmissibleData.piM`: it is automorphic of level `a` and rapidly decreasing. -/
lemma goodForm_mem_rapidOfLevel (F : D.GoodForm (D.spaceW j))
    {a : NumberField.RingOfIntegers D.E} (ha : D.piM ∣ a) :
    (F : UnitaryGroups.G D.E (D.signsW j) → ℂ) ∈ rapidOfLevel (D.spaceW j) a := by
  obtain ⟨⟨⟨f, hf_form⟩, hf_principal⟩, -⟩ := F
  have h_cusp : IsCuspKernel D.halfGap (FormKernel.ofHC D.paramW (D.signsW j)) :=
    AutomorphicForm.isCuspKernel_typeKernel_of_hasGap_two_mul D.paramW
      (by simpa only [D.card_rowIndex] using
        (D.nat_le_of_hasLogBound : 500 * D.r ^ 3 ≤ D.halfGap)) inferInstance
  exact ThetaLift.Rows.mem_rapidOfLevel_of_isCuspKernel h_cusp hf_form
    (FinPlace.ofAbovePrimeDividing D.piM D.levelPrime)
    (Space.mem_levelSpace_formRep_iff.1 hf_principal)
    (fun ⟨_, _, hw, _⟩ ↦ hw) ha

end GoodFormRapidDecay

end AdmissibleData

end
