module

public import MainProof.Data.CompositeLift
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelN.InducedLevelPrimePlaces
public import AutomorphicTheory.ThetaLift.Chains.AdmissibleTranslateCombinations
public import AutomorphicTheory.ThetaFunction.SpaceTheta.VacuumData
public import AutomorphicTheory.ThetaLift.Weil.CompactLift.ThetaKernelDefs
public import NumberTheory.NumberFields.General.NumberTheory.LevelGeneratorPlaces
public import AutomorphicTheory.ThetaLift.UpperRow.TranslationSupport
public import AutomorphicTheory.ThetaLift.Kernels.KernelGauge
public import AutomorphicTheory.ThetaLift.Chains.ChainGauge
public import AutomorphicTheory.AutomorphicForm.Adelic.AutomorphicForms.RestrictionGauge
public import AutomorphicTheory.ThetaLift.UpperRow.ChainValuation
public import MainProof.Data.ColumnLiftData
public import MainProof.Data.ChosenPlaces
public import MainProof.Data.Defs
public import MainProof.Data.Sizes.LevelPrimes
public import MainProof.Data.Sizes.LiftIndices

/-!
## Relation to the literature

Source: undetermined.

# Integrality of vacuum translates away from the split level
-/

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section

open Selmer

noncomputable section

namespace AdmissibleData

/-! ## Standard data -/

section StandardData

open Finset Parameters Space

variable {P : Parameters} (D : AdmissibleData P) {p : ℕ} [Fact p.Prime]

variable {D} {ϑ : ClassField.TameChar D.E (D.M * D.N)}

/-- At a prime away from the twist modulus and the split level, a weighted
translate of the vacuum lies in the standard data lattice. -/
lemma translateDatum_mem_standardData [PadicPlace p] (hQ : p.Coprime ϑ.normQ)
    (hp : p ≠ D.N) {x : D.Translations}
    (hx : x ∈ Seesaw.weightedChainTranslations D.X (ϑ.normQ * D.N) (star (D.piM : 𝔸f D.E)))
    (j : ℕ) {δ : NumberField.RingOfIntegers P.K}
    (hδ : δ = D.piMBar ∨ ¬p ∣ D.M) :
    (D.translateDatum x j).val ∈ Parameters.standardData (homX j) δ := by
  have hN : p.Coprime D.N := (Nat.coprime_primes Fact.out Fact.out).2 hp
  have h_coprime := Nat.coprime_mul_iff_right.2 ⟨hQ, hN⟩
  refine Parameters.finHeisenbergOp_intVacuum_mem_standardData (V := D.homX j) ?_
  refine Seesaw.mem_integralAfter_of_mem_weightedChainTranslations D.piMBar (I := D.X) (j := j)
    (by simpa only [piM] using hx) fun w hw ↦
      ⟨w.2.notMem_of_isCoprime_of_mem h_coprime.cast hw, hδ.imp_right fun h ↦ ?_⟩
  simp_all [← D.piM_mul_star, FinPlace.Divides, ← w.natCast_mem_iff_dvd,
    w.2.mul_mem_iff_mem_or_mem]

end StandardData

end AdmissibleData

end
