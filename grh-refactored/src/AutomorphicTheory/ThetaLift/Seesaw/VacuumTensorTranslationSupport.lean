module

public import AutomorphicTheory.ThetaLift.EdgePairs.GluedVacuumTensors
public import AutomorphicTheory.ThetaLift.UpperRow.TranslationSupport
public import AutomorphicTheory.ThetaFunction.SpaceTheta.VacuumData

/-!
# Support of translations of glued vacuum tensors

## Relation to the literature

Source: undetermined.
-/

open AutomorphicForm CyclotomicTower MatrixAlgebra NumberFields ThetaFunction UnitaryGroups Weil

@[expose] public section


open Exchange

namespace ThetaLift.Seesaw

open Space TensorChain
open scoped NumberField

/-- Restricting every edge translation to the places dividing `M q` preserves the glued
tensor when the product of the denominator and its conjugate is `M`. -/
lemma gluedScaledVacuumTensor_restrictChainTranslation (P : Parameters) (s : ℕ)
    (I : ℕ → Type) [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
    (π : 𝓞 P.K) {M q : ℕ}
    (hM : star (algebraMap (𝓞 P.K) (𝓞 (P.E s)) π) * algebraMap (𝓞 P.K) (𝓞 (P.E s)) π = M)
    (glue : ∀ i, Module.End ℂ (PairFinitePart (fun j ↦ stdSpace (P.E s) (I j)) i))
    (m : ℕ) {x : ∀ j, I (j + 1) × I j → 𝔸f (P.E s)}
    (hx : x ∈ weightedChainTranslations I q
      (star ((star (algebraMap (𝓞 P.K) (𝓞 (P.E s)) π) : 𝓞 (P.E s)) : 𝔸f (P.E s)))) :
    let S : Set (FinPlace (P.E s)) := {w | ↑(M * q) ∈ w.asIdeal}
    let y := restrictChainTranslation (I := I) S x
    let vac := gluedScaledVacuumTensor (fun j ↦ stdSpace (P.E s) (I j)) glue (P.vacuumScale s) m
    y ∈ weightedChainTranslations I q
        (star ((star (algebraMap (𝓞 P.K) (𝓞 (P.E s)) π) : 𝓞 (P.E s)) : 𝔸f (P.E s))) ∩
      translationsSupportedOn I S ∧
      vac x = vac y := by
  intro S y vac
  obtain ⟨hy, h_eq⟩ := restrictChainTranslation_spec (P := P) (s := s) (I := I) π hM hx
  have h_edge (j : ℕ) :
      translatedScaledVacuum (fun j ↦ stdSpace (P.E s) (I j)) (P.vacuumScale s) j (x j) =
        translatedScaledVacuum (fun j ↦ stdSpace (P.E s) (I j)) (P.vacuumScale s) j (y j) :=
    congrFun h_eq j
  refine ⟨hy, ?_⟩
  simp only [vac, gluedScaledVacuumTensor, h_edge]

end ThetaLift.Seesaw
