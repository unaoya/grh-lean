module

public import AutomorphicTheory.Weil.TameAndSplittingCharacters.TameModulus
public import AutomorphicTheory.Weil.TameAndSplittingCharacters.SplitTameCharacters

/-!
# Reduction of integral components at the ramified places

Extend an integral tuple by zero and reduce it modulo the modulus whose support is the same
set of places. The reduction has the prescribed residue at each place, is local and surjective,
and evaluates the tame character on units.

## Relation to the literature

Source: undetermined. General facts on reducing local integers at the ramified places modulo the
modulus; no reference is recorded here.
-/

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields SchurModule ThetaFunction UnitaryGroups Weil

@[expose] public section

open Exchange Analysis.Exchange DiscreteSeries.Exchange MatrixAlgebra.Exchange NumberFields.Exchange UnitaryGroups.Exchange Weil.Exchange

noncomputable section

namespace Exchange
open Analysis.Exchange DiscreteSeries.Exchange MatrixAlgebra.Exchange NumberFields.Exchange UnitaryGroups.Exchange Weil.Exchange

open RingHom Fintype Modulus Rows

variable {E : Type} [Field E] [CMType E]

/-- Extend the integral components at the ramified places by zero to the finite adelic integers.
Formerly `matchedIntegralSection`, this extends the components before reduction modulo the modulus. -/
def extendRamifiedIntegersByZero {μ : NumberField.InfinitePlace E → ℤ} (𝔠 : SplitTameChar E μ)
    (y : SemilocalField.O (F := LocProd 𝔠.ramifiedPlaces)) : Ô E :=
  ⟨adeleOfLocal 𝔠.ramifiedPlaces y, by
    simpa only [← adeleOfLocal_evalPlaces, evalPlaces_adeleOfLocal] using
      (𝔠.readsAt.mem_iff (adeleOfLocal 𝔠.ramifiedPlaces y)).1
        (by simpa only [evalPlaces_adeleOfLocal] using y.prop)⟩

/-- Reading the components at the ramified places recovers the input of the zero extension. -/
lemma evalPlaces_extendRamifiedIntegersByZero {μ : NumberField.InfinitePlace E → ℤ}
    (𝔠 : SplitTameChar E μ) (y : SemilocalField.O (F := LocProd 𝔠.ramifiedPlaces)) :
    evalPlaces 𝔠.ramifiedPlaces (extendRamifiedIntegersByZero 𝔠 y).val = y.val :=
  evalPlaces_adeleOfLocal 𝔠.ramifiedPlaces y.val

/-- Reduce the integers at the ramified places to the residue ring of the modulus by first
extending them by zero. Formerly `matchedLocalReduction`, this uses the zero extension as a right
inverse of reading the ramified components. -/
def localIntegersModulusReduction {μ : NumberField.InfinitePlace E → ℤ}
    (𝔪 : Modulus E) (𝔠 : SplitTameChar E μ)
    (h_ramified : (𝔠.ramifiedPlaces : Set (FinPlace E)) = 𝔪.places) :
    SemilocalField.O (F := LocProd 𝔠.ramifiedPlaces) →+* 𝔪.ResidueRing :=
  let ev : Ô E →+* SemilocalField.O := (evalPlaces 𝔠.ramifiedPlaces).restrict _ _ evalPlaces_mem_O
  ev.liftOfRightInverse (extendRamifiedIntegersByZero 𝔠)
    (fun y ↦ Subtype.ext (evalPlaces_extendRamifiedIntegersByZero 𝔠 y))
    ⟨𝔪.reduction, fun y hy ↦ by
      rw [mem_ker, ← map_zero 𝔪.reduction]
      exact 𝔪.reduction_congr fun w hw ↦
        congrFun (congrArg Subtype.val hy) ⟨w, h_ramified.ge hw⟩⟩

variable {μ : NumberField.InfinitePlace E → ℤ}
  (𝔪 : Modulus E) (𝔠 : SplitTameChar E μ)
  (h_ramified : (𝔠.ramifiedPlaces : Set (FinPlace E)) = 𝔪.places)

/-- Reduction at each prime of the modulus agrees with reduction of its local component. -/
lemma localIntegersModulusReduction_residueAt (i : 𝔠.ramifiedPlaces)
    (u : SemilocalField.O) :
    modulusResidue 𝔪 (h_ramified.le i.2) (localIntegersModulusReduction 𝔪 𝔠 h_ramified u) =
      residueAt i u :=
  (modulusResidue_reduction 𝔪 (h_ramified.le i.2) (extendRamifiedIntegersByZero 𝔠 u)).trans
    (congrArg (IsLocalRing.residue (LocInt i.val))
      (Subtype.ext (congrFun (evalPlaces_extendRamifiedIntegersByZero 𝔠 u) i)))

/-- The reduction is local since it preserves the residues at all primes of the modulus. -/
lemma localIntegersModulusReduction_isLocalHom : IsLocalHom (localIntegersModulusReduction 𝔪 𝔠 h_ramified) := by
  refine ⟨fun u hu ↦ isUnit_iff_residueAt_ne_zero.2 fun i ↦ ?_⟩
  rw [← localIntegersModulusReduction_residueAt 𝔪 𝔠 h_ramified]
  exact (hu.map _).ne_zero

/-- Every residue modulo the modulus has a lift in the local integers. -/
lemma localIntegersModulusReduction_surjective : Function.Surjective (localIntegersModulusReduction 𝔪 𝔠 h_ramified) := by
  intro x
  obtain ⟨y, rfl⟩ := 𝔪.reduction_surjective x
  let ev : Ô E →+* SemilocalField.O := (evalPlaces 𝔠.ramifiedPlaces).restrict _ _ evalPlaces_mem_O
  refine ⟨ev y, ?_⟩
  unfold localIntegersModulusReduction
  exact liftOfRightInverse_comp_apply ..

/-- On units, the semilocal character is the product of the residue characters of the modulus. -/
lemma localIntegersModulusReduction_character (u : SemilocalField.O) (hu : IsUnit u) :
    𝔠.semilocalChar u.val =
      𝔪.charOfTamePart 𝔠.tamePart (localIntegersModulusReduction 𝔪 𝔠 h_ramified u) := calc
  _ = ∏ i : 𝔠.ramifiedPlaces, 𝔠.tamePart i (residueAt i u) :=
    𝔠.localChar_apply_of_isUnit _ u hu
  _ = ∏ᶠ i : 𝔠.ramifiedPlaces, 𝔠.tamePart i
      (modulusResidue 𝔪 (h_ramified.le i.2) (localIntegersModulusReduction 𝔪 𝔠 h_ramified u)) := by
    simp only [localIntegersModulusReduction_residueAt, finprod_eq_prod_of_fintype]
  _ = ∏ᶠ w : 𝔪.places, 𝔠.tamePart w (modulusResidue 𝔪 w.2 (localIntegersModulusReduction 𝔪 𝔠 h_ramified u)) :=
    finprod_comp_equiv (f := fun w : 𝔪.places ↦
      𝔠.tamePart w (modulusResidue 𝔪 w.2 (localIntegersModulusReduction 𝔪 𝔠 h_ramified u)))
      (.subtypeEquivRight (Set.ext_iff.1 h_ramified))

/-- Reducing the components of an adele amounts to reducing its part on the support of the modulus. -/
lemma localIntegersModulusReduction_evalPlaces (z : 𝔸f E)
    (hz : evalPlaces 𝔠.ramifiedPlaces z ∈ SemilocalField.O)
    (h_support : idem 𝔪.places * z ∈ Ô E) :
    localIntegersModulusReduction 𝔪 𝔠 h_ramified ⟨evalPlaces 𝔠.ramifiedPlaces z, hz⟩ =
      𝔪.reduction ⟨idem 𝔪.places * z, h_support⟩ := by
  have h_eval : adeleOfLocal 𝔠.ramifiedPlaces (evalPlaces 𝔠.ramifiedPlaces z) =
      idem 𝔪.places * z :=
    (adeleOfLocal_evalPlaces _ z).trans (congrArg (fun S : Set (FinPlace E) ↦ idem S * z) h_ramified)
  exact congrArg 𝔪.reduction (Subtype.ext h_eval)

end Exchange

end
