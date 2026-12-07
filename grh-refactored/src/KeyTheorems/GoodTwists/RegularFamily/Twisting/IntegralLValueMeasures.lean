module

public import KeyTheorems.GoodTwists.RegularFamily.Twisting.LValueSystems
public import AutomorphicTheory.ThetaLift.Chains.TameCharacterMeasures
public import KeyTheorems.GoodTwists.Selmer.StickelbergerSystems
public import AutomorphicTheory.ThetaLift.PairLifts.AlgebraicPart
public import AutomorphicTheory.ThetaLift.PairLifts.AlgebraicPartIntegrality

/-!
# The Stickelberger systems of the L-values

The integral measure of a ramified pair is mapped to the group rings of the class groups `Cl_Q`. Its
Euler factors give the norm relation, and its values at twists give the ratios of `L`-values. In
this file `ϑ` is the character of the system, `τ` a tame character and `ξ` a twist.

* `ClassField.CriticalPair.stickelbergerChar`: the character `ϑ` of the system.
* `Selmer.exists_stickelbergerSystem_β_le_and_norm_eq`: the system of a ramified pair and a
  sign.

Notions from other files:
* `GoodTwists.Selmer.StickelbergerSystem`: elements `Θ_Q` of the group rings of the class groups `Cl_Q`
  with a norm relation. Its number `β` is `v(1(Θ_∅)) + ∑_e 2 v(ϑ(g) - 1)`, over the exponents `e`,
  where `g` is the Galois element of the system and `v` is `ellVal`, the `p`-adic valuation
  truncated below at `0`.
* `badPlaces D.E (p * (D.M * D.N))`: for the data `D` (a number field `E` and primes `p₀`, `p₁`, `N`), the finite
  set of places of `E` dividing `p p₀ p₁ N`. A modulus is auxiliary if its places have prime norm
  and it is disjoint from this set, from the conjugate of this set and from its own conjugate.
* `AdmissibleData.CriticalPair.ratio`: the ratio |L(z, (ντ^δ)⁻¹)| / |L(z, ν⁻¹)| for a tame character τ and
  a sign δ. Both L-functions omit the Euler factors at the chosen places and their conjugates; the
  numerator also omits those at the places of the modulus of τ and their conjugates.
* `CyclotomicTower.IsFromU1`: a Galois character `ψ` is a character for `Q` if `ψ(Art x) = η(x / x̄)` for an
  idele class character `η` of modulus `Q` that is trivial at the places over `p`.
* `ClassField.CriticalPair.IsTwistMeasure`: values, one for each tame character, that are an integral
  measure, take Euler factors when a place is added and give powers of the ratio at twists.

## Relation to the literature

See `KeyTheorems.GoodTwists.RegularFamily.Twisting.TwistingTheorem` for related work.
-/

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section

open GoodTwists

open Rows

open GoodTwists

open Finset WeilData HeckeChar AlgHeckeChar AutChar HasWeight Unitary
open scoped NumberField

namespace ClassField.CriticalPair

open Fintype LevelPlaces ThetaLift.LValueData NumberField

/-- The denominator-cleared algebraic parts at common chosen places interpolate
the partial critical values with one nonzero factor. They are nonnegative and
form integral measures on twists of fixed modulus. -/
lemma integralAlgebraicPartAtLevel_measure_spec
    {P : Parameters} {s modulus pointUpper : ℕ} {weightUpper : ℝ}
    {I n : Type} [Fintype I] [Fintype n] [DecidableEq n]
    {allowed : Set (FinPlace (P.E s))} {pair : CriticalPair (P.E s) allowed pointUpper weightUpper}
    (H : pair.HasLiftRank n) (chosen : I → FinPlace (P.E s))
    (h_chosen : Set.range chosen = allowed)
    (h_apart : ∀ ϑ : ClassField.TameChar (P.E s) modulus,
      IsConjApart (Sum.elim chosen (Subtype.val : ↥ϑ.Q → FinPlace (P.E s))))
    (π : ℂ) (h_π : π ≠ 0) (M A : ℕ) [NeZero M] [NeZero A]
    (h_mod : ∀ ϑ : ClassField.TameChar (P.E s) modulus,
      ((ϑ.normQ * M : ℕ) : 𝓞 (P.E s)) ∈
        ((LevelPlaces.ofFamilyAndFinset chosen ϑ.Q (h_apart ϑ)).levelModulus 1).ideal)
    (h_source : ∀ g : Gf (P.E s) Unit, classAut stdRatPoints (levelOf (n := Unit) chosen ⊥) g = ⊥)
    (h_stab : ∀ K ≤ stdLevel (P.E s) n, ∀ g : Gf (P.E s) n,
      Nat.card (classAut stdRatPoints K g) ∣ A)
    (h_π_int : ∀ (p : ℕ) [Fact p.Prime], ∀ j : PadicPlace p, ‖j.ιₚ (star π)‖ ≤ 1) :
    let unram (ϑ : ClassField.TameChar (P.E s) modulus) :=
      pair.mul_tamePart_eq_one_of_subset ϑ (LevelPlaces.ofFamilyAndFinset chosen ϑ.Q (h_apart ϑ))
        h_chosen.symm.subset (fun w hw ↦ ⟨⟨w, hw⟩, rfl⟩)
    let F (ϑ : ClassField.TameChar (P.E s) modulus) :=
      pair.integralAlgebraicPartAtLevel H ϑ (LevelPlaces.ofFamilyAndFinset chosen ϑ.Q (h_apart ϑ))
        (unram ϑ) π M (Core.numInfPlaces (P.E s)) A
    pair.IsIntegralLValueMeasure F := by
  intro unram F
  let X (ϑ : ClassField.TameChar (P.E s) modulus) :=
    ClassField.CriticalPair.lValueData H ϑ (LevelPlaces.ofFamilyAndFinset chosen ϑ.Q (h_apart ϑ)) (unram ϑ)
  let denom := pair.liftDenominator M (Core.numInfPlaces (P.E s)) P.d
  have h_unram (ϑ : ClassField.TameChar (P.E s) modulus) (w : FinPlace (P.E s))
      (hw : w ∉ Set.range chosen ∪ ↑ϑ.Q) : pair.tamePart w * ϑ.tamePart w = 1 :=
    unram ϑ w (by simpa [LevelPlaces.ofFamilyAndFinset] using hw)
  have h_interp := ClassField.CriticalPair.integralAlgebraicPartAtLevel_eq_mul_inverseL_of_chosenPlaces
    (P := P) (s := s)
    H chosen h_apart h_unram π M
    (Core.numInfPlaces (P.E s)) A (pair.liftNormalization_ne_zero h_π (card n))
    (pair.cast_groupOrder_mul_liftDenominator_sq_ne_zero M (Core.numInfPlaces (P.E s)) P.d A)
  refine ⟨⟨_, h_interp.1, fun ϑ ↦ ?_⟩, fun ϑ ↦ ?_, fun ϑ ↦ ?_⟩
  · simpa only [← h_chosen] using h_interp.2 ϑ
  · simp [F, ClassField.CriticalPair.integralAlgebraicPartAtLevel, ClassField.CriticalPair.algPartAtLevel]
  · let K := (X (ϑ.pow 0)).scaledPointKernel (P.vacuumScale s) (star π * P.jetScale s)
    have h_q : (∏ i : (X ϑ).TwistIndex, ((X ϑ).twistPlace i).q) = ϑ.normQ := prod_coe_sort _ _
    have h_den := pointKernelDenominator_eq_liftDenominator H (X (ϑ.pow 0)) (fun _ ↦ rfl) M P.d
    refine (X ϑ).isIntegralMeasure_of_norm_sq_eq_kernelPairing_sum K ϑ A denom
      (fun χ ↦ (‖pair.normalizedPairLiftAtLevel H χ (X χ).toLevelPlaces (X χ).unramified π‖ : ℂ) ^ 2)
      h_q (h_stab _ levelOf_le_stdLevel) ?_ ?_
    · intro p _ hp j g k
      have hp' : p.Coprime (ϑ.pow 0).normQ := hp
      exact (X (ϑ.pow 0)).weylGauge_smul_normalizedPointKernel_le_one (NeZero.ne M)
        (h_mod (ϑ.pow 0)) (dvd_of_eq h_den) hp' (h_π_int p j) g k
    · exact fun χ hQ ↦ norm_sq_normalizedPairLiftAtLevel_eq_sum H chosen h_apart h_unram π h_source ϑ hQ

end ClassField.CriticalPair
