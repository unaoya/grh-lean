module

public import NumberTheory.NumberFields.ClassField.GaloisActions.GaloisDefs
public import Foundations.LinearAlgebra.General.Topology

/-! # Local Galois-theoretic notions and discrete rational classes -/

open Existence MatrixAlgebra NumberFields

@[expose] public section

noncomputable section

section ContinuousHom

variable {G H : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [Monoid H]
  [TopologicalSpace H] [ContinuousMul H]

/-- A homomorphism from a topological group to a topological monoid is continuous as soon as its
kernel is open. -/
lemma Continuous.of_isOpen_ker (f : G →* H) (h_open : f.ker.IsOpen) : Continuous f :=
  continuous_of_tendsto_nhds_one f (tendsto_nhds_of_eventually_eq (h_open.mem_nhds f.map_one))

end ContinuousHom

section RationalClasses

open Int QuotientAddGroup AddCircle

namespace NumberFields

/-- The group ℚ/ℤ; it is given the discrete topology. -/
def QZ : Type := AddCircle (1 : ℚ)
  deriving AddCommGroup, DivisibleBy _ ℤ

/-- `ℚ/ℤ` carries the discrete topology. -/
instance : TopologicalSpace QZ := ⊥

instance : DiscreteTopology QZ := ⟨rfl⟩

/-- The quotient homomorphism ℚ → ℚ/ℤ. -/
def QZ.mk : ℚ →+ QZ := mk' (AddSubgroup.zmultiples 1)

namespace QZ

/-- Every element of `ℚ/ℤ` has finite order. -/
lemma isAddTorsion : IsAddTorsion QZ := by
  rintro ⟨x⟩
  exact isOfFinAddOrder_iff_exists_rat_eq_div.2 ⟨x, by simp⟩

end QZ

end NumberFields

end RationalClasses

section LocalDefs

open NumberField Units
open scoped Classical

namespace NumberFields

variable {Γ K Ω : Type*} [Group Γ] [Field K] [Field Ω] [Algebra K Ω] [MulSemiringAction Γ Ω]
  (A : ValuationSubring Ω) [TopologicalSpace Γ]

/-- `π` is a uniformiser of `K` for `A`: an element `x` of `K` lies in the maximal ideal of `A`
exactly when its valuation is at most that of `π`. Here `valuationVia K A x` is the valuation of
`A` at the image of `x` in `Ω`. -/
def IsUniformiser (π : K) : Prop :=
  ∀ x : K, valuationVia K A x < 1 ↔ valuationVia K A x ≤ valuationVia K A π

/-- For a subgroup `H` of `Γ`, the intermediate field of `Ω / K` of the elements fixed by `H`. -/
abbrev fixedFieldOf [IsProGalois Γ K Ω] (H : Subgroup Γ) : IntermediateField K Ω :=
  FixedPoints.intermediateField H

variable (Ω)

/-- The cyclotomic character modulo `N`: the homomorphism `Γ →* (ZMod N)ˣ` giving the action of `Γ`
on the `N`-th roots of unity in `Ω`. -/
def cyclotomicCharMod (N : ℕ) [NeZero N] [HasEnoughRootsOfUnity Ω N] : Γ →* (ZMod N)ˣ :=
  (modularCyclotomicCharacter Ω (HasEnoughRootsOfUnity.natCard_rootsOfUnity Ω N)).comp
    (MulSemiringAction.toRingAut Γ Ω)

variable (Γ)

/-- The homomorphism from `Kˣ` to the `Γ`-invariants of `Ωˣ` (both written additively) induced by
the map `K → Ω`. -/
def DiscreteUnits.ofBase [SMulCommClass Γ K Ω] :
    Additive Kˣ →+ (unitsRep (Γ := Γ) (Ω := Ω)).invariants :=
  (map (algebraMap K Ω)).toAdditive.codRestrict unitsRep.invariants
    fun x g ↦ ext (smul_algebraMap g (x.toMul : K))

end NumberFields

namespace NumberFields

variable (Γ K : Type*) {Ω : Type*} [Group Γ] [Field K] [Field Ω] [Algebra K Ω]
  [MulSemiringAction Γ Ω] (A : ValuationSubring Ω) [TopologicalSpace Γ]

section

variable [IsTopologicalGroup Γ]

/-- The number of elements of the residue field of the valuation ring `A ∩ K` of `K` (zero if it is
infinite). -/
abbrev residueCard : ℕ := Nat.card (IsLocalRing.ResidueField (valRingBelow K A))

/-- The order normalised on `K`: a chosen additive `f : Ωˣ → ℚ` with `n * f x = a` exactly when
`x ^ n` and `π ^ a` have equal valuation, for every uniformiser `π` of `K` (`NumberFields.IsUniformiser`: an
`x : K` lies in the maximal ideal of `A` exactly when its valuation is at most that of `π`);
valuations are those of `A`, taken in `Ω`. It is unspecified if no such map exists; see
`NumberFields.valuation_pow_eq_iff_mul_ordRat_eq_of_exists`. -/
def ordRat : DiscreteUnits Ω →+ ℚ :=
  Classical.epsilon fun f : DiscreteUnits Ω →+ ℚ ↦
    ∀ π : Kˣ, IsUniformiser A (π : K) → ∀ (x : DiscreteUnits Ω) (n : ℕ) (a : ℤ),
      A.valuation x.toMul ^ n = valuationVia K A π ^ a ↔ n * f x = a

/-- The defining property of `NumberFields.ordRat` (`x ^ n` and `π ^ a` have equal valuation in `A` exactly
when `n * ordRat K A x = a`, for each uniformiser `π`) holds as soon as some additive map has it. -/
lemma valuation_pow_eq_iff_mul_ordRat_eq_of_exists
    (h_exists : ∃ f : DiscreteUnits Ω →+ ℚ, ∀ π : Kˣ, IsUniformiser A (π : K) →
      ∀ (x : DiscreteUnits Ω) (n : ℕ) (a : ℤ),
        A.valuation x.toMul ^ n = valuationVia K A π ^ a ↔ n * f x = a)
    (π : Kˣ) (hπ : IsUniformiser A (π : K)) (x : DiscreteUnits Ω) (n : ℕ) (a : ℤ) :
    A.valuation x.toMul ^ n = valuationVia K A π ^ a ↔ n * ordRat K A x = a :=
  Classical.epsilon_spec h_exists π hπ x n a

end

variable {K} [IsProGalois Γ K Ω] [NumberField K] (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))

/-- For a finite prime `v` of the number field `K`, a chosen valuation subring of `NumberFields.Ω` (the
algebraic closure of `ℚ`) lying over `v`. It does lie over `v`
(`NumberFields.FinPlace.isPlaceOver_placeOver`). -/
def placeOver [Algebra K NumberFields.Ω] : ClosurePlace := Classical.epsilon fun A ↦ IsPlaceOver A v

omit [NumberField K] in
/-- `NumberFields.placeOver v` lies over `v`, provided some valuation subring of `NumberFields.Ω` does. -/
lemma isPlaceOver_placeOver_of_exists [Algebra K NumberFields.Ω]
    (h_exists : ∃ B : ClosurePlace, IsPlaceOver B v) :
    IsPlaceOver (placeOver v) v :=
  Classical.epsilon_spec h_exists

end NumberFields

end LocalDefs

end
