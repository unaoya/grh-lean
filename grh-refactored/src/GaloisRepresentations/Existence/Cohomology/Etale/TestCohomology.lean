module

public import Foundations.PowerSeries.General.Algebra.AbsIntegrallyClosedLocalInstances
public import GaloisRepresentations.Existence.General.Geometry.AlgebraPoints
public import GaloisRepresentations.Existence.General.Algebra.PreValuationTestRings
public import GaloisRepresentations.Existence.General.Algebra.AbelianFunctorOperations
public import GaloisRepresentations.Existence.General.Algebra.RepresentablePointFunctors
public import GaloisRepresentations.Existence.General.Geometry.SchemesOver
public import GaloisRepresentations.Existence.Cohomology.Etale.CohomologyAsExt

/-!
# Cohomology of point functors on test rings

Define locally constant coefficients and show the stability properties of test rings.

## Relation to the literature

Source: undetermined. See the source notes in `GaloisRepresentations.Existence.Cohomology.Etale.FilteredLimits` for the mathematical context.
-/

open Existence FormalSeries MatrixAlgebra

namespace FormalSeries.Variety.IsComparableRing
end FormalSeries.Variety.IsComparableRing
namespace Existence.Variety.CoeffAction
end Existence.Variety.CoeffAction
namespace Existence.Variety.H
end Existence.Variety.H

@[expose] public section

noncomputable section

/-!
## Test rings, functors of points and locally constant coefficients

* `Existence.Variety.PointFunctor`, `Existence.Variety.pointsToBase`: spaces, and the map from the functor of
  points of a scheme over Spec R to h_R.
-/

section TestCohomology

open CategoryTheory AlgebraicGeometry PrimeSpectrum Spec ObjectProperty Subfunctor

namespace Existence.Variety
open FormalSeries.Variety

variable (A : Type*) [CommRing A] (Λ : Ab.{0})

/-! ### Test rings -/

/-- The category of test rings (`Existence.Variety.IsTest`), as a full subcategory of commutative
rings. -/
abbrev TestRing : Type 1 := FullSubcategory (C := CommRingCat.{0}) (IsTest ·)

/-- The inclusion functor from the category of test rings into the category of commutative
rings. -/
abbrev testIncl : TestRing ⥤ CommRingCat := ObjectProperty.ι _

/-! ### Spaces and their cohomology -/

variable {X Y : PointFunctor} (u : X ⟶ Y) {R : CommRingCat} (s : X ⟶ reprBy R) (I : Set R)
  {B : CommRingCat} (φ : R ⟶ B)

/-- For an abelian group Λ, the functor on commutative rings sending A to the group of locally
constant functions Spec A → Λ. -/
def locConstSpec : CommRingCat.{0} ⥤ Ab where
  obj A := AddCommGrpCat.of (LocallyConstant (PrimeSpectrum A) Λ)
  map f :=
    AddCommGrpCat.ofHom (LocallyConstant.comapAddMonoidHom ⟨comap f.hom, continuous_comap f.hom⟩)

/-- For an abelian group Λ, the coefficient functor on test rings sending A to the group of
locally constant functions Spec A → Λ. -/
def locConstCoeff : AbFunctor TestRing := liftCoeff (testIncl ⋙ locConstSpec Λ)

/-- For a map u: X → Y of set-valued functors on rings, its restriction to a map of functors on
test rings. -/
abbrev mapOnTests : testIncl ⋙ X ⟶ testIncl ⋙ Y := testIncl.whiskerLeft u

/-- For u: X → Y and each degree n, the pull-back homomorphism Hⁿ(Y, Λ) → Hⁿ(X, Λ) on
cohomology computed on test rings. -/
abbrev TestCohomology.map :
    (n : ℕ) →
    H (freeAb.obj (testIncl ⋙ Y)) (locConstCoeff Λ) n →+
      H (freeAb.obj (testIncl ⋙ X)) (locConstCoeff Λ) n :=
  H.map (locConstCoeff Λ) (freeAb.map (mapOnTests u))

/-- The map u: X → Y of functors on rings induces isomorphisms Hⁱ(Y, Λ) → Hⁱ(X, Λ) in each degree i,
for cohomology computed on test rings with locally constant coefficients. -/
abbrev IsTestCohomEquiv : Prop := IsCohomEquiv (locConstCoeff Λ) (freeAb.map (mapOnTests u))

/-- The image of u: X → Y, restricted to test rings, is cohomologically dense in Y for the
coefficient functor of locally constant functions Spec A → Λ. -/
abbrev HasCohomDenseImage : Prop := IsCohomDense (locConstCoeff Λ) (range (mapOnTests u))

/-! ### Spaces over a ring -/

/-- For s: X → h_R and a subset I of R, the subfunctor of points x ∈ X(B) whose structure map
R → B sends I to 0. -/
def zeroPoints : Subfunctor X :=
  Subfunctor.mk (fun _ ↦ {x | ∀ a ∈ I, baseRingMap s x a = 0}) (by aesop)

/-- For s: X → h_R and a subset I of R, the subfunctor of points x ∈ X(B) whose structure map
R → B sends every element of I to a unit. -/
def unitPoints : Subfunctor X :=
  Subfunctor.mk (fun _ ↦ {x | ∀ a ∈ I, IsUnit (baseRingMap s x a)}) (by simp_all [IsUnit.map])

/-- For s: X → h_R and a ring map φ: R → B, the base change X_B = X ×_{h_R} h_B. -/
abbrev baseChangeOf : CommRingCat ⥤ Type 1 := fibreProd s (reprMap φ)

end Existence.Variety

end TestCohomology
namespace Existence.Variety
open FormalSeries.Variety

/-!
## Stability of test rings; local rings as valuation rings

Stability properties of test rings, the rings on which points and cohomology are evaluated.

* `Existence.Variety.isTest_of_preValuationRing`: an absolutely integrally closed domain in which of any
  two elements one divides the other is a test ring.
* `Existence.Variety.IsTest.pi`, `Existence.Variety.IsTest.localization`, `Existence.Variety.IsTest.quotient`:
  products, localisations and quotients by radical ideals of test rings are test rings.
* `Existence.Variety.IsTest.exists_valuationSubring_atPrime`: the local rings of a test ring are valuation
  rings of algebraically closed fields.
-/

section TestRings

open IsLocalRing ValuationRing IsLocalization IsAbsIntegrallyClosed LocallyConstant Ideal.Quotient

universe u

variable {A : Type u}
  {B : Type*} [CommRing A] [CommRing B]
  {M : Submonoid A} {f : A →+* B} (K : Type*) [Field K] [IsAlgClosed K]

/-- The group of locally constant functions `Spec A → Λ` is generated by the functions equal to
a constant `a` on the basic open set `D(e)` of an idempotent `e` and to `0` elsewhere: a subgroup
that contains these functions contains every locally constant function. -/
lemma locallyConstant_mem_of_indicator {Λ : Type*} [AddCommGroup Λ]
    {S : AddSubgroup (LocallyConstant (PrimeSpectrum A) Λ)}
    (h : ∀ (a : Λ) (e : A) (he : IsIdempotentElem e),
      indicator (const (PrimeSpectrum A) a) (PrimeSpectrum.isClopen_iff.mpr ⟨e, he, rfl⟩) ∈ S)
    (y : LocallyConstant (PrimeSpectrum A) Λ) : y ∈ S := by
  classical
  -- Each fibre of `y` is clopen, hence of the form `D(e a)` with `e a` idempotent, and `y` is
  -- the finite sum over its values `a` of the functions equal to `a` on `D(e a)` and `0` elsewhere.
  choose e he_idem h_fiber_eq using show ∀ a : Λ,
      ∃ e : A, IsIdempotentElem e ∧ {x | y.toFun x = a} = PrimeSpectrum.basicOpen e from
    fun a ↦ PrimeSpectrum.isClopen_iff.mp (y.isLocallyConstant.isClopen_fiber a)
  have h_clopen (a : Λ) : IsClopen (PrimeSpectrum.basicOpen (e a) : Set (PrimeSpectrum A)) :=
    PrimeSpectrum.isClopen_iff.mpr ⟨e a, he_idem a, rfl⟩
  have h_sum : y = ∑ a ∈ y.range_finite.toFinset,
      indicator (const (PrimeSpectrum A) a) (h_clopen a) := by
    ext x
    -- at `x` only the term of `a = y x` is non-zero
    change evalAddMonoidHom x y = evalAddMonoidHom x _
    rw [map_sum]
    simp [Set.indicator, ← h_fiber_eq]
  rw [h_sum]
  exact sum_mem fun a _ ↦ h a (e a) (he_idem a)

/-- If divisibility in `A` is total, every element of the extension of an ideal `J` along
`f : A →+* B` is a multiple of `f i` for a single `i ∈ J`. -/
lemma exists_map_dvd_of_mem_map [PreValuationRing A] {J : Ideal A} {x : B}
    (hx : x ∈ Ideal.map f J) : ∃ i ∈ J, f i ∣ x := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, hi, rfl⟩ := hx
    exact ⟨i, hi, dvd_rfl⟩
  | zero => exact ⟨0, J.zero_mem, dvd_zero _⟩
  | add x y _ _ ih_x ih_y =>
    -- of the two elements of `J`, one divides the other, and its image divides both terms
    obtain ⟨i, hi, h_dvd_x⟩ := ih_x
    obtain ⟨j, hj, h_dvd_y⟩ := ih_y
    obtain h_ij | h_ji := dvd_total i j
    · exact ⟨i, hi, dvd_add h_dvd_x ((map_dvd f h_ij).trans h_dvd_y)⟩
    · exact ⟨j, hj, dvd_add ((map_dvd f h_ji).trans h_dvd_x) h_dvd_y⟩
  | smul a x _ ih =>
    obtain ⟨i, hi, h_dvd_x⟩ := ih
    exact ⟨i, hi, h_dvd_x.mul_left a⟩

/-! ### Products, localisations and quotients of test rings -/

/-- A product of test rings is a test ring. -/
lemma IsTest.pi {ι : Type*} {R : ι → Type*} [∀ i : ι, CommRing (R i)]
    (h_test : ∀ i : ι, IsTest (R i)) : IsTest (∀ i : ι, R i) := by
  have h_red (i : ι) : IsReduced (R i) := (h_test i).isReduced
  refine
    { exists_root := fun P hP h_deg ↦ ?_
      isComparableRing := fun a b ↦ ?_
      isReduced := inferInstance }
  · -- choose a root of `P` in every factor
    have h_root (i : ι) : ∃ x : R i, P.eval₂ (Pi.evalRingHom R i) x = 0 :=
      (h_test i).exists_eval₂_eq_zero (Pi.evalRingHom R i) hP h_deg
    choose x hx using h_root
    -- the `i`-th component of `P(x)` is `P` evaluated at `x i` through the projection to `R i`
    have h_eval (i : ι) : P.eval x i = P.eval₂ (Pi.evalRingHom R i) (x i) := by
      simp [P.eval₂_eq_sum_range, Polynomial.eval]
    exact ⟨x, funext fun i ↦ (h_eval i).trans (hx i)⟩
  · -- choose a comparing idempotent in every factor
    have h_idem (i : ι) :
        ∃ e : R i, IsIdempotentElem e ∧ a i ∣ e * b i ∧ b i ∣ (1 - e) * a i :=
      (h_test i).isComparableRing (a i) (b i)
    choose e he_idem h_dvd_ab h_dvd_ba using h_idem
    exact ⟨e, funext he_idem, pi_dvd_iff.mpr h_dvd_ab, pi_dvd_iff.mpr h_dvd_ba⟩

/-- Let `A` be a test ring and `f : A →+* B` a ring map such that every element of `B` is
associated to (a unit times) the image of an element of `A`. Then any `y`, `z` in `B` have an
idempotent `e` of `A` with `y ∣ f e * z` and `z ∣ (1 - f e) * y` (`IsComparableRing f`). -/
lemma IsTest.isComparableRing_of_associated (h : IsTest A)
    (hf : ∀ y : B, ∃ x : A, Associated (f x) y) : IsComparableRing f := by
  -- Up to units, two elements of `B` are images of elements of `A`, and these are comparable.
  intro y z
  obtain ⟨a, u, rfl⟩ : ∃ a : A, Associated (f a) y := hf y
  obtain ⟨b, v, rfl⟩ : ∃ b : A, Associated (f b) z := hf z
  obtain ⟨e, he_idem, h_dvd_ab, h_dvd_ba⟩ :
      ∃ e : A, IsIdempotentElem e ∧ a ∣ e * b ∧ b ∣ (1 - e) * a := h.isComparableRing a b
  have h_dvd_yz : f a * u ∣ f e * (f b * v) := by
    simpa [← mul_assoc] using f.map_dvd h_dvd_ab
  have h_dvd_zy : f b * v ∣ (1 - f e) * (f a * u) := by
    simpa [← mul_assoc] using f.map_dvd h_dvd_ba
  exact ⟨e, he_idem, h_dvd_yz, h_dvd_zy⟩

open FormalSeries.Variety.IsComparableRing in
/-- If any two elements of `B` are comparable by an idempotent `e` of `A` through `f`, then they are
comparable by the idempotent `f e` of `B` itself. -/
lemma _root_.FormalSeries.Variety.IsComparableRing.id (h : IsComparableRing f) : IsComparableRing (id : B → B) := fun a b ↦
  have ⟨e, he_idem, h_dvd_ab, h_dvd_ba⟩ := h a b
  ⟨f e, he_idem.map f, h_dvd_ab, h_dvd_ba⟩

/-- Every element of the localisation of `A` at `M` is associated to the image of an element
of `A`. -/
lemma exists_associated_localization (y : Localization M) :
    ∃ x : A, Associated (algebraMap A (Localization M) x) y := by
  -- `y = x / s`, so `y` times the unit `s` is `x`
  obtain ⟨⟨x, s⟩, h_eq⟩ := IsLocalization.surj M y
  exact ⟨x, .symm ⟨(map_units (Localization M) s).unit, h_eq⟩⟩

/-- The localisation of a test ring `A` at a submonoid `M` is a test ring. -/
lemma IsTest.localization (h : IsTest A) : IsTest (Localization M) :=
  have : IsReduced A := h.isReduced
  ⟨h.of_isLocalization M,
    (h.isComparableRing_of_associated exists_associated_localization).id, inferInstance⟩

/-- The quotient of a test ring by a radical ideal is a test ring. -/
lemma IsTest.quotient (h : IsTest A) {J : Ideal A} (hJ : J.IsRadical) : IsTest (A ⧸ J) := by
  have h_assoc (y : A ⧸ J) : ∃ x : A, Associated (Ideal.Quotient.mk J x) y :=
    (mk_surjective y).imp fun _ hx ↦ .of_eq hx
  exact ⟨h.of_surjective mk_surjective, (h.isComparableRing_of_associated h_assoc).id,
    J.isRadical_iff_quotient_reduced.mp hJ⟩

/-- Let `A` be a test ring, `p` a prime ideal of `A` and `L` the localisation of `A` at `p`. Then
`L` is an absolutely integrally closed local domain (`IsAbsIntegrallyClosedLocal`), of any two
elements of `L` one divides the other (`PreValuationRing`), and there are an algebraically closed
field `K`, a valuation subring `O` of `K` and an `A`-algebra structure on `O` for which `O` is a
localisation of `A` at `p`. -/
lemma IsTest.exists_valuationSubring_atPrime (h : IsTest A) (p : Ideal A) [p.IsPrime] :
    let L := Localization.AtPrime p
    IsAbsIntegrallyClosedLocal L ∧ PreValuationRing L ∧
    ∃ (K : Type u) (_ : Field K) (_ : IsAlgClosed K) (O : ValuationSubring K) (_ : Algebra A O),
      IsLocalization.AtPrime O p := by
  -- The localisation `L` is a local test ring. There one of `e`, `1 - e` is a unit for every `e`,
  -- so of any two elements one divides the other; being reduced, `L` is then a domain, hence a
  -- valuation ring of its fraction field.
  intro L
  have h_test_L : IsTest L := h.localization
  have h_test_frac : IsTest (FractionRing L) := h_test_L.localization
  obtain ⟨h_aic, h_comp, h_red⟩ := h_test_L
  have h_total (x y : L) : x ∣ y ∨ y ∣ x := by
    obtain ⟨e, he_idem, h_dvd_xy, h_dvd_yx⟩ := h_comp x y
    obtain h_unit | h_unit : IsUnit e ∨ IsUnit (1 - e) := isUnit_or_isUnit_one_sub_self e
    · exact Or.inl (h_unit.dvd_mul_left.mp h_dvd_xy)
    · exact Or.inr (h_unit.dvd_mul_left.mp h_dvd_yx)
  -- `x * y` divides `x ^ 2` or `y ^ 2`, and `L` is reduced, so `L` has no zero divisors
  have h_sq (x y : L) : x * y ∣ x * x ∨ x * y ∣ y * y :=
    (h_total y x).imp (mul_dvd_mul_left x) fun hxy ↦ mul_dvd_mul_right hxy y
  have h_zero {x y : L} (hxy : x * y = 0) : x = 0 ∨ y = 0 := by
    simpa [hxy, ← sq] using h_sq x y
  have : NoZeroDivisors L := ⟨h_zero⟩
  have : IsDomain L := NoZeroDivisors.to_isDomain L
  have h_aic_local : IsAbsIntegrallyClosedLocal L := { h_aic with }
  have : ValuationRing L := iff_dvd_total.mpr ⟨h_total⟩
  -- `L` is the ring of integers `O` of its valuation on `FractionRing L`, which is algebraically
  -- closed as a localisation of the test ring `L`
  let O : ValuationSubring (FractionRing L) := (valuation L (FractionRing L)).valuationSubring
  let e_int : L ≃+* O := equivInteger L (FractionRing L)
  let h_alg : Algebra A O := (e_int.toRingHom.comp (algebraMap A L)).toAlgebra
  have h_loc : IsLocalization.AtPrime O p :=
    (isLocalization_iff_of_ringEquiv p.primeCompl e_int).1 inferInstance
  exact ⟨h_aic_local, inferInstance, FractionRing L, inferInstance, h_test_frac.isAlgClosed, O,
    h_alg, h_loc⟩

end TestRings

end Existence.Variety
end
