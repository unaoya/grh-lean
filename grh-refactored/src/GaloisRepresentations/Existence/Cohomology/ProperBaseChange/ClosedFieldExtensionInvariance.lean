module

public import GaloisRepresentations.Existence.Cohomology.ProperBaseChange.ProperFunctors
public import GaloisRepresentations.Existence.Cohomology.ChernClasses.ChernClass
public import GaloisRepresentations.Existence.Cohomology.ProperBaseChange.SubringSplitting
public import GaloisRepresentations.Existence.Cohomology.ProperBaseChange.ValuativeBaseChange
public import GaloisRepresentations.Existence.Cohomology.Etale.CohomologyAsExt
public import GaloisRepresentations.Existence.Cohomology.Etale.CohomologyFunctoriality
public import GaloisRepresentations.Existence.Cohomology.Etale.TestCohomology
public import GaloisRepresentations.Existence.Cohomology.ProperBaseChange.ConnectedCohomologyTests

/-!
# Invariance under extensions of algebraically closed fields

Cohomology is invariant under algebraically closed field extensions. Vanishing of a class is open on the base.

## Relation to the literature

Source: variant of known. Artin, SGA 4, Exp. XII, 5.1, 5.4 and 5.5 (1973). The model here uses functors on rings and constant mod-ℓ coefficients.
-/

open Analysis ClassField Existence FormalSeries MatrixAlgebra NumberFields PadicHodge UnitaryGroups

@[expose] public section

noncomputable section

namespace Existence.Variety
open FormalSeries.Variety MatrixAlgebra.Variety NumberFields.Variety PadicHodge.Variety

/-!
## Cohomology under extension of algebraically closed fields and open zero sets

Consequences of proper base change (`Existence.Variety.IsProperOver.proper_base_change`) for a functor `W`
proper over `R` (`Existence.Variety.IsProperOver`), with coefficients `ℤ/ℓ` for a prime `ℓ` invertible in
`R`: over an absolutely integrally closed valuation ring a class is determined by the closed fibre,
cohomology does not change under an extension of algebraically closed fields, and over a test ring
the primes at which a class vanishes form an open set.

Here `Existence.Variety.baseChangeOf s a` is the base change `W_S` along `a : R ⟶ S`,
`Existence.Variety.baseChangeTransition` is the map `W_T ⟶ W_S` given by a map `S ⟶ T` over `R`, and
`Existence.Variety.TestCohomology.map` is pull-back of classes.
-/

section FieldExtension

open CategoryTheory RingHom CommRingCat Ideal TestCohomology Subfunctor IsLocalRing Algebra
  PrimeSpectrum Set

/-- If `v'` factors through `v`, a class with coefficients in `Λ` that pulls back to zero along `v`
pulls back to zero along `v'`. -/
lemma TestCohomology.map_eq_zero_of_factors {n : ℕ} {W : CommRingCat ⥤ Type 1} {Λ : Ab}
    {X Z : PointFunctor} {v : W ⟶ X} {v' : Z ⟶ X}
    {x : H (freeAb.obj (testIncl ⋙ X)) (locConstCoeff Λ) n} {w : Z ⟶ W} (h_fac : w ≫ v = v') :
    map Λ (X := W) (Y := X) v n x = 0 → map Λ (X := Z) (Y := X) v' n x = 0 := by
  intro hx
  rw [← h_fac, map_comp, hx, map_zero]

/-- Pull-back of classes along the identity of `X` is the identity. -/
private lemma TestCohomology.map_id_apply {n : ℕ} {Λ : Ab} {X : PointFunctor}
    (x : H (freeAb.obj (testIncl ⋙ X)) (locConstCoeff Λ) n) : map Λ (𝟙 X) n x = x := by
  simp [TestCohomology.map, mapOnTests]

/-- Let `W` be a functor on rings that is proper over `R` through `s` (`hs`: closed diagonal and a
valuative criterion), `ℓ` a prime invertible in `R` (`hℓ`), and `A` an absolutely integrally closed
local domain (every monic polynomial of positive degree has a root) that is a valuation ring
(`PreValuationRing A`), with a ring map `a : R ⟶ A`. The residue map `A → κ` onto the residue field
of `A` induces a map `W_κ → W_A` of base changes (`baseChangeTransition`), and pull-back along it is
injective on `Hⁿ(–, ℤ/ℓ)`, the cohomology of functors on rings computed on test rings with locally
constant coefficients `ℤ/ℓ`: a class on `W_A` is determined by its restriction to the closed
fibre. -/
lemma IsProperOver.injective_map_residue {ℓ n : ℕ} {W : CommRingCat ⥤ Type 1} [ThePrime ℓ]
    {R : CommRingCat} {s : W ⟶ reprBy R} (hs : IsProperOver s) (hℓ : IsUnit (ℓ : R)) {A : Type}
    [CommRing A] [IsAbsIntegrallyClosedLocal A] [PreValuationRing A] {a : R ⟶ of A} :
    Function.Injective
      (TestCohomology.map ⟨ZMod ℓ⟩ (baseChangeTransition s (ofHom (residue A)) (a := a) rfl)
        n) := by
  -- By proper base change, restriction to the closed fibre `X₀` of `W_A` (the points that kill the
  -- maximal ideal) is injective, and the inclusion of `X₀` factors through `res : W_κ ⟶ W_A`.
  let pr : baseChangeOf s a ⟶ reprBy (of A) := fibreProd.snd s (reprMap a)
  let X₀ : Subfunctor (baseChangeOf s a) := zeroPoints pr (maximalIdeal A)
  let res : baseChangeOf s (a ≫ ofHom (residue A)) ⟶ baseChangeOf s a :=
    baseChangeTransition s (ofHom (residue A)) rfl
  have h_proper : IsProperOver pr := hs.baseChange a
  have hℓ_unit : IsUnit (ℓ : A) := by simpa using hℓ.map a.hom
  have h_equiv : IsTestCohomEquiv ⟨ZMod ℓ⟩ X₀.ι := h_proper.proper_base_change hℓ_unit
  have h_inj : Function.Injective (map ⟨ZMod ℓ⟩ X₀.ι n) := (h_equiv n).injective
  -- The ring map `A → B` of a point of `X₀` kills the maximal ideal, so it factors through `κ`.
  let fromResidue {B : CommRingCat} (y : X₀.toFunctor.obj B) : of (ResidueField A) ⟶ B :=
    ofHom (Ideal.Quotient.lift (maximalIdeal A) (baseRingMap pr y.val).hom y.property)
  -- `w` keeps the point of `W` and replaces the ring map `A → B` by `fromResidue y`.
  let w : X₀.toFunctor ⟶ baseChangeOf s (a ≫ ofHom (residue A)) :=
    { app B := ↾fun y ↦
        ⟨((fibreProd.fst s (reprMap a)).app B y.val, ⟨fromResidue y⟩), y.val.property⟩
      naturality B B' f := by
        -- Both sides have the same point of `W`, and their ring maps agree on each residue class.
        ext y
        exact baseChangeOf.ext rfl (residue_surjective.forall.mpr fun _ ↦ rfl) }
  have h_fac : w ≫ res = X₀.ι := rfl
  intro x y (hxy : map ⟨ZMod ℓ⟩ res n x = map ⟨ZMod ℓ⟩ res n y)
  apply h_inj
  calc map ⟨ZMod ℓ⟩ X₀.ι n x
      = map ⟨ZMod ℓ⟩ w n (map ⟨ZMod ℓ⟩ res n x) := by rw [← h_fac, map_comp]
    _ = map ⟨ZMod ℓ⟩ w n (map ⟨ZMod ℓ⟩ res n y) := by rw [hxy]
    _ = map ⟨ZMod ℓ⟩ X₀.ι n y := by rw [← h_fac, map_comp]

variable {ℓ n : ℕ} {W : CommRingCat ⥤ Type 1} [ThePrime ℓ] {R S T : CommRingCat} {s : W ⟶ reprBy R}

/-- Invariance under extension of algebraically closed fields. Let `W` be a functor on rings that is
proper over `R` (`hs`: closed diagonal and a valuative criterion over valuation rings of
algebraically closed fields), and `ℓ` a prime invertible in `R` (`hℓ`). Let `S`, `T` be fields that
are absolutely integrally closed, that is, algebraically closed, with ring maps `a : R ⟶ S`,
`b : R ⟶ T` and `φ : S ⟶ T` over `R` (`h_comp`). Then the map `W_T → W_S` of base changes induced by
`φ` is an isomorphism on cohomology with coefficients `ℤ/ℓ` in every degree, where cohomology of
functors on rings is computed on test rings with locally constant coefficients. -/
lemma IsProperOver.isTestCohomEquiv_field_extension (hs : IsProperOver s) (hℓ : IsUnit (ℓ : R))
    {a : R ⟶ S} {b : R ⟶ T} {φ : S ⟶ T} (h_comp : a ≫ φ = b) (hS : IsField S) (hT : IsField T)
    (hS_aic : IsAbsIntegrallyClosed S) (hT_aic : IsAbsIntegrallyClosed T) :
    IsTestCohomEquiv ⟨ZMod ℓ⟩ (baseChangeTransition s φ h_comp) := by
  -- Classes on `W_T`, and their vanishing, come from the finitely generated `S`-subalgebras `A t`
  -- of `T`, and these have `S`-points `β t` by the Nullstellensatz.
  subst h_comp
  intro n
  algebraize [φ.hom]
  let hS_field : Field S := hS.toField
  let hT_field : Field T := hT.toField
  have hS_closed : IsAlgClosed S := hS_aic.isAlgClosed
  have hT_closed : IsAlgClosed T := hT_aic.isAlgClosed
  let A (t : Finset T) : Subalgebra S T := adjoin S t
  let α (t : Finset T) : S ⟶ of (A t) := ofHom (algebraMap S (A t))
  have (t : Finset T) : Algebra.FiniteType S (A t) := .adjoin_of_finite t.finite_toSet
  have β (t : Finset T) : A t →ₐ[S] S := (nullstellensatz_exists_le_ker bot_ne_top).choose
  -- The maps `W_T ⟶ W_(A t) ⟶ W_S`, and the section `W_S ⟶ W_(A t)` given by the point `β t`;
  -- `fib b` is `W_B`.
  let fib {B : CommRingCat} (b : R ⟶ B) : CommRingCat ⥤ Type 1 := Variety.baseChangeOf s b
  let inc (t : Finset T) : fib (a ≫ φ) ⟶ fib (a ≫ α t) :=
    baseChangeTransition s (ofHom (A t).val.toRingHom) rfl
  let prj (t : Finset T) : fib (a ≫ α t) ⟶ fib a := baseChangeTransition s (α t) rfl
  have h_section (t : Finset T) : (a ≫ α t) ≫ ofHom (β t).toRingHom = a :=
    congr(a ≫ ofHom $((β t).comp_algebraMap))
  let sec (t : Finset T) : fib a ⟶ fib (a ≫ α t) :=
    baseChangeTransition s (ofHom (β t).toRingHom) (h_section t)
  -- Continuity: the cohomology of `W_T` is the filtered colimit of that of the `W_(A t)`: a class
  -- on `W_(A t)` that dies on `W_T` dies at a later stage, and each class comes from some stage.
  obtain ⟨h_dies, h_comes⟩ :=
    (hs.isCohomContinuous (Λ := ⟨ZMod ℓ⟩)).isFilteredColimit_adjoin s T a n
  refine ⟨(injective_iff_map_eq_zero _).mpr fun x hx ↦ ?_, fun y ↦ ?_⟩
  · -- A class that dies on `W_T` dies on some `W_(A t)`; pull back along the section.
    obtain ⟨t, f, ht⟩ := h_dies ∅ (map _ (prj ∅) n x) ((map_comp _ (prj ∅) x).symm.trans hx)
    rw [← TestCohomology.map_id_apply x]
    refine map_eq_zero_of_factors (w := sec t) ?_ ((map_comp ..).trans ht)
    ext
    exact baseChangeOf.ext rfl fun c ↦ congrArg _ ((β t).commutes c)
  · -- A class on `W_T` comes from some `x` on `W_(A t)`. Take a valuation ring `V ⊇ A t` of `T`
    -- whose maximal ideal contains the kernel of `β t`.
    obtain ⟨t, x, rfl⟩ : ∃ t x, map ⟨ZMod ℓ⟩ (inc t) n x = y := h_comes y
    obtain ⟨V, hV, h_ker⟩ : ∃ V : ValuationSubring T, (A t).toSubring ≤ V.toSubring ∧
        (A t).toSubring.subtype '' RingHom.ker (β t) ⊆ V.nonunits :=
      image_subset_nonunits_valuationSubring _ (RingHom.ker_ne_top (β t))
    let i : of (A t) ⟶ of V := ofHom (Subring.inclusion hV)
    let toA : fib (a ≫ α t ≫ i) ⟶ fib (a ≫ α t) := baseChangeTransition s i rfl
    let toS : fib (a ≫ α t ≫ i) ⟶ fib a := baseChangeTransition s (α t ≫ i) rfl
    -- As `c - β t c` lies in that kernel, `A t → V` and `A t → S → V` agree in the residue field of
    -- `V`. So `x` and its pull-back along the section have the same image on the fibre over that
    -- field, hence on `W_V` by `injective_map_residue`.
    have h_agree : map ⟨ZMod ℓ⟩ toS n (map _ (sec t) n x) = map _ toA n x := by
      apply hs.injective_map_residue hℓ
      simp only [← map_comp]
      congr 2
      ext
      refine baseChangeOf.ext rfl fun c ↦
        congrArg _ (Ideal.Quotient.eq.mpr (V.coe_mem_nonunits_iff.mp ?_))
      exact h_ker ⟨_, (RingHom.sub_mem_ker_iff _).mpr ((β t).commutes _), rfl⟩
    -- Pull this equality back to the generic fibre `W_T` of `W_V`.
    let gen : fib (a ≫ φ) ⟶ fib (a ≫ α t ≫ i) := baseChangeTransition s (ofHom V.subtype) rfl
    refine ⟨map _ (sec t) n x, ?_⟩
    calc _ = map _ gen n (map _ toS n (map _ (sec t) n x)) := map_comp gen toS _
      _ = map _ gen n (map _ toA n x) := congrArg _ h_agree
      _ = map _ (inc t) n x := (map_comp gen toA x).symm

/-- If every element of `I` divides `b`, then the points at which `b` becomes a unit lie among
the points at which every element of `I` becomes a unit. -/
private lemma unitPoints_singleton_le_of_forall_dvd {X : PointFunctor} {B : CommRingCat}
    (p : X ⟶ reprBy B) {I : Set B} {b : B} (hb : ∀ c ∈ I, c ∣ b) :
    unitPoints p {b} ≤ unitPoints p I :=
  fun _ _ hy c hc ↦ isUnit_of_dvd_unit (map_dvd _ (hb c hc)) (hy b rfl)

/-- If a class vanishes on the points at which every element of `I` becomes a unit, and every
element of `I` divides `d`, then it vanishes on the points at which `d` becomes a unit. -/
private lemma map_unitPoints_ι_eq_zero_of_forall_dvd {Λ : Ab} {X : PointFunctor} {B : CommRingCat}
    {p : X ⟶ reprBy B} {x : H (freeAb.obj (testIncl ⋙ X)) (locConstCoeff Λ) n} {I : Set B} {d : B}
    (hd : ∀ c ∈ I, c ∣ d) (hI : map Λ (unitPoints p I).ι n x = 0) :
    map Λ (unitPoints p {d}).ι n x = 0 :=
  map_eq_zero_of_factors (homOfLe_ι (unitPoints_singleton_le_of_forall_dvd p hd)) hI

/-- Let `T` be a test ring with a ring map `a : R ⟶ T`, and `x` a class in `Hⁿ(W_T, ℤ/ℓ)`. If `x`
vanishes on the points of `W_T` at which `b` becomes a unit and on those at which `c` becomes a
unit, then it vanishes on the points at which `b + c` becomes a unit. -/
private lemma map_unitPoints_ι_add_eq_zero {T : TestRing} {a : R ⟶ of T.obj}
    {x : H (freeAb.obj (testIncl ⋙ baseChangeOf s a)) (locConstCoeff ⟨ZMod ℓ⟩) n} {b c : T.obj}
    (hb : map ⟨ZMod ℓ⟩ (unitPoints (fibreProd.snd s (reprMap a)) {b}).ι n x = 0)
    (hc : map ⟨ZMod ℓ⟩ (unitPoints (fibreProd.snd s (reprMap a)) {c}).ι n x = 0) :
    map ⟨ZMod ℓ⟩ (unitPoints (fibreProd.snd s (reprMap a)) {b + c}).ι n x = 0 := by
  -- An idempotent `e` with `b ∣ e * c` and `c ∣ (1 - e) * b` cuts the points where `b + c` is a
  -- unit into two disjoint pieces, on one of which `c` is a unit and on the other `b`. By
  -- Mayer–Vietoris a class there is determined by its restrictions to the two pieces.
  let U : Set T.obj → Subfunctor (baseChangeOf s a) := unitPoints (fibreProd.snd s (reprMap a))
  obtain ⟨e, he, h_bc, h_cb⟩ : ∃ e : T.obj, IsIdempotentElem e ∧ b ∣ e * c ∧ c ∣ (1 - e) * b :=
    T.property.isComparableRing b c
  -- `P d` is the set of points at which `(1 - d) * (b + c)` is a unit.
  let P (d : T.obj) : Subfunctor (baseChangeOf s a) := U {(1 - d) * (b + c)}
  have h_piece (d : T.obj) : P d ≤ U {b + c} := unitPoints_singleton_le_of_forall_dvd _ (by simp)
  -- On the intersection `(1 - e) * (b + c)` and `e * (b + c)` are units, but their product is zero:
  -- only the zero ring has such points.
  have h_disj (B : CommRingCat) (k : (P e ⊓ P (1 - e)).toFunctor.obj B) : (0 : B) = 1 := by
    obtain ⟨hk_e, hk_one_sub⟩ := k.property
    have h_prod_eq : (1 - e) * (b + c) * ((1 - (1 - e)) * (b + c)) = 0 := by
      grind [IsIdempotentElem]
    have h_unit := (hk_e _ rfl).mul (hk_one_sub _ rfl)
    rwa [← map_mul, h_prod_eq, map_zero, isUnit_zero_iff] at h_unit
  -- A point of `U {b + c}` that kills `d` lies in `P d`, and the points that kill `e` or `1 - e`
  -- are dense.
  have h_mem_piece {B : CommRingCat} (y : (baseChangeOf s a).obj B) (d : T.obj)
      (hy : IsUnit (baseRingMap (fibreProd.snd s (reprMap a)) y (b + c)))
      (hd : baseRingMap (fibreProd.snd s (reprMap a)) y d = 0) : y ∈ (P d).obj B := by
    rintro _ rfl
    simpa [hd] using hy
  have h_dense : IsCohomDense (locConstCoeff ⟨ZMod ℓ⟩)
      (((P e ⊔ P (1 - e)).preimage (U {b + c}).ι).whisker testIncl) := by
    -- the structure map `T → B` of a point, as a morphism of test rings
    let toT : testIncl ⋙ (U {b + c}).toFunctor ⟶ reprBy T :=
      .mk fun _ ↦ ↾fun y ↦ ⟨⟨baseRingMap (fibreProd.snd s (reprMap a)) y.val⟩⟩
    refine .of_preimage_le (hasPartitions_locConstCoeff.isCohomDense_partition (A := T) _ he)
      toT fun _ y k ↦ ?_
    exact k.imp (h_mem_piece y.val e (y.property _ rfl))
      (h_mem_piece y.val (1 - e) (y.property _ rfl))
  -- `c` divides `(1 - e) * (b + c)`, and `b` divides `e * (b + c)`
  have h_c_dvd : c ∣ (1 - e) * (b + c) := by simp [h_cb, mul_add, dvd_add]
  have h_b_dvd : b ∣ (1 - (1 - e)) * (b + c) := by simp [h_bc, mul_add, dvd_add]
  -- By Mayer–Vietoris it is enough that the restrictions of the class to both pieces vanish.
  have h_restrict_inj := (mayer_vietoris_bijective (Λ := ⟨ZMod ℓ⟩) (h_piece e) (h_piece (1 - e))
    h_dense n h_disj).injective
  refine (map_eq_zero_iff _ h_restrict_inj).mp (Prod.ext ?_ ?_)
  · exact (H.map_map ..).trans (map_unitPoints_ι_eq_zero_of_forall_dvd (by simpa using h_c_dvd) hc)
  · exact (H.map_map ..).trans (map_unitPoints_ι_eq_zero_of_forall_dvd (by simpa using h_b_dvd) hb)

/-- For a class `x` on `W_T`, the ideal of the `b ∈ T` such that `x` vanishes on the points of
`W_T` at which `b` becomes a unit. -/
private def unitVanishingIdeal (T : TestRing) (a : R ⟶ of T.obj)
    (x : H (freeAb.obj (testIncl ⋙ baseChangeOf s a)) (locConstCoeff ⟨ZMod ℓ⟩) n) :
    Ideal T.obj where
  carrier := {b : T.obj | map ⟨ZMod ℓ⟩ (unitPoints (fibreProd.snd s (reprMap a)) {b}).ι n x = 0}
  add_mem' hb hc := map_unitPoints_ι_add_eq_zero hb hc
  -- no point makes `0` a unit except over the zero ring
  zero_mem' := hasPartitions_locConstCoeff.eq_zero_of_zero_ring (by simp [unitPoints]) ..
  smul_mem' _ _ hb := map_unitPoints_ι_eq_zero_of_forall_dvd (by simp) hb

/-- Let `W` be proper over `R`, `ℓ` a prime invertible in `R`, `T` a test ring with a ring map
`a : R ⟶ T`, and `x` a class on `W_T` that restricts to zero on the base change to the residue
field at a prime `P` of `T`. Then for some `b ∉ P` the class `x` vanishes on the points of `W_T`
at which `b` becomes a unit. -/
private lemma exists_notMem_map_unitPoints_ι_eq_zero_of_map_residue_eq_zero (hs : IsProperOver s)
    (hℓ : IsUnit (ℓ : R)) {T : TestRing} {a : R ⟶ of T.obj}
    {x : H (freeAb.obj (testIncl ⋙ baseChangeOf s a)) (locConstCoeff ⟨ZMod ℓ⟩) n}
    (P : PrimeSpectrum T.obj)
    (hP : map ⟨ZMod ℓ⟩
      (baseChangeTransition s (ofHom (algebraMap T.obj P.asIdeal.ResidueField)) (a := a) rfl) n
      x = 0) :
    ∃ b ∉ P.asIdeal, map ⟨ZMod ℓ⟩ (unitPoints (fibreProd.snd s (reprMap a)) {b}).ι n x = 0 := by
  -- The class vanishes over the local ring at `P` by `injective_map_residue`, so on `U M` for the
  -- complement `M` of `P`; by continuity it vanishes on `U t` for a finite `t ⊆ M`; take
  -- `b = ∏ t`.
  let U : Set T.obj → Subfunctor (baseChangeOf s a) := unitPoints (fibreProd.snd s (reprMap a))
  let M : Submonoid T.obj := P.asIdeal.primeCompl
  obtain ⟨h_aic_local, h_valuation, -⟩ := T.property.exists_valuationSubring_atPrime P.asIdeal
  let loc : baseChangeOf s (a ≫ ofHom (algebraMap T.obj (Localization M))) ⟶ baseChangeOf s a :=
    baseChangeTransition s (ofHom (algebraMap T.obj (Localization M))) rfl
  -- the residue field of the local ring at `P` is that of `P`
  have h_loc : map ⟨ZMod ℓ⟩ loc n x = 0 := hs.injective_map_residue hℓ (by simpa [← map_comp])
  -- `loc` is the pull-back of the localisation map, whose image holds the points inverting `M`.
  obtain ⟨w, h_fac⟩ : ∃ w, w ≫ loc = (U M).ι := by
    let pr : baseChangeOf s a ⟶ reprBy (of T.obj) := fibreProd.snd s (reprMap a)
    have h_pb : IsPullback (fibreProd.snd ..) loc (reprMap (ofHom (algebraMap ..))) pr :=
      isPullback_fibreProd.of_bot rfl isPullback_fibreProd
    let toImage := fromPreimage _ pr ≫ homOfLe (unitPoints_le_range_reprMap (Localization M) M)
    exact ⟨_, h_pb.lift_snd _ (U M).ι
      ((Category.assoc ..).trans
        (toImage ≫= IsIso.inv_hom_id_assoc (toRange (uliftCoyoneda.map _)) (ι _)))⟩
  have h_rep (I : Set T.obj) : IsRelAffine (U I).ι :=
    isRelAffine_ι_of_forall_map_mem_iff fun y ↦
      ⟨∅, baseRingMap (fibreProd.snd s (reprMap a)) y '' I, by simp [U, unitPoints]⟩
  have h_anti_U : Antitone U := fun _I _I' h_le _C _y hy c hc ↦ hy c (h_le hc)
  -- `U M` is the intersection of the `U t`, so its cohomology is the filtered colimit of theirs
  have h_cont := ((hs.baseChange a).isCohomContinuous
    (Λ := ⟨ZMod ℓ⟩)).isFilteredColimit_antitoneFamily h_anti_U h_rep
    (D := (monotone_image.comp (@Finset.coeEmb M).monotone).functor)
    (m := ⟨M, .mk fun _ ↦ ⟨⟨image_val_subset⟩⟩⟩) (fun hy c hc ↦ hy {⟨c, hc⟩} c (by simp)) (n := n)
  have h_M : map ⟨ZMod ℓ⟩ (U M).ι n x = 0 := map_eq_zero_of_factors h_fac h_loc
  obtain ⟨t, _, ht⟩ := h_cont.1 ∅ (map _ (ι _) n x) ((map_comp ..).symm.trans h_M)
  have h_fin : map ⟨ZMod ℓ⟩ (U (Subtype.val '' (t : Set M))).ι n x = 0 :=
    ((map_comp _ (ι _) x).trans ht :)
  have h_dvd_prod : ∀ d ∈ Subtype.val '' (t : Set M), d ∣ ∏ c ∈ t, (c : T.obj) :=
    forall_mem_image.mpr fun _ ↦ t.dvd_prod_of_mem _
  exact ⟨∏ c ∈ t, (c : T.obj), M.prod_mem fun c _ ↦ c.property,
    map_unitPoints_ι_eq_zero_of_forall_dvd h_dvd_prod h_fin⟩

/-- Let `W` be proper over `R` (`hs`), `ℓ` a prime invertible in `R` (`hℓ`), `T` a test ring
(absolutely integrally closed and reduced, with any two elements comparable for divisibility after
a splitting by an idempotent) with a ring map `a : R ⟶ T`, and `x` a class in
`Hⁿ(W_T, ℤ/ℓ)`. Let `z` be the set of primes `P` of `T` such that `x` restricts to zero on the
base change to the residue field `κ(P)`. Then `z` is open in `Spec T`, and if `z` is all of
`Spec T`, then `x = 0`. -/
lemma IsProperOver.isOpen_zero_set_and_eq_zero (hs : IsProperOver s) (hℓ : IsUnit (ℓ : R))
    (T : TestRing) {a : R ⟶ of T.obj}
    {x : H (freeAb.obj (testIncl ⋙ baseChangeOf s a)) (locConstCoeff ⟨ZMod ℓ⟩) n} :
    let z := {P : PrimeSpectrum T.obj | TestCohomology.map ⟨ZMod ℓ⟩
      (baseChangeTransition s (ofHom (algebraMap T.obj P.asIdeal.ResidueField)) (a := a) rfl) n
        x = 0}
    IsOpen z ∧ (z = univ → x = 0) := by
  -- The `b` such that `x` vanishes where `b` is invertible form an ideal `J` of `T`, and `z` is the
  -- complement of the zero locus of `J`.
  intro z
  let J : Ideal T.obj := unitVanishingIdeal T a x
  have hz : z = (zeroLocus J)ᶜ := by
    ext P
    rw [mem_compl_iff, mem_zeroLocus, not_subset]
    constructor
    · intro hP
      obtain ⟨b, hbP, hb⟩ :=
        exists_notMem_map_unitPoints_ι_eq_zero_of_map_residue_eq_zero hs hℓ P hP
      exact ⟨b, hb, hbP⟩
    · -- If `b ∉ P` then `b` is a unit in the residue field, so at every point of the fibre.
      rintro ⟨b, hb, hbP⟩
      have hb_unit : IsUnit (algebraMap T.obj P.asIdeal.ResidueField b) :=
        Ne.isUnit (algebraMap_residueField_eq_zero.not.mpr hbP)
      refine map_eq_zero_of_factors (lift_ι _ ?_) hb
      rintro _ _ ⟨y, rfl⟩ _ rfl
      -- the point `y` comes with a ring map out of the residue field, which keeps `b` a unit
      exact hb_unit.map y.val.snd.down.hom
  refine ⟨by simpa only [hz] using (isClosed_zeroLocus _).isOpen_compl, fun h_univ ↦ ?_⟩
  -- If `x` vanishes at every prime, the zero locus of `J` is empty, so `1 ∈ J`; and `1` is a
  -- unit at every point.
  have h_empty : zeroLocus (J : Set T.obj) = ∅ := compl_univ_iff.mp (hz.symm.trans h_univ)
  have h_one : map ⟨ZMod ℓ⟩ (unitPoints (fibreProd.snd s (reprMap a)) {1}).ι n x = 0 :=
    (eq_top_iff_one J).mp (zeroLocus_empty_iff_eq_top.mp h_empty)
  rw [← TestCohomology.map_id_apply x]
  exact map_eq_zero_of_factors (lift_ι (𝟙 _) fun _ _ ↦ by simp [unitPoints]) h_one

end FieldExtension

end Existence.Variety
