module

public import GaloisRepresentations.Existence.Cohomology.ProperBaseChange.ProperFunctors
public import GaloisRepresentations.Existence.Cohomology.ChernClasses.ChernClass
public import GaloisRepresentations.Existence.Cohomology.ProperBaseChange.SubringSplitting
public import GaloisRepresentations.Existence.Cohomology.Etale.CohomologyAsExt
public import GaloisRepresentations.Existence.Cohomology.Etale.CohomologyFunctoriality
public import GaloisRepresentations.Existence.Cohomology.Etale.TestCohomology
public import GaloisRepresentations.Existence.Cohomology.ProperBaseChange.ConnectedCohomologyTests
public import GaloisRepresentations.Existence.Cohomology.ProperBaseChange.FilteredCohomologyColimits
public import GaloisRepresentations.Existence.Cohomology.ProperBaseChange.ValuativeCohomologyDensity

/-!
# Proper base change over absolutely integrally closed valuation rings

A reduction to places and a Mayer–Vietoris splitting compare cohomology with the closed fibre.

## Relation to the literature

Source: variant of known. Artin, SGA 4, Exp. XII, 5.1, 5.4 and 5.5 (1973). The model here uses functors on rings and constant mod-ℓ coefficients.

Known result: Proper base change and invariance under extension of algebraically closed fields. Here
the coefficients are constant F_ℓ, the base is an absolutely integrally closed valuation ring, and
properness of a functor (`Existence.Variety.IsProperOver`) means a closed diagonal and a valuative
criterion. The proof reduces to spaces of places of a field and then uses Zorn's lemma on subrings
with a Mayer–Vietoris splitting, together with Kummer theory. Source: Artin, SGA 4 Exp. XII 5.1,
5.4, 5.5 (1973); Stacks Project Tag 095S; reduction to spaces of places as in Scholze, Étale
cohomology of diamonds (2017), Thm 19.2 and Lemma 19.4, after Huber, Math. Ann. 295 (1993).
-/

open Analysis ClassField Existence FormalSeries MatrixAlgebra NumberFields PadicHodge UnitaryGroups

@[expose] public section

noncomputable section

/-!
## Proper base change over absolutely integrally closed valuation rings

Proper base change for ℤ/ℓ-cohomology on test rings. The proof works on spaces of places:
* `ResiduePlace.ValuativeLift s ξ`: for a point `ξ ∈ Y(P)`, with `P` absolutely flat with
  algebraically closed residue fields, a lift of `ξ` to the product of the valuation rings of all
  places of `P`.
* `ResiduePlace.placeSpace z`, `ResiduePlace.placeSpaceMap z`: its space of places, mapping to `Y`;
  `placeGraph x` is the ring of pairs `(t, c)` such that the place `x` gives `t ∈ P` the value `c`.
* `ResiduePlace.killingPlaces z q`: the places that give every element of the ideal `q` the value
  `0`; for `q` maximal, `ResiduePlace.placesFiniteOn z J B` are those among them that are finite
  on the subring `B` of the residue field at `q` and whose structure map kills the ideal `J`.
* `IsAcyclicOver σ Λ`: for `σ : T → h_B` on test rings, the locally constant functions on the
  spectrum of `B` give `H⁰(T, Λ)`, and `Hⁿ(T, Λ) = 0` for `n > 0`.
-/

section ProperBaseChange2

open CategoryTheory CommRingCat Subfunctor IsLocalRing Ideal Quotient Existence.Variety FormalSeries.Variety MatrixAlgebra.Variety NumberFields.Variety PadicHodge.Variety ResiduePlace
  absIntegrallyClosedSubrings Filter Comparison ULift Functor Subring RingHom

open FormalSeries.Variety MatrixAlgebra.Variety NumberFields.Variety PadicHodge.Variety in
/-- Let `γ : D → F` be a ring map to a field, where of any two elements of `D` one divides the
other, and let `c` be a nonempty directed family in `absIntegrallyClosedSubrings γ` (the absolutely
integrally closed subrings of `F` that contain the image of `γ`). Then the union `S` of the family
is again in `absIntegrallyClosedSubrings γ`: there is a cocone `m` over the family with vertex `S`.
Moreover, for an ideal `J` of `D` and an abelian group `Λ`, the locally constant `Λ`-valued
functions on the spectrum of `S / J S` are the colimit of those on the spectra of `B / J B` for the
members `B` of the family. -/
lemma Existence.Variety.absIntegrallyClosedSubrings.exists_cocone_iSup {Λ : Ab} {F : Type} [Field F]
    {D : CommRingCat} [PreValuationRing D] (J : Ideal D) {γ : D →+* F}
    (c : Set (absIntegrallyClosedSubrings γ)) [hc : IsDirectedOrder c] [hne : Nonempty c] :
    ∃ m : Limits.Cocone (Subtype.mono_coe fun B : absIntegrallyClosedSubrings γ ↦ B ∈ c).functor,
      -- (a) the vertex is the union of the family
      m.pt.val = ⨆ B : c, B.val.val ∧
      -- (b) locally constant functions on the spectrum modulo `J` turn it into a colimit
      IsFilteredColimit ((quotientFunctor J γ ⋙ locConstSpec Λ).mapCocone m) := by
  let φ (B : c) : Subring F := B.val.val
  have h_mem (B : c) : γ.range ≤ φ B ∧ IsAbsIntegrallyClosed (φ B) := B.val.prop
  -- An element of the union lies in all large members, hence so do finitely many elements.
  have h_ev (x : ↥(iSup φ)) : ∀ᶠ B : c in atTop, x.val ∈ φ B := by
    obtain ⟨B, hB⟩ := (mem_iSup_of_directed hc.directed).mp x.prop
    exact eventually_atTop.mpr ⟨B, fun B' hBB' ↦ hBB' hB⟩
  have h_aic : IsAbsIntegrallyClosed ↥(iSup φ) := by
    refine ⟨fun p ↦ ?_⟩
    obtain ⟨B, hB⟩ : ∃ B : c, ∀ y ∈ p.coeffs, (y : F) ∈ φ B :=
      (p.coeffs.eventually_all.mpr fun y _ ↦ h_ev y).exists
    exact (h_mem B).2.exists_root_of_coeffs_subset_range (f := inclusion (le_iSup φ B))
      fun y hy ↦ ⟨⟨y, hB y hy⟩, rfl⟩
  let S : absIntegrallyClosedSubrings γ :=
    ⟨iSup φ, le_iSup_of_le hne.some (h_mem hne.some).1, h_aic⟩
  -- It is enough that `S / J S` is the colimit of the rings `B / J B`; check this on elements.
  refine ⟨⟨S, .mk fun B ↦ ⟨⟨le_iSup φ B⟩⟩⟩, rfl,
    isFilteredColimit_locConstSpec (c := (quotientFunctor J γ).mapCocone _) ?_ ?_⟩
  · rintro ⟨x⟩
    exact (h_ev x).exists.imp fun B hB ↦ ⟨⟦⟨x, hB⟩⟧, rfl⟩
  · -- An element `x` of `B` that lies in `J S` is `γ a * f` with `a ∈ J` and `f ∈ S`, so it lies in
    -- `J B'` for any member `B'` above `B` that contains `f`.
    rintro B ⟨x⟩ hx
    obtain ⟨a, ha, f, hf⟩ := exists_map_dvd_of_mem_map (eq_zero_iff_mem.mp hx)
    have hf_val : (x : F) = γ a * f := congrArg Subtype.val hf
    obtain ⟨B', hfB', hBB'⟩ : ∃ B' : c, f.val ∈ φ B' ∧ B ≤ B' :=
      ((h_ev f).and (eventually_ge_atTop B)).exists
    let f' : φ B' := ⟨f.val, hfB'⟩
    refine ⟨B', hBB'.hom, eq_zero_iff_mem.mpr (mem_of_dvd _ ⟨f', ?_⟩ (mem_map_of_mem _ ha))⟩
    exact Subtype.ext hf_val

section ValueMap

variable {Y : PointFunctor} {D P : CommRingCat} {s : Y ⟶ reprBy D} {ξ : Y.obj P}
  {z : ValuativeLift s ξ} {q : Ideal P} [q.IsMaximal] {J : Ideal D}

open FormalSeries.Variety MatrixAlgebra.Variety NumberFields.Variety PadicHodge.Variety in
/-- For a place `y` with values in `C` that vanishes on the maximal ideal `q` of `P`, the ring map
from `finiteValueSubring z y` to `C` that sends the residue of `t` to the value of `y` at `t`. It
is well defined: a pair `(t, c)` of the graph `placeGraph y` with `t ∈ q` has `c = 0`. -/
def Existence.Variety.ResiduePlace.residueValue {C : CommRingCat} (y : killingPlaces z q C) :
    finiteValueSubring z y →+* C :=
  .liftOfSurjective _ (rangeRestrict_surjective _)
    ⟨(snd P C).domRestrict (placeGraph y.val), fun w hw ↦
      placeGraph_unique w.prop
        (y.prop w.val.1 ((ker_algebraMap_residueField q).le
          (congrArg Subtype.val (RingHom.mem_ker.mp hw))))⟩

open FormalSeries.Variety MatrixAlgebra.Variety NumberFields.Variety PadicHodge.Variety in
/-- `residueValue y` sends the residue of `t` to `c` when `(t, c)` lies in the graph of `y`. -/
private lemma Existence.Variety.ResiduePlace.residueValue_apply {C : CommRingCat}
    {y : killingPlaces z q C} {t : P} {c : C} (h_graph : (t, c) ∈ placeGraph y.val) :
    residueValue y ⟨_, ⟨(t, c), h_graph⟩, rfl⟩ = c :=
  liftOfSurjective_comp_apply ..

open FormalSeries.Variety MatrixAlgebra.Variety NumberFields.Variety PadicHodge.Variety in
/-- For a place `x` that is finite on `B` and kills `J`, the restriction of `residueValue x` to `B`
kills the ideal `J B`. -/
lemma Existence.Variety.ResiduePlace.extendedIdeal_le_ker_residueValue_comp
    {B : absIntegrallyClosedSubrings ((algebraMap P q.ResidueField).comp (baseRingMap s ξ).hom)}
    {C : CommRingCat} (x : (placesFiniteOn z J B.val).toFunctor.obj C) :
    extendedIdeal J ((algebraMap P q.ResidueField).comp (baseRingMap s ξ).hom) B ≤
      RingHom.ker ((residueValue x.val).comp (B.val.inclusion x.prop.right)) :=
  map_le_of_le_comap (K := ker _) fun a ha ↦
    (residueValue_apply (baseRingMap_mem_placeGraph a)).trans (x.prop.left a ha)

open FormalSeries.Variety MatrixAlgebra.Variety NumberFields.Variety PadicHodge.Variety in
/-- The value map. Let `s : Y → h_D`, let `z` be a valuative lift of `ξ ∈ Y(P)`, let `q` be a
maximal ideal of `P`, `J` an ideal of `D`, and `B` a ring in `absIntegrallyClosedSubrings` for the
map from `D` to the residue field at `q`. A place `x` with values in `C` that is finite on `B` and
kills `J` gives a ring map `B / J B → C`, naturally in `C`, which sends the class of the residue
of `t` to the value of `x` at `t` (`ResiduePlace.baseRingMap_valueMap_mk`). -/
def Existence.Variety.ResiduePlace.valueMap {Y : PointFunctor} {D P : CommRingCat} {s : Y ⟶ reprBy D}
    {ξ : Y.obj P} {q : Ideal P} [q.IsMaximal] (z : ValuativeLift s ξ) (J : Ideal D)
    (B : absIntegrallyClosedSubrings ((algebraMap P q.ResidueField).comp (baseRingMap s ξ).hom)) :
    (placesFiniteOn z J B.val).toFunctor ⟶ reprBy ((quotientFunctor J _).obj B) where
  app C := ↾fun x ↦ ⟨ofHom (lift _ ((residueValue x.val).comp (B.val.inclusion x.prop.right))
    (extendedIdeal_le_ker_residueValue_comp x))⟩
  naturality C C' k := by
    -- A map of rings of values carries the graph of `x` into that of its image.
    ext x
    congrm ⟨?_⟩
    ext ⟨u, ht⟩
    obtain ⟨w, rfl⟩ := x.prop.2 ht
    -- For `w = (t, c)` it remains that `t` with the value of `residueValue x` at its residue lies
    -- in `placeGraph x`: this pair is `w`.
    have h_mem :
        (w.val.1, residueValue x.val ⟨_, ⟨w.val, w.prop⟩, rfl⟩) ∈ placeGraph x.val.val := by
      simpa only [residueValue_apply w.prop] using w.prop
    exact residueValue_apply (placeGraph_map h_mem)

open FormalSeries.Variety MatrixAlgebra.Variety NumberFields.Variety PadicHodge.Variety in
/-- The value map sends the class of the residue of `t` to `c` when the place `x` gives `t` the
value `c`. -/
lemma Existence.Variety.ResiduePlace.baseRingMap_valueMap_mk {Y : PointFunctor} {D P : CommRingCat}
    {s : Y ⟶ reprBy D} {ξ : Y.obj P} {z : ValuativeLift s ξ} {q : Ideal P} [q.IsMaximal]
    {J : Ideal D}
    (B : absIntegrallyClosedSubrings ((algebraMap P q.ResidueField).comp (baseRingMap s ξ).hom))
    {C : CommRingCat} {x : (placesFiniteOn z J B.val).toFunctor.obj C} {t : P} {c : C}
    (ht : algebraMap P q.ResidueField t ∈ B.val) (h_graph : (t, c) ∈ placeGraph x.val.val) :
    baseRingMap (B := C) (valueMap z J B) x
      (Ideal.Quotient.mk _ ⟨algebraMap P q.ResidueField t, ht⟩) = c :=
  residueValue_apply h_graph

end ValueMap

open FormalSeries.Variety MatrixAlgebra.Variety NumberFields.Variety PadicHodge.Variety in
/-- Let `D` be absolutely integrally closed, with one of any two elements dividing the other. Let
`s : Y → h_D`, let `z` be a valuative lift of `ξ ∈ Y(P)`, let `q` be a maximal ideal of `P` and `J`
a prime ideal of `D`. Places are taken of `P` over `D` via the map `D → P` given by `s` at `ξ`. If
`B` is a valuation ring of the residue field at `q`, the places that are finite on `B` and kill `J`
have the cohomology of the test ring `B / J B`: the map `v` to `h_{B / J B}`, which sends the class
of the residue of `t` to the value of the place at `t` (as `ResiduePlace.valueMap` does), is acyclic
over `Λ`. -/
lemma Existence.Variety.ResiduePlace.isAcyclicOver_of_mem_or_inv_mem {Λ : Ab} {Y : PointFunctor}
    {D P : CommRingCat}
    [IsAbsIntegrallyClosed D] [PreValuationRing D] {s : Y ⟶ reprBy D} {ξ : Y.obj P}
    {z : ValuativeLift s ξ} {q : Ideal P} [hq : q.IsMaximal] {J : Ideal D} [hJ : J.IsPrime]
    {B : absIntegrallyClosedSubrings ((algebraMap P q.ResidueField).comp (baseRingMap s ξ).hom)}
    (hB : ∀ x : q.ResidueField, x ∈ B.val ∨ x⁻¹ ∈ B.val)
    {v : (placesFiniteOn z J B.val).toFunctor ⟶ reprBy ((quotientFunctor J _).obj B)}
    (hv : ∀ {C : CommRingCat} {x : (placesFiniteOn z J B.val).toFunctor.obj C} {t : P} {c : C}
      (ht : algebraMap P q.ResidueField t ∈ B.val), (t, c) ∈ placeGraph x.val.val →
        baseRingMap (B := C) v x (Ideal.Quotient.mk _ ⟨algebraMap P q.ResidueField t, ht⟩) = c) :
    IsAcyclicOver (mapOnTests v) Λ := by
  have h_alg : ∀ (q' : Ideal P) [q'.IsPrime], IsAlgClosed _ := z.isAlgClosed_residueField
  let j : ResiduePlace (baseRingMap s ξ) :=
    ⟨⟨q, hq.isPrime⟩, ⟨B.val, hB⟩, fun d ↦ B.prop.1 ⟨d, rfl⟩⟩
  -- `J B` is radical: if `x ^ 2 ∈ J B`, then `x ^ 2` is divisible by the image of some `c ^ 2 ∈ J`,
  -- so `x` is divisible by the image of `c`, and `c ∈ J`.
  have h_rad : (extendedIdeal J _ B).IsRadical := by
    refine (Ideal.isRadical_iff_pow_one_lt 2 .refl).mpr fun x hx ↦ ?_
    obtain ⟨a, ha, hdvd⟩ := exists_map_dvd_of_mem_map hx
    obtain ⟨c, rfl⟩ : ∃ c : D, c ^ 2 = a := IsAbsIntegrallyClosed.exists_pow_eq 2 a
    rw [map_pow] at hdvd
    refine mem_of_dvd _ ?_ (mem_map_of_mem _ (hJ.isRadical ⟨2, ha⟩))
    exact (IsIntegrallyClosed.pow_dvd_pow_iff (R := j.valuationSubring) two_ne_zero).mp hdvd
  -- So `B / J B` is a test ring, and it remains to see that it represents the functor on tests.
  refine .of_bijective ((isTest_of_preValuationRing (A := j.valuationSubring)).quotient h_rad)
    fun {C} ↦ ?_
  let π : CommRingCat.of B.val ⟶ .of (B.val ⧸ extendedIdeal J _ B) := ofHom (Ideal.Quotient.mk _)
  let T : CommRingCat ⥤ Type 1 := (placesFiniteOn z J B.val).toFunctor
  -- The point given by the place `j` and a map `φ` on `B` has the values `φ` on `B`.
  have h_val {C : CommRingCat} {φ : CommRingCat.of j.valuationSubring ⟶ C} {x : T.obj C}
      (hx : x.val.val = ⟨⟦j.projHom ≫ φ⟧⟩) : π ≫ baseRingMap v x = φ := by
    ext ⟨y, hy⟩
    obtain ⟨t, rfl⟩ := q.algebraMap_residueField_surjective y
    refine hv hy ?_
    rw [hx]
    exact j.mem_fractionGraph_projHom t hy
  -- The inverse sends `φ : B / J B ⟶ C` to the image of the universal point `x₀`.
  let x₀ : T.obj (.of (B.val ⧸ extendedIdeal J _ B)) := by
    refine ⟨⟨⟨⟦j.projHom ≫ π⟧⟩, projHom_mem_killingPlaces j π⟩, fun a ha ↦ ?_, ?_⟩
    · -- The value of the place at `a ∈ J` is the class of the image of `a` modulo `J B`, so `0`.
      refine (placeGraph_unique (baseRingMap_mem_placeGraph a) ?_).trans
        (mk_ker.ge (mem_map_of_mem _ ha))
      apply mem_fractionGraph_projHom
    · exact q.algebraMap_residueField_surjective.forall.mpr fun t ht ↦
        ⟨⟨_, j.mem_fractionGraph_projHom t ht⟩, rfl⟩
  refine Function.bijective_iff_has_inverse.mpr
    ⟨fun φ ↦ T.map φ.down x₀, fun x ↦ Subtype.ext (Subtype.ext ?_), fun φ ↦ ?_⟩
  · -- The space of places is separated: compare in each local ring of `C`, where the image `y`
    -- of `x` is given by the place `j` and some `φ`.
    let loc (m : MaximalSpectrum C.obj) :
        CommRingCat.of C.obj ⟶ CommRingCat.of (Localization.AtPrime m.asIdeal) :=
      ofHom (algebraMap C.obj (Localization.AtPrime m.asIdeal))
    refine isProperOver_placeSpace.ext_of_jointly_injective loc
      (fun c hc ↦ eq_zero_of_localization c fun m hm ↦ hc ⟨m, hm⟩) fun m ↦ ?_
    let y := T.map (loc m) x
    obtain ⟨φ, hφ⟩ : ∃ φ, y.val.val = ⟨⟦j.projHom ≫ φ⟧⟩ :=
      exists_eq_projHom_comp_of_le_finiteValueSubring y.val.prop j.valuationSubring j.base_mem
        y.prop.2
    -- The rewrite is done in `hφ` rather than in the goal, where it is slow to elaborate.
    rw [← h_val hφ, baseRingMap_map] at hφ
    exact hφ.symm
  · -- The image of `x₀` under `φ` has the values `π ≫ φ` on `B`, and `π` is surjective.
    have h_comp : π ≫ baseRingMap v (T.map φ.down x₀) = π ≫ φ.down := h_val (φ := π ≫ φ.down) rfl
    exact down_injective (hom_ext (ringHom_ext (congrArg Hom.hom h_comp :)))

section ValueMaps

variable {Λ : Ab} {Y : PointFunctor} {D P : CommRingCat} {s : Y ⟶ reprBy D} {ξ : Y.obj P}
  {z : ValuativeLift s ξ} {q : Ideal P} [q.IsMaximal] {J : Ideal D}

open FormalSeries.Variety MatrixAlgebra.Variety NumberFields.Variety PadicHodge.Variety in
/-- Let `v B`, for every `B` in `absIntegrallyClosedSubrings`, be a map from the places that are
finite on `B` and kill `J` to `h_{B / J B}` that sends the class of the residue of `t` to the value
of the place at `t` (as `ResiduePlace.valueMap` does). Then the comparison maps `locConstClass`
(from the locally constant functions on the spectrum of `B / J B` to the cohomology of the places;
zero in positive degree) of the maps `v B` commute with enlarging `B`. Here
`TestCohomology.antitoneFamily h_anti Λ n` sends `B` to the cohomology in degree `n` of the places
for `B`, and `quotientFunctor J _ ⋙ locConstSpec Λ` sends `B` to the locally constant functions on
the spectrum of `B / J B`. -/
private lemma Existence.Variety.ResiduePlace.antitoneFamily_map_locConstClass_eq_of_baseRingMap_eq
    {v : ∀ B : absIntegrallyClosedSubrings ((algebraMap P q.ResidueField).comp
      (baseRingMap s ξ).hom),
      (placesFiniteOn z J B.val).toFunctor ⟶ reprBy ((quotientFunctor J _).obj B)}
    (hv : ∀ (B : absIntegrallyClosedSubrings
      ((algebraMap P q.ResidueField).comp (baseRingMap s ξ).hom))
      {C : CommRingCat} {x : (placesFiniteOn z J B.val).toFunctor.obj C} {t : P} {c : C}
      (ht : algebraMap P q.ResidueField t ∈ B.val), (t, c) ∈ placeGraph x.val.val →
        baseRingMap (B := C) (v B) x
          (Ideal.Quotient.mk _ ⟨algebraMap P q.ResidueField t, ht⟩) = c)
    (h_anti : Antitone fun B : absIntegrallyClosedSubrings ((algebraMap P q.ResidueField).comp
      (baseRingMap s ξ).hom) ↦ placesFiniteOn z J B.val)
    (n : ℕ) {B B' : absIntegrallyClosedSubrings ((algebraMap P q.ResidueField).comp
      (baseRingMap s ξ).hom)}
    (l : B ⟶ B') (f : (quotientFunctor J _ ⋙ locConstSpec Λ).obj B) :
    (TestCohomology.antitoneFamily h_anti Λ n).map l (locConstClass (mapOnTests (v B)) n f) =
      locConstClass (mapOnTests (v B')) n ((quotientFunctor J _ ⋙ locConstSpec Λ).map l f) := by
  -- It remains that `v B` and `v B'` agree, at a place `x` for `B'`, on the class of each `y ∈ B`.
  -- Write `y` as the residue of `t` for a pair `w = (t, c)` of the graph of `x`; both value
  -- maps send it to `c`.
  refine map_locConstClass (fun C x ↦ ?_) n
  rw [Functor.comp_map, ← Functor.map_comp_apply]
  congr 3 with ⟨y, hy⟩
  obtain ⟨w, rfl⟩ := x.prop.2 (l.le hy)
  exact (hv B hy w.prop).trans (hv B' _ w.prop).symm

open FormalSeries.Variety MatrixAlgebra.Variety NumberFields.Variety PadicHodge.Variety in
/-- If `B₃` is the ring generated by `B₁` and `B₂`, the places that are finite on `B₃` are those
that are finite on both `B₁` and `B₂`. -/
private lemma Existence.Variety.ResiduePlace.placesFiniteOn_eq_inf_of_isSplitting
    {B B₁ B₂ B₃ : absIntegrallyClosedSubrings ((algebraMap P q.ResidueField).comp
      (baseRingMap s ξ).hom)}
    (h_split : IsSplitting B B₁ B₂ B₃) :
    placesFiniteOn z J B₃.val = placesFiniteOn z J B₁.val ⊓ placesFiniteOn z J B₂.val := by
  -- After unfolding, both sides say that the place kills `J` and is finite on `B₁` and on `B₂`.
  ext
  simp [placesFiniteOn, h_split.eq_sup, and_assoc, and_left_comm]

open FormalSeries.Variety MatrixAlgebra.Variety NumberFields.Variety PadicHodge.Variety in
/-- If every valuation ring over `B` contains `B₁` or `B₂`, then among the places that are finite on
`B` and kill `J`, those that are finite on `B₁` or on `B₂` are dense (coefficients `Λ`). -/
private lemma Existence.Variety.ResiduePlace.isCohomDense_placesFiniteOn_sup_of_isSplitting
    {B B₁ B₂ B₃ : absIntegrallyClosedSubrings ((algebraMap P q.ResidueField).comp
      (baseRingMap s ξ).hom)}
    (h_split : IsSplitting B B₁ B₂ B₃) :
    IsCohomDense (locConstCoeff Λ)
      (((placesFiniteOn z J B₁.val ⊔ placesFiniteOn z J B₂.val).preimage
        (placesFiniteOn z J B.val).ι).whisker testIncl) := by
  -- A place on a valuation ring lies in the piece for `B₁` (`true`) or for `B₂` (`false`).
  refine .of_affine_cover
    (V := fun b ↦ (placesFiniteOn z J (cond b B₁.val B₂.val)).preimage (placesFiniteOn z J B.val).ι)
    (fun _ ↦ isRelAffine_placesFiniteOn.preimage _) fun _C x ↦ ?_
  obtain ⟨hx_zero, hx_finite⟩ := x.prop
  obtain hx | hx := h_split.le_or_le ⟨_, finiteValueSubring_mem_or_inv_mem _⟩ hx_finite
  exacts [⟨true, by tauto, hx_zero, hx⟩, ⟨false, by tauto, hx_zero, hx⟩]

open FormalSeries.Variety MatrixAlgebra.Variety NumberFields.Variety PadicHodge.Variety in
/-- The step of the downward induction in `ResiduePlace.exists_isAcyclicOver_placesFiniteOn` at a
ring `B` that splits into `B₁` and `B₂` (`IsSplitting`: both strictly contain `B`, and every
valuation ring containing `B` contains one of them), which generate `B₃`, such that the locally
constant functions on the spectra modulo `J` form an exact Mayer–Vietoris sequence. Let `v` be value
maps as in `ResiduePlace.antitoneFamily_map_locConstClass_eq_of_baseRingMap_eq`, and suppose that
over `B₃` the comparison map `locConstClass` is injective in degree `0` and surjective in every
degree below `n`. Then a class `y` of degree `n` (coefficients `Λ`) over `B` whose restrictions to
`B₁` and `B₂` come from locally constant functions comes from a locally constant function itself. -/
private lemma Existence.Variety.ResiduePlace.exists_locConstClass_eq_of_isSplitting
    {v : ∀ B : absIntegrallyClosedSubrings ((algebraMap P q.ResidueField).comp
      (baseRingMap s ξ).hom),
      (placesFiniteOn z J B.val).toFunctor ⟶ reprBy ((quotientFunctor J _).obj B)}
    (hv : ∀ (B : absIntegrallyClosedSubrings
      ((algebraMap P q.ResidueField).comp (baseRingMap s ξ).hom))
      {C : CommRingCat} {x : (placesFiniteOn z J B.val).toFunctor.obj C} {t : P} {c : C}
      (ht : algebraMap P q.ResidueField t ∈ B.val), (t, c) ∈ placeGraph x.val.val →
        baseRingMap (B := C) (v B) x
          (Ideal.Quotient.mk _ ⟨algebraMap P q.ResidueField t, ht⟩) = c)
    (h_anti : Antitone fun B : absIntegrallyClosedSubrings ((algebraMap P q.ResidueField).comp
      (baseRingMap s ξ).hom) ↦ placesFiniteOn z J B.val)
    {B B₁ B₂ B₃ : absIntegrallyClosedSubrings ((algebraMap P q.ResidueField).comp
      (baseRingMap s ξ).hom)}
    (h_split : IsSplitting B B₁ B₂ B₃)
    (h_exact : IsMayerVietorisExact (quotientFunctor J _ ⋙ locConstSpec Λ)
      h_split.lt_left.le h_split.lt_right.le h_split.left_le h_split.right_le)
    (n : ℕ) (h_inj₃ : Function.Injective (locConstClass (Λ := Λ) (mapOnTests (v B₃)) 0))
    (h_surj₃ : ∀ m < n, Function.Surjective (locConstClass (Λ := Λ) (mapOnTests (v B₃)) m))
    (y : (TestCohomology.antitoneFamily h_anti Λ n).obj B)
    (h_above₁ : ∃ f₁ : (quotientFunctor J _ ⋙ locConstSpec Λ).obj B₁,
      locConstClass (mapOnTests (v B₁)) n f₁ =
        (TestCohomology.antitoneFamily h_anti Λ n).map h_split.lt_left.le.hom y)
    (h_above₂ : ∃ f₂ : (quotientFunctor J _ ⋙ locConstSpec Λ).obj B₂,
      locConstClass (mapOnTests (v B₂)) n f₂ =
        (TestCohomology.antitoneFamily h_anti Λ n).map h_split.lt_right.le.hom y) :
    ∃ f : (quotientFunctor J _ ⋙ locConstSpec Λ).obj B,
      locConstClass (mapOnTests (v B)) n f = y := by
  -- Find `f` over `B` with the same classes over `B₁` and `B₂` as the restrictions of `y`; then
  -- `y` and the class of `f` are equal by Mayer–Vietoris for the places finite on `B₁`, `B₂`.
  let γ : D →+* q.ResidueField := (algebraMap P q.ResidueField).comp (baseRingMap s ξ).hom
  let LC : absIntegrallyClosedSubrings γ ⥤ Ab := quotientFunctor J γ ⋙ locConstSpec Λ
  -- `σ B'` is the value map `v B'` on test rings.
  let σ (B' : absIntegrallyClosedSubrings γ) := mapOnTests (v B')
  let Coh := TestCohomology.antitoneFamily h_anti Λ
  have h_nat (m : ℕ) {B' B'' : absIntegrallyClosedSubrings γ} (l : B' ⟶ B'') (f : LC.obj B') :
      (Coh m).map l (locConstClass (σ B') m f) = locConstClass (σ B'') m (LC.map l f) :=
    antitoneFamily_map_locConstClass_eq_of_baseRingMap_eq hv h_anti m l f
  obtain ⟨l₁, l₂⟩ : B ≤ B₁ ∧ B ≤ B₂ := ⟨h_split.lt_left.le, h_split.lt_right.le⟩
  obtain ⟨h₁, h₂⟩ : B₁ ≤ B₃ ∧ B₂ ≤ B₃ := ⟨h_split.left_le, h_split.right_le⟩
  obtain ⟨f₁, hf₁⟩ := h_above₁
  obtain ⟨f₂, hf₂⟩ := h_above₂
  -- A function `f` over `B` with the same classes as `f₁`, `f₂`: in degree `0` they agree over `B₃`
  -- by injectivity and glue; in higher degree `locConstClass` is zero.
  obtain ⟨f, hff₁, hff₂⟩ : ∃ f : LC.obj B,
      locConstClass (σ B₁) n (LC.map l₁.hom f) = locConstClass (σ B₁) n f₁ ∧
        locConstClass (σ B₂) n (LC.map l₂.hom f) = locConstClass (σ B₂) n f₂ := by
    cases n
    · -- Both functions have the class of the restriction of `y` to `B₃`.
      have h_agree : LC.map h₁.hom f₁ = LC.map h₂.hom f₂ := by
        apply h_inj₃
        calc locConstClass (σ B₃) 0 (LC.map h₁.hom f₁)
            = (Coh 0).map h₁.hom (locConstClass (σ B₁) 0 f₁) := (h_nat 0 h₁.hom f₁).symm
          _ = (Coh 0).map h₂.hom (locConstClass (σ B₂) 0 f₂) := by
            rw [hf₁, hf₂, ← Functor.map_comp_apply, ← Functor.map_comp_apply]
            rfl
          _ = locConstClass (σ B₃) 0 (LC.map h₂.hom f₂) := h_nat 0 h₂.hom f₂
      exact (h_exact.exists_glue f₁ f₂ h_agree).imp fun f hf ↦
        ⟨congrArg _ hf.left, congrArg _ hf.right⟩
    · exact ⟨0, rfl, rfl⟩
  -- The class of `f` and `y` have the same restrictions, so they are equal by Mayer–Vietoris.
  have h_res₁ : (Coh n).map l₁.hom (locConstClass (σ B) n f) = (Coh n).map l₁.hom y :=
    (h_nat n l₁.hom f).trans (hff₁.trans hf₁)
  have h_res₂ : (Coh n).map l₂.hom (locConstClass (σ B) n f) = (Coh n).map l₂.hom y :=
    (h_nat n l₂.hom f).trans (hff₂.trans hf₂)
  refine ⟨f, (TestCohomology.mayer_vietoris_injective (h_anti l₁) (h_anti l₂) ?_ n
    (T := placesFiniteOn z J B₃.val) ?_).left ?_ (Prod.ext h_res₁ h_res₂)⟩
  · exact isCohomDense_placesFiniteOn_sup_of_isSplitting h_split
  · exact placesFiniteOn_eq_inf_of_isSplitting h_split
  · -- In lower degrees a class over `B₃` comes from a function, which is a difference.
    refine fun m hm ↦ (h_surj₃ m hm).forall.mpr fun g ↦ ?_
    obtain ⟨g₁, g₂, hg⟩ : ∃ (g₁ : LC.obj B₁) (g₂ : LC.obj B₂),
        g = LC.map h₁.hom g₁ - LC.map h₂.hom g₂ := h_exact.exists_eq_sub g
    refine ⟨locConstClass (σ B₁) m g₁, locConstClass (σ B₂) m g₂, ?_⟩
    rw [hg, _root_.map_sub, ← h_nat, ← h_nat]
    rfl

end ValueMaps

open FormalSeries.Variety MatrixAlgebra.Variety NumberFields.Variety PadicHodge.Variety in
/-- Let `D` be absolutely integrally closed, with one of any two elements dividing the other and the
prime `ℓ` invertible in `D`. Let `s : Y → h_D`, let `z` be a valuative lift of `ξ ∈ Y(P)`, let `q`
be a maximal ideal of `P` and `J` a prime ideal of `D`. For every absolutely integrally closed
subring `B` of the residue field at `q` containing the image of `D`, the places of `P` over `D`
vanishing on `q` that are finite on `B` and kill `J` have the cohomology of `B / J B`. That is,
there is a map `σ` from them to `h_{B / J B}` on test rings that is acyclic over `ZMod ℓ`, so their
cohomology vanishes in positive degrees and in degree `0` consists of the locally constant functions
on the spectrum of `B / J B`. -/
lemma Existence.Variety.ResiduePlace.exists_isAcyclicOver_placesFiniteOn {ℓ : ℕ} [ThePrime ℓ]
  {Y : PointFunctor}
    {D P : CommRingCat} [IsAbsIntegrallyClosed D] [PreValuationRing D] {s : Y ⟶ reprBy D}
      {ξ : Y.obj P}
    (z : ValuativeLift s ξ) (hℓ : IsUnit (ℓ : D)) {q : Ideal P} [q.IsMaximal] (J : Ideal D)
    [J.IsPrime] (B : absIntegrallyClosedSubrings
      ((algebraMap P q.ResidueField).comp (baseRingMap s ξ).hom)) :
    ∃ σ : ((placesFiniteOn z J B.val).whisker testIncl).toFunctor ⟶
        testIncl ⋙ reprBy ((quotientFunctor J _).obj B),
      IsAcyclicOver σ ⟨ZMod ℓ⟩ := by
  -- Downward induction on `B` by Zorn's lemma: either `B` is a valuation ring, or it splits into
  -- two larger rings `B₁`, `B₂` and Mayer–Vietoris applies.
  have h_alg : ∀ (q : Ideal P) [q.IsPrime], IsAlgClosed q.ResidueField := z.isAlgClosed_residueField
  let γ : D →+* q.ResidueField := (algebraMap P q.ResidueField).comp (baseRingMap s ξ).hom
  let LC : absIntegrallyClosedSubrings γ ⥤ Ab := quotientFunctor J γ ⋙ locConstSpec ⟨ZMod ℓ⟩
  -- `v B` is the value map of `B`, with its values at residues given by `hv`.
  let v (B : absIntegrallyClosedSubrings γ) := valueMap z J B
  have hv : ∀ (B : absIntegrallyClosedSubrings γ) {C : CommRingCat}
    {x : (placesFiniteOn z J B.val).toFunctor.obj C}
      {t : P} {c : C} (ht : algebraMap P q.ResidueField t ∈ B.val), (t, c) ∈ placeGraph x.val.val →
      baseRingMap (B := C) (v B) x (Ideal.Quotient.mk _ ⟨algebraMap P q.ResidueField t, ht⟩) = c :=
    baseRingMap_valueMap_mk
  let σ (B : absIntegrallyClosedSubrings γ) :
      ((placesFiniteOn z J B.val).whisker testIncl).toFunctor ⟶
        testIncl ⋙ reprBy ((quotientFunctor J γ).obj B) :=
    mapOnTests (v B)
  refine ⟨σ B, ?_⟩
  have h_anti : Antitone fun B : absIntegrallyClosedSubrings γ ↦ placesFiniteOn z J B.val :=
    -- A place that is finite on a ring is finite on every smaller ring.
    antitone_const.inf fun B B' hBB' _C _y hy ↦ (show B.val ≤ B'.val from hBB').trans hy
  -- `Coh n` sends `B` to the cohomology in degree `n` of the places for `B`.
  let Coh := TestCohomology.antitoneFamily h_anti ⟨ZMod ℓ⟩
  have h_nat (n : ℕ) {B B' : absIntegrallyClosedSubrings γ} (l : B ⟶ B') (f : LC.obj B) :
      (Coh n).map l (locConstClass (σ B) n f) = locConstClass (σ B') n (LC.map l f) :=
    antitoneFamily_map_locConstClass_eq_of_baseRingMap_eq hv h_anti n l f
  -- Both sides turn the union of a directed family into a colimit, so by
  -- downward induction (`injective_of_isFilteredColimit_of_map_eq_zero` and
  -- `surjective_of_isFilteredColimit_of_exists_lift`) it is enough to treat an element over `B`
  -- whose images over all strictly larger rings vanish (injectivity) or lift (surjectivity).
  have h_colim (n : ℕ) {c : Set (absIntegrallyClosedSubrings γ)} [IsDirectedOrder c]
    [hne : Nonempty c] :
      ∃ m : Limits.Cocone (Subtype.mono_coe fun B : absIntegrallyClosedSubrings γ ↦ B ∈ c).functor,
        IsFilteredColimit (LC.mapCocone m) ∧ IsFilteredColimit ((Coh n).mapCocone m) := by
    -- The cocone point is the union of `c` (`hm_pt`).
    obtain ⟨m, hm_pt, hm_colim⟩ := exists_cocone_iSup (Λ := ⟨ZMod ℓ⟩) J c
    refine ⟨m, hm_colim, (isProperOver_placeSpace.isCohomContinuous.of_isRelAffine
      (isRelAffine_killingPlaces q)).isFilteredColimit_antitoneFamily h_anti
      (fun _ ↦ isRelAffine_placesFiniteOn) fun hx ↦ ?_⟩
    exact ⟨(hx hne.some).1, hm_pt.trans_le (iSup_le fun B ↦ (hx B).2)⟩
  have h_inj : ∀ B : absIntegrallyClosedSubrings γ,
    Function.Injective (locConstClass (Λ := ⟨ZMod ℓ⟩) (σ B) 0) := by
    refine injective_of_isFilteredColimit_of_map_eq_zero (h_nat 0) (h_colim 0)
      fun B f hf h_above ↦ ?_
    by_cases hB : ∀ x : q.ResidueField, x ∈ B.val ∨ x⁻¹ ∈ B.val
    · obtain ⟨h_inj_B, -⟩ : IsAcyclicOver (σ B) ⟨ZMod ℓ⟩ :=
        isAcyclicOver_of_mem_or_inv_mem hB (hv B)
      exact (injective_iff_map_eq_zero _).mp h_inj_B f hf
    · obtain ⟨B₁, B₂, B₃, h_split, h_exact⟩ := exists_isSplitting_isMayerVietorisExact J γ hℓ B hB
      exact h_exact.eq_zero f (h_above B₁ h_split.lt_left) (h_above B₂ h_split.lt_right)
  -- Surjectivity, by strong induction on the degree.
  refine ⟨h_inj B, fun n ↦ ?_⟩
  induction n using Nat.strongRecOn generalizing B with | ind n ih => ?_
  refine surjective_of_isFilteredColimit_of_exists_lift (h_nat n) (h_colim n)
    (fun B y h_above ↦ ?_) B
  by_cases hB : ∀ x : q.ResidueField, x ∈ B.val ∨ x⁻¹ ∈ B.val
  · obtain ⟨-, h_surj_B⟩ : IsAcyclicOver (σ B) ⟨ZMod ℓ⟩ := isAcyclicOver_of_mem_or_inv_mem hB (hv B)
    exact h_surj_B n y
  · obtain ⟨B₁, B₂, B₃, h_split, h_exact⟩ := exists_isSplitting_isMayerVietorisExact J γ hℓ B hB
    exact exists_locConstClass_eq_of_isSplitting hv h_anti h_split h_exact n (h_inj B₃)
      (fun m hm ↦ ih m hm B₃) y (h_above B₁ h_split.lt_left) (h_above B₂ h_split.lt_right)

open FormalSeries.Variety MatrixAlgebra.Variety NumberFields.Variety PadicHodge.Variety in
/-- Proper base change for the places `killingPlaces z q` that vanish on a maximal ideal `q` of `P`.
Let `A` be an absolutely integrally closed local domain in which of any two elements one divides the
other and the prime `ℓ` is invertible; let `s : Y → h_A` and let `z` be a valuative lift of
`ξ ∈ Y(P)`. Then the inclusion into `killingPlaces z q` of those of its places that lie over the
closed fibre of `Y` (the points whose structure map kills the maximal ideal of `A`) induces
isomorphisms on cohomology with coefficients `ZMod ℓ` on test rings. -/
lemma Existence.Variety.ResiduePlace.isTestCohomEquiv_closedFibre_killingPlaces {ℓ : ℕ} [ThePrime ℓ]
    {A : Type} [CommRing A]
    [IsAbsIntegrallyClosedLocal A] [PreValuationRing A] {Y : PointFunctor} {P : CommRingCat}
    {s : Y ⟶ reprBy ⟨A⟩}
    {ξ : Y.obj P} (z : ValuativeLift s ξ) (hℓ : IsUnit (ℓ : A)) (q : Ideal P) [q.IsMaximal] :
    IsTestCohomEquiv ⟨ZMod ℓ⟩
      ((killingPlaces z q).fromPreimage
        ((zeroPoints s (maximalIdeal A)).preimage (placeSpaceMap z)).ι) := by
  -- Apply `exists_isAcyclicOver_placesFiniteOn` to the image `B` of `A` in the residue field, on
  -- which every place is finite, with `J = ⊥` (all places) and `J` the maximal ideal (the closed
  -- fibre).
  let γ := (algebraMap P q.ResidueField).comp (baseRingMap s ξ).hom
  have h_surj : Function.Surjective γ.rangeRestrict := γ.rangeRestrict_surjective
  let B : absIntegrallyClosedSubrings γ := ⟨γ.range, le_rfl, .of_surjective h_surj⟩
  let T (J : Ideal A) := (placesFiniteOn z J B.val).whisker testIncl
  have h_all (C : CommRingCat) (x : (killingPlaces z q).toFunctor.obj C) :
      x ∈ placesFiniteOn z ⊥ B.val C :=
    ⟨by simp [zeroPoints], fun _ ⟨d, hd⟩ ↦ ⟨⟨_, baseRingMap_mem_placeGraph d⟩, hd⟩⟩
  obtain ⟨σ_bot, h_bot⟩ := exists_isAcyclicOver_placesFiniteOn z hℓ ⊥ B
  obtain ⟨σ_max, h_max⟩ := exists_isAcyclicOver_placesFiniteOn z hℓ (maximalIdeal A) B
  -- Both quotients of `B` are domains, so both functors have the cohomology of a point.
  have h_prime_bot : (extendedIdeal ⊥ γ B).IsPrime := by simp [isPrime_bot]
  have h_prime_max : (extendedIdeal (maximalIdeal A) γ B).IsPrime :=
    map_isPrime_of_surjective h_surj (le_maximalIdeal (ker_ne_top _))
  have h_le : T (maximalIdeal A) ≤ T ⊥ := fun _C x _hx ↦ h_all _ x
  have h_eqv : IsCohomEquiv (locConstCoeff ⟨ZMod ℓ⟩) (freeAb.map (homOfLe h_le)) :=
    h_bot.isCohomEquiv (isDomain _) (isDomain _) _ h_max
  have h_top : IsCohomEquiv (locConstCoeff ⟨ZMod ℓ⟩) (freeAb.map (T ⊥).ι) :=
    IsCohomDense.isCohomEquiv (.of_top_le fun _C x _hx ↦ h_all _ x)
  -- The map in question is injective with image `T (maximalIdeal A)`.
  refine (isCohomEquiv_iff_range (hg := mono_of_app_injective ?_) (U := T (maximalIdeal A)) ?_).mpr
    ?_
  · -- A point of the preimage is a place with a property, so the inclusion is injective.
    rintro _ ⟨⟨_⟩⟩ ⟨⟨_⟩⟩ ⟨⟩
    rfl
  · ext C x
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨y.val.prop, (h_all _ _).right⟩
    · rintro ⟨hx_zero, -⟩
      exact ⟨⟨⟨x.val, hx_zero⟩, x.prop⟩, rfl⟩
  · -- The inclusion of `T (maximalIdeal A)` factors through `T ⊥`; both factors are equivalences.
    rw [← homOfLe_ι h_le, Functor.map_comp]
    exact h_eqv.comp_iff.mpr h_top

open FormalSeries.Variety MatrixAlgebra.Variety NumberFields.Variety PadicHodge.Variety in
/-- The places that give the value `0` to all elements of an ideal behave like its zero locus. -/
lemma Existence.Variety.ResiduePlace.isZeroLocusFamily_killingPlaces {Y : PointFunctor}
    {D P : CommRingCat} {s : Y ⟶ reprBy D} {ξ : Y.obj P} (z : ValuativeLift s ξ) :
    IsZeroLocusFamily (killingPlaces z) where
  isRelAffine := isRelAffine_killingPlaces
  mem_sSup_iff {A x c} := by
    -- the elements with the value `0` form an additive submonoid `N`
    let N : AddSubmonoid P := (placeGraph x).toAddSubmonoid.comap (AddMonoidHom.inl P A)
    change (sSup c).toAddSubmonoid ≤ N ↔ ∀ a ∈ c, a.toAddSubmonoid ≤ N
    simp [sSup_eq_iSup, Submodule.iSup_toAddSubmonoid]
  subsingleton_of_mem_top {A x} hx :=
    subsingleton_of_zero_eq_one (placeGraph_unique (hx 1 Submodule.mem_top) (one_mem _))

open FormalSeries.Variety MatrixAlgebra.Variety NumberFields.Variety PadicHodge.Variety in
/-- Proper base change for the space of places of `z`, which is the source of `placeSpaceMap z`. Let
`A` be an absolutely integrally closed local domain in which one of any two elements divides the
other and the prime `ℓ` is a unit; let `s : Y → h_A` and let `z` be a valuative lift of `ξ ∈ Y(P)`.
Then the inclusion of the preimage of the closed fibre of `Y` (the points where the maximal ideal of
`A` maps to `0`) into the space of places induces isomorphisms on cohomology with coefficients
`ZMod ℓ` on test rings. -/
lemma Existence.Variety.ResiduePlace.isTestCohomEquiv_closedFibre {ℓ : ℕ} [ThePrime ℓ] {A : Type}
    [CommRing A]
    [IsAbsIntegrallyClosedLocal A] [PreValuationRing A] {Y : PointFunctor} {P : CommRingCat}
    {s : Y ⟶ reprBy ⟨A⟩} {ξ : Y.obj P} (z : ValuativeLift s ξ) (hℓ : IsUnit (ℓ : A)) :
    IsTestCohomEquiv ⟨ZMod ℓ⟩ ((zeroPoints s (maximalIdeal A)).preimage (placeSpaceMap z)).ι := by
  have hW : IsProperOver (placeSpaceMap z ≫ s) := isProperOver_placeSpace
  -- The family `killingPlaces z a` behaves like zero loci, which leaves two claims: the pieces for
  -- `e` and `1 - e`, `e` idempotent, are dense together, and the result holds over each proper
  -- ideal `q` that contains `e` or `1 - e` for every such `e`.
  refine IsTestCohomEquiv.of_connected
    (hW.isCohomContinuous.of_isRelAffine ((isRelAffine_zeroPoints s _).preimage _))
    hW.isCohomContinuous _ (isZeroLocusFamily_killingPlaces z) (fun e he ↦ ?_) fun q hq_ne hq ↦ ?_
  · -- A point in a valuation ring is given by a place `j`, whose prime contains `e` or `1 - e`.
    refine .of_affine_cover (V := fun b ↦ killingPlaces z (span {cond b e (1 - e)}))
      (fun _ ↦ isRelAffine_killingPlaces _) fun O x ↦ ?_
    obtain ⟨j, φ, -, hx⟩ := exists_isLocalHom_eq_projHom_comp x
    have hxj : x ∈ killingPlaces z j.prime.asIdeal ⟨O⟩ := by
      rw [hx j.valuationSubring j.base_mem le_rfl]
      exact projHom_mem_killingPlaces j _
    obtain ⟨b, hle⟩ : ∃ b : Bool, span {cond b e (1 - e)} ≤ j.prime.asIdeal := by
      simpa [or_comm] using j.prime.isPrime.mem_or_mem (x := e) (y := 1 - e) (by simp [he])
    refine ⟨b, ?_, fun t ht ↦ hxj t (hle ht)⟩
    -- The piece for `b` is one of the two pieces of the union.
    cases b
    exacts [fun _C _x hx ↦ Or.inr hx, fun _C _x hx ↦ Or.inl hx]
  · -- Such a `q` is maximal: for `t ∉ q` and `y * t * t = t`, the idempotent `y * t` is not in `q`,
    -- so `1 - y * t ∈ q`, and an ideal that contains `q` and `t` contains `1`.
    have hq_max : q.IsMaximal := by
      refine isMaximal_iff.mpr ⟨q.ne_top_iff_one.mp hq_ne, fun J t hqJ htq htJ ↦ ?_⟩
      obtain ⟨y, hy⟩ : ∃ y : P, y * t * t = t := z.absolutely_flat t
      have h_notMem : y * t ∉ q := fun h ↦ htq (by simpa [hy] using q.mul_mem_right t h)
      have h_idem : IsIdempotentElem (y * t) := by grind [IsIdempotentElem]
      have h_compl : 1 - y * t ∈ q := (hq (y * t) h_idem).resolve_left h_notMem
      simpa using J.add_mem (hqJ h_compl) (J.mul_mem_left y htJ)
    exact isTestCohomEquiv_closedFibre_killingPlaces z hℓ q

open FormalSeries.Variety MatrixAlgebra.Variety NumberFields.Variety PadicHodge.Variety in
/-- Proper base change. Let `A` be an absolutely integrally closed local domain that is a valuation
ring (`PreValuationRing`: of any two elements one divides the other) and in which the prime `ℓ` is
invertible, and let `s : Y ⟶ reprBy A` be proper. Then the inclusion of the closed fibre of `Y` (the
points whose structure map kills the maximal ideal of `A`) into `Y` induces isomorphisms on
cohomology with coefficients in `ZMod ℓ` on test rings, in every degree. -/
lemma Existence.Variety.IsProperOver.proper_base_change {ℓ : ℕ} [ThePrime ℓ] {Y : CommRingCat ⥤ Type 1}
    {A : Type} [CommRing A] [IsAbsIntegrallyClosedLocal A] [PreValuationRing A] {s : Y ⟶ reprBy ⟨A⟩}
    (hs : IsProperOver s) (hℓ : IsUnit (ℓ : A)) :
    IsTestCohomEquiv ⟨ZMod ℓ⟩ (zeroPoints s (maximalIdeal A)).ι := by
  -- Induction on `r` for all proper `Y` at once, by Čech descent along the cover by places.
  -- The comparison map is that of the inclusion of the closed fibre; its type is left to the
  -- elaborator, since unifying the written-out type is slow.
  refine (show IsBijective _ (freeAbMap (Y := _ ⋙ Y) _) from
    allBijective_iff_forall_bijectiveUpTo.mpr fun r ↦ ?_).eqv
  induction r generalizing Y with
  | zero =>
    -- Bijectivity up to degree `0` says nothing: no `n` has `2 * n < 0`.
    exact fun n ↦ ⟨fun h ↦ absurd h (Nat.not_lt_zero _), fun h ↦ absurd h (Nat.not_lt_zero _)⟩
  | succ r ih =>
    -- The space of places of `z` has dense image in `Y`; `bijectiveUpTo_of_cech_pred` needs the
    -- claim for it in all degrees and the induction hypothesis for its fibre powers over `Y`.
    obtain ⟨P, ξ, z, hdense⟩ := hs.exists_valuativeLift_hasCohomDenseImage (Λ := ⟨ZMod ℓ⟩)
    have hW : IsProperOver (placeSpaceMap z ≫ s) := isProperOver_placeSpace
    refine bijectiveUpTo_of_cech_pred (p' := mapOnTests (fromPreimage _ (placeSpaceMap z)))
      (v := mapOnTests (ι _)) rfl hdense.isCohomEquiv
      (hdense.of_preimage_le (mapOnTests (ι _)) ?_).isCohomEquiv ?_ fun m ↦ ?_
    · -- The cover stays dense on the closed fibre.
      rintro _ ⟨_, hy⟩ ⟨x, ⟨⟩⟩
      exact ⟨⟨x, hy⟩, rfl⟩
    · exact (isTestCohomEquiv_closedFibre z hℓ).bij
    -- The fibre powers of the cover are proper, so the induction hypothesis applies to them.
    -- `s'` is the structure map to `h_A` of the `m`-th fibre power of the cover.
    let s' := cech.proj (placeSpaceMap z) m 0 ≫ placeSpaceMap z ≫ s
    have h_proper_pow : IsProperOver s' := by
      induction m with
      | zero => exact hW.of_isPullback hW (.of_vert_isIso (g := 𝟙 _) ⟨rfl⟩) hW (𝟙 _) rfl
      | succ m hm => exact hW.of_isPullback hs isPullback_cech hm (𝟙 _) rfl
    -- The closed fibre of a fibre power is the fibre power of the cover of the closed fibre.
    refine (bijectiveUpTo_congr (p := 𝟙 _)
        (((zeroPoints s' (maximalIdeal A)).whisker testIncl).lift_ι _ ?_) (.of_isIso _)
        (.of_bijective fun C ↦ ?_)).mp ?_
    · rintro _ _ ⟨x, rfl⟩
      exact (x.val 0).prop
    · refine Function.bijective_iff_has_inverse.mpr ⟨fun x ↦
        ⟨fun i ↦ ⟨x.val.val i, ?_⟩, fun i j ↦ Subtype.ext (x.val.prop i j)⟩,
          fun _ ↦ rfl, fun _ ↦ rfl⟩
      -- All coordinates of `x` have the same image in `Y`, and it lies in the closed fibre.
      have h_zero : (placeSpaceMap z).app _ (x.val.val 0) ∈ (zeroPoints s (maximalIdeal A)).obj _ :=
        x.prop
      rwa [x.val.prop 0 i] at h_zero
    · exact ih h_proper_pow

end ProperBaseChange2
