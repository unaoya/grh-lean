module

public import GaloisRepresentations.Existence.Cohomology.ProperBaseChange.PlaceSpace
public import GaloisRepresentations.Existence.Cohomology.Etale.EllAdicCohomology
public import GaloisRepresentations.Existence.Cohomology.Etale.RelativeChains
public import GaloisRepresentations.Existence.General.Geometry.GeometricPoints
public import GaloisRepresentations.Existence.General.Geometry.PointsOfProperSchemes
public import GaloisRepresentations.Existence.Cohomology.Etale.CohomologyAsExt
public import GaloisRepresentations.Existence.Cohomology.Etale.CohomologyFunctoriality
public import GaloisRepresentations.Existence.Cohomology.Etale.TestCohomology
public import GaloisRepresentations.Existence.Cohomology.ProperBaseChange.ValuativeCohomologyDensity

/-!
# Base change and continuity for proper functors

Show stability under base change, density of coincidence subfunctors and continuity.

## Relation to the literature

Source: variant of known. Artin, SGA 4, Exp. XII (1973). The proper functors here are tested on rings.
-/

open ClassField Existence FormalSeries MatrixAlgebra NumberFields PadicHodge

namespace Existence.Variety
end Existence.Variety

@[expose] public section

/-!
## Proper functors on rings: base change, dense images, continuity

Formal properties of proper functors on rings. `Existence.Variety.IsProperOver s`, for `s : Z ⟶ reprBy D`,
says that equality of two points is cut out by an ideal (`diagonal_closed`), and that one point of
`Z` specialises to every geometric point whose structure map lands in a valuation ring, through that
ring (`valuative_cover`).
-/

namespace Existence.Variety.IsProperOver
open FormalSeries.Variety MatrixAlgebra.Variety NumberFields.Variety PadicHodge.Variety

open CategoryTheory CartesianMonoidalCategory CommRingCat Functor ResiduePlace Pi Limits

variable {Y Z : PointFunctor} {D T : CommRingCat.{0}} {s : Z ⟶ reprBy D} {Λ : Ab.{0}} {c : Y ⟶ Z}

/-- Let `Z` be proper over `D` and `y ∈ Z(T)` a point. The map `reprBy T ⟶ Z` given by `y` is
relatively representable (`IsRelAffine`): its pull-back along every point `reprBy A ⟶ Z` is
representable. -/
lemma isRelAffine_pointMap (h : IsProperOver s) (y : Z.obj T) :
    IsRelAffine (pointMap y : reprBy T ⟶ Z) := by
  -- It suffices that the diagonal of `Z` is relatively representable. It is isomorphic to the
  -- inclusion of its image, which `h.diagonal_closed` cuts out by the vanishing of an ideal.
  have h_image : IsRelAffine (Subfunctor.range (lift (𝟙 Z) (𝟙 Z))).ι := by
    refine isRelAffine_ι_of_forall_map_mem_iff fun x ↦ ?_
    obtain ⟨I, hI⟩ := h.diagonal_closed _ x.1 x.2
    refine ⟨I, ∅, fun C f ↦ (Set.ext_iff.1 Set.range_diag _).trans ?_⟩
    -- membership in the diagonal says that the two components agree
    change Z.map f x.1 = Z.map f x.2 ↔ _
    simpa [IsConcreteLE.le_iff] using hI C f
  refine .of_diag (F := uliftCoyoneda) (h_image.baseChange
    (v := Subfunctor.toRange (lift (𝟙 Z) (𝟙 Z))) (u := (tensorLeftIsoProd Z).inv.app Z) ?_) _
  exact .of_horiz_isIso ⟨hom_ext _ _ (prod.lift_fst ..).symm (prod.lift_snd ..).symm⟩

/-- Let `V` be the fibre product of `u : Z ⟶ W` and `p : Y ⟶ W`, with projections `q : V ⟶ Z` and
`v : V ⟶ Y`. Let `Z` be proper over `D` (through `s`), `W` proper over `T` (through `b`) and `Y`
proper over `T` (through `p ≫ b`). If `u` is compatible with the structure maps along a ring map
`ψ : T ⟶ D`, then `V` is proper over `D` (through `q ≫ s`). -/
lemma of_isPullback (h : IsProperOver s) {V W : PointFunctor} {b : W ⟶ reprBy T} {v : V ⟶ Y}
    {q : V ⟶ Z} {p : Y ⟶ W} {u : Z ⟶ W} (hW : IsProperOver b) (h_pb : IsPullback q v u p)
    (hY : IsProperOver (p ≫ b)) (ψ : T ⟶ D) (hψ : u ≫ b = s ≫ reprMap ψ) :
    IsProperOver (q ≫ s) := by
  obtain ⟨h_comm, h_glue⟩ := isPullback_iff.mp h_pb
  have h_ext (C : CommRingCat) (x y : V.obj C) :
      x = y ↔ v.app C x = v.app C y ∧ q.app C x = q.app C y :=
    ⟨fun hxy ↦ by simp [hxy], fun hxy ↦ (h_glue C _ _ (h_comm C y)).unique hxy ⟨rfl, rfl⟩⟩
  refine ⟨fun C x y ↦ ?_, ?_⟩
  · -- two points of `V` agree iff their images in `Z` and in `Y` agree: add the two ideals
    obtain ⟨I, hI⟩ := h.diagonal_closed C (q.app C x) (q.app C y)
    obtain ⟨I', hI'⟩ := hY.diagonal_closed C (v.app C x) (v.app C y)
    refine ⟨I' ⊔ I, fun C' f ↦ ?_⟩
    simp only [h_ext, NatTrans.naturality_apply, hI, hI', sup_le_iff]
  -- Let `a ∈ Z(P)`, `c ∈ Y(Q)` be the points through which valuative points factor. The fibre
  -- product of `reprBy P` and `reprBy Q` over `W` is some `reprBy R`, and `a`, `c` glue to a point
  -- `x ∈ V(R)`.
  obtain ⟨P, a, ha⟩ := h.valuative_cover
  obtain ⟨Q, c, hc⟩ := hY.valuative_cover
  obtain ⟨⟨R⟩, ⟨g⟩, hR⟩ := hW.isRelAffine_pointMap (u.app P a) (pointMap (p.app Q c))
  obtain ⟨⟨φ⟩, hR⟩ := uliftCoyoneda.map_surjective.exists.mp hR
  obtain ⟨hR_comm, hR_glue⟩ := isPullback_iff.mp hR
  have h_agree : u.app R (Z.map φ a) = p.app R (Y.map g c) := by
    -- the square `hR` commutes at the identity of `R`; then use naturality of `u` and `p`
    rw [NatTrans.naturality_apply, NatTrans.naturality_apply]
    exact hR_comm R ⟨𝟙 R⟩
  obtain ⟨x, ⟨hx_snd, hx_fst⟩, -⟩ := h_glue R (Y.map g c) (Z.map φ a) h_agree
  refine ⟨R, x, fun {K} _ _ O z hz ↦ ?_⟩
  -- the images of `z` in `Z` and `Y` have integral structure maps, so they lift to `O`
  obtain ⟨f, hf⟩ := ha O (q.app (of K) z) hz
  have h_base : baseRingMap (p ≫ b) (v.app (of K) z) = ψ ≫ baseRingMap (q ≫ s) z :=
    calc baseRingMap (p ≫ b) (v.app (of K) z)
      _ = baseRingMap (u ≫ b) (q.app (of K) z) := congr(baseRingMap b $(h_comm _ z)).symm
      _ = ψ ≫ baseRingMap (q ≫ s) z := by rw [hψ]; rfl
  obtain ⟨l, hl⟩ := hc O (v.app (of K) z) fun d ↦ by simpa [h_base] using hz (ψ d)
  -- the lifts agree in `W` over the field, hence over `O`, so they come from one map `R ⟶ O`
  have h_generic : W.map (ofHom O.subtype) (W.map f (u.app P a)) =
      W.map (ofHom O.subtype) (W.map l (p.app Q c)) := by
    simpa only [← map_comp_apply, ← NatTrans.naturality_apply, hf, hl] using h_comm _ z
  obtain ⟨⟨k⟩, ⟨⟨⟩, ⟨⟩⟩, -⟩ :=
    hR_glue (of O) ⟨l⟩ ⟨f⟩ (hW.injective_map_valuationSubring O h_generic)
  exact ⟨k, (h_ext _ _ _).2 ⟨by simpa [hx_snd] using hl, by simpa [hx_fst] using hf⟩⟩

open FormalSeries.Variety MatrixAlgebra.Variety NumberFields.Variety PadicHodge.Variety in
/-- The functor represented by a ring `R` is proper over `R`, through the identity map. -/
lemma _root_.Existence.Variety.isProperOver_id_reprBy {R : CommRingCat.{0}} :
    IsProperOver (𝟙 (reprBy R)) := by
  refine ⟨fun C x y ↦ ⟨⨆ d : R, .span {x.down.hom d - y.down.hom d}, fun C' f ↦ ?_⟩, R, ⟨𝟙 R⟩,
    fun O z hz ↦ ⟨ofHom (z.down.hom.codRestrict O hz), rfl⟩⟩
  -- two ring maps `x y : R ⟶ C` agree after `f` iff `f` kills all their differences
  have h_iff : x.down ≫ f = y.down ≫ f ↔
      ⨆ d : R, .span {x.down.hom d - y.down.hom d} ≤ RingHom.ker f.hom := by
    simp [ConcreteCategory.hom_ext_iff, sub_eq_zero]
  exact ULift.up_inj.trans h_iff

/-- The base change of a proper functor along a ring map `φ : D ⟶ T` is proper over `T`. -/
lemma baseChange (h : IsProperOver s) (φ : D ⟶ T) : IsProperOver (fibreProd.snd s (reprMap φ)) := by
  -- `reprBy T` is proper over itself; apply `of_isPullback` to the fibre product.
  exact isProperOver_id_reprBy.of_isPullback isProperOver_id_reprBy isPullback_fibreProd h φ rfl

/-- Let `c : Y ⟶ Z` be a map over `D`, with `Y` and `Z` proper over `D`, that is onto on points in
every algebraically closed field. Then `c` has dense image, for locally constant `Λ`-valued
coefficients. -/
lemma hasCohomDenseImage_of_surjective (h : IsProperOver s) (hY : IsProperOver (c ≫ s))
    (h_surj : ∀ (k : Type) [Field k] [IsAlgClosed k], Function.Surjective (c.app (of k))) :
    HasCohomDenseImage Λ c := by
  -- Let `a` be the universal point of `Y` given by properness. Its image in `Z` is again an atlas:
  -- a point `y` of `Z` in a valuation ring lifts generically to `Y`, that lift comes from `a`, and
  -- `Z` is separated. The atlas has dense image and factors through `c`.
  obtain ⟨T, a, ha⟩ := hY.valuative_cover
  have h_dense : HasCohomDenseImage Λ (pointMap (c.app T a)) := by
    refine (h.isRelAffine_pointMap _).hasCohomDenseImage_of_lifts fun {K} _ _ O y ↦ ?_
    obtain ⟨x, hx⟩ := h_surj K (Z.map (ofHom O.subtype) y)
    have hx_mem (d : D) : baseRingMap (c ≫ s) x d ∈ O := by
      have h_base : baseRingMap (c ≫ s) x = baseRingMap s y ≫ ofHom O.subtype :=
        calc baseRingMap (c ≫ s) x
          _ = baseRingMap s (c.app (of K) x) := rfl
          _ = baseRingMap s (Z.map (ofHom O.subtype) y) := by rw [hx]
          _ = baseRingMap s y ≫ ofHom O.subtype := baseRingMap_map ..
      simp [h_base]
    obtain ⟨u, hu⟩ := ha O x hx_mem
    have h_generic : Z.map (ofHom O.subtype) (Z.map u (c.app T a)) = Z.map (ofHom O.subtype) y := by
      rw [← hx, ← hu, NatTrans.naturality_apply, map_comp_apply]
    exact ⟨⟨u⟩, h.injective_map_valuationSubring O h_generic⟩
  exact h_dense.mono fun A _ ⟨u, hu⟩ ↦ ⟨_, (c.naturality_apply _ a).trans hu⟩

/-- Let `Z` be proper over `D` via `s`. Then there are a ring `P`, a point `ξ ∈ Z(P)` and a
valuative lift `z` of `ξ`, meaning a point of `Z` over the product of the valuation rings of all
places of `P` (a place is a prime of `P` with a valuation ring of its residue field containing the
image of `D` under `baseRingMap s ξ`) that agrees with `ξ` over the product of their residue fields.
For these, `placeSpaceMap z` has cohomologically dense image (`HasCohomDenseImage`) for the
coefficients sending `A` to the locally constant functions `Spec A → Λ`; this is the map to `Z` from
the space of places of `z`, sending the class of `f` to `f z`, and dense image means that its image,
restricted to test rings, is dense in `Z`. -/
lemma exists_valuativeLift_hasCohomDenseImage (h : IsProperOver s) :
    ∃ (P : CommRingCat) (ξ : Z.obj P) (z : ValuativeLift s ξ),
      HasCohomDenseImage Λ (placeSpaceMap z) := by
  -- With `a` the universal point of `Z`, over `T`, take for `P` the product of the algebraic
  -- closures of the residue fields of `T` and for `ξ` the image of `a`.
  obtain ⟨T, a, ha⟩ := h.valuative_cover
  let K (j : PrimeSpectrum T) : Type := AlgebraicClosure j.asIdeal.ResidueField
  let P : CommRingCat := of (∀ j, K j)
  let ξ : Z.obj P := Z.map (ofHom (algebraMap T P)) a
  have h_flat (x : ∀ j, K j) : ∃ y : ∀ j, K j, y * x * x = x := ⟨x⁻¹, funext fun _ ↦ by simp⟩
  have h_closed (q : Ideal P) [q.IsPrime] : IsAlgClosed q.ResidueField := by
    -- `P` is a test ring, so its local ring at `q` is absolutely integrally closed
    obtain ⟨h_aic, -⟩ :=
      (IsTest.pi fun _ ↦ isTest_of_preValuationRing : IsTest P).exists_valuationSubring_atPrime q
    infer_instance
  -- At each place `j` the point `ξ` comes from `a` by a map `u j` into the valuation ring.
  have h_lift (j : ResiduePlace (baseRingMap s ξ)) : ∃ u : T ⟶ of j.valuationSubring,
      Z.map (u ≫ ofHom j.valuationSubring.subtype) a = Z.map (ofHom (algebraMap T j.PlaceField))
        a := by
    have h_mem (d : D) :
        baseRingMap s (Z.map (ofHom (algebraMap T j.PlaceField)) a) d ∈ j.valuationSubring := by
      simpa [ξ, IsScalarTower.algebraMap_apply T P j.PlaceField] using j.base_mem d
    exact ha _ _ h_mem
  choose u hu using h_lift
  let z : Z.obj (prodValuationRing (baseRingMap s ξ)) := Z.map (ofHom (.pi fun j ↦ (u j).hom)) a
  have hz : Z.map toFieldProd z = Z.map (ofHom (algebraMap P _)) ξ := by
    refine h.ext_of_jointly_injective (fun j ↦ ofHom (evalRingHom _ j))
      (fun _ h_zero ↦ funext h_zero) fun j ↦ ?_
    -- at the place `j`, both sides are the image of `a` under `T ⟶ κ(j)`
    calc Z.map (ofHom (evalRingHom _ j)) (Z.map toFieldProd z)
      _ = Z.map (u j ≫ ofHom j.valuationSubring.subtype) a := by
        simp only [z, ← map_comp_apply]
        rfl
      _ = Z.map (ofHom (algebraMap T j.PlaceField)) a := hu j
      _ = Z.map (ofHom (evalRingHom _ j)) (Z.map (ofHom (algebraMap P _)) ξ) := by
        simp only [ξ, ← map_comp_apply]
        rfl
  -- By `hasCohomDenseImage_of_surjective` it is enough that every point `y` of `Z` in an
  -- algebraically closed field `L` comes from a place. It comes from a map `T → L`, which extends
  -- to `P` through the factor `K q`, where `q` is its kernel.
  refine ⟨P, ξ, ⟨z, hz, h, h_flat, h_closed⟩,
    h.hasCohomDenseImage_of_surjective isProperOver_placeSpace fun L _ _ y ↦ ?_⟩
  choose v hv using ha ⊤ y (by simp)
  choose q l hl using exists_algebraMap_residueField_comp_eq
    (v ≫ ofHom (ValuationSubring.subtype _))
  algebraize [l.hom]
  -- `k` extends the map `l` from the residue field at `q` to its algebraic closure `K q`
  let k : K q →ₐ[_] L := IsAlgClosed.lift (R := q.asIdeal.ResidueField)
  choose p m hm using
    exists_algebraMap_residueField_comp_eq (P := P) (ofHom (k.toRingHom.comp (evalRingHom K q)))
  -- The place is the kernel `p` of that extension, with the trivial valuation ring.
  let j : ResiduePlace (baseRingMap s ξ) := ⟨p, ⊤, by simp⟩
  let π : of (∀ i : ResiduePlace (baseRingMap s ξ), i.PlaceField) ⟶ of L :=
    ofHom (evalRingHom PlaceField j) ≫ m
  refine ⟨⟨⟦toFieldProd ≫ π⟧⟩, ?_⟩
  calc Z.map (toFieldProd ≫ π) z
    _ = Z.map π (Z.map (ofHom (algebraMap P _)) ξ) := by rw [map_comp_apply, hz]
    _ = y := by
      simp_rw [ξ, ← hv, ← map_comp_apply, ← hl]
      congr 3 with x
      exact congr($hm _).trans (k.commutes _)

/-- A functor of points that is proper over `D` has the continuity property `IsCohomContinuous`
for filtered limits, with locally constant `Λ`-valued coefficients. -/
lemma isCohomContinuous (h : IsProperOver s) : IsCohomContinuous Λ Z := by
  -- The universal point `a` given by properness is an atlas with dense image: a point `y` in a
  -- valuation ring comes from `a` generically, hence integrally since `Z` is separated.
  obtain ⟨T, a, ha⟩ := h.valuative_cover
  have h_dense : HasCohomDenseImage Λ (pointMap a) := by
    refine (h.isRelAffine_pointMap a).hasCohomDenseImage_of_lifts fun O y ↦ ?_
    obtain ⟨u, hu⟩ := ha O (Z.map (ofHom O.subtype) y) (by simp)
    have h_generic : Z.map (ofHom O.subtype) (Z.map u a) = Z.map (ofHom O.subtype) y := by
      rwa [← map_comp_apply]
    exact ⟨⟨u⟩, h.injective_map_valuationSubring O h_generic⟩
  exact .of_hasCohomDenseImage (h.isRelAffine_pointMap a) h_dense

end Existence.Variety.IsProperOver

/-! ## Density of subfunctors holding the points that keep the coincidences at a geometric point -/

open FormalSeries.Variety MatrixAlgebra.Variety NumberFields.Variety PadicHodge.Variety in
open CategoryTheory in
/-- Let `Z` be proper over `D` via `s` (`IsProperOver`: closed diagonal plus a uniform valuative
criterion), let `P i : Y ⟶ Z` be finitely many maps, and let `U` be a subfunctor of `Y` restricted
to test rings (`TestRing`, via `testIncl`). Suppose that for every point `z` of `Y` over an
algebraically closed field, `U` contains every point `x` of `Y` over a test ring that keeps the
coincidences of `z`: whenever `P i` and `P j` agree at `z` they agree at `x`. Then `U` is dense
(`IsCohomDense`) for the coefficients `locConstCoeff Λ` (A ↦ locally constant functions Spec A → Λ):
for every point h_A → Y, the inclusion of the preimage of `U` into h_A induces bijections on all
`Ext^n(−, locConstCoeff Λ)`. -/
lemma Existence.Variety.IsProperOver.isCohomDense_of_coincidences {Λ : Ab}
    {Y Z : CommRingCat ⥤ Type 1} {D : CommRingCat} {s : Z ⟶ reprBy D}
    (h : IsProperOver s) {U : Subfunctor (testIncl ⋙ Y)}
    {J : Type} [Finite J] (P : J → (Y ⟶ Z))
    (h_pattern :
      ∀ {k : Type} [Field k] [IsAlgClosed k] (z : Y.obj (CommRingCat.of k)) (B : TestRing)
        (x : (testIncl ⋙ Y).obj B),
        (∀ i j : J, (P i).app (CommRingCat.of k) z = (P j).app (CommRingCat.of k) z →
          (P i).app B.obj x = (P j).app B.obj x) →
        x ∈ U.obj B) :
    IsCohomDense (Y := testIncl ⋙ Y) (locConstCoeff Λ) U := by
  -- Cover `Y` by the loci `V ε` where `P i` and `P j` agree for all `j ∈ ε i`; there are finitely
  -- many patterns `ε`. By `IsCohomDense.of_affine_cover` it suffices that each `V ε` is relatively
  -- affine and that each point over a valuation ring `O` of an algebraically closed field lies in
  -- some `V ε` contained in `U`.
  let V (ε : J → Set J) : Subfunctor Y :=
    ⟨fun A ↦ {y | ∀ i, ∀ j ∈ ε i, P i A y = P j A y},
      fun f y hy i j hij ↦ by simpa using congrArg (Z.map f) (hy i j hij)⟩
  refine .of_affine_cover (V := V) (fun ε ↦ isRelAffine_ι_of_forall_map_mem_iff fun {R} y ↦ ?_)
    fun {K} _ _ O y ↦ ?_
  · -- `Z` is separated, so `V ε` is cut out by the ideals `I` of the coincidences.
    choose I hI using h.diagonal_closed
    refine ⟨⋃ (i) (j ∈ ε i), I _ (P i _ y) (P j _ y), ∅, fun B f ↦ ?_⟩
    -- by naturality, `P i` and `P j` agree at `f y` iff `f` kills the ideal of their values at `y`
    have h_pair (i j : J) : Z.map f ((P i).app R y) = Z.map f ((P j).app R y) ↔
        ∀ a ∈ I R ((P i).app R y) ((P j).app R y), f a = 0 :=
      (hI R _ _ B f).trans IsConcreteLE.le_iff
    -- both sides say that `f` kills `I (P i y) (P j y)` whenever `j ∈ ε i`
    aesop (add simp [V, h_pair])
  · -- A point `y` over `O` has the coincidences of its generic point `z`, as points of `Z` over `O`
    -- inject into points over the field; the locus of this pattern lies in `U` by `h_pattern`.
    let z : Y.obj (CommRingCat.of K) := Y.map (CommRingCat.ofHom O.subtype) y
    refine ⟨fun i ↦ {j | P i _ z = P j _ z}, h_pattern z, fun i j hij ↦ ?_⟩
    have h_generic : Z.map (CommRingCat.ofHom O.subtype) ((P i).app _ y) =
        Z.map (CommRingCat.ofHom O.subtype) ((P j).app _ y) := by
      simpa [z, CategoryTheory.NatTrans.naturality_apply] using hij
    exact h.injective_map_valuationSubring O h_generic
