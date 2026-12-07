module

public import GaloisRepresentations.Existence.Cohomology.ProperBaseChange.PlaceSpace
public import GaloisRepresentations.Existence.Cohomology.Etale.EllAdicCohomology
public import GaloisRepresentations.Existence.Cohomology.Etale.RelativeChains
public import GaloisRepresentations.Existence.General.Geometry.GeometricPoints
public import GaloisRepresentations.Existence.General.Geometry.PointsOfProperSchemes
public import GaloisRepresentations.Existence.Cohomology.Etale.CohomologyAsExt
public import GaloisRepresentations.Existence.Cohomology.Etale.CohomologyFunctoriality
public import GaloisRepresentations.Existence.Cohomology.Etale.TestCohomology
public import GaloisRepresentations.Existence.Cohomology.ProperBaseChange.ConnectedCohomologyTests

/-!
# Valuative criteria for cohomological density

Test cohomological density by lifting points in valuation rings.

## Relation to the literature

Source: variant of known. Artin, SGA 4, Exp. XII (1973). The proper functors here are tested on rings.
-/

open ClassField Existence FormalSeries MatrixAlgebra NumberFields PadicHodge

namespace Existence.Variety
end Existence.Variety

@[expose] public section

/-!
## Density criteria tested on points in valuation rings

Each local ring of a test ring is a valuation ring of an algebraically closed field
(`Existence.Variety.IsTest.exists_valuationSubring_atPrime`). This is why it suffices to test the
criteria on points in such valuation rings.
-/

section ValuativeDensity

open CategoryTheory CommRingCat Ideal Subfunctor Function Pi RingHom

namespace Existence.Variety
open FormalSeries.Variety MatrixAlgebra.Variety NumberFields.Variety PadicHodge.Variety

/-- Let `p : X ⟶ Y` be a map of functors on rings that is relatively representable (`IsRelAffine`:
its pull-back along every point `reprBy A ⟶ Y` is representable). Suppose that `p` is onto on
`O`-points for every valuation subring `O` of every algebraically closed field. Then the image of
`p`, restricted to test rings, is cohomologically dense in `Y` (`HasCohomDenseImage`) for the
coefficients sending `A` to the locally constant functions `Spec A → Λ`: over every point
`reprBy A ⟶ Y`, the inclusion of the preimage of the image into `reprBy A` is an equivalence for
these coefficients. -/
lemma IsRelAffine.hasCohomDenseImage_of_lifts {X Y : PointFunctor} {p : X ⟶ Y} {Λ : Ab}
    (hp : IsRelAffine p)
    (h_lift : ∀ {K : Type} [Field K] [IsAlgClosed K] (O : ValuationSubring K),
      Surjective (p.app (of O))) :
    HasCohomDenseImage Λ p := by
  -- Let `U` be the preimage in `reprBy A.obj` of the image of `p`. By
  -- `IsTestCohomEquiv.of_connected` it is enough to compare `U` and `reprBy A.obj`
  -- over the zero locus of a proper ideal `J` that contains `e` or `1 - e` for every idempotent
  -- `e`. There every point factors through a local ring of `A`, a valuation ring, over which `p`
  -- is onto.
  intro A y
  let U : Subfunctor (reprBy A.obj) := (range p).preimage (pointMap y)
  -- The functor that `A` represents on test rings is the restriction of `reprBy A.obj`, so it
  -- suffices that `U` and `reprBy A.obj` have the same cohomology on test rings.
  suffices h_eqv : IsTestCohomEquiv Λ U.ι from
    ((Comparison.isBijective_congr (p' := fromPreimage (U.whisker _) _) rfl
        (.of_bijective (pointMap_id_bijective_of_fullyFaithful testIncl A))
      (.of_bijective fun B ↦ (pointMap_id_bijective_of_fullyFaithful testIncl A B).restrictPreimage
        _)).mp h_eqv.bij).eqv
  -- The pull-back of `p` along `y` is a map `reprFunctor.map π` of representable functors with
  -- image `U`: an atlas of `U`, which makes cohomology continuous over `U`.
  have h_cont : IsCohomContinuous Λ U.toFunctor := by
    obtain ⟨⟨T⟩, π, p', h_pb⟩ := hp (pointMap y)
    have h_range : range (𝟙 _ ≫ reprFunctor.map π) ≤ U := by
      rintro B _ ⟨x, rfl⟩
      -- the square `h_pb` commutes at `x`, so `p' x` lies over the image of `x`
      exact ⟨p'.app B x, congr($h_pb.w.1 _ x)⟩
    obtain ⟨-, h_glue⟩ := isPullback_iff.mp h_pb
    refine .of_hasCohomDenseImage
      ((hp.baseChange h_pb).baseChange (.of_horiz_isIso_mono ⟨(U.lift_ι _ h_range).symm⟩))
      (.of_top_le fun _ ⟨_, _, e⟩ _ ↦ ?_)
    -- the point of the pull-back over the pair that `e` glues is a preimage
    exact (h_glue _ _ _ e).imp fun t ⟨⟨h_val, _⟩, _⟩ ↦ Subtype.ext h_val
  refine IsTestCohomEquiv.of_connected h_cont
    (.of_hasCohomDenseImage (IsRelAffine.id_mem _) (.of_top_le fun _ x _ ↦ ⟨x, rfl⟩))
    U.ι (isZeroLocusFamily_zeroPoints (𝟙 (reprBy A.obj))) (fun e he ↦ ?_) fun J hJ h_conn ↦ ?_
  · -- The points that kill `e` or `1 - e` are dense.
    exact .of_preimage_le (hasPartitions_locConstCoeff.isCohomDense_partition _ he)
      (by exact {app _ := ↾fun x ↦ ⟨⟨x.1⟩⟩}) fun _ _ ↦
      .imp (span_singleton_le_iff_mem (ker _)).mpr (span_singleton_le_iff_mem (ker _)).mpr
  · -- The local ring of `A` at a maximal ideal `q ⊇ J` is a valuation ring `O`. We show that every
    -- point `f` that kills `J` lies in `U`, so that the inclusion is bijective on points.
    obtain ⟨q, hq, hJq⟩ := J.exists_le_maximal hJ
    obtain ⟨-, -, K, _, _, O, _, hO⟩ := A.property.exists_valuationSubring_atPrime q
    refine .of_bijective fun B ↦ ⟨fun x₁ x₂ h_eq ↦ Subtype.ext (Subtype.ext congr($h_eq.1)),
      fun ⟨f, hf⟩ ↦ ?_⟩
    -- An element `b ∉ q` divides an idempotent `e ∉ q`. Then `e ∉ J`, so `1 - e ∈ J` is killed by
    -- `f`, and `f e = 1` makes `f b` a unit.
    have h_unit : f ∈ (unitPoints (𝟙 (reprBy A.obj)) q.primeCompl).obj B.obj := by
      intro b hb
      obtain ⟨e, he_q, he, h_dvd⟩ :=
        exists_dvd_idempotent_of_notMem A.property.isComparableRing hq hb
      have h_one : baseRingMap (𝟙 _) f 1 = baseRingMap (𝟙 _) f e :=
        (sub_mem_ker_iff _).mp (hf _ ((h_conn e he).resolve_left fun h ↦ he_q (hJq h)))
      exact isUnit_of_dvd_unit (map_dvd _ h_dvd) (by simp [← h_one])
    -- So `f` factors through `O`, and the `O`-point `A → O` lies in `U` by hypothesis.
    obtain ⟨g, rfl⟩ := unitPoints_le_range_reprMap O q.primeCompl _ h_unit
    exact ⟨⟨⟨_, U.map _ (h_lift O _)⟩, hf⟩, rfl⟩

/-- Let `V i`, for `i` in a finite type `J`, be subfunctors of a functor `Y` on rings whose
inclusions are relatively representable, and let `U` be a subfunctor of the restriction
`testIncl ⋙ Y` of `Y` to test rings. Suppose that every point of `Y` in a valuation ring of an
algebraically closed field lies in some `V i` whose restriction to test rings is contained in `U`.
Then `U` is dense (`IsCohomDense`) for `locConstCoeff Λ` (`A ↦` locally constant functions
`Spec A → Λ`): for every point `reprBy A ⟶ Y` with `A` a test ring, the inclusion of the preimage of
`U` into `reprBy A` is an equivalence for these coefficients. -/
lemma IsCohomDense.of_affine_cover {Y : CommRingCat ⥤ Type 1} {Λ : Ab}
    {U : Subfunctor (testIncl ⋙ Y)} {J : Type} [Finite J] {V : J → Subfunctor Y}
    (hV_rep : ∀ i : J, IsRelAffine (V i).ι)
    (h_cover : ∀ {K : Type} [Field K] [IsAlgClosed K] (O : ValuationSubring K) (y : Y.obj (of O)),
      ∃ i : J, (V i).whisker testIncl ≤ U ∧ y ∈ (V i).obj (of O)) :
    IsCohomDense (Y := testIncl ⋙ Y) (locConstCoeff Λ) U := by
  classical
  -- Fix a point `y` over a test ring `A`. The pull-back of `V i` along `y` is represented by a ring
  -- map `φ i : A ⟶ R i`: a map `f` out of `A` carries `y` into `V i` iff it factors through `φ i`.
  intro A y
  have h_rep (i : J) : ∃ (R : CommRingCat) (φ : A.obj ⟶ R), ∀ (B : CommRingCat) (f : A.obj ⟶ B),
      Y.map f y ∈ (V i).obj B ↔ ∃ u : R ⟶ B, φ ≫ u = f := by
    obtain ⟨h_comm, h_lift⟩ := isPullback_iff.mp ((hV_rep i).isPullback (pointMap (A := A.obj) y))
    refine ⟨_, ((hV_rep i).snd (pointMap y)).unop, fun B f ↦ ⟨fun hf ↦ ?_, ?_⟩⟩
    · obtain ⟨z, ⟨hz, -⟩, -⟩ := h_lift B ⟨f⟩ ⟨_, hf⟩ rfl
      exact ⟨z.down, congr(($hz).down)⟩
    · rintro ⟨u, rfl⟩
      exact (h_comm B ⟨u⟩).subst (Subtype.mem _)
  choose R φ hφ using h_rep
  -- Map `A` to the product of the `R i` over the pieces `V i` that lie in `U`. By `h_cover` every
  -- point in a valuation ring lifts to one factor, so `reprMap π` has dense image.
  let I : Type := {i : J // (V i).whisker testIncl ≤ U}
  let π : A.obj ⟶ of (∀ i : I, R i) := ofHom (.pi fun i ↦ (φ i).hom)
  have h_dense : HasCohomDenseImage Λ (reprMap π) := by
    refine IsRelAffine.hasCohomDenseImage_of_lifts (.map uliftCoyoneda _) fun O ⟨f⟩ ↦ ?_
    obtain ⟨i, hi_le, hi_mem⟩ := h_cover O (Y.map f y)
    obtain ⟨u, rfl⟩ := (hφ i _ f).mp hi_mem
    exact ⟨⟨ofHom (evalRingHom _ (⟨i, hi_le⟩ : I)) ≫ u⟩, rfl⟩
  -- Density is transitive (`IsCohomDense.trans`) and Zariski local (`h_zar`), so it suffices that
  -- points of this image carry `y` into `U` Zariski locally. Let `f : A ⟶ C` factor through
  -- `g : ∏ R i ⟶ C`, and let `m` be a maximal ideal of `C`.
  have h_zar : HasZariskiDescent testIncl (locConstCoeff Λ) :=
    hasPartitions_locConstCoeff.hasZariskiDescent (𝟙 _) (by simp) fun C ↦
      C.property.isComparableRing
  refine h_dense.trans (U := U.preimage (mapOnTests (pointMap y)))
    (h_zar fun C ⟨⟨f⟩, ⟨g⟩, hfg⟩ m hm_max ↦ ?_) A ⟨𝟙 _⟩
  replace hfg : π ≫ g = f := congr(($hfg).down)
  -- The idempotents `single i 1` generate the unit ideal, so the image of one of them avoids `m`.
  obtain ⟨i, hi⟩ : ∃ i : I, g.hom (single i 1) ∉ m := by
    by_contra! h_mem
    exact comap_ne_top g.hom hm_max.ne_top
      (eq_top_mono (span_le.mpr (Set.range_subset_iff.mpr h_mem)) (span_single_eq_top _))
  -- Where it is inverted, `g` factors through the factor `R i`, so `y` lands in `V i ≤ U`.
  refine ⟨_, hi, fun D ⟨l⟩ hl ↦ i.property D ((hφ i _ (f ≫ l)).mpr ?_)⟩
  have h_ker : ker (evalRingHom (fun i : I ↦ R i) i) ≤ ker (g ≫ l).hom := fun x hx ↦ by
    -- `x` with `x i = 0` is killed by `single i 1`, which becomes a unit along `g ≫ l`
    have h_single : (single i 1 : (i : I) → R i) * x = 0 := by
      simp [← single_mul_left, show x i = 0 from hx]
    exact hl.mul_right_eq_zero.mp (by simp [← map_mul, h_single])
  obtain ⟨u, hu⟩ : ∃ u : R i →+* D.obj, u.comp (evalRingHom _ i) = (g ≫ l).hom :=
    ⟨_, liftOfSurjective_comp _ (Function.surjective_eval i) ⟨_, h_ker⟩⟩
  refine ⟨ofHom u, ?_⟩
  rw [← hfg]
  -- the component of `π` at `i` is `φ i`
  exact congr(π ≫ ofHom $hu)

end Existence.Variety

end ValuativeDensity
