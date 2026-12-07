module

public import GaloisRepresentations.Existence.Cohomology.ProperBaseChange.PlaceSpace
public import GaloisRepresentations.Existence.Cohomology.Etale.EllAdicCohomology
public import GaloisRepresentations.Existence.Cohomology.Etale.RelativeChains
public import GaloisRepresentations.Existence.General.Geometry.GeometricPoints
public import GaloisRepresentations.Existence.General.Geometry.PointsOfProperSchemes
public import GaloisRepresentations.Existence.Cohomology.Etale.CohomologyAsExt
public import GaloisRepresentations.Existence.Cohomology.Etale.CohomologyFunctoriality
public import GaloisRepresentations.Existence.Cohomology.Etale.TestCohomology
public import GaloisRepresentations.Existence.Cohomology.ProperBaseChange.FilteredCohomologyColimits

/-!
# Connected tests and Mayer–Vietoris

Use Mayer–Vietoris and zero loci to reduce a comparison to connected tests.

## Relation to the literature

Source: variant of known. Artin, SGA 4, Exp. XII (1973). The proper functors here are tested on rings.
-/

open ClassField Existence FormalSeries MatrixAlgebra NumberFields PadicHodge

namespace Existence.Variety
end Existence.Variety

@[expose] public section

/-!
## Zorn's lemma, Mayer–Vietoris and reduction to connected pieces

The local-to-global principle is proved by Zorn's lemma over the ideals of a ring `R` and by
Mayer–Vietoris for subfunctors `U, V ≤ W` of a set-valued functor `Y` with `U ⊔ V` dense in `W`.
Here `U.whisker testIncl` is `U` restricted to test rings, `homOfLe h` is the inclusion map given
by `h : U ≤ W`, and `TestCohomology.map Λ f n` is the pull-back `Hⁿ(W) → Hⁿ(U)` along `f`.
-/

namespace Existence.Variety
open FormalSeries.Variety MatrixAlgebra.Variety NumberFields.Variety PadicHodge.Variety

open CategoryTheory Subfunctor Function Ideal Abelian.Ext LongExactSeq

variable {Λ : Ab.{0}} {R : Type} [CommRing R] {X Y : PointFunctor} {U V W : Subfunctor Y}

/-- If the inclusion of the subfunctor `U` into `Y` is relatively affine (`Existence.Variety.IsRelAffine`:
its pull-back along every point is representable), so is the inclusion of its preimage under any
`f : X ⟶ Y`. -/
lemma IsRelAffine.preimage (h : IsRelAffine U.ι) (f : X ⟶ Y) : IsRelAffine (U.preimage f).ι := by
  -- the preimage of `U` is its pull-back along `f`
  refine h.baseChange (?_ : IsPullback (fromPreimage U f) (U.preimage f).ι U.ι f)
  rw [isPullback_iff]
  aesop (add simp [ExistsUnique, toFunctor])

/-- Pull-back along `(f, -g) : M ⟶ N ⊞ N'` sends the class with components `x`, `y` to
`f^* x - g^* y`. -/
private lemma map_biprod_lift_neg_biprodAddEquiv_symm {F M N N' : AbFunctor TestRing} (f : M ⟶ N)
    (g : M ⟶ N') {n : ℕ} (x : H N F n) (y : H N' F n) :
    H.map F (Limits.biprod.lift f (-g)) n (biprodAddEquiv.symm (x, y)) =
      H.map F f n x - H.map F g n y := by
  simp [biprodAddEquiv, H.map, sub_eq_add_neg]

/-- On test rings, let `U ⊔ V ≤ W` (this is `h_le`), and let `U ⊔ V`, seen as a subfunctor of `W`,
be dense in `W` for the locally constant `Λ`-valued coefficients. Then the inclusion `U ⊔ V → W`
induces isomorphisms `Hⁿ(W) → Hⁿ(U ⊔ V)` in every degree. -/
lemma TestCohomology.isCohomEquiv_sup_of_isCohomDense
    (h_dense : IsCohomDense (locConstCoeff Λ) (((U ⊔ V).preimage W.ι).whisker testIncl))
    (h_le : U.whisker testIncl ⊔ V.whisker testIncl ≤ W.whisker testIncl) :
    IsCohomEquiv (locConstCoeff Λ) (freeAb.map (homOfLe h_le)) := by
  have h_range : Subfunctor.range (homOfLe h_le) = ((U ⊔ V).preimage W.ι).whisker testIncl := by
    aesop (add simp [homOfLe, toFunctor])
  exact (isCohomEquiv_iff_range h_range).2 h_dense.isCohomEquiv

/-- The restriction `Hⁿ(W) → Hⁿ(U) × Hⁿ(V)` on test rings is the restriction to `U ⊔ V`, followed by
the pull-back along `ℤ[U] ⊞ ℤ[V] → ℤ[U ⊔ V]` and the splitting of the cohomology of the sum. -/
private lemma TestCohomology.prod_map_homOfLe_eq_comp (hUW : U ≤ W) (hVW : V ≤ W)
    (h_le : U.whisker testIncl ⊔ V.whisker testIncl ≤ W.whisker testIncl) (n : ℕ) :
    ⇑((map Λ (homOfLe hUW) n).prod (map Λ (homOfLe hVW) n)) =
      biprodAddEquiv ∘
        H.map (locConstCoeff Λ) (Limits.biprod.desc (freeAb.map (homOfLe le_sup_left))
          (freeAb.map (homOfLe le_sup_right))) n ∘
        H.map (locConstCoeff Λ) (freeAb.map (homOfLe h_le)) n := by
  symm
  funext x
  simp [biprodAddEquiv, H.map, ← Functor.map_comp]
  rfl

/-- Mayer–Vietoris for subfunctors `U, V ≤ W` of `Y`, in the cohomology `H` of the free abelian
functors `ℤ[−]` restricted to test rings (`testIncl`), with coefficients `locConstCoeff Λ`
(A ↦ locally constant functions Spec A → Λ). Assume `U ⊔ V` is dense in `W` for these coefficients
(`IsCohomDense`: for every point h_A → W on test rings, the inclusion of the preimage of `U ⊔ V`
into h_A induces bijections on all `Ext^n(−, locConstCoeff Λ)`). If in each degree `m < n` every
class on `U ⊓ V` is a difference of restrictions of classes on `U` and on `V`, then the restriction
`Hⁿ(W) → Hⁿ(U) × Hⁿ(V)` is injective. -/
lemma TestCohomology.mayer_vietoris_injective_of_sub_surjective (hUW : U ≤ W) (hVW : V ≤ W)
    (h_dense : IsCohomDense (locConstCoeff Λ) (((U ⊔ V).preimage W.ι).whisker testIncl)) (n : ℕ)
    (h_surj : ∀ m < n, ∀ z : H (freeAb.obj (testIncl ⋙ (U ⊓ V).toFunctor)) (locConstCoeff Λ) m,
      ∃ (x : H (freeAb.obj (testIncl ⋙ U.toFunctor)) (locConstCoeff Λ) m)
        (y : H (freeAb.obj (testIncl ⋙ V.toFunctor)) (locConstCoeff Λ) m),
        map Λ (homOfLe inf_le_left) m x - map Λ (homOfLe inf_le_right) m y = z) :
    Injective ((map Λ (homOfLe hUW) n).prod (map Λ (homOfLe hVW) n)) := by
  -- In the long exact sequence of `0 → ℤ[U ⊓ V] → ℤ[U] ⊞ ℤ[V] → ℤ[U ⊔ V] → 0`, split the middle
  -- term by `biprodAddEquiv`; density lets `W` replace the union.
  have h_le : U.whisker testIncl ⊔ V.whisker testIncl ≤ W.whisker testIncl :=
    sup_le (fun A ↦ hUW (testIncl.obj A)) fun A ↦ hVW (testIncl.obj A)
  obtain ⟨w, h_exact⟩ :=
    mayer_vietoris_shortExact (U := U.whisker testIncl) (V := V.whisker testIncl)
  -- `Hⁿ(U ⊔ V) → Hⁿ(U) × Hⁿ(V)` is injective, as the next map is onto in lower degrees
  have h_inj : Injective ((contravariant h_exact (locConstCoeff Λ)).f n) := by
    refine (contravariant h_exact _).f_injective_of_g_surjective fun m hm z ↦ ?_
    obtain ⟨x, y, hxy⟩ := h_surj m hm z
    exact ⟨biprodAddEquiv.symm (x, y), (map_biprod_lift_neg_biprodAddEquiv_symm ..).trans hxy⟩
  rw [prod_map_homOfLe_eq_comp hUW hVW h_le]
  exact biprodAddEquiv.injective.comp
    (h_inj.comp (isCohomEquiv_sup_of_isCohomDense h_dense h_le n).injective)

/-- Mayer–Vietoris for subfunctors `U, V ≤ W` of `Y` with `U ⊔ V` dense in `W`, on test rings with
locally constant `Λ`-valued coefficients: if `U ⊓ V` has points only over the zero ring, then the
restriction `Hⁿ(W) → Hⁿ(U) × Hⁿ(V)` is bijective. -/
lemma TestCohomology.mayer_vietoris_bijective (hUW : U ≤ W) (hVW : V ≤ W)
    (h_dense : IsCohomDense (locConstCoeff Λ) (((U ⊔ V).preimage W.ι).whisker testIncl)) (n : ℕ)
    (h_zero : ∀ B : CommRingCat, (U ⊓ V).toFunctor.obj B → (0 : B) = 1) :
    Bijective ((map Λ (homOfLe hUW) n).prod (map Λ (homOfLe hVW) n)) := by
  have h_le : U.whisker testIncl ⊔ V.whisker testIncl ≤ W.whisker testIncl :=
    sup_le (fun A ↦ hUW (testIncl.obj A)) fun A ↦ hVW (testIncl.obj A)
  -- the short exact sequence `0 → ℤ[U ⊓ V] → ℤ[U] ⊞ ℤ[V] → ℤ[U ⊔ V] → 0` on test rings
  obtain ⟨w, h_exact⟩ :=
    mayer_vietoris_shortExact (U := U.whisker testIncl) (V := V.whisker testIncl)
  -- `U ⊓ V` is acyclic, so `U ⊔ V` has the cohomology of the middle term `ℤ[U] ⊞ ℤ[V]`
  have h_acyclic (m : ℕ)
      (x : H (freeAb.obj (U.whisker testIncl ⊓ V.whisker testIncl).toFunctor) (locConstCoeff Λ) m) :
      x = 0 :=
    hasPartitions_locConstCoeff.eq_zero_of_zero_ring (fun (A : TestRing) ↦ h_zero A.obj) m x
  rw [prod_map_homOfLe_eq_comp hUW hVW h_le]
  exact biprodAddEquiv.bijective.comp ((isCohomEquiv_quotient_of_acyclic h_exact h_acyclic n).comp
    (isCohomEquiv_sup_of_isCohomDense h_dense h_le n))

/-- Mayer–Vietoris for `U, V ≤ W` with `U ⊔ V` dense in `W`, on test rings with coefficients `Λ`,
with `U ⊓ V` given as `T` and `hT`: `Hⁿ(W) → Hⁿ(U) × Hⁿ(V)` is injective if in each degree `m < n`
every class on `T` is a difference of restrictions from `U` and `V`, and bijective if `T` has
points only over the zero ring. The two halves are `mayer_vietoris_injective_of_sub_surjective`
and `mayer_vietoris_bijective`. -/
lemma TestCohomology.mayer_vietoris_injective (hUW : U ≤ W) (hVW : V ≤ W)
    (h_dense : IsCohomDense (locConstCoeff Λ) (((U ⊔ V).preimage W.ι).whisker testIncl)) (n : ℕ)
    {T : Subfunctor Y} (hT : T = U ⊓ V) :
    ((∀ m < n, ∀ z : H (freeAb.obj (testIncl ⋙ T.toFunctor)) (locConstCoeff Λ) m,
        ∃ (x : H (freeAb.obj (testIncl ⋙ U.toFunctor)) (locConstCoeff Λ) m)
          (y : H (freeAb.obj (testIncl ⋙ V.toFunctor)) (locConstCoeff Λ) m),
          map Λ (homOfLe (hT.le.trans inf_le_left)) m x -
            map Λ (homOfLe (hT.le.trans inf_le_right)) m y = z) →
      Injective ((map Λ (homOfLe hUW) n).prod (map Λ (homOfLe hVW) n))) ∧
    ((∀ B : CommRingCat, T.toFunctor.obj B → (0 : B) = 1) →
      Bijective ((map Λ (homOfLe hUW) n).prod (map Λ (homOfLe hVW) n))) := by
  subst hT
  exact ⟨mayer_vietoris_injective_of_sub_surjective hUW hVW h_dense n,
    mayer_vietoris_bijective hUW hVW h_dense n⟩

/-- The subfunctors `U a ⊆ Y`, for ideals `a` of `R`, behave like the zero loci `V(a)` of the
ideals in `Spec R`. -/
structure IsZeroLocusFamily (U : Ideal R → Subfunctor Y) : Prop where
  /-- Each inclusion `U a ⊆ Y` is relatively affine. -/
  isRelAffine (a : Ideal R) : IsRelAffine (U a).ι
  /-- The zero locus of a sum of ideals is the intersection of their zero loci. -/
  mem_sSup_iff {A : CommRingCat} {x : Y.obj A} {c : Set (Ideal R)} :
    x ∈ (U (sSup c)).obj A ↔ ∀ a ∈ c, x ∈ (U a).obj A
  /-- The zero locus of the unit ideal has points only over the zero ring. -/
  subsingleton_of_mem_top {A : CommRingCat} {x : Y.obj A} (hx : x ∈ (U ⊤).obj A) : Subsingleton A

namespace IsZeroLocusFamily

variable {U : Ideal R → Subfunctor Y} {A : CommRingCat} {x : Y.obj A}

/-- Every point lies in the zero locus of the zero ideal. -/
lemma mem_bot (hU : IsZeroLocusFamily U) : x ∈ (U ⊥).obj A := by
  rw [← sSup_empty, hU.mem_sSup_iff]
  simp

/-- The zero locus of `a ⊔ b` is the intersection of the zero loci of `a` and `b`. -/
lemma mem_sup_iff (hU : IsZeroLocusFamily U) {a b : Ideal R} :
    x ∈ (U (a ⊔ b)).obj A ↔ x ∈ (U a).obj A ∧ x ∈ (U b).obj A := by
  rw [← sSup_pair, hU.mem_sSup_iff]
  simp

/-- Larger ideals have smaller zero loci. -/
lemma antitone (hU : IsZeroLocusFamily U) : Antitone U := by
  intro a b hab A x hx
  rw [← sup_eq_right.mpr hab] at hx
  exact (hU.mem_sup_iff.mp hx).left

/-- The preimages of the zero loci under `p : Z ⟶ Y` also shrink as the ideal grows. -/
lemma antitone_preimage (hU : IsZeroLocusFamily U) {Z : PointFunctor} (p : Z ⟶ Y) :
    Antitone fun a : Ideal R ↦ (U a).preimage p :=
  fun _ _ hab A _ hz ↦ hU.antitone hab A hz

/-- The zero loci of `(e)` and `(1 - e)` meet only over the zero ring. -/
lemma subsingleton_of_mem_span_of_mem_span_one_sub (hU : IsZeroLocusFamily U) {e : R}
    (hx : x ∈ (U (span {e})).obj A) (hx' : x ∈ (U (span {1 - e})).obj A) : Subsingleton A := by
  have h_top : span {e} ⊔ span {1 - e} = (⊤ : Ideal R) :=
    (sup_eq_top_iff_isCoprime e (1 - e)).2 ⟨1, 1, by simp⟩
  refine hU.subsingleton_of_mem_top (x := x) ?_
  rw [← h_top, hU.mem_sup_iff]
  exact ⟨hx, hx'⟩

end IsZeroLocusFamily

/-- Let `s : X ⟶ reprBy S` be a map to the functor `h_S` represented by the ring `S`. The
subfunctors `zeroPoints s J` of points whose ring map `S → A` kills the ideal `J` form a family
of zero loci (`Existence.Variety.IsZeroLocusFamily`). -/
lemma isZeroLocusFamily_zeroPoints {S : CommRingCat} (s : X ⟶ reprBy S) :
    IsZeroLocusFamily fun J : Ideal S ↦ zeroPoints s J where
  isRelAffine J := isRelAffine_zeroPoints s J
  mem_sSup_iff {A x c} :=
    -- `x` lies in `zeroPoints s J` iff `J` is contained in the kernel of its ring map
    sSup_le_iff (a := RingHom.ker (baseRingMap s x).hom)
  subsingleton_of_mem_top {A x} hx := by
    have h_one : baseRingMap s x 1 = 0 := hx 1 Submodule.mem_top
    exact subsingleton_of_zero_eq_one (by simpa using h_one.symm)

/-- Mayer–Vietoris for the two pieces that an element `e` cuts out of a zero locus `U a`, pulled
back along `p : Z ⟶ Y`. If `U (e) ⊔ U (1 - e)` is dense in `Y` on test rings, then the restriction
`Hⁿ(U a) → Hⁿ(U (a ⊔ (e))) × Hⁿ(U (a ⊔ (1 - e)))` of the preimages is bijective: the union of the
two pieces is dense in `U a`, and they meet only over the zero ring. -/
private lemma bijective_prod_map_sup_span_of_isCohomDense {U : Ideal R → Subfunctor Y}
    (hU : IsZeroLocusFamily U) {e : R}
    (h_dense : IsCohomDense (locConstCoeff Λ) ((U (span {e}) ⊔ U (span {1 - e})).whisker testIncl))
    {Z : PointFunctor} (p : Z ⟶ Y) (a : Ideal R) (n : ℕ) :
    Bijective
      ((TestCohomology.map Λ
          (homOfLe (hU.antitone_preimage p (le_sup_left : a ≤ a ⊔ span {e}))) n).prod
        (TestCohomology.map Λ
          (homOfLe (hU.antitone_preimage p (le_sup_left : a ≤ a ⊔ span {1 - e}))) n)) := by
  refine TestCohomology.mayer_vietoris_bijective _ _ ?_ n ?_
  · -- a point over `U a` and over `U (e)` or `U (1 - e)` lies over one of the two pieces
    refine h_dense.of_preimage_le (mapOnTests (Subfunctor.ι _ ≫ p)) fun A z hz ↦ ?_
    exact hz.imp (fun hz_e ↦ hU.mem_sup_iff.mpr ⟨z.property, hz_e⟩)
      fun hz_e' ↦ hU.mem_sup_iff.mpr ⟨z.property, hz_e'⟩
  · -- the two pieces meet only over the zero ring
    rintro B ⟨z, hz_e, hz_e'⟩
    have h_subsingleton : Subsingleton B := hU.subsingleton_of_mem_span_of_mem_span_one_sub
      (hU.mem_sup_iff.mp hz_e).right (hU.mem_sup_iff.mp hz_e').right
    exact Subsingleton.elim 0 1

/-- Over a zero locus `U a`, either the pull-back `Hⁿ(U a) → Hⁿ(u⁻¹(U a))` along `u : X ⟶ Y` is
bijective, or an idempotent `e` splits `a`: neither `e` nor `1 - e` lies in `a`. The first case
holds for `a = ⊤`, where both groups vanish, and, by `h_conn`, for proper `a` that no idempotent
splits. -/
private lemma bijective_map_fromPreimage_or_exists_isIdempotentElem {U : Ideal R → Subfunctor Y}
    (hU : IsZeroLocusFamily U) (u : X ⟶ Y)
    (h_conn : ∀ a : Ideal R, a ≠ ⊤ → (∀ e : R, IsIdempotentElem e → e ∈ a ∨ 1 - e ∈ a) →
      IsTestCohomEquiv Λ (fromPreimage (U a) u))
    (a : Ideal R) (n : ℕ) :
    Bijective (TestCohomology.map Λ (fromPreimage (U a) u) n) ∨
      ∃ e : R, IsIdempotentElem e ∧ e ∉ a ∧ 1 - e ∉ a := by
  refine or_iff_not_imp_right.mpr fun h_no_split ↦ ?_
  obtain rfl | ha := eq_or_ne a ⊤
  · -- all points of `U ⊤` and of its preimages lie over the zero ring, so both groups vanish
    have h_vanish {Z : PointFunctor} (p : Z ⟶ Y)
        (x : H (freeAb.obj (testIncl ⋙ ((U ⊤).preimage p).toFunctor)) (locConstCoeff Λ) n) :
        x = 0 := by
      refine hasPartitions_locConstCoeff.eq_zero_of_zero_ring (fun B z ↦ ?_) n x
      exact (hU.subsingleton_of_mem_top z.property).elim 0 1
    -- the preimage of `U ⊤` along `𝟙 Y` is `U ⊤` itself
    exact ⟨fun x y _ ↦ (h_vanish (𝟙 Y) x).trans (h_vanish (𝟙 Y) y).symm,
      fun y ↦ ⟨0, (h_vanish u _).trans (h_vanish u y).symm⟩⟩
  · -- `a` is proper and no idempotent splits it
    refine h_conn a ha (fun e he ↦ ?_) n
    by_contra h_not
    exact h_no_split ⟨e, he, not_or.mp h_not⟩

/-- Local-to-global principle. Let `X`, `Y` have continuous cohomology with coefficients `Λ`
(`IsCohomContinuous`), and let the `U a ⊆ Y`, `a` an ideal of `R`, be zero loci
(`IsZeroLocusFamily`). Assume that for every idempotent `e`, `U (e) ⊔ U (1 - e)` is dense for
locally constant `Λ`-coefficients (`IsCohomDense`): for each point `h_A → Y` with `A` a test ring
(`testIncl`), the inclusion of its preimage in `h_A` is a cohomology equivalence. If `u : X ⟶ Y`
induces isomorphisms on cohomology (`IsTestCohomEquiv`) over `U a` for each proper ideal `a`
containing `e` or `1 - e` for every idempotent `e` (each connected piece), then so does `u`. -/
lemma IsTestCohomEquiv.of_connected (hX : IsCohomContinuous Λ X)
    (hY : IsCohomContinuous Λ Y) (u : X ⟶ Y) {U : Ideal R → Subfunctor Y} (hU : IsZeroLocusFamily U)
    (h_dense : ∀ e : R, IsIdempotentElem e →
      IsCohomDense (locConstCoeff Λ) ((U (span {e}) ⊔ U (span {1 - e})).whisker testIncl))
    (h_conn : ∀ a : Ideal R, a ≠ ⊤ → (∀ e : R, IsIdempotentElem e → e ∈ a ∨ 1 - e ∈ a) →
      IsTestCohomEquiv Λ (fromPreimage (U a) u)) :
    IsTestCohomEquiv Λ u := by
  -- By Zorn's lemma, using continuity along chains, it is enough to prove bijectivity over `U a`
  -- from bijectivity over all `U b`, `a < b`. If `a` is not connected, an idempotent `e` splits
  -- `U a` into `U (a + (e))` and `U (a + (1 - e))`.
  -- First replace `Y` by `U ⊥`, which is all of `Y`.
  have h_bot : IsCohomDense (locConstCoeff Λ) ((U ⊥).whisker testIncl) :=
    .of_top_le fun A y _ ↦ hU.mem_bot
  refine h_bot.isCohomEquiv_of_fromPreimage fun n ↦ ?_
  -- `G a = Hⁿ(U a)` and `K a = Hⁿ(u⁻¹(U a))`, with restriction maps, and `π a : G a → K a` is the
  -- pull-back along `u`; the goal is that `π ⊥` is bijective.
  let G : Ideal R ⥤ AddCommGrpCat := TestCohomology.antitoneFamily hU.antitone Λ n
  let K : Ideal R ⥤ AddCommGrpCat := TestCohomology.antitoneFamily (hU.antitone_preimage u) Λ n
  let π (a : Ideal R) : G.obj a →+ K.obj a := TestCohomology.map Λ (fromPreimage (U a) u) n
  show Bijective (π ⊥)
  have h_nat {a b : Ideal R} (f : a ⟶ b) (x : G.obj a) : K.map f (π a x) = π b (G.map f x) :=
    -- both sides are the pull-back along the composite `u⁻¹(U b) → U a`
    calc K.map f (π a x)
      _ = TestCohomology.map Λ
            (homOfLe (hU.antitone_preimage u f.le) ≫ fromPreimage (U a) u) n x :=
        (TestCohomology.map_comp ..).symm
      _ = TestCohomology.map Λ (fromPreimage (U b) u ≫ homOfLe (hU.antitone f.le)) n x := rfl
      _ = π b (G.map f x) := TestCohomology.map_comp ..
  -- For directed `c`, the vertex is `sSup c`: `U (sSup c)` contains the intersection of the
  -- `U a`, so continuity makes the cohomology over it the colimit.
  have h_colim : ∀ {c : Set (Ideal R)} [IsDirectedOrder c] [Nonempty c],
      ∃ t : Limits.Cocone (Subtype.mono_coe fun a : Ideal R ↦ a ∈ c).functor,
        IsFilteredColimit (G.mapCocone t) ∧ IsFilteredColimit (K.mapCocone t) := by
    intro c hc_directed hc_nonempty
    have h_inter {A : CommRingCat} {y : Y.obj A} (hy : ∀ j : c, y ∈ (U j).obj A) :
        y ∈ (U (sSup c)).obj A := by
      simpa [hU.mem_sSup_iff] using hy
    exact ⟨⟨sSup c, { app a := homOfLE (le_sSup a.property) }⟩,
      hY.isFilteredColimit_antitoneFamily hU.antitone hU.isRelAffine h_inter,
      hX.isFilteredColimit_antitoneFamily (hU.antitone_preimage u)
        (fun a ↦ (hU.isRelAffine a).preimage u) h_inter⟩
  constructor
  · refine injective_of_isFilteredColimit_of_map_eq_zero h_nat h_colim (fun a x hx h_later ↦ ?_) ⊥
    obtain h_bij | ⟨e, he_idem, he_notMem, he'_notMem⟩ :=
      bijective_map_fromPreimage_or_exists_isIdempotentElem hU u h_conn a n
    · exact (map_eq_zero_iff (π a) h_bij.injective).mp hx
    · -- `x` dies on both pieces, whose ideals are strictly larger than `a`; the preimage of
      -- `U a` along `𝟙 Y` is `U a` itself
      have h_lt_e : a < a ⊔ span {e} := by simpa using he_notMem
      have h_lt_e' : a < a ⊔ span {1 - e} := by simpa using he'_notMem
      have h_restrict_zero : (G.map h_lt_e.le.hom x, G.map h_lt_e'.le.hom x) = 0 :=
        Prod.ext (h_later _ h_lt_e) (h_later _ h_lt_e')
      exact (map_eq_zero_iff _
        (bijective_prod_map_sup_span_of_isCohomDense hU (h_dense e he_idem) (𝟙 Y) a n).injective
        (x := x)).mp h_restrict_zero
  · refine surjective_of_isFilteredColimit_of_exists_lift h_nat h_colim (fun a y h_later ↦ ?_) ⊥
    obtain h_bij | ⟨e, he_idem, he_notMem, he'_notMem⟩ :=
      bijective_map_fromPreimage_or_exists_isIdempotentElem hU u h_conn a n
    · exact h_bij.surjective y
    · -- Lift the restrictions of `y` to the two pieces, glue the lifts on `U a`, and compare the
      -- image of the glued class with `y` on the pieces.
      have h_lt_e : a < a ⊔ span {e} := by simpa using he_notMem
      have h_lt_e' : a < a ⊔ span {1 - e} := by simpa using he'_notMem
      obtain ⟨x₁, hx₁⟩ : ∃ x₁ : G.obj (a ⊔ span {e}), π _ x₁ = K.map h_lt_e.le.hom y :=
        h_later _ h_lt_e
      obtain ⟨x₂, hx₂⟩ : ∃ x₂ : G.obj (a ⊔ span {1 - e}), π _ x₂ = K.map h_lt_e'.le.hom y :=
        h_later _ h_lt_e'
      obtain ⟨x, hx⟩ : ∃ x : G.obj a, (G.map h_lt_e.le.hom x, G.map h_lt_e'.le.hom x) = (x₁, x₂) :=
        (bijective_prod_map_sup_span_of_isCohomDense hU (h_dense e he_idem) (𝟙 Y) a n).surjective
          (x₁, x₂)
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hx
      refine ⟨x,
        (bijective_prod_map_sup_span_of_isCohomDense hU (h_dense e he_idem) u a n).injective ?_⟩
      exact Prod.ext ((h_nat le_sup_left.hom x).trans hx₁) ((h_nat le_sup_left.hom x).trans hx₂)

end Existence.Variety
