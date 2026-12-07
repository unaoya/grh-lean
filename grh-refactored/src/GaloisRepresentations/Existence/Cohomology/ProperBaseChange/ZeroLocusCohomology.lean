module

public import GaloisRepresentations.Existence.Cohomology.ProperBaseChange.ProperFunctors
public import GaloisRepresentations.Existence.Cohomology.ChernClasses.ChernClass
public import GaloisRepresentations.Existence.Cohomology.ProperBaseChange.SubringSplitting
public import GaloisRepresentations.Existence.Cohomology.ProperBaseChange.ClosedFieldExtensionInvariance
public import GaloisRepresentations.Existence.Cohomology.Etale.AdditiveYoneda
public import GaloisRepresentations.Existence.Cohomology.Etale.CohomologyAsExt
public import GaloisRepresentations.Existence.Cohomology.Etale.CohomologyFunctoriality
public import GaloisRepresentations.Existence.Cohomology.Etale.TestCohomology
public import GaloisRepresentations.Existence.Cohomology.TorsionCoefficients.SliceCohomology
public import GaloisRepresentations.Existence.Cohomology.TorsionCoefficients.TensorClasses
public import GaloisRepresentations.Existence.Cohomology.TorsionCoefficients.TorsionTheories

/-!
# Projective-line tests for proper base change on a zero locus

Powers of the projective line are proper, and restrictions to zero loci detect classes with support.

## Relation to the literature

Source: variant of known. Artin, SGA 4, Exp. XII, 5.1, 5.4 and 5.5 (1973). The model here uses functors on rings and constant mod-ℓ coefficients.
-/

open Analysis ClassField Existence FormalSeries MatrixAlgebra NumberFields PadicHodge UnitaryGroups

@[expose] public section

noncomputable section

namespace Existence.Variety
open FormalSeries.Variety MatrixAlgebra.Variety NumberFields.Variety PadicHodge.Variety

/-! ## Powers of the projective line; proper base change for coefficients on a zero locus -/

section ProperBaseChange

open CategoryTheory MonoidalCategory CommRingCat Function projLine Ideal AddEquiv Functor
  InvertsPrime

variable {ℓ : ℕ} {A : Type} [CommRing A] {X : CommRingCat ⥤ Type 1} {D : Type _} [Category D]
  (g : D ⥤ TestOver A) (I : IdealFamily (elementsProj (X ⊗ reprBy (CommRingCat.of A))))
  (c : TestOver A)

/-- For every index type `ι`, the power `(ℙ¹)^ι` of the projective line (`projLinePow ι`) is
proper over `ℤ`, through its unique map to the terminal functor `reprBy ℤ`. -/
lemma isProperOver_projLinePow (ι : Type) :
    IsProperOver ((zIsInitial.op.isTerminalObj uliftCoyoneda (Opposite.op (CommRingCat.of ℤ))).from
      (projLinePow ι)) := by
  -- The universal point is the family `(1 + u_i v_i : v_i)` over `ℤ[u_i, v_i]`.
  refine
    { diagonal_closed := fun B x y ↦ ?_
      valuative_cover := ⟨of (FreeCommRing (ι ⊕ ι)), fun i ↦ ⟨⟦(.of (.inl i), .of (.inr i))⟧⟩,
        fun {K} _ _ O x _ ↦ ?_⟩ }
  · -- Separated: two families agree exactly where the determinants of their rows vanish.
    refine ⟨⨆ i, span {(unimodularRow (x i)).1 * (unimodularRow (y i)).2 -
      (unimodularRow (x i)).2 * (unimodularRow (y i)).1}, fun B' f ↦ ?_⟩
    rw [iSup_le_iff]
    refine funext_iff.trans (forall_congr' fun i ↦ ULift.up_inj.trans ?_)
    rw [← (x i).down.out_eq, ← (y i).down.out_eq]
    simp [Quotient.eq, projLineSetoid, unimodularRow, sub_eq_zero]
  · -- Valuative criterion: each point of the line over `K` is `(1 + u v : v)` with `u, v` in `O`,
    -- since one of its two homogeneous coordinates is a multiple of the other by an element of `O`.
    have h_point (a : K × K) : ∃ u v : O, (⟦(u, v)⟧ : Quotient (projLineSetoid K)) = ⟦a⟧ := by
      rcases le_total (O.valuation a.2) (O.valuation (1 + a.1 * a.2)) with h_le | h_le
      · obtain ⟨c, hc⟩ : ∃ c : O, (c : K) * (1 + a.1 * a.2) = a.2 :=
          (O.valuation_le_iff _ _).mp h_le
        exact ⟨0, c, by simp [Quotient.eq, projLineSetoid, hc]⟩
      · obtain ⟨c, hc⟩ : ∃ c : O, (c : K) * a.2 = 1 + a.1 * a.2 := (O.valuation_le_iff _ _).mp h_le
        exact ⟨c - 1, 1, by simp [Quotient.eq, projLineSetoid, hc]⟩
    choose u v huv using fun i : ι ↦ h_point (x i).down.out
    refine ⟨ofHom (FreeCommRing.lift (Sum.elim u v)), funext fun i ↦ congrArg ULift.up ?_⟩
    simpa using huv i

/-- For a test `c` over `A` and a prime `P` of `c`, the residue field of `c` at `P` as a test over
`A`, together with the canonical map from `c` to it. -/
def residueTest (P : PrimeSpectrum c.1) : Under c :=
  -- the residue field at `P` is a test, being that of an absolutely integrally closed local domain
  have := (c.2.exists_valuationSubring_atPrime P).1
  Under.mk (Y := ⟨CommAlgCat.of A P.1.ResidueField, isTest_of_preValuationRing⟩)
    ⟨CommAlg.homOfRingHom (algebraMap ..) (by tauto)⟩

/-- Classes are detected at points, for a functor `g` from `D` to tests over `A` and a coefficient
`F` on `D`. For a test `c` over `A` the groups in question are `Extⁿ(ℤ[Hom(c, g –)], F)`, and a
class vanishes at a prime `P` of `c` if it restricts to zero over the residue field of `c` at
`P` (`residueTest c P`). -/
structure IsDetectedAtPoints (F : AbFunctor D) : Prop where
  /-- For a class `x` over a test `c`, the set `z` of primes of `c` at which `x` vanishes is open,
  and if `z` is all of `Spec c`, then `x = 0`. -/
  isOpen_zero_set_and_eq_zero (c : TestOver A) (n : ℕ)
    (x : H (freeAb.obj (g ⋙ reprFunctor.obj (Opposite.op c))) F n) :
    let z := {P : PrimeSpectrum c.obj |
      H.map F (freeAb.map (g.whiskerLeft (reprMap (residueTest c P).hom))) n x = 0}
    IsOpen z ∧ (z = Set.univ → x = 0)
  /-- A map `φ : V ⟶ k` of tests over `A` that are fields induces bijections on these groups. -/
  isCohomEquiv_map_of_isField (V k : TestOver A) (φ : V ⟶ k) (hV : IsField V.obj)
    (hk : IsField k.obj) :
    IsCohomEquiv F (freeAb.map (g.whiskerLeft (reprMap φ)))

/-- The family I on the points of X × Spec A, pulled back to tests: to a test B over A and x ∈ X(B)
it assigns the ideal of I at the point (x, A → B). -/
def IdealFamily.pullToTests : IdealFamily (ringOf (testOfPoint A X)) :=
  -- `a` is a test over `A` with a point `a.2` of `X`; its structure map is a point of
  -- `reprBy (of A)`, and a morphism `f` respects both.
  I.whisker
    (sectionLift (ringOf (testOfPoint A X))
      ⟨fun a ↦ (a.2, ⟨ofHom (algebraMap A a.1.1)⟩), fun f ↦
        congr(⟨$(f.2), ⟨ofHom $(f.1.1.1.comp_algebraMap)⟩⟩)⟩)

/-- For a family `I` of ideals on the points of `X × Spec A` and `p : X ⟶ reprBy ℤ`, the subfunctor
of the base change `X_A` of the points at which `I` is zero. -/
private def botLocusBaseChange (p : X ⟶ reprBy (CommRingCat.of ℤ)) :
    Subfunctor (baseChangeOf p (zIsInitial.to (of A))) :=
  ⟨fun C ↦ {x : (baseChangeOf p (zIsInitial.to (CommRingCat.of A))).obj C | I.ideal
    (Functor.elementsMk _ C x.1) = ⊥},
    fun {C C'} f x ↦ @I.botLocus.map (Functor.elementsMk _ C x.1)
      (Functor.elementsMk _ C' ((baseChangeOf p (zIsInitial.to (of A))).map f x).1) ⟨f, rfl⟩ ⟨⟩⟩

/-- If `X` is proper over `ℤ`, the locus `botLocusBaseChange I p` in `X_A` where the family of
ideals `I` is zero is proper over `A`: a universal point `a` of `X_A`, taken modulo the ideal of
`I` at `a`, is a universal point of the locus. -/
private lemma isProperOver_botLocusBaseChange {p : X ⟶ reprBy (CommRingCat.of ℤ)}
    (hX : IsProperOver p) :
    IsProperOver ((botLocusBaseChange I p).ι ≫
      fibreProd.snd p (reprMap (zIsInitial.to (of A)))) := by
  let XA : CommRingCat ⥤ Type 1 := baseChangeOf p (zIsInitial.to (of A))
  let W : Subfunctor XA := botLocusBaseChange I p
  obtain ⟨h_sep, T, a, ha⟩ := hX.baseChange (zIsInitial.to (of A))
  let J : Ideal T := I.ideal (Functor.elementsMk _ T a.val)
  -- The image under `f` of the universal point `a` lies in `W` exactly when `f` kills `J`.
  have h_mem {C : CommRingCat} (f : T ⟶ C) : XA.map f a ∈ W.obj C ↔ J ≤ RingHom.ker f.hom := by
    have h_map : J.map f.hom = I.ideal (Functor.elementsMk _ C (XA.map f a).val) :=
      I.map_eq (a := Functor.elementsMk _ T a.val)
        (b := Functor.elementsMk _ C (XA.map f a).val) ⟨f, rfl⟩
    exact h_map.symm.congr_left.trans (map_eq_bot_iff_le_ker _)
  -- So `a` modulo `J` is a universal point of `W`.
  refine
    { diagonal_closed := fun C x y ↦ ?_
      valuative_cover := ⟨of (T ⧸ J), ⟨_, (h_mem _).mpr mk_ker.ge⟩, fun O z hz ↦ ?_⟩ }
  · exact (h_sep C x.val y.val).imp fun _ h_iff C' f ↦ Subtype.ext_iff.trans (h_iff C' f)
  · obtain ⟨f, hf⟩ : ∃ f : T ⟶ of O, XA.map (f ≫ ofHom O.subtype) a = z.val := ha O z.val hz
    have h_ker : J ≤ RingHom.ker (f ≫ ofHom O.subtype).hom :=
      (h_mem _).mp (by simpa only [hf] using z.property)
    exact ⟨ofHom (Ideal.Quotient.lift J f.hom fun _ hb ↦ Subtype.ext (h_ker hb)),
      Subtype.ext ((Functor.map_comp_apply ..).symm.trans hf)⟩

/-- Proper base change for a coefficient that is `ℤ/ℓ` on the zero locus of a family of ideals.
`InvertsPrime A ℓ`: `A` is an absolutely integrally closed local domain in which the prime `ℓ` is
invertible. Let `X` be proper over `ℤ` (`hX`), and `I` a family of ideals on the points of
`X × Spec A`, pulled back by `I.pullToTests` to pairs `(B, x)` of a test `B` over `A` (an
`A`-algebra whose ring is a test ring) and `x ∈ X(B)`. Let `F` be a functor from these pairs to
abelian groups, and `β` a map to `F` from the locally constant functions `Spec B → ℤ/ℓ` that is
bijective where `I = 0` (`hβ`). If the locus `I = 0` is dense for `F` (`h_dense`: over every
representable point its inclusion is an equivalence for `F`), then `F` is detected at points: for
every test `c` over `A`, a class in `Extⁿ(ℤ[Hom(c, testOfPoint –)], F)` that restricts to zero over
every residue field of `c` is zero. -/
lemma IdealFamily.isDetectedAtPoints_of_proper [InvertsPrime A ℓ]
    {p : X ⟶ reprBy (CommRingCat.of ℤ)} (hX : IsProperOver p)
    {F : (ringOf (𝟭 (TestOver A)) ⋙ X).Elements ⥤ AddCommGrpCat}
    (β : locConstAlong (testOfPoint A X) ⟶ F)
    (hβ : ∀ a : (ringOf (𝟭 (TestOver A)) ⋙ X).Elements, I.pullToTests.ideal a = ⊥ → Bijective (β a))
    (h_dense : IsCohomDense F I.pullToTests.botLocus) :
    IsDetectedAtPoints (testOfPoint A X) F := by
  -- The locus `W = {I = 0}` in `X_A` is proper over `A`. For a test `c` over `A`, the cohomology of
  -- `h_c` with coefficients `F` is that of `W_c` with coefficients `ℤ/ℓ`, naturally in `c`; both
  -- claims then come from `IsProperOver.isOpen_zero_set_and_eq_zero` and
  -- `IsProperOver.isTestCohomEquiv_field_extension`.
  let W : Subfunctor (baseChangeOf p (zIsInitial.to (of A))) := botLocusBaseChange I p
  let s : W.toFunctor ⟶ reprBy (of A) := W.ι ≫ fibreProd.snd p (reprMap (zIsInitial.to (of A)))
  have hs : IsProperOver s := isProperOver_botLocusBaseChange I hX
  -- `κ` compares `ℤ/ℓ` on all tests with `F` through `β`; `Wc c = W_c`, and `U c` is the part of
  -- `h_c` where `I = 0`.
  let κ : Comparison (locConstCoeff ⟨ZMod ℓ⟩) F := ⟨testOfPoint A X ⋙ TestOver.toTest A, β⟩
  let Wc (c : TestOver A) : CommRingCat ⥤ Type 1 := baseChangeOf s (ofHom (algebraMap A c.obj))
  let U (c : TestOver A) : Subfunctor (testOfPoint A X ⋙ reprBy c) :=
    I.pullToTests.botLocus.preimage (toUnit (testOfPoint A X ⋙ reprBy c))
  -- A map `c ⟶ d` with a point of `X(d)` where `I = 0` is a point of `W_c`.
  let u (c : TestOver A) : (U c).toFunctor ⟶ κ.functor ⋙ testIncl ⋙ Wc c :=
    { app d := ↾fun x ↦
        ⟨(⟨⟨(d.2, ⟨ofHom (algebraMap A d.1.1)⟩), congr(⟨$(zIsInitial.hom_ext ..)⟩)⟩, x.2⟩,
          ⟨ofHom x.1.1.1.1.1⟩), congr(⟨ofHom $(x.1.1.1.1.comp_algebraMap.symm)⟩)⟩
      naturality _ _ f := .symm congr(↾fun _ ↦ ⟨(⟨$(baseChangeOf.ext f.2 f.1.1.1.2), _⟩, _), _⟩) }
  -- `u c` is bijective on cohomology, because `β` is bijective where `I = 0`.
  have hu (c : TestOver A) : κ.IsBijective (freeAbMap (u c)) := by
    -- A point of `W_c(T)` is `x ∈ X(T)`, an `A`-algebra structure `α` on `T` with `I = 0` at
    -- `(x, α)`, and an `A`-algebra map `γ : c → T`; this point is its own universal point.
    refine Comparison.HasUniversalPoints.isBijective fun T ⟨⟨⟨⟨⟨x, ⟨α⟩⟩, _⟩, hI⟩, ⟨γ⟩⟩, hγ⟩ ↦ ?_
    let hT_algebra : Algebra A T.obj := α.hom.toAlgebra
    let B : (ringOf (𝟭 (TestOver A)) ⋙ X).Elements :=
      Functor.elementsMk _ ⟨.of A T.obj, T.property⟩ x
    let γA : c ⟶ B.1 := ⟨CommAlgCat.ofHom ⟨γ.hom, fun a ↦ congr($(hγ.symm).1.1 a)⟩⟩
    refine ⟨B, ⟨⟨γA⟩, hI⟩, 𝟙 T, ((baseChangeOf ..).map_id_apply ..).symm, fun D z f hf ↦ ?_,
      .comp (hβ B hI) bijective_id⟩
    -- The components of `hf` say that `f` is `A`-linear, sends `x` to the point of `D`, and
    -- carries `γ` to `z`.
    let fA : B.1 ⟶ D.1 := ⟨CommAlgCat.ofHom ⟨f.1.hom, fun a ↦ congr($hf.1.1.1.1.2.1.1 a).symm⟩⟩
    refine ⟨⟨fA, congr($hf.1.1.1.1.1).symm⟩, ⟨?_, rfl⟩, ?_⟩
    · exact congr(⟨⟨⟨CommAlgCat.ofHom ⟨$(hf.symm).1.2.1.1, _⟩⟩⟩, _⟩)
    · -- Uniqueness: a map `y` with `κ.functor.map y = f` is `fA`.
      rintro y ⟨-, rfl⟩
      rfl
  -- `I = 0` is dense for `F`, so `h_c` and `U c` have the same cohomology, which by `hu` is that of
  -- `W_c`.
  let e {c : TestOver A} {n : ℕ} :
      H (freeAb.obj (testOfPoint A X ⋙ reprBy c)) F n ≃+
        H (freeAb.obj (testIncl ⋙ Wc c)) (locConstCoeff ⟨ZMod ℓ⟩) n :=
    (ofBijective _ ((h_dense.preimage _).isCohomEquiv n)).trans (ofBijective _ (hu c n)).symm
  -- `e` is natural in `c`.
  have he {c k : TestOver A} (φ : c ⟶ k) (n : ℕ)
      (x : H (freeAb.obj (testOfPoint A X ⋙ reprBy c)) F n) :
      TestCohomology.map _
          (baseChangeTransition s ((ringOf (𝟭 _)).map φ) (hom_ext φ.1.1.comp_algebraMap)) n (e x) =
        e (H.map F (freeAb.map ((testOfPoint A X).whiskerLeft (reprMap φ))) n x) := by
    refine (hu k n).injective (.trans (κ.map_pull_eq_pull_map (a := freeAbMap (u c))
      (a' := freeAb.map (Subfunctor.fromPreimage _ (Functor.whiskerLeft _ (reprMap φ))))
      (by exact freeAb.hom_ext fun _ _ ↦ rfl) n _).symm ?_)
    -- `κ.pull (u d)` undoes the second half of `e`, so both sides pull `x` back along one map
    have h_pull_e {d : TestOver A} (y : H (freeAb.obj (testOfPoint A X ⋙ reprBy d)) F n) :
        κ.pull (freeAbMap (u d)) n (e y) = H.map F (freeAb.map (U d).ι) n y :=
      (ofBijective _ (hu d n)).apply_symm_apply _
    refine (congrArg _ (h_pull_e x)).trans (Eq.trans ?_ (h_pull_e _).symm)
    rw [H.map_map, H.map_map]
    rfl
  refine ⟨fun c n x ↦ ?_, fun V k φ hV hk n ↦ ?_⟩
  · -- `using!`: the residue map of `residueTest c P` and the algebra map to the residue field at
    -- `P` agree only after unfolding definitions.
    simpa only [← e.map_eq_zero_iff, ← he] using!
      hs.isOpen_zero_set_and_eq_zero isUnit_prime ⟨of _, c.property⟩
  · exact (Comparison.bijective_iff_of_comm_sq (he φ n) e.bijective e.bijective).mpr
      (hs.isTestCohomEquiv_field_extension isUnit_prime _ hV hk V.property.toIsAbsIntegrallyClosed
        k.property.toIsAbsIntegrallyClosed n)

end ProperBaseChange

end Existence.Variety

end
