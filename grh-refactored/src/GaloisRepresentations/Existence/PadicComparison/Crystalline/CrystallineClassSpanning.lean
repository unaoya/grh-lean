module

public import GaloisRepresentations.Existence.PadicComparison.Crystalline.DividedPowerEnvelope
public import GaloisRepresentations.Existence.Cohomology.Etale.ChartedSchemes
public import GaloisRepresentations.Existence.PadicComparison.Primitive.PeriodCoefficients
public import GaloisRepresentations.Existence.PadicComparison.Crystalline.ComparisonMap
public import GaloisRepresentations.Existence.PadicComparison.Crystalline.CrystallineChartComparison
public import GaloisRepresentations.Existence.Cohomology.Etale.AdditiveYoneda
public import GaloisRepresentations.Existence.Cohomology.Etale.CohomologyAsExt
public import GaloisRepresentations.Existence.Cohomology.Etale.CohomologyFunctoriality

/-!
# Spanning by crystalline classes

Flat base change and comparison on charted functors give spanning of
finite period cohomology by the classes pulled back from the divided-power reduction.

## Relation to the literature

Source: variant of known. Bhatt–Morrow–Scholze, *Integral p-adic Hodge theory*,
2018, Theorem 1.1(i), following Faltings, *Crystalline cohomology and p-adic
Galois representations*, 1989. This comparison is on p-adic tests and uses
p-complete torsion-free algebras modulo the divided-power ideal.
-/

open Analysis ClassField CyclotomicTower Existence FormalSeries MatrixAlgebra NumberFields PadicHodge Selmer ThetaFunction UnitaryGroups

@[expose] public section

noncomputable section

namespace Existence.Variety
open FormalSeries.Variety MatrixAlgebra.Variety NumberFields.Variety PadicHodge.Variety Selmer.Variety UnitaryGroups.Variety

/-!
## Spanning of period cohomology by crystalline classes

Here S is a ring with a map r : R → S/𝔡(S), O_C is an R-algebra, A_max an S-algebra, and V a
subfunctor of a functor X on R-algebras.

* `Existence.Variety.crysComparison`, `Existence.Variety.toCrysPoints`: the comparison from p-torsion-free
  p-complete S-algebras to p-adic tests, and the map from V on p-adic tests to D ↦ V(D/𝔡).
-/

section CrystallineClasses

open CategoryTheory ObjectProperty TensorProduct Ideal Function Functor Period Submodule LinearEquiv
  IsDiscreteValuationRing MvPolynomial Comparison H Module Abelian Flat LinearMap Quotient Envelope

variable {p : ℕ} [ThePrime p]
  {S R : Type} [CommRing S] [CommRing R]
  {r : R →+* S ⧸ pdIdeal S} {X : CommAlg R ⥤ Type 1} (V : Subfunctor X)

/-- Flat base change for the maps from an S/𝔡(S)-algebra to reductions modulo divided powers. Here
𝔡 is the ideal `Existence.Variety.pdIdeal` of the x with n! ∣ x^n for all n, and G is a commutative
S/𝔡(S)-algebra. The free abelian group on the functor B ↦ Hom(G, B/𝔡(B)), on p-torsion-free
p-complete S-algebras B, has flat base change (`Existence.Variety.HasFlatBaseChange`): its cohomology
commutes with tensoring by flat modules. -/
lemma HasFlatBaseChange.pdReduction_reprBy (G : CommAlg (S ⧸ pdIdeal S)) :
    HasFlatBaseChange (freeAb.obj (pdReduction (RingHom.id (S ⧸ pdIdeal S)) ⋙ reprBy G)) := by
  -- Čech descent along the cover `q : L ⟶ Hom (G, – / 𝔡)`, where a point of `L B` is a map
  -- `G ⟶ B / 𝔡` together with a lift to `B` of the image of each element of `G`.
  let ρ : CrysTest S ⥤ CommAlg (S ⧸ pdIdeal S) := pdReduction (.id (S ⧸ pdIdeal S))
  let L : CrysTest S ⥤ Type 1 := .mk
    (fun B ↦ {x : ULift (G ⟶ ρ.obj B) × (G → B) // ∀ g, (x.2 g : B ⧸ pdIdeal B) = x.1.1 g})
    fun f ↦ ↾fun x ↦ ⟨(⟨x.1.1.1 ≫ ρ.map f⟩, f.1 ∘ x.1.2), fun g ↦ congr(ρ.map f $(x.2 g))⟩
  let q : L ⟶ ρ ⋙ reprBy G := .mk fun B ↦ ↾fun x ↦ x.1.1
  -- Lifts can always be chosen, so the image of `q` is everything.
  have h_onto (B : CrysTest S) : Bijective ((Subfunctor.range q).ι.app B) := by
    refine (Equiv.subtypeUnivEquiv fun y ↦ ?_).bijective
    let lifts : G → B := fun g ↦ Quot.out (y.down.hom g)
    exact ⟨⟨(y, lifts), fun g ↦ Quot.out_eq (y.down.hom g)⟩, rfl⟩
  refine isClosedClass.freeAb_of_bijective _ h_onto fun S' T M ↦
    fun Φ ↦ HasBaseChange.devissage.allBijective_freeAb_range_of_cech q fun m ↦ ?_
  -- The `(m + 1)`-fold fibre power of `q` is represented by the envelope `E` of the polynomial
  -- ring on `m + 1` copies of `G` along the kernel of `π : X (i, g) ↦ g`.
  let π : MvPolynomial (Fin (m + 1) × G) S →+* G :=
    eval₂Hom ((algebraMap (S ⧸ pdIdeal S) G).comp (pdQuotientMk S)) Prod.snd
  have hπ : Surjective π := fun g ↦ ⟨X (0, g), by simp [π]⟩
  let E : CrysTest S := Envelope S {f | π f = 0}
  -- The kernel of `π` lands in `𝔡 E`, so `π` induces `y : G → E / 𝔡`.
  have h_ker_le : RingHom.ker π ≤
      RingHom.ker ((pdQuotientMk E).comp (algebraMap (MvPolynomial (Fin (m + 1) × G) S) E)) :=
    fun f hf ↦ eq_zero_iff_mem.2 (algebraMap_mem_pdIdeal S _ hf)
  obtain ⟨y, hy⟩ : ∃ y : G →+* E ⧸ pdIdeal E, ∀ x : MvPolynomial (Fin (m + 1) × G) S,
      y (π x) = Ideal.Quotient.mk (pdIdeal E) (algebraMap (MvPolynomial (Fin (m + 1) × G) S) E x) :=
    ⟨π.liftOfSurjective hπ ⟨_, h_ker_le⟩, π.liftOfSurjective_comp_apply hπ ⟨_, h_ker_le⟩⟩
  -- `y` is a map of `S / 𝔡`-algebras: on the class of `s : S` both sides are the class of `s`.
  have hy_algebraMap (c : S ⧸ pdIdeal S) :
      y (algebraMap (S ⧸ pdIdeal S) G c) = algebraMap (S ⧸ pdIdeal S) (ρ.obj E) c := by
    obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective c
    rw [show algebraMap (S ⧸ pdIdeal S) G (Ideal.Quotient.mk _ s) = π (C s) by simp [π], hy]
    exact congrArg (Ideal.Quotient.mk (pdIdeal E))
      (IsScalarTower.algebraMap_apply S (MvPolynomial (Fin (m + 1) × G) S) E s).symm
  let y' : G ⟶ ρ.obj E := CommAlg.homOfRingHom y hy_algebraMap
  -- The variable `X (i, g)` of the envelope lifts `y g`.
  have hy_X (i : Fin (m + 1)) (g : G) :
      Ideal.Quotient.mk (pdIdeal E) (algebraMap (MvPolynomial (Fin (m + 1) × G) S) E (X (i, g))) =
        y g := by
    simp [← hy, π]
  -- The universal point: `y` with the lifts `g ↦ X (i, g)`.
  let z : (cech q m).obj E :=
    ⟨fun i ↦ ⟨(⟨y'⟩, fun g ↦ algebraMap (MvPolynomial _ S) E (X (i, g))), hy_X i⟩, fun _ _ ↦ rfl⟩
  -- Representable functors have base change, so it remains to see that `z` is universal.
  refine HasBaseChange.devissage.isClosedClass.freeAb_of_bijective (pointMap z)
    (fun B ↦ (bijective_iff_existsUnique _).2 fun e ↦ ?_)
        (HasBaseChange.baseChangeMap_bijective_freeAb_reprBy E)
  -- A point `e` over `B` gives `k : X (i, g) ↦` (the `i`-th lift of `g`). It sends the kernel
  -- of `π` into `𝔡 B`, because modulo `𝔡 B` it is the common map `G ⟶ B / 𝔡` composed with `π`.
  let k : MvPolynomial (Fin (m + 1) × G) S →ₐ[S] B := aeval fun (i, g) ↦ (e.val i).val.2 g
  -- All points of `e` have the same map `φ : G → B / 𝔡`, and each lift reduces to it.
  let φ : G →+* B ⧸ pdIdeal B := (e.val 0).val.1.down.hom.toRingHom
  have h_lift (i : Fin (m + 1)) (g : G) :
      Ideal.Quotient.mk (pdIdeal B) ((e.val i).val.2 g) = φ g := by
    rw [(e.val i).property g, show (e.val i).val.1 = (e.val 0).val.1 from e.property i 0]
    rfl
  have h_k_mod (f) : Ideal.Quotient.mk (pdIdeal B) (k f) = φ (π f) := by
    induction f using MvPolynomial.induction_on with
    | C s =>
      have h_commutes : φ (algebraMap (S ⧸ pdIdeal S) G (pdQuotientMk S s)) =
          algebraMap S (B ⧸ pdIdeal B) s :=
        (e.val 0).val.1.down.hom.commutes _
      simp [k, π, h_commutes]
    | add a b ha hb => simp [ha, hb]
    | mul_X a v ha => simp [k, π, ha, h_lift]
  have hk (f : MvPolynomial (Fin (m + 1) × G) S) (hf : π f = 0) : k f ∈ pdIdeal B := by
    rw [← eq_zero_iff_mem, h_k_mod, hf, map_zero]
  -- A map out of `E` is the same as a map out of the polynomial ring sending the kernel into `𝔡 B`.
  refine (Equiv.ulift.existsUnique_congr fun g ↦ ?_).2 (existsUnique_lift _ _ k hk)
  -- A map `g : E ⟶ B` sends `z` to `e` exactly when it extends `k`, since a point of `L B` is
  -- determined by its lifts: its map to `B / 𝔡` sends each element to the class of its lift.
  have h_inj : Injective fun a : L.obj B ↦ a.val.2 := by
    rintro ⟨⟨⟨φa⟩, la⟩, ha⟩ ⟨⟨⟨φb⟩, lb⟩, hb⟩ (rfl : la = lb)
    obtain rfl : φa = φb := CommAlgCat.hom_ext (AlgHom.ext fun g ↦ (ha g).symm.trans (hb g))
    rfl
  -- The `b`-lift of the `i`-th point of `g · z` is the image under `g` of the variable `X (i, b)`.
  have h_lift_pointMap (i : Fin (m + 1)) (b : G) :
      (((pointMap z).app B g).val i).val.2 b =
        g.down.hom.hom (algebraMap (MvPolynomial (Fin (m + 1) × G) S)
          (PrincipalCompletion (preEnvelope {f | π f = 0}) p) (X (i, b))) :=
    rfl
  -- Both sides say that for each `i` and `b`, `g` sends `X (i, b)` to the `b`-lift of the
  -- `i`-th point of `e`.
  refine Subtype.ext_iff.trans ?_
  simp [← h_inj.eq_iff, _root_.funext_iff, MvPolynomial.algHom_ext_iff, k, h_lift_pointMap]

/-- Flat base change for the points of V modulo divided powers. Suppose that V satisfies
`Existence.Variety.IsCharting` (V covers X and is built from charts étale over tori). Then the free
abelian group on D ↦ V(D/𝔡(D)), on p-torsion-free p-complete S-algebras D, has flat base change
(`Existence.Variety.HasFlatBaseChange`). Here D/𝔡(D) is an R-algebra through r : R → S/𝔡(S). -/
lemma hasFlatBaseChange_freeAb_pdReduction_of_isCharting (hV : IsCharting V) :
    HasFlatBaseChange (freeAb.obj (pdReduction r ⋙ V.toFunctor)) := by
  algebraize [r]
  -- It holds on each chart by `Existence.Variety.HasFlatBaseChange.pdReduction_reprBy`.
  obtain ⟨-, h_charts⟩ := hV
  exact h_charts _ (HasFlatBaseChange.isClosedClass.comap (restrictAlong _)) fun b _ ↦
    ((HasFlatBaseChange.isClosedClass.comap
      (restrictAlong (@pdReduction p _ S ..))).freeAb_of_bijective
      _ (pointMap_algBaseChange_unit_bijective b.coordRing) (.pdReduction_reprBy _) :)

section

variable {C C' C'' : Type 1} [Category.{0} C] [Category.{0} C'] [Category.{0} C'']
  {A K : Type} [CommRing A] [CommRing K] {L : C' ⥤ C} {U : C ⥤ C'} (adj : L ⊣ U) (φ : C'' ⥤ C)
  (Θ : C ⥤ CommAlg A)

/-- For an adjunction L ⊣ U, a functor φ into the source of U and a functor Θ to A-algebras, the
map of A-modules Θ(L(U(φ c))) → Θ(φ c) induced by the counit, natural in c. -/
private def counitCoeff :
    (φ ⋙ U) ⋙ (L ⋙ Θ) ⋙ asModules (𝟭 (CommAlg A)) ⟶ asModules (φ ⋙ Θ) :=
  φ.whiskerLeft (whiskerRight adj.counit (asModules Θ))

/-- Let L ⊣ U. If restriction along φ, via v : Y'' ⟶ Y ∘ U ∘ φ, is bijective on the cohomology of Y
∘ U with coefficients G ∘ Θ, then the comparison along U ∘ φ given by the counit is bijective on the
cohomology of Y with coefficients G ∘ Θ ∘ L. -/
private lemma coeffCompBijective_counitCoeff (G : ModuleCat A ⥤ ModuleCat K) {Y : C' ⥤ Type 1}
    {Y'' : C'' ⥤ Type 1} (v : Y'' ⟶ (φ ⋙ U) ⋙ Y)
    (hv : (Comparison.restrict φ (moduleCoeff (asModules Θ ⋙ G))).IsBijective
      (freeAbMap (Y := U ⋙ Y) v)) :
    CoeffCompBijective (counitCoeff adj φ Θ) (freeAbMap v) G := by
  refine (isBijective_of_adj (F := moduleCoeff (asModules Θ ⋙ G)) adj).trans hv ?_
  exact freeAb.hom_ext fun _ _ ↦ rfl

end

variable [h : CrysPeriodAlgebra] [Algebra R OC] [Algebra S Amax]
  (i : pdReduction integersToPdQuotient ⋙ restrictAlg R OC ⟶ CrysTest.restrictScalars S ⋙
    pdReduction r)

/-- The comparison (a functor from p-adic tests with a map of coefficient functors) along the
functor sending a p-adic test c to D = completed A_max ⊗ W(c^♭), viewed over S, from coefficients D
to B_max ⊗ D by x ↦ 1 ⊗ x. -/
abbrev crysComparison :
    Comparison (moduleCoeff (asModules (ι fun (A : CommAlg S) ↦ IsCompleteTorsionFree A)))
      (moduleCoeff (asModules (crysThickening ⋙
        ι fun (A : CommAlg Amax) ↦ IsCompleteTorsionFree A) ⋙ tensorWith Bmax Bmax)) :=
  Comparison.of (F := moduleCoeff (asModules (ι _))) (crysThickening ⋙ CrysTest.restrictScalars S :)
    (tensorWith.mk Bmax (1 : Bmax) (asModules (crysThickening ⋙ ι _)))

/-- The natural map V(c) → V(D/𝔡(D)) on p-adic tests c induced by `Existence.Variety.testToPdReduction`
followed by i, which passes from the R-structure through O_C to the one through r, D the completion
of A_max ⊗ W(c^♭) viewed over S. -/
def toCrysPoints :
    PadicTest.algFunctor ⋙ restrictAlg R OC ⋙ V.toFunctor ⟶
      (crysThickening ⋙ CrysTest.restrictScalars S) ⋙ pdReduction r ⋙ V.toFunctor :=
  -- Apply `V` to `testToPdReduction`, read over `R`, followed by the comparison `i` at the ring
  -- given by `crysThickening`.
  (whiskerRight (whiskerRight testToPdReduction (restrictAlg R OC) ≫ crysThickening.whiskerLeft i)
    V.toFunctor :)

/-- Completed base change along S → A_max: the functor sending a p-torsion-free p-complete
S-algebra D to the p-adic completion of A_max ⊗_S D. As A_max is flat over S, this completion is
again p-torsion-free. -/
private def crysBaseChange [Module.Flat S Amax] : CrysTest S ⥤ CrysTest Amax :=
  lift (fun B ↦ IsCompleteTorsionFree B.1) (ι _ ⋙ algBaseChange Amax ⋙ algCompletion Amax p)
    fun D ↦
      isCompleteTorsionFree_completion fun _ _ h_smul ↦
        D.property.isSMulRegular_natCast.lTensor _ (mod_cast h_smul)

/-- The map from A_max ⊗_S D to its p-adic completion (`crysBaseChange` of D), natural in the
p-torsion-free p-complete S-algebra D. -/
private def toCrysBaseChange [Module.Flat S Amax] :
    ((ι _ ⋙ algBaseChange Amax) ⋙ 𝟭 (CommAlg Amax) : CrysTest S ⥤ CommAlg Amax) ⟶
      crysBaseChange ⋙ ι _ :=
  (ι _ ⋙ algBaseChange _).whiskerLeft (algCompletion.of ..)

/-- Completed base change along S → A_max (`crysBaseChange`) is left adjoint to restriction of
scalars, between p-torsion-free p-complete S-algebras and A_max-algebras. -/
private def crysBaseChangeAdj [Module.Flat S Amax] :
    crysBaseChange (S := S) ⊣ CrysTest.restrictScalars S := by
  -- Maps from the completion of `Amax ⊗ A` to the complete algebra `B` are maps from `Amax ⊗ A`.
  have bij_cpl (A : CrysTest S) (B : CrysTest Amax) :
      Bijective fun g : (crysBaseChange.obj A).obj ⟶ B.obj ↦ toCrysBaseChange.app A ≫ g :=
    (isCompletionBijective_completion (B := (algBaseChange Amax).obj A.obj)).comp_bijective
      (toCrysBaseChange.app A) B.property.complete
  let homEquiv (A : CrysTest S) (B : CrysTest Amax) :
      (crysBaseChange.obj A ⟶ B) ≃ (A ⟶ (CrysTest.restrictScalars S).obj B) :=
    -- Forget the subcategory, restrict along the map to the completion (`B` is complete), and use
    -- the adjunction of base change.
    .trans (.mk _ .mk) <| .trans (.ofBijective _ (bij_cpl A B)) <|
      (algBaseChangeAdj.homEquiv ..).trans (.mk (fun f ↦ ⟨f⟩) fun f ↦ f.hom)
  refine .mkOfHomEquiv
    { homEquiv := homEquiv
      homEquiv_naturality_left_symm := fun f ↦ (homEquiv ..).surjective.forall.2 fun g ↦ ?_
      homEquiv_naturality_right := fun _ _ ↦ rfl }
  -- Naturality in `A`: both sides restrict `g` along `f` and the map to the completion.
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_eq]
  ext
  exact congrArg _ (toCrysBaseChange.naturality_apply f (1 ⊗ₜ _))

attribute [-instance] addCommGroupH in
/-- Completing the coefficients is bijective on cohomology, under a finiteness condition. Let S be a
p-torsion-free p-complete discrete valuation ring with uniformiser p, over which A_max is a flat
algebra. Let N be a functor to abelian groups on p-torsion-free p-complete S-algebras D that has
flat base change (`Existence.Variety.HasFlatBaseChange`). Let L D be the p-adic completion of A_max ⊗_S D
(`crysBaseChange`). Suppose that B_max ⊗ H^m(N, L D) is a finite B_max-module in every degree m.
Then the map H^n(N, A_max ⊗_S D) → H^n(N, L D) induced by the completion is bijective. -/
private lemma bijective_pullₗ_toCrysBaseChange [IsDomain S] [IsDiscreteValuationRing S]
    [Module.Flat S Amax] (hS : IsCompleteTorsionFree S) (hp : Irreducible (p : S))
    {N : CrysTest S ⥤ Ab} (hN : HasFlatBaseChange N)
    (h_fin : ∀ m : ℕ, Module.Finite Bmax
      (Bmax ⊗[Amax] H N (moduleCoeff ((crysBaseChange ⋙ ι _) ⋙ asModules (𝟭 (CommAlg Amax)))) m))
    (n : ℕ) :
    Bijective (pullₗ (φ := 𝟭 (CrysTest S)) (Φ := asModules (ι _) ⋙ tensorWith Amax Amax)
      (Φ' := asModules (crysBaseChange ⋙ ι _)) (N := N)
      (whiskerRight toCrysBaseChange (asModules (𝟭 (CommAlg Amax)))) (𝟙 N) n) := by
  -- By flat base change and reduction mod `p`, it suffices that `H^m(N, D)` have finite rank
  -- over `S` whenever the kernel of the map is `p`-divisible. We show that independent families
  -- stay independent in `Bmax ⊗ H^m(N, L D)`, which is finite.
  -- A topological basis of `Amax` over `S`, given by its coordinate functionals. `h_max` and
  -- `h_complete` are the instances that `Amax.nonempty_adicBasis` needs.
  have h_max : (Ideal.span {(p : S)}).IsMaximal := hp.prime.isMaximal_span_singleton
  have h_complete : IsAdicComplete (Ideal.span {(p : S)}) S := hS.complete
  obtain ⟨coord⟩ := Amax.nonempty_adicBasis S (rfl : Ideal.span {(p : S)} = _)
  -- `flatEquiv m` is flat base change, and `complMap m` passes from the coefficients `Amax ⊗ D` to
  -- their completion.
  let flatEquiv (m : ℕ) : Amax ⊗[S] H N (moduleCoeff (asModules (ι _))) m ≃ₗ[Amax]
      H N (moduleCoeff (asModules (ι _) ⋙ tensorWith Amax Amax)) m :=
    ofBijective _ (hN S Amax Amax (asModules (ι _)) m)
  -- `toCompl` is the map of coefficients to the completion, typed as
  -- `isBijective_of_isReductionMod` states it.
  let toCompl : 𝟭 (CrysTest S) ⋙ asModules (ι _) ⋙ tensorWith Amax Amax ⟶
      asModules (crysBaseChange ⋙ ι _) :=
    whiskerRight toCrysBaseChange (asModules (𝟭 (CommAlg Amax)))
  let complMap (m : ℕ) : H N (moduleCoeff (asModules (ι _) ⋙ tensorWith Amax Amax)) m →ₗ[Amax]
      H N (moduleCoeff (asModules (crysBaseChange ⋙ ι _))) m :=
    pullₗ toCompl (𝟙 N) m
  -- If the kernel of `complMap m` is `p`-divisible, `z ↦ complMap m (flatEquiv m (1 ⊗ z))` keeps
  -- independence.
  have h_indep (m : ℕ)
      (h_div : ∀ x : (complMap m).ker, ∃ y : (complMap m).ker, (p : Amax) • y = x)
      (s : Set (H N (moduleCoeff (asModules (ι _))) m)) (hs : LinearIndepOn S id s) :
      LinearIndependent Amax fun z : s ↦ complMap m (flatEquiv m (1 ⊗ₜ z.val)) := by
    -- A coefficient `a d` vanishes if all its coordinates `coord.coord i (a d)` do, and these are
    -- the coefficients of a relation over `S`.
    rw [linearIndependent_iff']
    intro w a h_sum d hd
    refine coord.eq_zero_of_coord fun i ↦ linearIndependent_iff'.1 hs w (coord.coord i ∘ a) ?_ d hd
    -- The coordinate `ω = coord.coord i ⊗ 1` maps the kernel to a `p`-divisible subset of a
    -- derived `p`-complete module, and such a subset is zero.
    let ω (x : (complMap m).ker) : H N (moduleCoeff (asModules (ι _))) m :=
      lift (.lsmul S _ ∘ₗ coord.coord i) ((flatEquiv m).symm x)
    have h_approx (x : (complMap m).ker) : ∃ (c : S) (y : (complMap m).ker),
        ω x = (0 : S →ₗ[S] H N (moduleCoeff (asModules (ι _))) m) c + (p : S) • ω y := by
      obtain ⟨y, hy⟩ := h_div x
      exact ⟨0, y, by simp [ω, ← hy, Nat.cast_smul_eq_nsmul]⟩
    have hω (x : (complMap m).ker) : ω x = 0 := by
      obtain ⟨c, hc⟩ :=
        (IsDerivedComplete.cohomology (fun D ↦ D.property.isDerivedComplete)
          ..).exists_apply_eq_of_approx
          hS.isDerivedComplete 0 ω h_approx x
      rw [← hc, LinearMap.zero_apply]
    have h_sum_ker : ∑ d ∈ w, a d • flatEquiv m (1 ⊗ₜ d.val) ∈ (complMap m).ker := by
      simpa using h_sum
    -- Applying `ω` to the relation gives the relation between the coordinates.
    simpa [ω, smul_tmul'] using hω ⟨_, h_sum_ker⟩
  refine hN.isBijective_of_isReductionMod hS h.isCompleteTorsionFree (fun D ↦ D.property) hp toCompl
    (fun m h_div ↦ ?_) (fun D ↦ (crysBaseChange.obj D).property)
    (fun _ _ _ _ ↦ .comp_algebraMap) n
  -- An independent family of `H^m(N, D)` of the size of its rank stays independent in the finite
  -- module `Bmax ⊗ H^m(N, L D)`, so the rank is finite.
  obtain ⟨s, hs_rank, hs⟩ := exists_set_linearIndependent S (H N (moduleCoeff (asModules (ι _))) m)
  -- The instance that `lt_aleph0_of_finite` needs.
  have h_fin_m : Module.Finite Bmax
      (Bmax ⊗[Amax] H N (moduleCoeff (asModules (crysBaseChange ⋙ ι _))) m) := h_fin m
  exact hs_rank.ge.trans_lt
    (linearIndependent_one_tmul (S := Bmax) (h_indep m h_div s hs)).lt_aleph0_of_finite

attribute [-instance] addCommGroupH in
/-- Let S be a p-torsion-free p-complete discrete valuation ring with uniformiser p, and 𝔡(D) the
ideal of x with n! ∣ xⁿ for all n. On p-torsion-free p-complete A_max-algebras D, let `i` be an
isomorphism of R-algebras from D/𝔡(D), reduced along O_C → A_max/𝔡(A_max), to D viewed over S and
reduced along `r`. Let `V` be a subfunctor of the functor `X` on R-algebras with `IsCharting V`.
Suppose that for every degree, the cohomology of V on p-adic tests c (products of cells with a map
from O_C) is a finite B_max-module, with coefficients B_max ⊗ D, where D is the completed
A_max ⊗ W(c^♭). Then in each degree n it is spanned over B_max by the classes pulled back along
`Existence.Variety.crysComparison` from H^n of D ↦ V(D/𝔡(D)). -/
lemma span_range_crysComparison_pull_eq_top (hi_iso : IsIso i) [IsDomain S]
    [IsDiscreteValuationRing S] (hS : IsCompleteTorsionFree S) (hV : IsCharting V)
    (hp : Irreducible (p : S))
    (h_fin : ∀ n : ℕ,
      Module.Finite Bmax
        (H (freeAb.obj (PadicTest.algFunctor ⋙ restrictAlg R OC ⋙ V.toFunctor))
          (moduleCoeff (asModules (crysThickening ⋙ ι _) ⋙ tensorWith Bmax Bmax)) n))
    (n : ℕ) :
    Submodule.span Bmax
      (Set.range (crysComparison.pull (freeAbMap (toCrysPoints V i)) n)) = ⊤ := by
  -- Work on `p`-torsion-free complete `S`-algebras `D`, with `N` the free abelian group on the
  -- points of `V` in `D / 𝔡`. We identify the period cohomology with `Bmax ⊗ Amax ⊗ H^n(N, D)`, so
  -- that the elements `1 ⊗ 1 ⊗ z` go to crystalline classes. Flat base change applies because
  -- `Amax` is torsion-free over the discrete valuation ring `S`.
  have h_torsionFree : IsTorsionFree S Amax := by
    -- `p` is regular on `Amax`, and every nonzero element of `S` divides a power of `p`.
    refine isTorsionFree_of_dvd_pow h.isSMulRegular_natCast fun ht ↦ ?_
    obtain ⟨k, hk⟩ := associated_pow_irreducible ht hp
    exact ⟨k, hk.dvd⟩
  algebraize [r, (algebraMap Amax Bmax).comp (algebraMap S Amax)]
  let N : CrysTest S ⥤ Ab := freeAb.obj (pdReduction r ⋙ V.toFunctor)
  -- Completed base change `L` along `S → Amax` is left adjoint to restriction of scalars.
  let L : CrysTest S ⥤ CrysTest Amax := crysBaseChange
  let adj : L ⊣ CrysTest.restrictScalars S := crysBaseChangeAdj
  -- Flat base change and the crystalline comparison hold on charts, hence on `V`.
  have hN : HasFlatBaseChange N := hasFlatBaseChange_freeAb_pdReduction_of_isCharting V hV
  obtain ⟨-, h_charts⟩ := hV
  -- The comparison: `H^n(N, Bmax ⊗ L D)` is the period cohomology of `V` on `p`-adic tests.
  -- By `adj` one may pass from `S`-algebras to `Amax`-algebras, where it holds on charts.
  have h_cmp :
      CoeffCompBijective (counitCoeff adj crysThickening (ι _)) (freeAbMap (toCrysPoints V i))
        (tensorWith Bmax Bmax) := by
    have h_toCrysPoints : 𝟙 _ ≫ toCrysPoints V i =
        whiskerRight testToPdReduction _ ≫ crysThickening.whiskerLeft (whiskerRight i _) := by
      rw [Category.id_comp, toCrysPoints, whiskerRight_comp]
      rfl
    refine coeffCompBijective_counitCoeff adj crysThickening (ι _) (tensorWith Bmax Bmax) _
      (((Comparison.restrict ..).isBijective_congr h_toCrysPoints (.of_isIso _) (.of_isIso _)).2 ?_)
    exact h_charts _ ((isClosedClass (.restrict ..) testToPdReduction).comap (restrictAlong _))
      fun b ↦ hasCrysComparison_chart _ b.etale
  -- `θ n` goes from `Bmax ⊗ H'`, where `H'` has the completed coefficients `L D`, to the period
  -- cohomology: flat base change, then the comparison.
  let θ (n : ℕ) :
      Bmax ⊗[Amax] H N (moduleCoeff ((L ⋙ ι _) ⋙ asModules (𝟭 (CommAlg Amax)))) n ≃ₗ[Bmax]
        H (freeAb.obj (PadicTest.algFunctor ⋙ restrictAlg R OC ⋙ V.toFunctor))
          (moduleCoeff (asModules (crysThickening ⋙ ι _) ⋙ tensorWith Bmax Bmax)) n :=
    ofBijective _ (hN Amax Bmax Bmax _ n) ≪≫ₗ ofBijective (pullₗ ..) (h_cmp n)
  -- `flatEquiv` is flat base change, and `complMap` passes from the coefficients `Amax ⊗ D` to
  -- their completion `L D`.
  let flatEquiv : Amax ⊗[S] H N (moduleCoeff (asModules (ι _))) n ≃ₗ[Amax]
      H N (moduleCoeff (asModules (ι _) ⋙ tensorWith Amax Amax)) n :=
    ofBijective _ (hN S Amax Amax (asModules (ι _)) n)
  let complMap : H N (moduleCoeff (asModules (ι _) ⋙ tensorWith Amax Amax)) n →ₗ[Amax]
      H N (moduleCoeff (asModules (L ⋙ ι _))) n :=
    pullₗ (φ := 𝟭 _) (whiskerRight toCrysBaseChange (asModules (𝟭 _))) (𝟙 N) n
  -- Completion of the coefficients is bijective on cohomology, as `Bmax ⊗ H^m(N, L D)` is finite.
  have hu : Bijective complMap :=
    bijective_pullₗ_toCrysBaseChange hS hp hN (fun m ↦ (h_fin m).equiv (θ m).symm) n
  let e :
      Bmax ⊗[Amax] (Amax ⊗[S] H N (moduleCoeff (asModules (ι _))) n) ≃ₗ[Bmax]
        H (freeAb.obj (PadicTest.algFunctor ⋙ restrictAlg R OC ⋙ V.toFunctor))
          (moduleCoeff (asModules (crysThickening ⋙ ι _) ⋙ tensorWith Bmax Bmax)) n :=
    (flatEquiv ≪≫ₗ ofBijective complMap hu).baseChange Amax Bmax _ _ ≪≫ₗ θ n
  -- For `z` in `H^n(N, D)`, `e (1 ⊗ 1 ⊗ z)` is the crystalline class of `z`: both are images of `z`
  -- under maps of coefficients, which agree by the triangle identity of `adj`.
  have h_pull_push (z : H N (moduleCoeff (asModules (ι _))) n) :
      (ofModuleHom (crysThickening ⋙ CrysTest.restrictScalars S)
          (whiskerRight (counitCoeff adj crysThickening (ι _))
            (tensorWith Bmax Bmax))).pull (freeAbMap (toCrysPoints V i)) n
        (push N (tensorWith.mk Amax 1 (asModules (ι _)) ≫
            coeffMap (whiskerRight toCrysBaseChange (asModules (𝟭 (CommAlg Amax)))) ≫
              tensorWith.mk Bmax 1 ((L ⋙ ι _) ⋙ asModules (𝟭 (CommAlg Amax)))) n z) =
        crysComparison.pull (freeAbMap (toCrysPoints V i)) n z := by
    refine (crysComparison.pull_push _ _ _ ?_ ..).trans (Ext.comp_mk₀_id _)
    ext c x
    exact congr(⟨_ ⊗ₜ $(adj.right_triangle_components (crysThickening.obj c)) _⟩)
  -- The elements `1 ⊗ 1 ⊗ z` span the source of `e`, so it is enough that `e` send each of them
  -- to a crystalline class.
  -- That is, the quotient by the span, precomposed with `e`, is zero on all `1 ⊗ 1 ⊗ z`.
  refine (orderIsoMapComap e).symm.injective ((ker_mkQ _).symm.trans (ker_eq_top.2 ?_))
  ext z
  refine (Quotient.mk_eq_zero _).2 (subset_span ⟨z, .symm ?_⟩)
  -- Unfolding `e` on `1 ⊗ 1 ⊗ z` gives the left side of `h_pull_push z`.
  simpa [e, complMap, flatEquiv, θ, ← push_comp, pullₗ, pull_id_eq_push] using h_pull_push z

end CrystallineClasses

end Existence.Variety

end
