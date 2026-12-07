module

public import GaloisRepresentations.Existence.Cohomology.Hodge.DepthVanishing
public import Foundations.LinearAlgebra.General.Groups.CongruenceSubgroups
public import GaloisRepresentations.Existence.Cohomology.Hodge.ExtSigns
public import GaloisRepresentations.Existence.Cohomology.Hodge.GrothendieckSymbol
public import GaloisRepresentations.Existence.Cohomology.Etale.AdditiveYoneda
public import GaloisRepresentations.Existence.Cohomology.Etale.CohomologyAsExt
public import GaloisRepresentations.Existence.Cohomology.Etale.CohomologyFunctoriality

/-!
# Hodge classes of points

Use charts, excision and the symbol to define the Hodge classes supported at points.

## Relation to the literature

Source: variant of known. R. Hartshorne, *Residues and Duality* (1966), III.9. Grothendieck’s symbol and local classes are represented as Ext classes on the category of test rings.
-/

open ClassField Existence FormalSeries MatrixAlgebra NumberFields PadicHodge

@[expose] public section

noncomputable section

namespace Existence.Variety
open FormalSeries.Variety MatrixAlgebra.Variety NumberFields.Variety PadicHodge.Variety

/-! ## Point classes, excision and classes supported at finitely many points -/

section PointClass

open CategoryTheory Function Ideal TrivSqZeroExt relFreeAb Field HodgeTest

variable {k : Type} [Field k]
  {X X' : CommAlg k ⥤ Type 1} {d e : ℕ} {R R' : CommAlg k} {U : Subfunctor X} {g : Fin d → R}
  {m : k} {ξ : HodgeH (relFreeAb U) d} (a : EtaleChart e X) {z : X (CommAlgCat.of k k)}

seal H.map

/-! ### Symbols on a chart and excision -/

/-- Let `a` be a chart with ring `R` and `e` coordinates. Some ring map `μ : R → R ⊕ R ^ e` is a
section of the projection such that, for `f ∈ R ^ d` and `S` the locus of `Spec R` where `f` spans
the unit ideal, `μ` maps the test `(R, R ^ e)` relative to `someUnitLocus f` (where some `f i` is a
unit) into `Spec R` relative to `S`, by an inclusion `h`, bijectively on Hodge cohomology in all
degrees. -/
lemma EtaleChart.exists_section_isCohomEquiv : ∃ μ : a.coordRing ⟶ HodgeTest.sqZeroExt ⟨_, Fin e⟩,
    LeftInverse fst μ ∧
    ∀ {d : ℕ} {f : Fin d → a.coordRing} {S},
      S = (unimodular (k := k)).preimage (pointMap ⟨f⟩) → ∃ h,
      IsCohomEquiv hodgeCoeff (relFreeAb.map (U' := someUnitLocus (c := ⟨_, Fin e⟩) f) (𝟙 _) h ≫
        relFreeAb.map (U := S.whisker HodgeTest.sqZeroExt) (pointMap ⟨μ⟩) le_rfl) := by
  -- A unit `f i` generates the unit ideal. The first map is an equivalence because
  -- `someUnitLocus f` is dense where `f` is unimodular, the second because the universal point
  -- represents the chart.
  obtain ⟨μ, μ_fst, μ_bij⟩ := a.exists_univPoint
  obtain ⟨μ_inj, μ_surj⟩ := forall_and.mp μ_bij
  refine ⟨μ, μ_fst, fun {d f S} hS ↦ ?_⟩
  -- Read `f` as `fst ∘ μ ∘ f`, so that both sides speak of the point `μ ∘ f`.
  rw [show f = fun i ↦ fst (μ (f i)) by simp [μ_fst _], hS]
  refine ⟨fun _ _ ⟨i, hi⟩ ↦ projSpace.span_eq_top_of_isUnit i (isUnit_iff_isUnit_fst.mpr hi),
    Iff.mpr (IsCohomEquiv.comp_iff (isCohomEquiv_of_le _ fun c y ↦
      isCohomEquiv_someUnitLocus_of_span_eq_top ?_))
      ?_⟩
  · -- `f` is unimodular at `y`; project from `A ⊕ M` to `A`
    apply unimodular.map c.baseProj y.property
  · -- by `μ_surj` the range of the universal point is everything, so excision applies
    exact relFreeAb.excision _ (.of_top_le (by tauto)) (m := mono_of_app_injective μ_inj) rfl

/-- On a chart `a` of `X`, let `x` be a point of a functor `X'` with values in the coordinate ring,
and let `P` be a property of points of `X'`. Suppose two `d`-tuples `f`, `g` of functions both cut
out the locus where `x` satisfies `P`, meaning an algebra map kills all their entries exactly when
the image of `x` satisfies `P`. Then they have the same symbol, `[df / f] = [dg / g]`, relative to
the preimage of the complement of that locus. -/
lemma EtaleChart.symbolClass_eq_of_cutsOutLocus {f g : Fin d → a.coordRing}
    {P : (K : CommAlg k) → X'.obj K → Prop} {x : X'.obj a.coordRing} (hf : CutsOutLocus X' P x f)
    (hg : CutsOutLocus X' P x g) :
    symbolClass.map (relFreeAb.map _ hf.preimage_fieldLocus_not.le) =
      symbolClass.map (relFreeAb.map _ hg.preimage_fieldLocus_not.le) := by
  -- Both families cut out `P`, so they span one ideal: test against the quotient by any ideal.
  have h_span : span (.range f) = span (.range g) := by
    refine eq_of_forall_ge_iff fun I ↦ ?_
    rw [← I.mk_ker]
    exact (hf _ (CommAlgCat.ofHom (Quotient.mkₐ k I))).trans (hg ..).symm
  -- Write `f = M g`. Pull both classes back along the universal point `μ` and apply the
  -- transformation law `symbolClass_transformation` with both matrices equal to `M` and scalar `1`.
  have h_comb (i : Fin d) : ∃ M_i : Fin d → a.coordRing, ∑ j, M_i j * g j = f i :=
    mem_span_range_iff_exists_fun.mp (h_span.le (subset_span ⟨i, rfl⟩))
  choose M hM using h_comb
  obtain ⟨⟨μ : _ →ₐ[k] TrivSqZeroExt a.coordRing (Fin e → a.coordRing)⟩, μ_fst : LeftInverse _ μ,
    h_eqv⟩ :=
    a.exists_section_isCohomEquiv
  -- By the Leibniz rule, `d f = M d g` modulo the ideal.
  have h_leibniz (i : Fin d) (j : Fin e) :
      (μ (f i)).snd j - ∑ l, M i l * (μ (g l)).snd j ∈ span (.range f) := by
    rw [h_span]
    simp [← hM, snd_sum, μ_fst _, Ideal.sum_mem, mul_mem_right, mem_span_range_self,
      Finset.sum_add_distrib]
  have hf_eq : f = Matrix.mulVec M (fst ∘ μ ∘ g) := by
    simp [funext_iff, ← hM, Matrix.mulVec, dotProduct, μ_fst _]
  -- The pull-back is injective, so compare there. The two composite maps of relative chains are
  -- induced by the tuples `μ ∘ f` and `μ ∘ g`.
  obtain ⟨h_le, h_bij⟩ := h_eqv hf.preimage_fieldLocus_not
  apply (h_bij d).injective
  erw [← H.map_comp, ← H.map_comp]
  refine (symbolClass_transformation (f := μ ∘ f) (g := μ ∘ g) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    (by simp [comp_def, μ_fst _]) M M 1 hf_eq h_leibniz (by simp)).trans (one_smul ..)

/-- Excision. Let `u : X' ⟶ X` be injective on points with open image, and let every point in a
field outside the image lie in an open subfunctor contained in `U`. Then pull-back along `u`
is bijective from the Hodge cohomology of `(X, U)` to that of `(X', u⁻¹ U)` in all degrees. -/
lemma hodge_excision {u : X' ⟶ X} [Mono u] (hu_open : IsOpenSubfunctor (Subfunctor.range u))
    (h_cover : ∀ K : CommAlg k, IsField K.carrier → ∀ x ∉ Subfunctor.range u K, ∃ O : Subfunctor X,
      IsOpenSubfunctor O ∧ x ∈ O K ∧ O ≤ U)
    {U' : Subfunctor X'} (hU' : U' = U.preimage u) :
    IsCohomEquiv hodgeCoeff (sqZeroExt.whiskerLeft (relFreeAb.map u hU'.le)) := by
  -- Every point in a field lies in an open set contained in the range of `u` or in `U`.
  have h_open (K : CommAlg k) (hK : IsField K.1) (x : X K) :
      ∃ O : Subfunctor X, IsOpenSubfunctor O ∧ x ∈ O K ∧
        O.whisker sqZeroExt ≤ .range (sqZeroExt.whiskerLeft u) ⊔ U.whisker sqZeroExt := by
    by_cases hx : x ∈ Subfunctor.range u K
    · exact ⟨_, hu_open, hx, le_sup_left⟩
    · obtain ⟨O, hO_open, hx_O, hO_le⟩ := h_cover K hK x hx
      exact ⟨O, hO_open, hx_O, le_sup_of_le_right fun c ↦ hO_le _⟩
  -- So their union is dense by Zariski descent, and `relFreeAb.excision` applies.
  have h_dens : IsCohomDense hodgeCoeff (.range (sqZeroExt.whiskerLeft u) ⊔ U.whisker sqZeroExt) :=
    hasZariskiDescent_hodgeCoeff (isZariskiLocallyTop_of_open_cover h_open)
  subst hU'
  exact excision (U := U.whisker _) ((restrictAlong _).map u) h_dens rfl

/-- Pulling a Hodge class back along α ≫ β is pulling it back along β, then along α. -/
@[local simp ←]
lemma HodgeH.map_comp {N : CommAlg k ⥤ AddCommGrpCat} {N' M : AbFunctor (CommAlg k)} (α : M ⟶ N')
    (β : N' ⟶ N) (x : HodgeH (k := k) N d) :
    x.map (α ≫ β) = (x.map β).map α := .symm (H.map_comp ..).symm

@[simp]
lemma HodgeH.map_zero {N : AbFunctor (CommAlg k)} : ξ.map (N' := N) 0 = 0 :=
  ((H.mapHom ..).flip ξ).map_zero

/-! ### Local multiplicities and the class of a point -/

/-- Let `y ∈ X(R)` be a point, `P` a locus of `X`, and `g ∈ R ^ d` functions. Then
`IsLocalSymbol ξ y P g m` says three things. First, `g` cuts out `P` at `y`. Second, the point `y`
maps the part of `Spec R` off the preimage of `P` into `U`. Third, the pull-back of `ξ` along `y` is
`m • [dg / g]` in the Hodge cohomology of `Spec R` relative to that part. -/
def IsLocalSymbol (ξ : HodgeH (relFreeAb U) d) (y : X.obj R) (P : (K : CommAlg k) → X.obj K → Prop)
    (g : Fin d → R) (m : k) : Prop :=
  ∃ᵉ (D : CutsOutLocus X P y g) (h),
    HodgeH.map (relFreeAb.map (pointMap (A := R) y) (U := U) h) ξ =
      m • HodgeH.map (relFreeAb.map _ D.preimage_fieldLocus_not.le) (symbolClass (k := k) (d := d))

/-- A local description `m • [dg / g]` at `y` is preserved by a ring map `φ : R ⟶ R'`. -/
lemma IsLocalSymbol.map {y : X.obj R} {P : (K : CommAlg k) → X.obj K → Prop}
    (h_symbol : IsLocalSymbol ξ y P g m) (φ : R ⟶ R') :
    IsLocalSymbol ξ (X.map φ y) P (φ ∘ g) m := by
  -- Pull the equation back along the map `Spec R' ⟶ Spec R` induced by `φ`.
  obtain ⟨h_cut, h_le, h_eq⟩ := h_symbol
  have cut : CutsOutLocus X P (X.map φ y) (φ ∘ g) := fun A ψ ↦ by
    simpa [span_le, Set.range_subset_iff] using h_cut A (φ ≫ ψ)
  use cut
  rw! (transparency := .all) [← pointMap_comp _ (pointMap y)]
  exact ⟨_, by simpa using! congr($(h_eq).map (relFreeAb.map _ le_rfl))⟩

/-- The relative class `ξ` has multiplicity `n z` at each `z ∈ s`: some chart contains `z`,
some `d` functions `g` on it cut out `z`, and there `ξ` restricts to `n z • [dg / g]`
relative to the complement of `z`. Nothing is asked of `ξ` away from `s`. -/
def IsPointSum (s : Set (X (CommAlgCat.of k k))) (n : X (CommAlgCat.of k k) → k)
    (ξ : HodgeH (relFreeAb U) d) :
    Prop :=
  ∀ z ∈ s, ∃ᵉ (a : EtaleChart d X) (g : Fin d → a.coordRing),
    z ∈ a.locus (CommAlgCat.of k k) ∧ IsLocalSymbol ξ a.point (ComesFromPoints {z}) g (n z)

/-- The class of a `k`-point `z` in the Hodge cohomology of degree `d`: the image of a chosen
class with support `z` and multiplicity `1` at `z`; if there is no such class, the image of
an arbitrary class with support `z`. -/
noncomputable def pointClass (d : ℕ) (z : X (CommAlgCat.of k k)) : HodgeH (freeAb.obj X) d :=
  HodgeH.map (q := d) (π (offPoints {z})) (Classical.epsilon (IsPointSum {z} 1))

variable [IsSeparatedFunctor X]

/-- Let X be separated and z a k-point of X that lies in U. A point x of X over a field K that is
not in U lies in an open subfunctor contained in the complement of z, namely that complement. -/
lemma exists_isOpenSubfunctor_le_offPoints (hz : z ∈ U.obj (CommAlgCat.of k k)) ⦃K : CommAlg k⦄
    (hK : IsField K.carrier) ⦃x : X.obj K⦄ (hx : x ∉ U K) :
    ∃ O : Subfunctor X, IsOpenSubfunctor O ∧ x ∈ O K ∧ O ≤ offPoints {z} := by
  -- The image of `z` lies in `U K`, so it is not `x`; take `O = offPoints {z}`.
  have hz_mem : X.map structureMap z ∈ U K := U.map structureMap hz
  have hx_off : x ∈ offPoints {z} K := by aesop (add simp [mem_offPoints_iff, ComesFromPoints])
  exact ⟨offPoints {z}, isOpenSubfunctor_offPoints, hx_off, le_rfl⟩

/-- Let `X` be separated, `a` a chart of dimension `e` that contains `z`, and `g` functions on `a`
that cut out `z`. Some class with support `z` restricts to `[dg / g]` on `a`, and so has
multiplicity `1` at `z`. -/
lemma EtaleChart.exists_isLocalSymbol {g : Fin e → a.coordRing}
    (h_cut : CutsOutLocus X (ComesFromPoints {z}) a.point g)
    (hz : z ∈ a.locus.obj (CommAlgCat.of k k)) :
    ∃ ξ : HodgeH (relFreeAb (offPoints {z})) e,
      IsLocalSymbol ξ a.point (ComesFromPoints {z}) g 1 ∧ IsPointSum {z} 1 ξ := by
  -- By excision, the symbol of `g` on the chart comes from a class with support `z`.
  obtain ⟨ξ, hξ⟩ := (hodge_excision a.isOpenSubfunctor
    (exists_isOpenSubfunctor_le_offPoints hz) rfl e).surjective _
  have h_loc : IsLocalSymbol ξ a.point (ComesFromPoints {z}) g 1 := ⟨h_cut, _, hξ⟩
  exact ⟨ξ, h_loc, forall_eq.mpr ⟨a, g, hz, h_loc⟩⟩

/-- On a separated `X`, a class with support `z` and multiplicity `n z` at `z` maps to
`n z • pointClass d z` in the Hodge cohomology of `X`. -/
lemma IsPointSum.map_eq_smul_pointClass {n : X.obj (CommAlgCat.of k k) → k}
    {ξ : HodgeH (relFreeAb (offPoints {z})) d} (h_mult : IsPointSum {z} n ξ) :
    HodgeH.map (π (offPoints {z})) ξ = n z • pointClass d z := by
  -- Compare `ξ` with the class `ξ₀` chosen in `pointClass`, on the intersection `c` of their two
  -- charts.
  obtain ⟨a, g, hz, hξ⟩ := h_mult z rfl
  let ξ₀ : HodgeH (relFreeAb (offPoints {z})) d := Classical.epsilon (IsPointSum {z} 1)
  have h₀ : IsPointSum {z} 1 ξ₀ :=
    Classical.epsilon_spec ((a.exists_isLocalSymbol hξ.fst hz).imp fun _ ↦ And.right)
  obtain ⟨b, g₀, hz₀, hξ₀⟩ := h₀ z rfl
  obtain ⟨c, hc⟩ := a.exists_locus_eq_inf b
  obtain ⟨⟨⟨φ : a.coordRing ⟶ c.coordRing⟩, hφ : X.map φ a.point = c.point⟩,
    ⟨ψ : b.coordRing ⟶ c.coordRing⟩, hψ : X.map ψ b.point = c.point⟩ := hc.le _ c.point_mem_locus
  obtain ⟨cut, _, local_eq⟩ : IsLocalSymbol ξ c.point (ComesFromPoints {z}) (φ ∘ g) (n z) := by
    simpa only [hφ] using hξ.map φ
  obtain ⟨cut₀, _, local_eq₀⟩ : IsLocalSymbol ξ₀ c.point (ComesFromPoints {z}) (ψ ∘ g₀) 1 := by
    simpa only [hψ, Pi.one_apply] using hξ₀.map ψ
  -- Both families cut out `z` on `c`, so they have the same symbol.
  rw [c.symbolClass_eq_of_cutsOutLocus cut cut₀, ← local_eq₀.trans (one_smul ..), ← map_smul]
    at local_eq
  -- By excision, restriction to the chart `c` is injective on classes with support `z`.
  obtain rfl : ξ = n z • ξ₀ := (hodge_excision c.isOpenSubfunctor
    (exists_isOpenSubfunctor_le_offPoints (hc.ge _ ⟨hz, hz₀⟩)) rfl d).injective local_eq
  exact map_smul ..

/-- On a separated `X`, every class with support `z` and multiplicity `1` at `z` maps to
`pointClass d z`. So `pointClass d z` does not depend on the choice made in its definition. -/
lemma IsPointSum.map_eq_pointClass {d : ℕ} {z : X (CommAlgCat.of k k)}
    {ξ₀ : HodgeH (relFreeAb (offPoints {z})) d} (h_mult : IsPointSum {z} 1 ξ₀) :
    HodgeH.map (π (offPoints {z})) ξ₀ = pointClass d z := by
  rw [h_mult.map_eq_smul_pointClass, Pi.one_apply, one_smul]

/-- On a separated `X`, a class with support in a finite set `s` of `k`-points and
multiplicities `n` maps to `∑ z ∈ s, n z • pointClass d z` in the Hodge cohomology of `X`. -/
lemma IsPointSum.map_eq_sum_pointClass {s : Finset (X (CommAlgCat.of k k))}
    {n : X.obj (CommAlgCat.of k k) → k} (h_mult : IsPointSum s n ξ) (hU : U = offPoints s) :
    HodgeH.map (π U) ξ = ∑ z ∈ s, n z • pointClass d z := by
  classical
  induction s using Finset.induction generalizing U with
  | empty =>
    -- no point lies in the empty set, so every class is `0` relative to `offPoints ∅`
    have h_zero : π U = 0 := freeAb.hom_ext fun _ _ ↦ mk_eq_zero (hU.ge _ nofun)
    simp [h_zero]
  | insert z s hz ih => ?_
  obtain rfl : U = offPoints {z} ⊓ offPoints s := by
    rw [hU]
    refine Subfunctor.ext (funext fun A ↦ Set.ext fun p ↦ ?_)
    change (∀ (K : CommAlg k) (φ : A ⟶ K), IsField K.carrier →
        ¬ ComesFromPoints (↑(insert z s)) K (X.map φ p)) ↔
      (∀ (K : CommAlg k) (φ : A ⟶ K), IsField K.carrier →
        ¬ ComesFromPoints {z} K (X.map φ p)) ∧
        (∀ (K : CommAlg k) (φ : A ⟶ K), IsField K.carrier →
          ¬ ComesFromPoints ↑s K (X.map φ p))
    simp only [Finset.coe_insert, ComesFromPoints, Set.mem_insert_iff, Set.mem_singleton_iff,
      or_and_right, exists_or, not_or, imp_and, forall_and]
  -- Mayer–Vietoris: `ξ` is the sum of classes `x` with support `z` and `y` with support `s`.
  -- Excision gives `x` that agrees with `ξ` on `V = offPoints s`.
  let V : Subfunctor X := offPoints s
  have hV_open : IsOpenSubfunctor (Subfunctor.range V.ι) := by simp [V, isOpenSubfunctor_offPoints]
  have hz_V : z ∈ (Subfunctor.range V.ι).obj (CommAlgCat.of k k) := by
    simpa [V, toIsField, mem_offPoints_iff, ComesFromPoints]
  have h_restrict : (offPoints {z} ⊓ V).preimage V.ι = (offPoints {z}).preimage V.ι :=
    Subfunctor.ext (funext fun _ ↦ Set.ext fun p ↦ and_iff_left p.property)
  obtain ⟨x : HodgeH (relFreeAb (offPoints {z})) d,
      hx : x.map (map V.ι h_restrict.le) = ξ.map (map V.ι le_rfl)⟩ :=
    (hodge_excision hV_open (exists_isOpenSubfunctor_le_offPoints hz_V) h_restrict d).2 _
  -- `ξ - x` restricts to `0` on `V`, so by the long exact sequence of the triple
  -- `offPoints {z} ⊓ V ≤ V ≤ X` it comes from a class `y` relative to `V`.
  have h_diff : (ξ - x.map (map (𝟙 X) (by simp))).map (map V.ι le_rfl) = 0 :=
    (HodgeH.map _).sub_mem_ker_iff.mpr (by simpa using! hx.symm)
  obtain ⟨y : HodgeH .., hy : y.map (relFreeAb.map _ (by simp)) = _⟩ :=
    ((LongExactSeq.contravariant ((shortExact_triple ..).2.map_of_exact (restrictAlong _))
      _).exact_f_g d _).1 h_diff
  -- In such a sum, a class with support `t'` vanishes on the chart at a point `w ∉ t'`, as that
  -- chart misses `t'`; so the other summand has the multiplicity of `ξ` at `w`.
  have h_isPointSum_of_eq_add {t : Set (X (CommAlgCat.of k k))} {A B : Subfunctor X}
      {l : offPoints {z} ⊓ V ≤ A.preimage (𝟙 X)} {l' : offPoints {z} ⊓ V ≤ B.preimage (𝟙 X)}
      {x : HodgeH (relFreeAb A) d} {y : HodgeH (relFreeAb B) d} (t' : Set (X (CommAlgCat.of k k)))
      (h_sum : ξ = .map (map (𝟙 X) (U := A) l) x + .map (map (𝟙 X) (U := B) l') y)
      (hB : B = offPoints t') (ht : t = ↑(insert z s) \ t') : IsPointSum t n x := by
    subst hB ht
    rintro w ⟨hw, hw'⟩
    obtain ⟨a, g, ha, cut, h_le_chart, local_eq⟩ := h_mult w hw
    have h_vanish : map _ h_le_chart ≫ map _ l' = 0 := by
      refine hom_ext fun C σ ↦ mk_eq_zero fun K φ hK ↦ (mem_offPoints_iff hK).mp ?_
      -- a point of the chart in `t'` is not `w`, so by `h_le_chart` and `l'` it lies in
      -- `offPoints t'`
      change X.map φ (X.map σ.down a.point) ∈ (offPoints t').obj K
      rw [← X.map_comp_apply]
      by_contra h_notMem
      have hw_mem : w ∈ (offPoints t').obj (CommAlgCat.of k k) := by
        aesop (add simp [mem_offPoints_iff, ComesFromPoints, toIsField])
      obtain ⟨O, -, h_mem_O, hO_le⟩ := exists_isOpenSubfunctor_le_offPoints hw_mem hK h_notMem
      tauto
    exact ⟨a, g, ha, cut, _, by simpa [h_sum, h_vanish] using local_eq⟩
  obtain rfl := add_eq_of_eq_sub' hy
  -- The case of one point applies to `x`, the induction hypothesis to `y`.
  have hz_set : z ∉ (s : Set (X (CommAlgCat.of k k))) := hz
  have hx_sum : IsPointSum {z} n x :=
    h_isPointSum_of_eq_add s rfl (by simp [V]) (by
      rw [Finset.coe_insert, Set.insert_sdiff_eq_singleton hz_set])
  have hy_sum : IsPointSum s n y :=
    h_isPointSum_of_eq_add {z} (add_comm ..) rfl (by
      rw [Finset.coe_insert, Set.insert_sdiff_of_mem _ (Set.mem_singleton z),
        Set.sdiff_singleton_eq_self hz_set])
  simp [V, hz, ← ih hy_sum, ← hx_sum.map_eq_smul_pointClass, π_map]

end PointClass

end Existence.Variety

end
