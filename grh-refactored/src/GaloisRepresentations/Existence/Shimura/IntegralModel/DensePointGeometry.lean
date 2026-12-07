module

public import GaloisRepresentations.Existence.General.Geometry.SerreTheorem
public import GaloisRepresentations.Existence.Shimura.ThetaModuli.RiemannRelation
public import GaloisRepresentations.Existence.Shimura.ThetaFamilies.TorusModel
public import GaloisRepresentations.Existence.Shimura.ThetaModuli.PELPeriodData
public import GaloisRepresentations.Existence.Shimura.ThetaModuli.PELThetaTori
public import GaloisRepresentations.Existence.Shimura.ThetaModuli.ThetaCoordinateValuations
public import GaloisRepresentations.Existence.Shimura.ThetaModuli.TorsionLattices
public import GaloisRepresentations.Existence.General.Geometry.LineBundles
public import GaloisRepresentations.Existence.General.Geometry.PicardGroup
public import GaloisRepresentations.Existence.General.Geometry.PointFunctionDescent

/-!
# Linear systems and group schemes from dense complex points

Extend linear systems from dense points and use density to construct smooth group schemes.

## Relation to the literature

Source: variant of known. G. Shimura, *On analytic families of polarized abelian varieties and automorphic functions* (1963). The PEL objects here are described by their complex uniformisations.
-/

open Analysis AutomorphicForm ClassField CyclotomicTower Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule ThetaFunction UnitaryGroups Weil

@[expose] public section

/-! ## Linear systems from coordinates at dense points -/

section LinearSystemExtension

open AlgebraicGeometry PointFn LineBundle Finset CategoryTheory

open AutomorphicForm.Variety ClassField.Variety FormalSeries.Variety MatrixAlgebra.Variety NumberFields.Variety PadicHodge.Variety UnitaryGroups.Variety in
/-- The family `w` is a local combination of the family `m`: for every index `j` and every point
`s` of `Z` there are an open `U` containing `s`, indices `e : Q → J` and a function `c` regular
on `U` such that `w a j = c (ξ a) * ∑ q, m a (e q)` at every complex point `ξ a` that lands in `U`.
Here `w a` and `m a` are vectors of complex coordinates attached to the point `ξ a`. -/
def Existence.Variety.ThetaNull.IsLocalCombination {Z : Scheme} {J X : Type} (Q : Type*) [Fintype Q]
    (ξ : X → (Spec (CommRingCat.of ℂ) ⟶ Z)) (w m : X → J → ℂ) : Prop :=
  ∀ (j : J) (s : Z), ∃ U : Z.Opens, s ∈ U ∧ ∃ (e : Q → J) (c : PointFn Z), IsRegularOn c U ∧
    ∀ a : X, LandsIn (ξ a) U → c (CommRingCat.of ℂ) (ξ a) * ∑ q : Q, m a (e q) = w a j

open AutomorphicForm.Variety ClassField.Variety FormalSeries.Variety MatrixAlgebra.Variety NumberFields.Variety PadicHodge.Variety UnitaryGroups.Variety in
/-- Let the points `ξ a` separate `Z`, with homogeneous coordinates `m a` for the linear system
`M`. If each of the families `w` and `m` is a local combination of the other, then the `w a` are
homogeneous coordinates of the `ξ a` for a linear system `N` in the class of `M`. -/
lemma Existence.Variety.ThetaNull.exists_isLinearSystem {Z : Scheme} {J X : Type} {Q : Type*}
    [Finite J] [Fintype Q] {M : LineBundle Z J} {ξ : X → (Spec (CommRingCat.of ℂ) ⟶ Z)}
    {m w : X → J → ℂ} (hξ : IsSeparatingFamily ξ) (hM : M.IsLinearSystem)
    (hm : ∀ a : X, M.IsHomogeneousCoords (ξ a) (m a))
    (h_wm : IsLocalCombination Q ξ w m) (h_mw : IsLocalCombination Q ξ m w) :
    ∃ N : LineBundle Z J,
      N.IsLinearSystem ∧ (∀ a : X, N.IsHomogeneousCoords (ξ a) (w a)) ∧
        N.picClass = M.picClass := by
  let _ : Fintype J := Fintype.ofFinite J
  -- Each `w · j` defines a section `σ j` of `M` on a finer cover. By `h_mw` these sections have
  -- no common zero, so they are the coordinates of a map `f` to projective space, and the
  -- pull-back of the hyperplane bundle along `f` is the required linear system.
  choose U hU e c hc h_sum using h_wm
  have h_cover (j : J) : ⨆ s : Z, U j s = ⊤ := top_unique fun s _ ↦
    TopologicalSpace.Opens.mem_iSup.mpr ⟨s, hU j s⟩
  -- `L` is `M` on the cover by the sets `M.opens k ⊓ ⨅ j, U j (s j)`.
  let L : LineBundle Z (J × (J → Z)) := M.mul (pi (fun j : J ↦ mk (U j) 1 (h_cover j)) ∅)
  have L_opens {A : CommRingCat} {t : Spec A ⟶ Z} (k : J × (J → Z)) :
      LandsIn t (L.opens k) ↔ LandsIn t (M.opens k.fst) ∧ ∀ j : J, LandsIn t (U j (k.snd j)) := by
    simp [L, landsIn_iInf]
  have L_transition (i k : J × (J → Z)) : L.transition i k = M.transition i.fst k.fst := by
    simp [L, LineBundle.mul]
  let σ (j : J) (k : J × (J → Z)) : PointFn Z :=
    c j (k.snd j) * ∑ q : Q, M.transition k.fst (e j (k.snd j) q)
  have σ_reg (j : J) (k : J × (J → Z)) : (σ j k).IsRegularOn (L.opens k) := by
    intro A B φ t ht
    obtain ⟨ht_M, ht_U⟩ := (L_opens k).mp ht
    have h_trans (l : J) :
        M.transition k.fst l B (Spec.map φ ≫ t) = φ (M.transition k.fst l A t) :=
      hM.isRegularOn_transition k.fst l φ t ht_M
    simp [σ, h_trans, hc j (k.snd j) φ t (ht_U j)]
  -- In the chart `k` the coordinate `m a k.fst` is nonzero and the transitions are ratios.
  have m_ne (k : J × (J → Z)) (a : X) (ha : LandsIn (ξ a) (L.opens k)) : m a k.fst ≠ 0 :=
    (((hm a).landsIn_iff_isUnit k.fst).mp ((L_opens k).mp ha).left).ne_zero
  have M_transition (k : J × (J → Z)) (l : J) (a : X) (ha : LandsIn (ξ a) (L.opens k)) :
      M.transition k.fst l (CommRingCat.of ℂ) (ξ a) = m a l / m a k.fst := by
    simpa [div_eq_mul_inv] using (hm a).transition_eq_mul_inverse (m_ne k a ha).isUnit l
  have σ_val (j : J) (k : J × (J → Z)) (a : X) (ha : LandsIn (ξ a) (L.opens k)) :
      σ j k (CommRingCat.of ℂ) (ξ a) = w a j / m a k.fst := by
    obtain ⟨-, ha_U⟩ := (L_opens k).mp ha
    simp [σ, M_transition k _ a ha, ← sum_div, ← mul_div_assoc, ← h_sum j _ a (ha_U j)]
  -- The local expressions `σ j k` are compatible because they are so at the points `ξ a`.
  have σ_section (j : J) : L.IsSection (σ j) := by
    refine ⟨σ_reg j, fun i k A t hi hk ↦ ?_⟩
    have h_agree (a : X) (ha : LandsIn (ξ a) (L.opens i ⊓ L.opens k)) :
        σ j i (CommRingCat.of ℂ) (ξ a) =
          (L.transition i k * σ j k) (CommRingCat.of ℂ) (ξ a) := by
      obtain ⟨ha_i, ha_k⟩ := landsIn_inf.mp ha
      simp [L_transition, M_transition, σ_val, m_ne, ha_i, ha_k, field]
    exact hξ.pointFn_ext ((σ_reg j i).mono inf_le_left)
      (((L.regular i k).mul (σ_reg j k)).mono (by simp)) h_agree A t (landsIn_inf.mpr ⟨hi, hk⟩)
  -- No common zero: near a point of `L.opens k`, the function `1` is a combination of the `σ j k`.
  have σ_ne (k : J × (J → Z)) (K : Type) [Field K] (t : Spec (CommRingCat.of K) ⟶ Z)
      (ht : LandsIn t (L.opens k)) : ∃ j : J, σ j k (CommRingCat.of K) t ≠ 0 := by
    obtain ⟨V, hV, e', c', hc', h_sum'⟩ := h_mw k.fst (t (IsLocalRing.closedPoint K))
    have h_reg : (c' * ∑ q : Q, σ (e' q) k).IsRegularOn (L.opens k ⊓ V) := by
      intro A B φ u hu
      obtain ⟨hu_L, hu_V⟩ := landsIn_inf.mp hu
      simp [hc' φ u hu_V, σ_reg _ k φ u hu_L]
    -- At `ξ a` the combination is `(c' * ∑ q, w a (e' q)) / m a k.fst`, and `h_sum'` says that the
    -- numerator is `m a k.fst`.
    have h_agree (a : X) (ha : LandsIn (ξ a) (L.opens k ⊓ V)) :
        (c' * ∑ q : Q, σ (e' q) k) (CommRingCat.of ℂ) (ξ a) = 1 := by
      obtain ⟨ha_L, ha_V⟩ := landsIn_inf.mp ha
      simpa [σ_val, ← sum_div, ← mul_div_assoc, m_ne, ha_L, div_eq_one_iff_eq] using h_sum' a ha_V
    have h_one : (c' * ∑ q : Q, σ (e' q) k) (CommRingCat.of K) t = 1 :=
      hξ.pointFn_ext (g := 1) h_reg (by simp [IsRegularOn]) h_agree _ t
        (landsIn_inf.mpr ⟨ht, landsIn_iff_mem.mpr hV⟩)
    by_contra! h_zero
    simp [h_zero] at h_one
  obtain ⟨f, h_class, h_coords⟩ :
      ∃ f : Z ⟶ ProjSpace J, L.picClass = ((ProjSpace.hyperplaneBundle J).pull f).picClass ∧
        ∀ (k : J × (J → Z)) (A : CommRingCat) (t : Spec A ⟶ Z), LandsIn t (L.opens k) →
          ((ProjSpace.hyperplaneBundle J).pull f).IsHomogeneousCoords t fun j : J ↦ σ j k A t :=
    L.exists_picClass_eq_pull_hyperplane (𝟙 Z) σ_section fun k K _ t ↦ σ_ne k K (t ≫ 𝟙 Z)
  refine ⟨_, ProjSpace.isLinearSystem_hyperplaneBundle.pull f, fun a ↦ ?_,
    by simpa [L] using h_class.symm⟩
  -- In a chart `k` containing `ξ a` the vector `w a / m a k.fst` gives coordinates; scale it by
  -- the unit `m a k.fst`.
  obtain ⟨k, hk⟩ := L.exists_landsIn (ξ a)
  have h_div : ((ProjSpace.hyperplaneBundle J).pull f).IsHomogeneousCoords (ξ a)
      fun j : J ↦ w a j / m a k.fst := by simpa only [σ_val _ k a hk] using h_coords k _ _ hk
  have h_scale : w a = m a k.fst • fun j : J ↦ w a j / m a k.fst :=
    funext fun j ↦ (mul_div_cancel₀ (w a j) (m_ne k a hk)).symm
  rw [h_scale]
  exact h_div.smul (m_ne k a hk).isUnit

end LinearSystemExtension

/-!
## Theta families from dense complex points carrying theta tori

Smoothness and the group axioms by density, the level coordinates of a theta torus, padding tuples,
and the extension of the group law and of the theta structure from the points `η i` to `A`.
-/

namespace Existence

open CategoryTheory AlgebraicGeometry Limits MonoidalCategory CartesianMonoidalCategory NumberField
  ThetaObject Obj LineBundle PointFn AddObj Variety ThetaNull Scheme ThetaTori ThetaTorus PeriodMap
  Category Over Spec IsLocalRing

attribute [local instance low] Fintype.ofFinite

variable {V ι κ : Type} [FinComplexSpace V] {S : Scheme} [IsReduced S] [IsLocallyNoetherian S]
  [Finite ι] {η : κ → (Spec (CommRingCat.of ℂ) ⟶ S)}

omit [Finite ι] in
/-- Homogeneous coordinates for a product of line bundles: if for each factor `l : K` the values
`θ k (w l)`, `k : ι`, are homogeneous coordinates of `t` for `M l`, then the products
`∏ l, θ (μ l) (w l)`, indexed by `μ : K → ι`, are homogeneous coordinates of `t` for the product
bundle `LineBundle.pi M`. Here `V` is any type. -/
lemma LineBundle.IsHomogeneousCoords.pi {K : Type} {X : Scheme} {t : Spec (CommRingCat.of ℂ) ⟶ X}
    {V : Sort*} [Fintype K] {M : K → LineBundle X ι} {θ : ι → V → ℂ} {w : K → V}
    (h : ∀ l : K, (M l).IsHomogeneousCoords t fun k : ι ↦ θ k (w l)) :
    (LineBundle.pi M).IsHomogeneousCoords t fun μ : K → ι ↦ ∏ l : K, θ (μ l) (w l) := by
  simp_all [IsHomogeneousCoords, landsIn_iInf, Finset.prod_ne_zero_iff, Finset.prod_mul_distrib]

open HasRingHomProperty MorphismProperty Hom in
omit [IsReduced S] in
/-- A flat proper commutative group scheme A over a locally noetherian S is smooth if every point of
S specialises to the image of a point over an algebraically closed field along which the fibre of A
is reduced. -/
lemma smooth_of_allSpecializeTo_isReduced {A : Over S} [AddObj A] [Flat A.hom] [IsProper A.hom]
    (h_reduced : AllSpecializeTo S fun t ↦ AlgebraicGeometry.IsReduced (Limits.pullback A.hom t)) :
    Smooth A.hom := by
  -- The smooth locus is open, so it suffices that every y specialises to a point x in it.
  let π : A.left ⟶ S := A.hom
  refine smoothLocus_eq_top_iff.mp (top_unique fun y _ ↦ ?_)
  obtain ⟨k, _, _, t, h_spec : π y ⤳ t (closedPoint k), h_red⟩ : ∃ (k : Type) (_ : Field k)
    (_ : IsAlgClosed k) (t : Spec (CommRingCat.of k) ⟶ S), π y ⤳ t (closedPoint k) ∧
    AlgebraicGeometry.IsReduced (Limits.pullback A.hom t) := h_reduced (π y)
  obtain ⟨x, hyx, hx⟩ : ∃ x : A.left, y ⤳ x ∧ π x = t (closedPoint k) :=
    π.isClosedMap.specializingMap h_spec
  refine hyx.mem_open π.smoothLocus.is_open' ?_
  -- The fibre along t is a reduced group over an algebraically closed field: its smooth locus is
  -- dense, hence non-empty, and translations spread smoothness to the whole group.
  have h_geom : Smooth (pullback.snd π t) := by
    have h_dense : Dense ((pullback.snd π t).smoothLocus : Set ↥(Limits.pullback π t)) :=
      (pullback.snd π t).dense_smoothLocus_of_perfectField
    -- The fibre is non-empty: it contains a point over `x`.
    have h_nonempty : Nonempty (pullback.snd π t).smoothLocus :=
      (h_dense.nonempty_iff.mpr (Pullback.exists_preimage_pullback x _ hx).nonempty).to_subtype
    refine (pullbackAddObj t).property_of_isOpenImmersion _ (Opens.ι _) h_nonempty ?_
    simp [π, ← smoothLocus_eq_top_iff, ← preimage_smoothLocus_eq]
  obtain ⟨U, hU, htU⟩ : ∃ V : S.Opens, IsAffineOpen V ∧ LandsIn t V := exists_isAffineOpen_landsIn t
  have hxU : π x ∈ U := by
    rw [hx]
    exact landsIn_iff_mem.mp htU
  obtain ⟨W, hW, hxW, hWU⟩ : ∃ W : A.left.Opens, IsAffineOpen W ∧ x ∈ W ∧ W ≤ π ⁻¹ᵁ U :=
    exists_isAffineOpen_mem_and_subset (π.mem_preimage.mpr hxU)
  -- Smoothness descends from k to the residue field of the image of t.
  have h_fibre : Smooth ((hW.fromSpec ≫ π).fiberToSpecResidueField (t (closedPoint k))) := by
    -- `id (closedPoint k)`: in this form the surjectivity instance below is found.
    refine of_isPullback_of_descendsAlong (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact)
      (isPullback_fiberToSpecResidueField_of_isPullback
        (.paste_vert (.of_hasPullback ..) (.of_hasPullback _ t)) (id (closedPoint k))).flip ?_ ?_
    · and_intros <;> infer_instance
    · exact of_isPullback (.of_hasPullback ..) (comp_mem _ _ _ inferInstance h_geom)
  -- Fibre criterion: Γ(U) → Γ(W) is flat, finitely presented, and has a smooth fibre through x.
  let : Algebra Γ(S, U) Γ(A.left, W) := (π.appLE U W hWU).hom'.toAlgebra
  have : Module.Flat Γ(S, U) Γ(A.left, W) := π.flat_appLE hU hW hWU
  have : Algebra.FinitePresentation Γ(S, U) Γ(A.left, W) := π.finitePresentation_appLE hU hW hWU
  let 𝔮 : Ideal Γ(A.left, W) := (hW.primeIdealOf ⟨x, hxW⟩).asIdeal
  let 𝔭 : Ideal Γ(S, U) := 𝔮.under Γ(S, U)
  suffices Algebra.FormallySmooth 𝔭.ResidueField (𝔭.Fiber Γ(A.left, W)) from
    (formallySmooth_stalkMap_iff U hU W hW hWU hxW).mpr (.of_formallySmooth_fiber 𝔭 𝔮)
  -- Restate the fibre through Spec Γ(W) → Spec Γ(U), at the prime under the prime of x.
  have h_point :
      hU.fromSpec (Spec.map (π.appLE U W hWU) (hW.primeIdealOf ⟨x, hxW⟩)) = t (closedPoint k) := by
    -- `erw`: `primeIdealOf` is a point of the prime spectrum, which is the carrier of
    -- `Spec Γ(A.left, W)` only after unfolding.
    erw [← Hom.comp_apply, hU.SpecMap_appLE_fromSpec _ hW, Hom.comp_apply, hW.fromSpec_primeIdealOf,
      hx]
  rw [← h_point, ← hU.SpecMap_appLE_fromSpec π hW hWU] at h_fibre
  -- The ring-theoretic fibre at that prime is isomorphic to it, so it is smooth.
  have h_alg_smooth : Algebra.Smooth 𝔭.ResidueField (𝔭.Fiber Γ(A.left, W)) :=
    RingHom.smooth_algebraMap.mp (Spec_iff.mp (of_isPullback
      (.paste_horiz (.of_horiz_isIso ⟨(fiberToSpecResidueFieldIso ..).inv.w⟩)
        (isPullback_fiberToSpecResidueField_of_isPullback (.of_horiz_isIso_mono ⟨id_comp _⟩)
          (Spec.map (π.appLE U W hWU) _))) h_fibre))
  exact h_alg_smooth.formallySmooth

/-- Group and module laws by density. Let `V` be a finite-dimensional complex space, `O` a
commutative ring and `S` reduced and locally noetherian with complex points `η i`, the finite
subfamily `η ∘ j` being dense. Let `A` be flat and proper over `S` with a reduced geometric fibre at
a specialisation of every point, and let maps `e i : V → A(η i)` be such that all points `e i z`
separate `A` and, for each `i`, the `e i v` separate the fibre of `A` over `η i`. If the addition,
the zero and the action `F i` of `O` on `V` extend to morphisms `m`, `o` and `f c` of `A`, then `A`
is an abelian scheme with an `O`-module structure, each `e i` is additive, and
`c • e i z = e i (F i c z)`. -/
lemma exists_isAbelianScheme (j : ι → κ) (hη : IsDenseFamily fun i : ι ↦ η (j i)) {O : Type}
    [CommRing O] {A : Over S} {e : ∀ i : κ, V → (Over.mk (η i) ⟶ A)}
    (he_sep : ∀ i : κ, IsSeparatingFamily fun v : V ↦ (lift (e i v) (𝟙 (Over.mk (η i)))).left)
    (h_sep : IsSeparatingFamily fun s : κ × V ↦ (e s.1 s.2).left) [Flat A.hom] [IsProper A.hom]
    (h_reduced : AllSpecializeTo S fun t ↦ IsReduced (pullback A.hom t))
    {f : O → (A ⟶ A)} {F : κ → O →+* V →L[ℂ] V}
    (hf : ∀ (d : O) (i : κ) (z : V), e i z ≫ f d = e i (F i d z))
    (m : A ⊗ A ⟶ A) (o : 𝟙_ (Over S) ⟶ A)
    (hm : ∀ (i : κ) (y z : V), e i (y + z) = lift (e i y) (e i z) ≫ m)
    (ho : ∀ i : κ, toUnit (Over.mk (η i)) ≫ o = e i 0) :
    ∃ (_ : IsAbelianScheme A) (_ : ModuleObj O A) (ε : ∀ i : κ, V →+ (Over.mk (η i) ⟶ A)),
      (e = fun (i : κ) (z : V) ↦ ε i z) ∧ ∀ (c : O) (i : κ) (z : V), c • e i z = e i (F i c z) := by
  -- Every axiom is an equality of morphisms out of A, A ⊗ A or A ⊗ A ⊗ A. The points e, their
  -- pairs and their triples separate these schemes, so each axiom reduces to the same law in V.
  -- `IsSeparatingFamily` is the conjunction of reducedness and density.
  have h_red : IsReduced A.left := And.left h_sep
  have h_pairs : IsSeparatingFamily fun z : (κ × V) × V ↦
      (lift (e z.1.1 z.2) (e z.1.1 z.1.2)).left :=
    h_sep.prod (y := fun s : κ × V ↦ e s.1 s.2) (e := fun s : κ × V ↦ e s.1) hη h_red
      fun s : κ × V ↦ (he_sep s.1).right
  have h_flat : Flat (A ⊗ A).hom := Flat.comp (pullback.fst ..) _
  have h_triples : IsSeparatingFamily fun z : ((κ × V) × V) × V ↦
      (lift (e z.1.1.1 z.2) (lift (e z.1.1.1 z.1.2) (e z.1.1.1 z.1.1.2))).left :=
    h_pairs.prod (y := fun s : (κ × V) × V ↦ lift (e s.1.1 s.2) (e s.1.1 s.1.2))
      (e := fun s : (κ × V) × V ↦ e s.1.1) hη h_red fun s : (κ × V) × V ↦ (he_sep s.1.1).right
  have h_left : (λ_ A).inv = lift (toUnit A) (𝟙 A) := by aesop
  have h_right : (ρ_ A).inv = lift (𝟙 A) (toUnit A) := by aesop
  let _ : AddGrpObj A :=
    { zero := o
      add := m
      neg := f (-1)
      zero_add := (λ_ A).inv_comp_eq_id.1 (h_sep.hom_ext (by simp [← hm, ho, ← assoc, h_left]))
      add_zero := (ρ_ A).inv_comp_eq_id.1 (h_sep.hom_ext (by simp [← hm, ho, ← assoc, h_right]))
      add_assoc :=
        (α_ A A A).inv_comp_eq.1 (h_triples.hom_ext (by simp [← hm, ← assoc, add_assoc]))
      left_neg := h_sep.hom_ext (by simp [← hm, ho, hf, ← assoc])
      right_neg := h_sep.hom_ext (by simp [← hm, ho, hf, ← assoc]) }
  let _ : AddObj A :=
    { add_comm := h_pairs.hom_ext (by simp +zetaDelta [← hm, ← assoc, AddMonObj.add, add_comm]) }
  have h_add (T : Over S) (x y : T ⟶ A) : x + y = lift x y ≫ m := rfl
  -- The endomorphisms f c are additive and depend on c as a ring action.
  have hf_hom (c : O) : IsAdditive (f c) :=
    isAdditive_of_universal (h_pairs.hom_ext (by simp [h_add, ← hm, hf, ← assoc]))
  have hf_add (c d : O) : f (c + d) = f c + f d :=
    h_sep.hom_ext (by simp [h_add, ← hm, hf, ← assoc])
  have hf_mul (c d : O) : f (c * d) = f d ≫ f c := h_sep.hom_ext (by simp [hf, ← assoc])
  have hf_one : f 1 = 𝟙 A := h_sep.hom_ext (by simp [hf])
  let module (T : Over S) : Module O (T ⟶ A) :=
    letI : SMul O (T ⟶ A) := ⟨fun c x ↦ x ≫ f c⟩
    Module.ofMinimalAxioms (fun c x y ↦ add_comp x y (f c))
      (fun c d x ↦ (x ≫= hf_add c d).trans (comp_add ..)) (fun c d x ↦ x ≫= hf_mul c d)
      fun x ↦ x ≫= hf_one
  let moduleObj : ModuleObj O A := { comp_smul _ _ _ := (assoc ..).symm }
  -- Multiplication by N ≠ 0 is f N. It sends e i (N⁻¹ • z) to e i z, so its closed image is dense.
  have h_onto (N : ℕ) (hN : N ≠ 0) : Surjective (N • 𝟙 A).left := by
    rw [← N.cast_smul_eq_nsmul O (𝟙 A)]
    have h_dense : IsDenseFamily fun s : κ × V ↦ (e s.1 s.2).left := And.right h_sep
    refine h_dense.surjective _ (fun z : κ × V ↦ (e z.1 ((N⁻¹ : ℂ) • z.2)).left) fun z ↦ ?_
    have h_comp_left :
        (e z.1 ((N⁻¹ : ℂ) • z.2) ≫ f N).left = (e z.1 (F z.1 N ((N⁻¹ : ℂ) • z.2))).left :=
      congrArg CommaMorphism.left (hf N z.1 ((N⁻¹ : ℂ) • z.2))
    refine h_comp_left.trans ?_
    simp [← N.cast_smul_eq_nsmul ℂ, hN]
  exact ⟨{ toSmooth := smooth_of_allSpecializeTo_isReduced h_reduced, nsmul_surjective := h_onto },
    moduleObj, fun i ↦ .mk' (e i) (hm i), rfl, hf⟩

end Existence
