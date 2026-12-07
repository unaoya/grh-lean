module

public import GaloisRepresentations.Existence.General.Geometry.SerreTheorem
public import GaloisRepresentations.Existence.Shimura.ThetaModuli.RiemannRelation
public import GaloisRepresentations.Existence.Shimura.ThetaFamilies.TorusModel
public import GaloisRepresentations.Existence.Shimura.ThetaModuli.PELPeriodData
public import GaloisRepresentations.Existence.Shimura.ThetaModuli.PELThetaTori
public import GaloisRepresentations.Existence.Shimura.ThetaModuli.ThetaCoordinateValuations
public import GaloisRepresentations.Existence.Shimura.ThetaModuli.TorsionLattices
public import GaloisRepresentations.Existence.Shimura.IntegralModel.DensePointGeometry
public import GaloisRepresentations.Existence.Shimura.IntegralModel.RiemannRelationsFromPoints
public import GaloisRepresentations.Existence.General.Geometry.LineBundleFrameDescent
public import GaloisRepresentations.Existence.General.Geometry.LineBundles
public import GaloisRepresentations.Existence.General.Geometry.PicardGroup
public import GaloisRepresentations.Existence.General.Geometry.PointFunctionDescent

/-!
# Theta families from dense complex points

Extend the theta law over local rings and construct the family with the prescribed complex models.

## Relation to the literature

Source: variant of known. G. Shimura, *On analytic families of polarized abelian varieties and automorphic functions* (1963). The PEL objects here are described by their complex uniformisations.
-/

open Analysis AutomorphicForm ClassField CyclotomicTower Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule ThetaFunction UnitaryGroups Weil

@[expose] public section

namespace Existence

open CategoryTheory AlgebraicGeometry Limits MonoidalCategory CartesianMonoidalCategory NumberField
  ThetaObject Obj LineBundle PointFn AddObj Variety ThetaNull Scheme ThetaTori ThetaTorus PeriodMap
  Category Over Spec IsLocalRing

attribute [local instance low] Fintype.ofFinite

variable {V ι κ : Type} [FinComplexSpace V] {S : Scheme} [IsReduced S] [IsLocallyNoetherian S]
  [Finite ι] {η : κ → (Spec (CommRingCat.of ℂ) ⟶ S)}

section LevelCoordinates

variable {E : Type} [Field E] [CMBase E] {D : PEL E}

variable {S : Scheme} {η : κ → (Spec (CommRingCat.of ℂ) ⟶ S)} {R : CommRingCat}
  {g : κ → GL D.Index (𝔸f E)} {ℓ : κ → Matrix D.Index D.Index ℂ}
  {x : ∀ k : κ, ThetaTorus D (g k) (ℓ k) V} {c : D.levelTorsion → LineBundle S D.dualTorsion}

variable {V κ : Type} [FinComplexSpace V] {E : Type} [Field E] [CMBase E] {D : PEL E} {S : Scheme}
  {η : κ → (Spec (CommRingCat.of ℂ) ⟶ S)} {R : CommRingCat} {g : κ → GL D.Index (𝔸f E)}
  {ℓ : κ → Matrix D.Index D.Index ℂ} {x : ∀ k : κ, ThetaTorus D (g k) (ℓ k) V}
  {c : D.levelTorsion → LineBundle S D.dualTorsion}

open AutomorphicForm.Variety ClassField.Variety FormalSeries.Variety MatrixAlgebra.Variety NumberFields.Variety PadicHodge.Variety UnitaryGroups.Variety in
/-- The theta law on base changes to local rings. Assume the following: the linear systems `c ω` on
`S` have, at the separating complex points `η i`, the theta coordinates of `x i` at lifts of `ω`;
they satisfy `h_index`; and `#D.dualTorsion` is a unit in `R`. Also `N` embeds the `𝓞 E`-group `A`
projectively with theta coordinates at the separating points `e i z`, and `σ` lifts the level
torsion. Then for a base change `T` of `A` along `t : Spec B ⟶ S`, `B` local, the pull-backs of `N`
and `σ` on `D.dualTorsion` form a theta structure (`IsThetaStructure`) for the Lagrangian, with some
characters `C s`. -/
lemma Variety.exists_isThetaStructure
    (hc : ∀ ω : D.levelTorsion, (c ω).IsLinearSystem)
    (hx : ∀ (i : κ) (ω : D.levelTorsion),
      (c ω).IsHomogeneousCoords (η i) fun k : D.dualTorsion ↦
        (x i).thetaCoord k ((x i).torsionLift ω))
    (h_index : ∀ (t : S) (s : D.dualTorsion), ∃ a : D.dualTorsion,
      IsNonvanishingIndex c t a ∧ IsNonvanishingIndex c t (-a) ∧ IsNonvanishingIndex c t (s - a))
    (π : S ⟶ Spec R) (hT : IsUnit (Nat.card D.dualTorsion : R))
    (hη_sep : IsSeparatingFamily fun i : κ ↦ (toUnit (Over.mk (η i))).left)
    {A : Over S} [AddObj A] [ModuleObj (𝓞 E) A] {N : LineBundle A.left D.dualTorsion}
    (hN : N.IsProjEmbedding A.hom) {e : ∀ i : κ, V →+ (Over.mk (η i) ⟶ A)}
    (he_coords : ∀ (i : κ) (z : V),
      N.IsHomogeneousCoords (e i z).left fun k : D.dualTorsion ↦ (x i).thetaCoord k z)
    (he_sep : IsSeparatingFamily fun s : κ × V ↦ (e s.1 s.2).left)
    {σ : D.levelTorsion →ₗ[𝓞 E] (𝟙_ (Over S) ⟶ A)} (hσ : ∀ (l : D.levelTorsion) (i : κ),
      toUnit (Over.mk (η i)) ≫ σ l = e i ((x i).torsionLift l))
    {B : Type} [CommRing B] [IsLocalRing B] (t : Spec (CommRingCat.of B) ⟶ S)
    {T : Over (Spec (CommRingCat.of B))} [AddObj T] [ModuleObj (𝓞 E) T]
    {q : (Over.map t).obj T ⟶ A} (hq : IsGroupBaseChange t (B := T) q) :
    ∃ C : D.dualTorsion → AddChar D.dualTorsion B,
      IsThetaStructure (D.lagrangian.addSubgroupOf D.dualTorsion)
      (.comp (hq.pullSection ∘ₗ σ) (AddSubgroup.inclusion D.dualTorsion_le_levelTorsion))
      (hN.isLinearSystem.pull q.left) C := by
  -- The bicharacters of the `x i` are the values of regular functions `r s m` near `t`.
  obtain ⟨W, r, hW, hr, hr_val⟩ := exists_isRegularOn_bicharacter hc hx h_index t
  -- Two functions regular on `W` that agree at the dense points `η i` agree at `t`.
  have h_ext {r₁ r₂ : PointFn S} (h₁ : IsRegularOn r₁ W) (h₂ : IsRegularOn r₂ W)
      (h : ∀ i, LandsIn (η i) W → r₁ (.of ℂ) (η i) = r₂ (.of ℂ) (η i)) :
      r₁ (.of B) t = r₂ (.of B) t :=
    hη_sep.pointFn_ext h₁ h₂ h _ t hW
  -- The value of `r s m` at `t` is again a character in `m`.
  have hC_zero (s : D.dualTorsion) : r s 0 (.of B) t = (1 : PointFn S) (.of B) t :=
    h_ext (hr s 0) (by simp [IsRegularOn]) (by simp +contextual [hr_val])
  have hC_add (s m m' : D.dualTorsion) : r s (m + m') (.of B) t = (r s m * r s m') (.of B) t :=
    h_ext (hr s (m + m')) (by simp +contextual [IsRegularOn, hr _ _ _])
      (by simp +contextual [hr_val, AddChar.map_add_eq_mul])
  let C (s : D.dualTorsion) : AddChar D.dualTorsion B :=
    .mk (fun m ↦ r s m (.of B) t) (hC_zero s) (hC_add s)
  -- The five conditions: the identity `C s (-m) = C m s`, the theta law, equal coordinates on the
  -- Lagrangian, the order of `D.dualTorsion` is a unit, and the vanishing sums off the Lagrangian.
  refine ⟨C, fun s m ↦ ?_, fun ε s ↦ ?_, fun s hs ↦ ?_, ?_, fun s hs ↦ ?_⟩
  · exact h_ext (hr s _) (hr m s) (by simp +contextual [hr_val, bicharacter_neg_eq_swap])
  · refine exists_isSectionLift_coordSection _ _ fun l m _ y hl hm ↦
      ⟨⟨(ε : ℤ) • l - s, ?_⟩, fun k ↦ ?_⟩
    · simp [N.transition_self, landsIn_preimage.1 hl, ↓H0_smul, smul_smul, AddChar.val_isUnit,
        IsUnit.map, -AddChar.coe_mk, coordSection]
    -- The map `y ↦ ε y + σ s` of `T` is the base change of `(ε • 𝟙 A) ≫ tr`.
    let s' : D.levelTorsion := ⟨s, D.dualTorsion_le_levelTorsion s.property⟩
    let tr : A ⟶ A := translation (σ s')
    have h_comm : ((ε : ℤ) • 𝟙 T).left ≫ (translation (hq.pullSection (σ s'))).left ≫ q.left =
        q.left ≫ ((ε : ℤ) • 𝟙 A).left ≫ tr.left := by
      simpa [tr, ← hq.translation_comp, Int.cast_smul_eq_zsmul] using
        hq.smul_id_comp (ε : ℤ) =≫ tr.left
    have h_reg (m : D.dualTorsion) : (PointFn.pull A.hom (r s m) *
        N.transition l ((ε : ℤ) • (s + m))).IsRegularOn (A.hom ⁻¹ᵁ W ⊓ N.opens l) :=
      ((hr s m).pull A.hom).mul (hN.isLinearSystem.isRegularOn_transition l _)
    -- The sign `ε` acts on theta functions up to a constant `ρ i`.
    choose ρ h_neg using fun i ↦ (x i).exists_thetaCoord_sign_smul ε
    -- The law on `A`: at theta points it is `thetaCoord_add_torsionLift` and `h_neg`.
    have h_law : (PointFn.pull A.hom (r s k) * N.transition l ((ε : ℤ) • (s + k))) _ (y ≫ q.left) =
        (PointFn.pull A.hom (r s m) * N.transition l ((ε : ℤ) • (s + m)) *
          PointFn.pull (((ε : ℤ) • 𝟙 A) ≫ tr).left (N.transition m k)) _ (y ≫ q.left) := by
      refine he_sep.pointFn_ext ((h_reg k).mono inf_le_left) ((h_reg m).mul
        ((hN.isLinearSystem.isRegularOn_transition m k).pull (((ε : ℤ) • 𝟙 A) ≫ tr).left)) ?_ _ _ ?_
      · simp +contextual [hr_val, he_coords .., thetaCoord_add_torsionLift, h_neg, ← comp_left,
          field, tr, s', hσ, ← map_zsmul, ← map_add, comp_add, AddGrpObj.comp_zsmul]
      · simpa [tr, ← h_comm, LandsIn.comp, hW] using! ⟨hl, hm⟩
    -- `using!`: the coordinate sections of the pull-back of `N` are its transitions only up to
    -- unfolding `coordSection`.
    simpa [↓H0_smul, ← hr _ _ _ _ hW, C, tr, ← h_comm] using! h_law
  · -- On the Lagrangian the two sections have the same transitions: checked at the points `e i z`.
    exact H0_ext fun _ _ B' u hu ↦ he_sep.pointFn_ext
      (hN.isLinearSystem.isRegularOn_transition _ _) (hN.isLinearSystem.isRegularOn_transition _ _)
      (by simp +contextual [he_coords .., thetaCoord_eq_of_mem_lagrangian _ s hs]) B' _ hu
  · simpa using hT.map (preimage (t ≫ π)).hom
  · -- For `s` outside the Lagrangian the sum is zero at each `η i`.
    -- `using!`: the sum of the functions `r s l ^ 2` agrees with the sum of their values only up to
    -- unfolding.
    simpa using! h_ext (r₁ := ∑ l : D.lagrangian.addSubgroupOf D.dualTorsion, r s l ^ 2) (r₂ := 0)
      (by simp +contextual [IsRegularOn, hr _ _ _]) (by simp [IsRegularOn])
      fun i hi ↦ by simpa [hr_val _ _ _ hi] using! (x i).sum_bicharacter_sq_eq_zero hs

open AutomorphicForm.Variety ClassField.Variety FormalSeries.Variety MatrixAlgebra.Variety NumberFields.Variety PadicHodge.Variety UnitaryGroups.Variety in
/-- Sections of `A` that restrict at each `η i` to `e i` of the lift of the level point are the
function of an `𝓞 E`-linear map `ς`, when the `e i` respect the action of `𝓞 E` and vanish on the
period lattices. -/
lemma Variety.exists_linearMap_coe_eq_of_comp_eq_torsionLift {E : Type} [Field E] [CMBase E]
    {D : PEL E} {S : Scheme} {η : κ → (Spec (CommRingCat.of ℂ) ⟶ S)}
    {g : κ → GL D.Index (𝔸f E)} {ℓ : κ → Matrix D.Index D.Index ℂ}
    {x : ∀ k : κ, ThetaTorus D (g k) (ℓ k) V}
    (hη_sep : IsSeparatingFamily fun i : κ ↦ (toUnit (Over.mk (η i))).left)
    {A : Over S} [AddObj A] [ModuleObj (𝓞 E) A] [IsSeparated A.hom]
    {e : ∀ i : κ, V →+ (Over.mk (η i) ⟶ A)}
    (he_smul : ∀ (d : 𝓞 E) (i : κ) (z : V), d • e i z = e i ((x i).intAction d z))
    (he_lattice : ∀ (i : κ) (l : V), l ∈ (x i).periodLattice → e i l = 0)
    {σ : D.levelTorsion → (𝟙_ (Over S) ⟶ A)} (hσ : ∀ (l : D.levelTorsion) (i : κ),
      toUnit (Over.mk (η i)) ≫ σ l = e i ((x i).torsionLift l)) :
    ∃ ς : D.levelTorsion →ₗ[𝓞 E] (𝟙_ (Over S) ⟶ A), ⇑ς = σ := by
  -- At each `η i` both sides are `e i` of lifts that differ by an element of the period lattice.
  have hσ_add (l m : D.levelTorsion) : σ (l + m) = σ l + σ m := by
    refine hη_sep.hom_ext fun i ↦ sub_eq_zero.1 ?_
    simp [hσ, PeriodMap.torsionLift, ← map_add, ← map_sub, comp_add]
    exact he_lattice i _ ⟨_, by simp, rfl⟩
  have hσ_smul (d : 𝓞 E) (l : D.levelTorsion) : σ (d • l) = d • σ l := by
    refine hη_sep.hom_ext fun i ↦ sub_eq_zero.1 ?_
    simp [hσ, he_smul, PeriodMap.torsionLift, intAction, ← toRealVectors_smul, ← map_sub]
    exact he_lattice i _ ⟨_, by simp, rfl⟩
  exact ⟨⟨⟨σ, hσ_add⟩, hσ_smul⟩, rfl⟩

open AutomorphicForm.Variety ClassField.Variety FormalSeries.Variety MatrixAlgebra.Variety NumberFields.Variety PadicHodge.Variety UnitaryGroups.Variety in
/-- The points of `A` over a point `η` of `S`, seen as points of the fibre of `A` over `η`; the map
is `𝓞 E`-linear. -/
noncomputable def Variety.fibrePointMap {E : Type} [Field E] {S : Scheme}
    (A : Over S) [AddObj A] [ModuleObj (𝓞 E) A] (η : Spec (CommRingCat.of ℂ) ⟶ S) :
    (Over.mk η ⟶ A) →ₗ[𝓞 E] (𝟙_ (Over (Spec (CommRingCat.of ℂ))) ⟶ (Over.pullback η).obj A) :=
  ((isGroupBaseChange_counit (O := 𝓞 E) (A := A) η).pointEquiv (T := 𝟙_ _)).symm.toLinearMap

open AutomorphicForm.Variety ClassField.Variety FormalSeries.Variety MatrixAlgebra.Variety NumberFields.Variety PadicHodge.Variety UnitaryGroups.Variety in
/-- The point of the fibre given by `fibrePointMap A η u` is the pair of `u` and the point `η`. -/
lemma Variety.fibrePointMap_left {E : Type} [Field E] {S : Scheme}
    {η : Spec (CommRingCat.of ℂ) ⟶ S} (A : Over S) [AddObj A] [ModuleObj (𝓞 E) A]
    (u : Over.mk η ⟶ A) :
    (fibrePointMap (E := E) A η u).left = (lift u (𝟙 (Over.mk η))).left :=
  -- `using!`: `fibrePointMap` is the pull-back lift only after unfolding `pointEquiv`.
  pullback.hom_ext (by simpa [pullback.lift_fst] using!
      (isGroupBaseChange_counit (O := 𝓞 E) (A := A) η).isPullback.lift_fst ..)
    (by simpa [pullback.lift_snd] using (fibrePointMap (E := E) A η u).w)

open AutomorphicForm.Variety ClassField.Variety FormalSeries.Variety MatrixAlgebra.Variety NumberFields.Variety PadicHodge.Variety UnitaryGroups.Variety in
/-- The torus `x` uniformises the fibre of `A` over the complex point `η`: the fibre has a
uniformisation `u` with exponential map `e` followed by `fibrePointMap A η`, lattice the period
lattice of `x`, and the theta functions of `x` as theta coordinates of the pull-back of `N`; and
its relative dimension `d` is `abelianDim E D.Index`. -/
lemma Variety.exists_uniformisation_pullback_of_isSeparatingFamily {E : Type} [Field E] [CMBase E]
    {D : PEL E} {S : Scheme} {η : Spec (CommRingCat.of ℂ) ⟶ S} {g : GL D.Index (𝔸f E)}
    {ℓ : Matrix D.Index D.Index ℂ} (x : ThetaTorus D g ℓ V)
    {A : Over S} [IsAbelianScheme A] [ModuleObj (𝓞 E) A] {N : LineBundle A.left D.dualTorsion}
    (hN : N.IsProjEmbedding A.hom) (h_par : N.picClass.ParallelogramLaw) {e : V →+ (Over.mk η ⟶ A)}
    (he_coords : ∀ z : V, N.IsHomogeneousCoords (e z).left fun k : D.dualTorsion ↦ x.thetaCoord k z)
    (he_fibre : IsSeparatingFamily fun z : V ↦ (lift (e z) (𝟙 (Over.mk η))).left)
    (he_lattice : ∀ l : V, l ∈ x.periodLattice → e l = 0)
    (d : ℕ) (h_smooth : SmoothOfRelativeDimension d ((Over.pullback η).obj A).hom) :
    ∃ u : Uniformisation ((Over.pullback η).obj A) V,
      HasThetaCoords u.lattice (atGeneric u.expMap) (N.pull ((mapPullbackAdj η).counit.app A).left)
        x.automorphyForm x.multiplier (flip x.thetaCoord) ∧
      u.expMap = .comp (fibrePointMap (E := E) A η) e ∧ u.lattice = x.periodLattice ∧
      d = abelianDim E D.Index := by
  have h_fibre := isGroupBaseChange_counit (O := 𝓞 E) (A := A) η
  refine x.exists_uniformisation_of_isSeparatingFamily d h_smooth
    (hN.of_isPullback h_fibre.isPullback) ?_ _ ?_
    ?_ ?_
  · -- the pull-back of `N` to the fibre satisfies the parallelogram law
    simp [Pic.ParallelogramLaw, ↓h_fibre.atPoint_picClass_pull, h_par _]
  · -- the points of `e` separate the fibre
    simpa [fibrePointMap_left] using he_fibre
  · -- the theta functions of `x` are homogeneous coordinates along `e`
    simp [fibrePointMap_left, he_coords, IsHomogeneousCoords.pull_iff]
  · -- `e` kills the period lattice
    simp +contextual [he_lattice]

end LevelCoordinates

open AutomorphicForm.Variety ClassField.Variety FormalSeries.Variety MatrixAlgebra.Variety NumberFields.Variety PadicHodge.Variety UnitaryGroups.Variety in
omit [IsLocallyNoetherian S] in
/-- The signature condition for `A`: at every point `s` of `S` with values in a local ring there are
coordinates of `A` at `0` in which `𝓞 E` acts on the Lie algebra by matrices `m` with the signature
given by `β` and `b` (`HasSignature`). `Φ v₀` is the embedding of `E` into `ℂ` at the base place
`v₀`. -/
lemma Variety.exists_isLieChart_hasSignature (j : ι → κ) (hη : IsDenseFamily fun i : ι ↦ η (j i))
    {E : Type} [Field E] [CMBase E] {D : PEL E} {R : CommRingCat} {π : S ⟶ Spec R} {φ : 𝓞 E →+* R}
    (hη_base : ∀ (i : κ) (d : 𝓞 E), (preimage (η i ≫ π ≫ specMap φ)).hom d = Φ v₀ d.val)
    {g : κ → GL D.Index (𝔸f E)} {ℓ : κ → Matrix D.Index D.Index ℂ}
    {x : ∀ k : κ, ThetaTorus D (g k) (ℓ k) V} (hβ : IsUnit (φ (star D.β - D.β)))
    {A : Over S} [AddObj A] [ModuleObj (𝓞 E) A]
    (h_dim : SmoothOfRelativeDimension (abelianDim E D.Index) A.hom)
    {e : ∀ i : κ, V →+ (Over.mk (η i) ⟶ A)}
    (he_smul : ∀ (d : 𝓞 E) (i : κ) (z : V), d • e i z = e i ((x i).intAction d z))
    {u : ∀ i : κ, Uniformisation ((Over.pullback (η i)).obj A) V}
    (hu_e : ∀ i : κ, (u i).expMap = .comp (fibrePointMap (E := E) A (η i)) (e i))
    (b : ℤ) {B : CommRingCat} (s : Spec B ⟶ S) [IsLocalRing B] :
    ∃ (U : A.left.Opens) (z : Fin (abelianDim E D.Index) → Γ(A.left, U))
      (m : 𝓞 E → Matrix (Fin (abelianDim E D.Index)) (Fin (abelianDim E D.Index)) B),
      IsLieChart A (ι := Fin (abelianDim E D.Index)) s U z m ∧
      HasSignature (preimage (s ≫ π ≫ specMap φ)).hom (star D.β - b) (D.β - b) m := by
  -- Work over the stalk at the closed point of `s`; there `HasSignature` is checked at the dense
  -- points `η (j i)`, where it becomes a statement on the action on `V` (`hasSignature_iff`).
  rw [← Spec_stalkClosedPointTo_fromSpecStalk s]
  simp only [assoc, preimage_comp, preimage_map, CommRingCat.hom_comp]
  obtain ⟨U, z, m, h_jac⟩ :=
    exists_isLieChart (O := 𝓞 E) h_dim (S.fromSpecStalk (s (closedPoint _)))
  refine ⟨U, z, _, h_jac rfl, .of_points (stalk_eq_zero_of_dense hη) ?_ _ (.map _ ?_)⟩
  · rintro ⟨i, ψ, hψ⟩
    exact ((u _).hasSignature_iff (F := (x (j i)).intAction) (by simp [hu_e, ← he_smul])
      (h_jac hψ) (isGroupBaseChange_counit (O := 𝓞 E) (A := A) (η (j i)))
      (Existence.Variety.finrank_eq_abelianDim (x (j i)).realEquiv)).2
      ((x (j i)).exists_eigenline b fun d ↦ by simpa [← hψ] using hη_base (j i) d)
  · simpa [← assoc] using hβ.map (preimage (S.fromSpecStalk (s (closedPoint _)) ≫ π)).hom

open AutomorphicForm.Variety ClassField.Variety FormalSeries.Variety MatrixAlgebra.Variety NumberFields.Variety PadicHodge.Variety UnitaryGroups.Variety in
unseal ThetaObject.groupScheme ThetaObject.toFamily in
/-- A theta family from dense complex points: if `S` is embedded by the linear systems `c ω` whose
coordinates at the complex points `η i` are the theta functions of the theta tori `x i`, then `S`
is, under the further hypotheses of the statement, the base of a theta family whose object at each
`η i` is modelled on `x i`. Here `S` is reduced and locally noetherian, `V` is a finite-dimensional
complex space, and `Φ v₀` is the embedding of `E` into `ℂ` at the base place `v₀`. -/
theorem Variety.exists_thetaFamily_of_points (j : ι → κ) (hη : IsDenseFamily fun i : ι ↦ η (j i))
    {E : Type} [Field E] [CMBase E] {D : PEL E} {R : CommRingCat} {π : S ⟶ Spec R}
    {φ : 𝓞 E →+* R} (hφ : Mono (specMap φ))
    (hη_base : ∀ (i : κ) (d : 𝓞 E), (preimage (η i ≫ π ≫ specMap φ)).hom d = Φ v₀ d.val)
    {g : κ → GL D.Index (𝔸f E)} {ℓ : κ → Matrix D.Index D.Index ℂ}
    {c : D.levelTorsion → LineBundle S D.dualTorsion} {x : ∀ k : κ, ThetaTorus D (g k) (ℓ k) V}
    (hc : ∀ ω : D.levelTorsion, (c ω).IsLinearSystem) [Fintype D.levelTorsion]
    (hπ : (LineBundle.pi c).IsProjEmbedding π)
    (hx : ∀ (i : κ) (ω : D.levelTorsion),
      (c ω).IsHomogeneousCoords (η i) fun k : D.dualTorsion ↦
        (x i).thetaCoord k ((x i).torsionLift ω))
    (hβ : IsUnit (φ (star D.β - D.β))) (hT : IsUnit (Nat.card D.dualTorsion : R))
    (h_closed : AllSpecializeTo S fun {k : Type} [Field k] (t : Spec (CommRingCat.of k) ⟶ S) ↦
      ∃ Z : Set (D.dualTorsion → k), IsCutOutAt D.paddedNorm D.exponentBound
        (thetaRanks D.dualTorsion D.paddedNorm) c t Z)
    (h_index : ∀ (t : S) (s : D.dualTorsion), ∃ a : D.dualTorsion,
      IsNonvanishingIndex c t a ∧ IsNonvanishingIndex c t (-a) ∧ IsNonvanishingIndex c t (s - a)) :
    ∃ X : ThetaFamily D S (π ≫ specMap φ), ∀ i : κ, X.IsModelledOn (η i) (x i) := by
  -- `A` is the closure of the theta points over `S`. Riemann's relation extends the maps
  -- `(z, y) ↦ a z + b y` from the theta points to `A ⊗ A`; this makes `A` an abelian scheme with
  -- an action of `𝓞 E` and gives the class identities. The other fields of `ThetaFamily` are
  -- mostly identities of regular functions, checked at the dense complex points.
  obtain ⟨A, N, e, h_closure⟩ : ∃ (A : Over S) (N : LineBundle A.left D.dualTorsion)
      (e : ∀ i, V → (Over.mk (η i) ⟶ A)), IsFlatClosure (fun i z k ↦ (x i).thetaCoord k z) N e :=
    exists_isFlatClosure j hη hc (Nat.le_of_lt D.three_le_paddedNorm) D.isCutDegree
      (fun i ↦ (x i).thetaCoord_vector_ne_zero)
      (fun i ↦ (x i).isCutOutAt_range_thetaCoord (hx i)) h_closed
  obtain ⟨hN, h_flat, he_coords, he_fibre, h_reduced, he_sep⟩ := h_closure
  replace he_fibre (i : κ) :
      IsSeparatingFamily fun z : V ↦ (lift (e i z) (𝟙 (Over.mk (η i)))).left := he_fibre i
  have h_proper : IsProper A.hom := hN.isProper
  have hη_sep : IsSeparatingFamily fun i : κ ↦ (toUnit (Over.mk (η i))).left :=
    ⟨(inferInstance : IsReduced S), hη.of_comp⟩
  have he_pairs :
      IsSeparatingFamily fun s : (κ × V) × V ↦ (lift (e s.1.1 s.2) (e s.1.1 s.1.2)).left :=
    he_sep.prod (y := fun s : κ × V ↦ e s.1 s.2) (e := fun s ↦ e s.1) hη he_sep.1
      fun s ↦ (he_fibre s.1).right
  -- The linear systems `c l` are the coordinates of sections `σ l` of `A`.
  have h_section (l : D.levelTorsion) : ∃ σ : 𝟙_ (Over S) ⟶ A,
      (∀ i : κ, toUnit (Over.mk (η i)) ≫ σ = e i ((x i).torsionLift l)) ∧ N.pull σ.left = c l :=
    hη_sep.exists_map_of_coords (hc l) hN (fun i ↦ hx i l) fun i ↦ he_coords i _
  choose σ hσ hσ_pull using h_section
  -- The group law and the action of `𝓞 E`; from here on the `e i` are homomorphisms.
  have h_zero (i : κ) : toUnit (Over.mk (η i)) ≫ σ 0 = e i 0 := by simp [hσ]
  obtain ⟨⟨add, h_add⟩, h_act⟩ :=
    exists_add_and_intAction hc hx h_index π hT hN he_coords he_pairs h_zero
  choose f hf using h_act
  obtain ⟨_, _, e, rfl, he_smul⟩ :=
    exists_isAbelianScheme j hη he_fibre he_sep h_reduced hf add (σ 0) h_add h_zero
  -- The `rfl` above replaced `e` by a family of additive maps; put the facts back in plain form.
  beta_reduce at he_coords he_fibre he_sep he_pairs hσ he_smul
  have h_class : D.HasClassLaws N.picClass :=
    hasClassLaws_picClass hc hx h_index π hT hN he_coords he_pairs he_smul
  have he_lattice (i : κ) (l : V) (hl : l ∈ (x i).periodLattice) : e i l = 0 :=
    (x i).map_eq_zero_of_mem_periodLattice hN (he_coords i) hl
  -- `σ` is linear: the lifts `(x i).torsionLift l` are linear in `l` modulo the lattice.
  obtain ⟨ς, rfl⟩ := exists_linearMap_coe_eq_of_comp_eq_torsionLift hη_sep he_smul he_lattice hσ
  -- `e i` uniformises the fibre over `η i`, and this forces the dimension.
  have h_unif (i : κ) := exists_uniformisation_pullback_of_isSeparatingFamily (x i) hN h_class.1
    (he_coords i)
    (he_fibre i) (he_lattice i)
  have h_dim : SmoothOfRelativeDimension (abelianDim E D.Index) A.hom := by
    refine smoothOfRelativeDimension_of_fibres he_sep.2 fun s d h_smooth ↦ ?_
    obtain ⟨-, -, -, -, hd⟩ := h_unif s.1 d h_smooth
    exact hd
  -- The fibre over `η i` is the base change of `A` along `η i`, so it has the same dimension.
  choose u hu_theta hu_e hu_L _ using fun i : κ ↦
    h_unif i _ ((smoothOfRelativeDimension_isStableUnderBaseChange _).1
      (isGroupBaseChange_counit (O := 𝓞 E) (A := A) (η i)).isPullback h_dim)
  refine ⟨{ total := A, lineBundle := N, embeds := hN, levelPoints := ς, class_laws := h_class
            relative_dim := h_dim
            theta_law t T _ _ q hq :=
              exists_isThetaStructure hc hx h_index π hT hη_sep hN he_coords he_sep hσ t hq
            signature b _ s _ :=
              exists_isLieChart_hasSignature j hη hη_base hβ h_dim he_smul hu_e b s
            eq_of_level_coords_eq t t' h_base h_coord := ?ext }, fun i ↦ ?model⟩
  case ext =>
    -- The lists agree, so do the pull-backs of the product of the `c l`.
    have h_pi : pi (fun l : D.levelTorsion ↦ N.pull (t ≫ (ς l).left)) =
        pi (fun l : D.levelTorsion ↦ N.pull (t' ≫ (ς l).left)) := congrArg pi (funext h_coord)
    exact hπ.ext (by simpa [← hσ_pull, pull_pi] using h_pi) (hφ.right_cancellation _ _ h_base)
  case model =>
    refine ⟨⟨hη_base i, u i, _, _, hu_theta i, fun d w ↦ ?_, fun l ↦ ?_, hu_L i⟩, rfl⟩
    -- `using!`: the exponential map `u i` matches `fibrePointMap A (η i)` only up to unfolding.
    · simpa [hu_e, he_smul, intAction] using!
        (fibrePointMap (E := E) A (η i)).map_smul d (e i ((x i).realEquiv w))
    · simpa [hu_e] using! congr(fibrePointMap (E := E) A (η i) $(hσ l i))

end Existence
