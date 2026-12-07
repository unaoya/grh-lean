module

public import Representations.UnitaryGroups.Adelic.Unitary.Defs
public import GaloisRepresentations.Existence.Cohomology.Etale.RelativeChains
public import GaloisRepresentations.Existence.Cohomology.Hodge.LerayHirsch
public import GaloisRepresentations.Existence.PadicComparison.Descent.CohomologyBaseChange
public import GaloisRepresentations.Existence.PadicComparison.HodgeTate.ExtCocycles
public import GaloisRepresentations.Existence.Cohomology.Etale.AdditiveYoneda
public import GaloisRepresentations.Existence.Cohomology.Etale.CohomologyAsExt
public import GaloisRepresentations.Existence.Cohomology.Etale.CohomologyFunctoriality
public import GaloisRepresentations.Existence.Cohomology.Etale.TestCohomology

/-!
# Tensoring degree-two Ext classes

Tensor an Ext class between flat functors with any functor.

## Relation to the literature

Source: variant of known. J. S. Milne, *Étale Cohomology*, Chapter VI. The construction uses Ext on test rings with support cut out by families of ideals.
-/

open Analysis ClassField Existence FormalSeries MatrixAlgebra NumberFields PadicHodge UnitaryGroups

@[expose] public section

noncomputable section

namespace Existence.Variety
open FormalSeries.Variety MatrixAlgebra.Variety NumberFields.Variety PadicHodge.Variety

/-!
## Tensoring a degree 2 class between flat functors with every functor

A class `ξ` in `Ext² (N, K)` between functors with flat values is written as a product of two
extension classes of short exact sequences that stay exact after tensoring, and a map.

Conventions: `Existence.Variety.AbFunctor` is the category of covariant functors to abelian groups,
`Existence.Variety.H` is `Ext` in it, `Existence.Variety.TotalH` the sum over all degrees with the Yoneda
product `Existence.Variety.TotalH.comp`, and `Existence.Variety.abTensor` the pointwise tensor product.
-/

section TensoringClasses

open CategoryTheory Abelian TotalH AddCommGrpCat

variable {C : Type 1} [Category.{0} C] {N K : AbFunctor C}
set_option backward.isDefEq.respectTransparency false

/-- The constant functor on C with value the one-point set. -/
abbrev onePointFunctor (C : Type*) [Category C] : C ⥤ Type 1 := Functor.const C PUnit.{2}

/-- For `ρ : ℤ[pt] ⟶ K`, that is, a family of elements `ρ [pt]` of the values of `K` compatible
with the maps of `K`, the map `S ⟶ S ⊗ K`, `x ↦ x ⊗ ρ [pt]`, natural in `S`. -/
def tensorPoint (ρ : freeAb.obj (onePointFunctor C) ⟶ K) :
    𝟭 (AbFunctor C) ⟶ abTensor.flip.obj K where
  app S :=
    { app c :=
        ofHom ((TensorProduct.mk ℤ (S.obj c) (K.obj c)).flip
          (ρ.app c (FreeAbelianGroup.of ⟨⟩))).toAddMonoidHom
      naturality c c' f := by
        -- The elements `ρ.app c (.of ⟨⟩)` are compatible with the maps of `K`; so on `x` both
        -- sides are `S.map f x ⊗ K.map f (ρ [pt])`, by the definition of `abTensor`.
        rw [show ρ.app c' (.of ⟨⟩) = K.map f (ρ.app c (.of ⟨⟩)) from ρ.naturality_apply f (.of ⟨⟩)]
        rfl }

/-- A family of classes in `Ext² (S ⊗ φ^* N, S ⊗ φ^* K)`, one for every functor `φ : D ⥤ C` and
every functor `S` from `D` to abelian groups; `φ^* N` is `φ ⋙ N`. -/
abbrev TensorClassFamily (N K : AbFunctor C) : Type 2 :=
  ∀ (D : Type 1) [Category.{0} D] (φ : D ⥤ C) (S : AbFunctor D),
    H ((abTensor.flip.obj (φ ⋙ N)).obj S) ((abTensor.flip.obj (φ ⋙ K)).obj S) 2

/-- The family `h` extends `(φ, S) ↦ S ⊗ φ^* ξ` from flat `S` to all `S`, compatibly with classes
between the functors `S` and with restriction. The equations are in total cohomology. -/
structure IsTensorClass [HasFlatValues N] [HasFlatValues K] (ξ : H N K 2)
    (h : TensorClassFamily N K) : Prop where
  /-- For a class `y` from `S` to `S'`, `y ⊗ φ^* N` followed by `h D φ S'` is `h D φ S` followed
  by `y ⊗ φ^* K`. -/
  comm (D : Type 1) [Category.{0} D] (φ : D ⥤ C) (S S' : AbFunctor D) (y : TotalH S S') :
    comp (map (abTensor.flip.obj (φ ⋙ N)) y) (h D φ S').toTotalH =
      comp (h D φ S).toTotalH (map (abTensor.flip.obj (φ ⋙ K)) y)
  /-- For flat `S` the class is `ξ`, restricted along `φ` and tensored with `S`. -/
  eq_of_flat (D : Type 1) [Category.{0} D] (φ : D ⥤ C) (S : AbFunctor D) [HasFlatValues S] :
    (h D φ S).toTotalH = map (abTensor.obj S) (map (restrictAlong φ) ξ.toTotalH)
  /-- The classes are compatible with restriction along a further functor `ψ : E ⥤ D`. -/
  restrict (D : Type 1) [Category.{0} D] (φ : D ⥤ C) (S : AbFunctor D)
    (E : Type 1) [Category.{0} E] (ψ : E ⥤ D) :
    map (restrictAlong ψ) (h D φ S).toTotalH = (h E (ψ ⋙ φ) (ψ ⋙ S)).toTotalH

/-- Let `N` and `K` be functors with flat values and `ξ` a class in `Ext² (N, K)`. Then `ξ` can
be tensored with every functor, flat or not, compatibly: there is a family of classes in
`Ext² (S ⊗ φ^* N, S ⊗ φ^* K)`, for every functor `φ : D ⥤ C` and every `S` on `D`, that commutes
with classes between the `S`, is the restricted and tensored `ξ` for `S` with flat values, and is
compatible with restriction (`Existence.Variety.IsTensorClass`). -/
lemma exists_isTensorClass [HasFlatValues N] [HasFlatValues K] (ξ : H N K 2) :
    ∃ h : TensorClassFamily N K, IsTensorClass ξ h := by
  -- Cover N twice by sums of representables: ξ is the product of two extension classes and a map u.
  -- The two sequences stay exact after restricting and tensoring, which defines the new classes.
  -- `g M` is the cover of `M`; its extension class maps Extⁿ(ker, F) onto Extⁿ⁺¹(M, F) (`h_onto`).
  have h_cover : ∀ M : AbFunctor C, ∃ (ι : Type 1) (c : ι → C)
      (g : freeAb.obj (sigma fun i : ι ↦ reprBy (c i)) ⟶ M) (h_ses : (kerComplex g).ShortExact),
      ∀ (F : AbFunctor C) (n : ℕ),
        Function.Surjective ((LongExactSeq.contravariant h_ses F).δ n) :=
    fun M ↦ exists_acyclic_cover M
  choose ι c g h_exact h_onto using h_cover
  -- the values of the kernel of a cover are subgroups of free groups, so flat
  have h_flat_ker (M : AbFunctor C) : HasFlatValues (kerComplex (g M)).X₁ :=
    ⟨fun A ↦
      have := HasFlatValues.flat A (F := freeAb.obj (sigma fun i ↦ reprBy (c M i)))
      inferInstanceAs (Module.Flat ℤ ((g M).app A).hom.toIntLinearMap.ker)⟩
  let N₁ : AbFunctor C := (kerComplex (g N)).X₁
  -- ξ comes from degree 1 on the kernel N₁ and that from degree 0, so from a map u (`h_onto`)
  obtain ⟨u, rfl⟩ : ∃ u : (kerComplex (g N₁)).X₁ ⟶ K,
      (h_exact N).extClass.comp ((h_exact N₁).extClass.comp (.mk₀ u) rfl) rfl = ξ :=
    (h_onto N K 1).comp ((h_onto N₁ K 0).comp (Ext.mk₀_bijective _ K).surjective) ξ
  -- the cover of a flat M, restricted along φ, stays exact after tensoring with any functor
  have h_ses_tensor {D : Type 1} [Category.{0} D] (φ : D ⥤ C) (M : AbFunctor C) [HasFlatValues M]
      (S : AbFunctor D) :
      (ShortComplex.mk
        ((abTensor.flip.map (φ.whiskerLeft (kerComplex (g M)).f)).app S)
        ((abTensor.flip.map (φ.whiskerLeft (g M))).app S)
        (((kerComplex (g M)).map (restrictAlong φ)).map (abTensor.obj S)).zero).ShortExact :=
    abTensor_shortExact (G := φ ⋙ M) (G' := φ ⋙ (kerComplex (g M)).X₁)
      ((h_exact M).map_of_exact (restrictAlong φ)) S
  refine ⟨fun D _ φ S ↦ (h_ses_tensor φ N S).extClass.comp
      ((h_ses_tensor φ N₁ S).extClass.comp
        (.mk₀ ((abTensor.flip.map (φ.whiskerLeft u)).app S)) rfl) rfl,
    { comm := ?_, eq_of_flat := ?_, restrict := ?_ }⟩
  · intro D instD φ S S' y
    induction y using DirectSum.induction_on with
    | of a y =>
      -- y passes each extension class with the sign (-1) ^ a (`extClass_sign_comm`), and the two
      -- signs cancel; it passes the map induced by u by `naturality`
      -- (`map_of` and the `flip` simp lemmas are excluded)
      simp only [Nat.add_zero, ← comp_of,
        comp_assoc_of_eq (extClass_sign_comm (h_ses_tensor φ _) _), Int.reduceNeg, map_zsmul,
        AddMonoidHom.smul_apply, comp_assoc, naturality, smul_smul, ← mul_pow, mul_neg, mul_one,
        neg_neg, one_pow, one_smul, N₁]
    | zero => simp only [map_zero, AddMonoidHom.zero_apply]
    | add y y' hy hy' => simp only [map_add, AddMonoidHom.add_apply, hy, hy']
  · intro D instD φ S instS
    -- exact functors respect Yoneda products, extension classes and `mk₀`; then both sides are the
    -- same class, written with `abTensor.flip` or `abTensor`
    simp only [map_of, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_extClass,
      Ext.mapExactFunctor_mk₀]
    rfl
  · intro D instD φ S E instE ψ
    -- likewise
    simp only [map_of, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_extClass,
      Ext.mapExactFunctor_mk₀]
    rfl

end TensoringClasses

end Existence.Variety
end
