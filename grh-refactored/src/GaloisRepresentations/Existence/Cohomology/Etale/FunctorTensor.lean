module

public import GaloisRepresentations.Existence.Cohomology.Etale.BijectiveComparisons
public import GaloisRepresentations.Existence.Cohomology.Etale.AdditiveYoneda
public import GaloisRepresentations.Existence.Cohomology.Etale.CohomologyAsExt

/-!
# Tensor products of abelian-group-valued functors

The pointwise tensor product is additive and exact for flat values. This file also
records the additive group structure used for degreewise Ext groups.
-/

open Existence FormalSeries MatrixAlgebra

@[expose] public section

noncomputable section

namespace Existence.Variety
open FormalSeries.Variety

open CategoryTheory Abelian Ext TensorProduct Functor DirectSum Function H LongExactSeq

variable {C C' : Type 1} [Category C] [Category C'] {N F G G' : AbFunctor C} {a : ℕ}

/-! ### The pointwise tensor product and flat functors -/

@[ext high]
lemma addCommGrp_tensor_hom_ext {A B X : Ab} {f g : .of (A ⊗[ℤ] B) ⟶ X}
    (h : ∀ (a : A) (b : B), f (a ⊗ₜ b) = g (a ⊗ₜ b)) :
    f = g :=
  AddCommGrpCat.hom_ext (AddMonoidHom.toIntLinearMap_injective (ext' h))

/-- For homomorphisms f: A → A' and g: B → B' of abelian groups, the homomorphism f ⊗ g: A ⊗ B →
A' ⊗ B' of tensor products over ℤ. -/
abbrev abTensorMap {A B A' B' : Ab} (f : A ⟶ A') (g : B ⟶ B') :
    AddCommGrpCat.of (A ⊗[ℤ] B) ⟶ AddCommGrpCat.of (A' ⊗[ℤ] B') :=
  AddCommGrpCat.ofHom (TensorProduct.map f.hom.toIntLinearMap g.hom.toIntLinearMap).toAddMonoidHom

/-- The pointwise tensor product over ℤ of two functors from C to abelian groups, as a
bifunctor. -/
def abTensor : AbFunctor C ⥤ AbFunctor C ⥤ AbFunctor C :=
  curryObj
    { obj p :=
        { obj c := AddCommGrpCat.of (p.1.obj c ⊗[ℤ] p.2.obj c)
          map f := abTensorMap (p.1.map f) (p.2.map f) }
      map f := { app c := abTensorMap (f.1.app c) (f.2.app c) }
      map_id _ := by
        ext
        rfl
      map_comp _ _ := by
        ext
        rfl }

/-- Two maps out of a pointwise tensor product `F ⊗ G` are equal if at each object `c` they agree
on the pure tensors `a ⊗ b`. -/
lemma abTensor_hom_ext {f g : abTensor F G ⟶ G'}
    (h_tmul : ∀ (c : C) (a : F.obj c) (b : G.obj c), f c (a ⊗ₜ b) = g c (a ⊗ₜ b)) : f = g :=
  NatTrans.ext (funext fun c ↦ addCommGrp_tensor_hom_ext (h_tmul c))

/-- Every value F(c) of the functor F from C to abelian groups is a flat ℤ-module. -/
class HasFlatValues (F : AbFunctor C) where
  /-- Each value of `F` is a flat `ℤ`-module. -/
  flat (c : C) : Module.Flat ℤ (F.obj c)

instance (φ : C' ⥤ C) [HasFlatValues F] : HasFlatValues (C := C') (φ ⋙ F) :=
  ⟨fun c ↦ HasFlatValues.flat (φ.obj c)⟩

instance : (abTensor F).Additive := ⟨abTensor_hom_ext fun _ _ _ ↦ tmul_add ..⟩

instance : (abTensor.flip F).Additive := ⟨abTensor_hom_ext fun _ _ _ ↦ add_tmul ..⟩

instance [HasFlatValues F] : IsExactFunctor (abTensor F) := by
  -- Exactness is tested object by object, where it is the flatness of `F.obj c`.
  have h_exact (S : ShortComplex (AbFunctor C)) (hS : S.Exact) : (S.map (abTensor F)).Exact :=
    (exact_of_app fun c ↦ (HasFlatValues.flat c).lTensor_exact _
      (exact_of_shortComplex_exact (hS.map ((evaluation ..).obj c)))).2
  obtain ⟨_, _⟩ := ((abTensor F).exact_tfae.out 2 4 :).mp h_exact
  exact ⟨⟩

instance [HasFlatValues F] : IsExactFunctor (abTensor.flip F) := by
  -- The same argument, with the flat factor on the right.
  have h_exact (S : ShortComplex (AbFunctor C)) (hS : S.Exact) : (S.map (abTensor.flip F)).Exact :=
    (exact_of_app fun c ↦ (HasFlatValues.flat c).rTensor_exact _
      (exact_of_shortComplex_exact (hS.map ((evaluation ..).obj c)))).2
  obtain ⟨_, _⟩ := ((abTensor.flip F).exact_tfae.out 2 4 :).mp h_exact
  exact ⟨⟩

/-! ### Total cohomology and the Yoneda product -/

/-- The sum `x + y` of two classes in `Ext^a(N, F)`, as a named constant for
`Existence.Variety.addCommGroupH`. -/
@[reducible]
def H.add (x y : H N F a) : H N F a := x + y

/-- The abelian group structure of `Ext^a(N, F)`, equal to Mathlib's by definition. The addition is
written through `Existence.Variety.H.add` for elaboration only: without the named constant,
definitional equality checks on sums of classes time out in later files. -/
instance addCommGroupH : AddCommGroup (H N F a) := { Ext.instAddCommGroup with add := .add }

end Existence.Variety

end
