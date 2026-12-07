module

public import Foundations.LinearAlgebra.Base
public import GaloisRepresentations.Existence.General.Geometry.LineBundles
public import GaloisRepresentations.Existence.General.Geometry.PointFunctionDescent
public import GaloisRepresentations.Existence.General.Geometry.LineBundleFrameDescent

/-!
# The Picard group and pullback

Form the group of line bundles up to isomorphism, with pullback and triviality over local rings.

## Relation to the literature

Source: known. These are standard facts on line bundles and faithfully flat descent, in the language of ring-valued points.
-/

open MatrixAlgebra

namespace Existence.LandsIn
end Existence.LandsIn
namespace Existence.LineBundle
end Existence.LineBundle
namespace Existence.LineBundle.IsIsomorphic
end Existence.LineBundle.IsIsomorphic
namespace Existence.PointFn
end Existence.PointFn

@[expose] public section

noncomputable section

namespace Existence

section PicardGroup

open CategoryTheory AlgebraicGeometry PointFn Ring LandsIn LineBundle

variable {X Y Z : Scheme} {ι κ : Type}
  {A : CommRingCat} {L : LineBundle X ι} {M : LineBundle X κ} {u s : ι → PointFn X}
  (K : LineBundle X ι) (p : Y ⟶ X) (q : Z ⟶ Y)

open Equiv IsIsomorphic Quotient

/-! ### The Picard group -/

/-- The Picard group of `X`: line bundles given by a cover and a cocycle, modulo isomorphism. The
group law is written additively. -/
def Pic (X : Scheme) : Type 1 :=
  Quotient (α := Σ ι : Type, LineBundle X ι)
    { r := fun L M ↦ L.2.IsIsomorphic M.2
      iseqv :=
        { refl := fun L ↦ IsIsomorphic.refl L.2
          symm := IsIsomorphic.symm
          trans := IsIsomorphic.trans } }

/-- The class of the line bundle K in the Picard group of X. -/
def LineBundle.picClass : Pic X := ⟦⟨ι, K⟩⟧

/-- Two line bundles have the same class in the Picard group if and only if they are isomorphic. -/
lemma LineBundle.picClass_eq_iff : L.picClass = M.picClass ↔ L.IsIsomorphic M := eq

/-- Let `e : κ → ι` send each open of `M` into an open of `L`, that is, `M.opens a ≤ L.opens (e a)`.
Suppose that at every point in `M.opens a` the transition functions agree:
`M.transition a b = L.transition (e a) (e b)`. Then `L` and `M` have the same class in the Picard
group. -/
lemma LineBundle.picClass_eq_of_le (e : κ → ι) (h_le : ∀ a : κ, M.opens a ≤ L.opens (e a))
    (h_transition : ∀ (a b : κ) (A : CommRingCat) (t : Spec A ⟶ X), LandsIn t (M.opens a) →
      M.transition a b A t = L.transition (e a) (e b) A t) :
    L.picClass = M.picClass := by
  -- a frame of `L ⊗ L⁻¹`, read at the indices `(i, e a)`, is a frame of `L ⊗ M⁻¹`
  obtain ⟨u, hu⟩ : ∃ u : ι × ι → PointFn X, (L.mul L.inv).IsFrame u := IsIsomorphic.refl L
  have h_frame : (L.mul M.inv).IsFrame (u ∘ Prod.map id e) := by
    refine hu.comp_of_le (Prod.map id e) (fun i ↦ inf_le_inf le_rfl (h_le i.2)) ?_
    rintro ⟨i, a⟩ ⟨j, b⟩ A t - hj
    simp [h_transition b a A t (landsIn_inf.1 hj).2]
  exact picClass_eq_iff.2 ⟨_, h_frame⟩

/-- The tensor product of line bundles is associative up to isomorphism. -/
lemma LineBundle.picClass_mul_assoc {μ : Type} (N : LineBundle X μ) :
    ((L.mul M).mul N).picClass = (L.mul (M.mul N)).picClass :=
  picClass_eq_of_le (fun a ↦ ((a.1, a.2.1), a.2.2)) (by simp [inf_assoc]) (by simp [mul_assoc])

/-- The tensor product of line bundles is commutative up to isomorphism. -/
lemma LineBundle.picClass_mul_comm : (L.mul M).picClass = (M.mul L).picClass :=
  picClass_eq_of_le (fun a ↦ (a.2, a.1)) (by simp) (by simp [mul_comm])

/-- The trivial line bundle is neutral for the tensor product up to isomorphism. -/
lemma LineBundle.picClass_mul_one : (L.mul one).picClass = L.picClass :=
  picClass_eq_of_le (fun a ↦ (a, ())) (by simp) (by simp)

/-- The tensor product of a line bundle with its dual is isomorphic to the trivial bundle. -/
lemma LineBundle.picClass_mul_inv :
    (L.mul L.inv).picClass = (one : LineBundle X Unit).picClass := by
  -- a frame of `L ⊗ L⁻¹` is also a frame of `(L ⊗ L⁻¹) ⊗ one⁻¹`
  obtain ⟨u, hu⟩ : ∃ u : ι × ι → PointFn X, (L.mul L.inv).IsFrame u := IsIsomorphic.refl L
  exact picClass_eq_iff.2 ⟨u ∘ Prod.fst, hu.comp_of_le _ (fun _ ↦ inf_le_left) (by simp)⟩

/-- The sum in the Picard group is the tensor product of line bundles. -/
instance : Add (Pic X) where
  add := Quotient.map₂ (fun L M ↦ ⟨L.fst × M.fst, L.snd.mul M.snd⟩)
    fun _ _ hL _ _ hM ↦ IsIsomorphic.mul hL hM

/-- The negative in the Picard group is the dual line bundle. -/
instance : Neg (Pic X) where
  neg := Quotient.map (fun L ↦ ⟨L.fst, L.snd.inv⟩) fun _ _ ⟨_, hu⟩ ↦ ⟨_, hu.inv⟩

/-- Zero in the Picard group is the class of the trivial line bundle. -/
instance : Zero (Pic X) where
  zero := one.picClass

instance : AddCommGroup (Pic X) where
  toAddGroup := AddGroup.ofRightAxioms
    (fun a b c ↦ Quotient.inductionOn₃ a b c fun _ _ N ↦ picClass_mul_assoc N.2)
    (Quotient.ind fun _ ↦ picClass_mul_one) (Quotient.ind fun _ ↦ picClass_mul_inv)
  add_comm a b := Quotient.inductionOn₂ a b fun _ _ ↦ picClass_mul_comm

@[simp]
lemma LineBundle.picClass_mul : (L.mul M).picClass = L.picClass + M.picClass := rfl

lemma LineBundle.picClass_one : (one : LineBundle X Unit).picClass = 0 := rfl

lemma Pic.exists_picClass_eq (c : Pic X) : ∃ (ι : Type) (L : LineBundle X ι), L.picClass = c := by
  obtain ⟨ι, L⟩ := c
  exact ⟨ι, L, rfl⟩

/-- A line bundle with zero class in the Picard group has a nowhere vanishing section. -/
lemma LineBundle.exists_isFrame_of_picClass_eq_zero (h_zero : L.picClass = 0) :
    ∃ s : ι → PointFn X, L.IsFrame s :=
  (picClass_eq_iff.1 (h_zero.trans picClass_one.symm)).exists_isFrame
    ⟨1, by simp [IsFrame, IsSection, IsRegularOn]⟩

namespace Pic

/-- For p: Y → X, the homomorphism Pic X → Pic Y sending the class of a line bundle to the class
of its pull-back. -/
def pull : Pic X →+ Pic Y :=
  AddMonoidHom.mk' (Quotient.map (fun L ↦ ⟨L.fst, L.2.pull p⟩) fun _ _ ⟨_, h⟩ ↦ ⟨_, h.pull p⟩) <| by
    rintro ⟨L⟩ ⟨M⟩
    rfl

@[simp]
lemma pull_picClass : pull p K.picClass = (K.pull p).picClass := rfl

/-- Pull-back along `q ≫ p` is pull-back along `p` followed by pull-back along `q`. -/
lemma pull_comp (c : Pic X) : pull (q ≫ p) c = pull q (pull p c) := by
  obtain ⟨L⟩ := c
  rfl

@[simp]
lemma pull_id (c : Pic X) : pull (𝟙 X) c = c := by
  obtain ⟨L⟩ := c
  rfl

/-- The Picard group of the spectrum of a local ring `A` is trivial. -/
lemma eq_zero_of_isLocalRing (c : Pic (Spec A)) [IsLocalRing A] : c = 0 := by
  obtain ⟨ι, L, rfl⟩ := c.exists_picClass_eq
  -- As `A` is local, some member `L.opens i` of the cover is the whole of `Spec A`. So the trivial
  -- bundle is `L` restricted to the single chart `i`, where the transition function is 1.
  obtain ⟨i, hi⟩ := L.exists_landsIn (𝟙 (Spec A))
  have h_top : ⊤ ≤ L.opens i := by simpa [LandsIn] using hi
  rw [← picClass_one]
  exact picClass_eq_of_le (fun _ ↦ i) (fun _ ↦ h_top)
    fun _ _ B t _ ↦ (L.transition_self i B t (landsIn_top.mono h_top)).symm

end Pic

end PicardGroup

end Existence

end
