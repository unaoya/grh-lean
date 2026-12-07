module

public import Foundations.LinearAlgebra.Base

/-!
# Line bundles as cocycles on a cover

Define functions on points, line bundles, sections and frames.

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

/-! ## Functions on points, line bundles as cocycles, sections and frames -/

section LineBundles

open CategoryTheory AlgebraicGeometry Spec RingHom

namespace Existence

variable {X Y Z : Scheme.{0}} {ι κ : Type}

/-! ### Functions on ring-valued points -/

/-- For a ring homomorphism `φ : R →+* B`, the induced morphism of schemes `Spec B ⟶ Spec R`. -/
abbrev specMap {R B : Type} [CommRing R] [CommRing B] (φ : R →+* B) :
    Spec (CommRingCat.of B) ⟶ Spec (CommRingCat.of R) :=
  Spec.map (CommRingCat.ofHom φ)

/-- The morphism `t : Y ⟶ X` lands in the open `U`, that is, `t ⁻¹ᵁ U` is all of `Y`. -/
def LandsIn (t : Y ⟶ X) (U : X.Opens) : Prop := ⊤ ≤ t ⁻¹ᵁ U

/-- Functions on ring-valued points of `X`: rules attaching an element of `A` to every point
`Spec A ⟶ X`, for every ring `A`, with no compatibility required. -/
abbrev PointFn (X : Scheme) : Type 1 := ∀ A : CommRingCat, (Spec.{0} A ⟶ X) → A

variable {t : Y ⟶ X} {U : X.Opens} (f : PointFn X)

@[simp]
lemma landsIn_inf {V : X.Opens} : LandsIn t (U ⊓ V) ↔ LandsIn t U ∧ LandsIn t V := by
  rw [LandsIn, Scheme.Hom.preimage_inf, le_inf_iff, LandsIn, LandsIn]

@[simp]
lemma landsIn_top : LandsIn t ⊤ := le_rfl

@[simp]
lemma landsIn_preimage {s : Z ⟶ Y} : LandsIn s (t ⁻¹ᵁ U) ↔ LandsIn (s ≫ t) U := .rfl

lemma LandsIn.comp (ht : LandsIn t U) (a : Z ⟶ Y) : LandsIn (Y := Z) (a ≫ t) U := by
  simpa [LandsIn] using a.preimage_mono ht

/-- The function `f` is regular on `U`: for points `t : Spec A ⟶ X` landing in `U`, its value
commutes with all ring maps `φ : A ⟶ B`. -/
def PointFn.IsRegularOn (U : X.Opens) : Prop :=
  ∀ ⦃A B : CommRingCat⦄ (φ : A ⟶ B) (t : Spec A ⟶ X), LandsIn t U → f B (Spec.map φ ≫ t) = φ (f A t)

/-- For a point `t : Spec A ⟶ X` landing in `U`, the ring map `Γ(X, U) ⟶ A` evaluating sections
at `t`. -/
def PointFn.evalSection {A : CommRingCat} (t : Spec A ⟶ X) (h : LandsIn t U) : Γ(X, U) ⟶ A :=
  t.appLE U ⊤ h ≫ (Scheme.ΓSpecIso A).hom

open scoped Classical in
/-- The function on points given by a section `s` over `U`: its value at `t` is the pull-back of
`s` along `t` if `t` lands in `U`, and `0` otherwise. -/
def PointFn.ofSection : Γ(X, U) →ₙ+* PointFn X where
  toFun s _ t := if h : LandsIn t U then evalSection t h s else 0
  map_mul' := by aesop
  map_zero' := by aesop
  map_add' := by aesop

variable (X ι) in
/-- A line bundle on X as an open cover U_i with transition functions g_ij regular on U_i ∩ U_j,
satisfying g_ii = 1 and g_ij g_jk = g_ik (`opens i` is U_i, `transition i j` is g_ij). -/
@[ext]
structure LineBundle where
  /-- The open sets on which the bundle is trivialised. -/
  opens : ι → X.Opens
  /-- The transition functions, as functions on ring-valued points of `X`. -/
  transition : ι → ι → PointFn X
  /-- The open sets cover `X`. -/
  cover : ⨆ i : ι, opens i = ⊤ := by simp [← iSup_inf_iSup, ← iInf_iSup_eq_of_finite,
    LineBundle.cover]
  /-- The transition function g_ij is regular on U_i ∩ U_j. -/
  regular (i j : ι) : (transition i j).IsRegularOn (opens i ⊓ opens j) := by
    simp_all [PointFn.IsRegularOn, LineBundle.regular _ _ _ _]
  /-- The function g_ii is 1 at the points of U_i. -/
  transition_self (i : ι) (A : CommRingCat) (t : Spec A ⟶ X) :
      LandsIn t (opens i) → transition i i A t = 1 := by
    simp +contextual [LineBundle.transition_self]
  /-- The cocycle condition g_ij g_jk = g_ik at the points of U_i ∩ U_j ∩ U_k. -/
  transition_trans (i j k : ι) (A : CommRingCat) (t : Spec A ⟶ X) :
      LandsIn t (opens i) → LandsIn t (opens j) → LandsIn t (opens k) →
      transition i j A t * transition j k A t = transition i k A t := by
    (try simp +contextual [LineBundle.transition_trans, ← Finset.prod_mul_distrib]) <;>
      grind [LineBundle.transition_trans]

variable (L : LineBundle X ι) (M : LineBundle X κ) (R : Type) [CommRing R] [X.Over (Spec ⟨R⟩)]
  (p : Y ⟶ X)

/-- For `p : Y ⟶ X` and a function `f` on ring-valued points of `X`, the function
`t ↦ f (t ≫ p)` on ring-valued points of `Y`. -/
@[simp]
def PointFn.pull (f : PointFn X) : PointFn Y :=
  fun (A : CommRingCat) (t : Spec A ⟶ Y) ↦ f A (t ≫ p)

/-- For a scheme `X` over `R`, a point `t : Spec A ⟶ X` makes `A` an `R`-algebra, and a scalar
`r : R` gives the function sending each such `t` to the image of `r` in `A`. -/
instance : Algebra R (PointFn X) :=
  toAlgebra (.pi fun _ ↦ .pi (· ≫ X ↘ Spec ⟨R⟩ |> preimage |>.hom))

namespace LineBundle

/-! ### Operations on line bundles -/

/-- The pull-back of the line bundle (U_i, g_ij) along p: Y → X, with cover p⁻¹U_i and
transition functions p*g_ij. -/
@[simps]
def pull : LineBundle Y ι where
  opens i := p ⁻¹ᵁ L.opens i
  transition i j := (L.transition i j).pull p
  cover := p.iSup_preimage_eq_top L.cover

/-- The trivial line bundle on X: the single open set X and the transition function 1. -/
@[simps]
def one {X : Scheme} : LineBundle X Unit where
  opens _ := ⊤
  transition _ _ := 1

/-- The dual line bundle: the same cover, with (i, j) transition function g_ji. -/
@[simps]
def inv : LineBundle X ι where
  opens := L.opens
  transition i j := L.transition j i

/-- The tensor product L ⊗ M: the cover by the intersections of an open of L with an open of M, with
products of transition functions. -/
@[simps]
def mul : LineBundle X (ι × κ) where
  opens i := L.opens i.1 ⊓ M.opens i.2
  transition i j := L.transition i.1 j.1 * M.transition i.2 j.2

/-! ### Sections -/

/-- The family (s_i) is a global section of L: each s_i is regular on U_i, and s_i = g_ij s_j at
points landing in U_i and U_j. -/
def IsSection (s : ι → PointFn X) : Prop :=
  (∀ i : ι, (s i).IsRegularOn (L.opens i)) ∧
  ∀ (i j : ι) (A : CommRingCat) (t : Spec A ⟶ X), LandsIn t (L.opens i) → LandsIn t (L.opens j) →
    s i A t = L.transition i j A t * s j A t

/-- The family s is a nowhere vanishing global section of L: a section with s_i a unit at every
point landing in U_i. -/
def IsFrame (s : ι → PointFn X) : Prop :=
  L.IsSection s ∧
  ∀ (i : ι) (A : CommRingCat) (t : Spec A ⟶ X), LandsIn t (L.opens i) → IsUnit (s i A t)

/-- The line bundles L and M are isomorphic: L ⊗ M⁻¹ has a nowhere vanishing global section. -/
def IsIsomorphic : Prop := ∃ u : ι × κ → PointFn X, (L.mul M.inv).IsFrame u

/-- The R-module of global sections of L, for a scheme X over R. Each s_i is normalised to be zero
at the points that do not land in U_i. -/
def H0 : Submodule R (ι → PointFn X) where
  carrier :=
    {s : ι → PointFn X |
      L.IsSection s ∧
      ∀ (i : ι) (A : CommRingCat) (t : Spec A ⟶ X), ¬LandsIn t (L.opens i) → s i A t = 0}
  add_mem' := by
    simp [IsSection, PointFn.IsRegularOn]
    grind
  zero_mem' := by simp [IsSection, PointFn.IsRegularOn]
  smul_mem' := by
    -- at a point `t` a scalar acts by multiplication with its image in the ring of `t`
    simp [IsSection, PointFn.IsRegularOn, HSMul.hSMul, SMul.smul]
    grind

end LineBundle

end Existence

end LineBundles

namespace Existence.Variety

open CategoryTheory AlgebraicGeometry LineBundle PointFn Spec

variable {R : Type} [CommRing R] {X : Over (Spec (CommRingCat.of R))} {ι : Type}
  {L : LineBundle X.left ι}

/-- Two sections of `L` are equal if they agree on each chart `L.opens i`. Only charts on which both
`i`-th components are regular need to be checked, and there they must agree at all points that land
in the chart. -/
lemma H0_ext {r s : L.H0 R}
    (h_agree : ∀ {i : ι}, (r.val i).IsRegularOn (L.opens i) → (s.val i).IsRegularOn (L.opens i) →
      ∀ (B : CommRingCat) (t : Spec B ⟶ X.left), LandsIn t (L.opens i) →
        r.val i B t = s.val i B t) :
    r = s := by
  obtain ⟨⟨hr_reg, -⟩, hr_zero⟩ := r.prop
  obtain ⟨⟨hs_reg, -⟩, hs_zero⟩ := s.prop
  ext i B t
  -- on `L.opens i` this is `h_agree`; off it the `i`-th components of both sections vanish
  by_cases ht : LandsIn t (L.opens i)
  · exact h_agree (hr_reg i) (hs_reg i) B t ht
  · rw [hr_zero i B t ht, hs_zero i B t ht]

end Existence.Variety

namespace Existence

open CategoryTheory AlgebraicGeometry TrivSqZeroExt CommRingCat Spec

variable {R M : Type} [CommRing R]
  [AddCommGroup M] [Module R M] [Module Rᵐᵒᵖ M] [IsCentralScalar R M]

variable (R M) in
/-- The morphism Spec R → Spec(R ⊕ M) induced by the projection of the trivial square-zero
extension R ⊕ M onto R. -/
abbrev Variety.sqZeroReduction :
    Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of (TrivSqZeroExt R M)) :=
  specMap (fstHom R R M).toRingHom

end Existence

end
