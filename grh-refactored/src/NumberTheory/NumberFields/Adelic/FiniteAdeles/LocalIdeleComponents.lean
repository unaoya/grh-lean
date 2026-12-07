module

public import NumberTheory.NumberFields.Adelic.FiniteAdeles.FiniteAdeleIdempotents
public import NumberTheory.NumberFields.Adelic.FiniteAdeles.IdeleMaps

/-!
# Local components of ideles

Embed a unit of a local field as an idele supported at its place, and describe the subgroup of
finite ideles that are units away from a specified set of places.
-/

open Analysis MatrixAlgebra NumberFields

@[expose] public section

noncomputable section

open IsDedekindDomain Set Units FiniteAdeleRing

namespace NumberFields

variable {K : Type*} [Field K] [NumberField K]
  (S : Set (FinPlace K)) (v : FinPlace K)

/-- For a finite place v, the homomorphism from K_v^× to the units of `NumberFields.𝔸 K` placing the element
at v and 1 at all other places, finite and infinite. -/
def locFullIdele : (LocField v)ˣ →* (𝔸 K)ˣ := finIdeleIncl.comp (unitsMapNonUnital (singleAdele v))

/-- The group of finite ideles of K whose components at all places outside S are units. -/
def idelesUnitOff : Subgroup (𝔸f K)ˣ := ⨅ v ∉ S, ((map Valued.v.toMonoidHom).comp (ideleAt v)).ker

@[simp]
lemma locIdele_apply_self (x : (LocField v)ˣ) : (locIdele v x).val v = x := by simp [locIdele]

variable {v} {w : FinPlace K}

@[simp]
lemma locIdele_apply_of_ne (h_ne : w ≠ v) (x : (LocField v)ˣ) : (locIdele v x).val w = 1 := by
  simp_all [locIdele]

end NumberFields

end
