module

public import NumberTheory.NumberFields.Adelic.Hecke.Basic

/-!
# Support of products in a group algebra

A basis element indexed by `g` times one indexed by `h` is indexed by `g * h`.
`NumberFields.Variety.spanOn.mul` uses this rule to bound the support of a product in the spans
of two prescribed subsets of the group.
-/

open Analysis MatrixAlgebra NumberFields

@[expose] public section

open scoped Pointwise
open MonoidAlgebra Submodule

namespace NumberFields.Variety

variable {G k : Type*} [Group G] [CommRing k] {D D' D'' : Set G}
  {a b : k[G]}

/-- If `a` is supported on `D`, `b` on `D'`, and `D * D' ⊆ D''`, then `a * b` is supported on
`D''`. -/
lemma spanOn.mul (ha : a ∈ spanOn k D) (hb : b ∈ spanOn k D')
    (h_mul : ∀ g ∈ D, ∀ g' ∈ D', g * g' ∈ D'') :
    a * b ∈ spanOn k D'' := by
  have h_prod : a * b ∈ spanOn k D * spanOn k D' := mul_mem_mul ha hb
  rw [spanOn, spanOn, span_mul_span] at h_prod
  -- `[g] [g'] = [g g']`, and `g g' ∈ D''`
  refine span_mono (Set.mul_subset_iff.mpr ?_) h_prod
  rintro _ ⟨g, hg, rfl⟩ _ ⟨g', hg', rfl⟩
  exact ⟨g * g', h_mul g hg g' hg', map_mul (of k G) g g'⟩

end NumberFields.Variety
