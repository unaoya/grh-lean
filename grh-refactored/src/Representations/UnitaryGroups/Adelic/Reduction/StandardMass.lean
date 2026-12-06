module

public import Representations.UnitaryGroups.Adelic.Reduction.DefiniteClassSums

/-! # The mass for an arbitrary basis of the standard definite unitary space -/

open MatrixAlgebra NumberFields UnitaryGroups

@[expose] public section

namespace PoincareMap

open Matrix MatrixAlgebra.U Fintype Function

variable {E : Type*} [Field E] [CMType E] {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- An element `g` of the finite adelic unitary group lies in `stdRatPoints`, the image of the
unitary group over `E`, if and only if all its matrix entries come from `E`. -/
lemma mem_stdRatPoints_iff {g : Gf E κ} :
    g ∈ (stdRatPoints : Subgroup (Gf E κ)) ↔
      ∀ i j : κ, g.val i j ∈ (algebraMap E (𝔸f E)).range := by
  refine ⟨?_, fun h_entries ↦ ?_⟩
  · rintro ⟨γ, rfl⟩ i j
    simp [stdSpace_embFin]
  · -- The matrix `M` of rational preimages of the entries is unitary, as its image `g` is.
    choose M hM using h_entries
    obtain ⟨γ, -, hγ⟩ := mem_range_map (J := 1) (g := g) (by simp)
      (algebraMap E (𝔸f E)).injective isUnit_one (by simp) (M := .of M) (ext hM)
    exact ⟨γ, (Subtype.ext (stdSpace_embFin γ)).trans hγ⟩

variable (E κ)

open Pointwise in
/-- For a finite type `κ`, the class sum of `1` over the rational points of the standard definite
space of basis `κ` and the stabiliser `stdLevel E κ` of its standard lattice is the mass in rank
`card κ`, the class sum of `1` for the basis `Fin (card κ)`. -/
lemma classSum_stdRatPoints_eq_mass :
    classSum stdRatPoints (stdLevel E κ) (1 : Gf E κ → ℝ) = mass E (card κ) := by
  -- Renumbering the basis is an isomorphism that matches both pairs of subgroups. We apply the
  -- orbit count to the action on a single point.
  let ι : Gf E (Fin (card κ)) ≃* Gf E κ :=
    reindex (equivFin κ).symm (submatrix_one_equiv (equivFin κ))
  have ι_apply (g : Gf E (Fin (card κ))) (i j : κ) :
      (ι g).val i j = g.val (equivFin κ i) (equivFin κ j) := rfl
  have h_rat : stdRatPoints = stdRatPoints.comap ι.toMonoidHom := Subgroup.ext fun g ↦ by
    rw [Subgroup.mem_comap, mem_stdRatPoints_iff, mem_stdRatPoints_iff]
    simp [ι_apply, reindex_equiv (equivFin κ)]
  have h_int : stdLevel E (Fin (card κ)) = (stdLevel E κ).comap ι.toMonoidHom := by
    simp [SetLike.ext_iff, mem_stdLevel, ι_apply, reindex_equiv (equivFin κ)]
  have h_stab : MulAction.stabilizer (Gf E κ) () = ι.toMonoidHom.range := by simp [SetLike.ext_iff]
  -- Both orbits of the point are the whole one-point set.
  have h_count : (1 : Gf E κ → ℝ) = fun g : Gf E κ ↦
      ((MulAction.orbit (stdRatPoints : Subgroup (Gf E κ)) () ∩
        g • MulAction.orbit (stdLevel E κ) ()).ncard : ℝ) := by
    simp [funext_iff, MulAction.orbit, Set.range_const]
  rw [mass, h_count]
  exact classSum_card_orbit _ _ () ι.toMonoidHom ι.injective h_stab h_rat h_int

end PoincareMap
