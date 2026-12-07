module

public import GaloisRepresentations.Existence.Cohomology.ProperBaseChange.PlaceSpace
public import GaloisRepresentations.Existence.Cohomology.Etale.EllAdicCohomology
public import GaloisRepresentations.Existence.Cohomology.Etale.RelativeChains
public import GaloisRepresentations.Existence.General.Geometry.GeometricPoints
public import GaloisRepresentations.Existence.General.Geometry.PointsOfProperSchemes
public import GaloisRepresentations.Existence.Cohomology.Etale.CohomologyAsExt
public import GaloisRepresentations.Existence.Cohomology.Etale.CohomologyFunctoriality
public import GaloisRepresentations.Existence.Cohomology.Etale.TestCohomology

/-!
# Tests for injectivity and surjectivity on filtered colimits

Use downward induction by Zorn’s lemma to give injectivity and surjectivity criteria.

## Relation to the literature

Source: variant of known. Artin, SGA 4, Exp. XII (1973). The proper functors here are tested on rings.
-/

open ClassField Existence FormalSeries MatrixAlgebra NumberFields PadicHodge

namespace Existence.Variety
end Existence.Variety

@[expose] public section

namespace Existence.Variety
open FormalSeries.Variety MatrixAlgebra.Variety NumberFields.Variety PadicHodge.Variety

open CategoryTheory Subfunctor Function Ideal Abelian.Ext LongExactSeq

/-- Downward induction by Zorn's lemma. Let `P` be a property of the elements above `a`. If every
nonempty chain of counterexamples has an upper bound that is a counterexample, and `P` holds at `m`
as soon as it holds strictly above `m`, then `P` holds everywhere above `a`. -/
lemma forall_gt_of_chain_counterexample {α : Type*} [PartialOrder α] {a : α}
    {P : ∀ b : α, a < b → Prop}
    (h_chain : ∀ c : Set α,
      (∀ b ∈ c, ∃ h : a < b, ¬P b h) →
      IsChain (· ≤ ·) c → c.Nonempty →
      ∃ (m : α) (h : a < m), ¬P m h ∧ ∀ b ∈ c, b ≤ m)
    (h_step : ∀ (m : α) (h : a < m), (∀ (b : α) (hb : m < b), P b (h.trans hb)) → P m h) (b : α)
    (hb : a < b) :
    P b hb := by
  by_contra h_fail
  -- A maximal counterexample `m` contradicts `h_step`.
  obtain ⟨m, -, h_max⟩ : ∃ m : α, b ≤ m ∧ Maximal (· ∈ {b : α | ∃ h : a < b, ¬P b h}) m := by
    refine zorn_le_nonempty₀ _ (fun c hc_sub hc_chain z hz ↦ ?_) b ⟨hb, h_fail⟩
    obtain ⟨ub, ha_ub, hub_fail, h_le_ub⟩ := h_chain c hc_sub hc_chain ⟨z, hz⟩
    exact ⟨ub, ⟨ha_ub, hub_fail⟩, h_le_ub⟩
  obtain ⟨ha_m, hm_fail⟩ := h_max.prop
  refine hm_fail (h_step m ha_m fun d hd ↦ ?_)
  by_contra hd_fail
  exact h_max.not_gt ⟨ha_m.trans hd, hd_fail⟩ hd

/-- Downward induction, injective half. Let `π` be a natural map (`h_nat`) between functors `G`, `K`
from a partial order `α` to abelian groups, such that every nonempty directed subset has a cocone
whose images under `G` and `K` are filtered colimits (`h_colim`). If each element of the kernel of
any `π a` that dies at all `b > a` is zero (`h_step`), then `π a` is injective. -/
lemma injective_of_isFilteredColimit_of_map_eq_zero {α : Type} [PartialOrder α]
    {G K : α ⥤ Ab} {π : ∀ a : α, G.obj a →+ K.obj a}
    (h_nat : ∀ {a b : α} (f : a ⟶ b) (x : G.obj a), K.map f (π a x) = π b (G.map f x))
    (h_colim : ∀ {c : Set α} [IsDirectedOrder c] [Nonempty c],
      ∃ m : Limits.Cocone (Subtype.mono_coe fun a : α ↦ a ∈ c).functor,
        IsFilteredColimit (G.mapCocone m) ∧ IsFilteredColimit (K.mapCocone m))
    (h_step : ∀ (a : α) (x : G.obj a), π a x = 0 →
      (∀ (b : α) (hab : a < b), G.map hab.le.hom x = 0) → x = 0)
    (a : α) :
    Injective (π a) := by
  refine (injective_iff_map_eq_zero _).2 fun x hx ↦ h_step a x hx ?_
  -- Downward induction: a chain of indices at which `x` survives is bounded by the vertex of a
  -- colimit cocone, and `x` survives there too.
  refine forall_gt_of_chain_counterexample (P := fun b hab ↦ G.map hab.le.hom x = 0) ?_ ?_
  · intro c hc_sub h_chain ⟨z, hz⟩
    have hc_directed : IsDirectedOrder c := ⟨h_chain.directed⟩
    have hc_nonempty : Nonempty c := ⟨⟨z, hz⟩⟩
    -- `hG_ker`: an element that maps to `0` at the vertex dies at a later member of `c`
    obtain ⟨t, ⟨hG_ker, -⟩, -⟩ := h_colim (c := c)
    obtain ⟨haz, -⟩ := hc_sub z hz
    have h_le_vertex : ∀ b ∈ c, b ≤ t.pt := fun b hb ↦ leOfHom (t.ι.app ⟨b, hb⟩)
    refine ⟨t.pt, haz.trans_le (h_le_vertex z hz), fun h_zero ↦ ?_, h_le_vertex⟩
    -- if `x` dies at the vertex, it dies at some member `b` of the chain
    have h_zero_vertex : (G.mapCocone t).ι.app ⟨z, hz⟩ (G.map haz.le.hom x) = 0 :=
      (G.map_comp_apply haz.le.hom (t.ι.app ⟨z, hz⟩) x).symm.trans h_zero
    obtain ⟨b, f, hb⟩ := hG_ker ⟨z, hz⟩ (G.map haz.le.hom x) h_zero_vertex
    obtain ⟨hab, hb_survives⟩ := hc_sub b b.property
    exact hb_survives ((G.map_comp_apply haz.le.hom (homOfLE (leOfHom f)) x).trans hb)
  · -- if `x` dies at every `b > m`, its image at `m` is in the kernel of `π m` and dies above `m`
    intro m ham hm
    refine h_step m (G.map ham.le.hom x) (by rw [← h_nat, hx, map_zero]) fun b hb ↦ ?_
    rw [← G.map_comp_apply]
    exact hm b hb

/-- Downward induction, surjective half. Let `G, K : α ⥤ Ab` be functors on a partial order `α`,
with homomorphisms `π a : G a → K a` natural in `a` (`h_nat`). Suppose that every nonempty directed
subset of `α` has a cocone in `α` that both `G` and `K` send to filtered colimits in the elementwise
sense, where every element of the vertex comes from some stage and an element vanishing in the
vertex already vanishes at a later stage (`h_colim`). If every `y ∈ K a` whose images in `K b` lift
along `π b` for all `b > a` itself lifts along `π a` (`h_step`), then `π a` is surjective. -/
lemma surjective_of_isFilteredColimit_of_exists_lift {α : Type} [PartialOrder α]
    {G K : α ⥤ Ab} {π : ∀ a : α, G.obj a →+ K.obj a}
    (h_nat : ∀ {a b : α} (f : a ⟶ b) (x : G.obj a), K.map f (π a x) = π b (G.map f x))
    (h_colim : ∀ {c : Set α} [IsDirectedOrder c] [Nonempty c],
      ∃ m : Limits.Cocone (Subtype.mono_coe fun a : α ↦ a ∈ c).functor,
        IsFilteredColimit (G.mapCocone m) ∧ IsFilteredColimit (K.mapCocone m))
    (h_step : ∀ (a : α) (y : K.obj a),
      (∀ (b : α) (hab : a < b), ∃ x : G.obj b, π b x = K.map hab.le.hom y) →
      ∃ x : G.obj a, π a x = y)
    (a : α) :
    Surjective (π a) := by
  refine fun y ↦ h_step a y ?_
  -- Downward induction: a chain of indices at which the image of `y` has no lift is bounded by
  -- the vertex of a colimit cocone, and it has no lift there either.
  refine forall_gt_of_chain_counterexample
    (P := fun b hab ↦ ∃ x : G.obj b, π b x = K.map hab.le.hom y) ?_ ?_
  · intro c hc_sub h_chain ⟨z, hz⟩
    have hc_directed : IsDirectedOrder c := ⟨h_chain.directed⟩
    have hc_nonempty : Nonempty c := ⟨⟨z, hz⟩⟩
    -- `hG_surj`: every element at the vertex comes from a member of `c`; `hK_ker`: an element
    -- that maps to `0` at the vertex dies at a later member of `c`
    obtain ⟨t, ⟨-, hG_surj⟩, ⟨hK_ker, -⟩⟩ := h_colim (c := c)
    obtain ⟨haz, -⟩ := hc_sub z hz
    have h_le_vertex : ∀ b ∈ c, b ≤ t.pt := fun b hb ↦ leOfHom (t.ι.app ⟨b, hb⟩)
    refine ⟨t.pt, haz.trans_le (h_le_vertex z hz), ?_, h_le_vertex⟩
    -- A lift `x₀` at the vertex comes from some `x` at a member `b` of the chain. The difference
    -- of `π b x` and the image of `y` dies at the vertex, so at a later member `d`.
    rintro ⟨x₀, hx₀⟩
    obtain ⟨b, x, rfl⟩ := hG_surj x₀
    obtain ⟨hab, -⟩ := hc_sub b b.property
    have h_diff_vertex : (K.mapCocone t).ι.app b (π b x - K.map hab.le.hom y) = 0 := by
      change K.map (homOfLE (h_le_vertex b b.property)) (π b x - K.map hab.le.hom y) = 0
      rw [map_sub, ← K.map_comp_apply, sub_eq_zero]
      exact (h_nat _ x).trans hx₀
    obtain ⟨d, f, hd⟩ := hK_ker b (π b x - K.map hab.le.hom y) h_diff_vertex
    obtain ⟨had, hd_no_lift⟩ := hc_sub d d.property
    have h_bd : (b : α) ≤ d := leOfHom f
    have h_diff_d : K.map (homOfLE h_bd) (π b x - K.map hab.le.hom y) = 0 := hd
    rw [map_sub, ← K.map_comp_apply, sub_eq_zero] at h_diff_d
    exact hd_no_lift ⟨G.map (homOfLE h_bd) x, (h_nat _ x).symm.trans h_diff_d⟩
  · -- if the images of `y` lift at every `b > m`, the image of `y` at `m` satisfies `h_step`
    refine fun m ham hm ↦ h_step m (K.map ham.le.hom y) fun b hb ↦ ?_
    rw [← K.map_comp_apply]
    exact hm b hb

end Existence.Variety
