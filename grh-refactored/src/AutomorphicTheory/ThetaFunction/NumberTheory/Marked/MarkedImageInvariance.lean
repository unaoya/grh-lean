module

public import AutomorphicTheory.ThetaFunction.NumberTheory.Marked.MarkedPlaces

/-!
# Invariance of first conjugate images

## Relation to the literature

Source: undetermined.
-/

public section

namespace Finset

/-- Two maps preserving equality and conjugacy select the same number of first conjugate
images, and an element induces a selected image for either both maps or neither. -/
lemma firstConjugateImage_card_eq_and_mem_iff
    {A B : Type*} [LinearOrder A] [DecidableEq B] [Star B] (source : Finset A)
    {f g : A → B}
    (h_eq : ∀ σ τ, f σ = f τ ↔ g σ = g τ)
    (h_star : ∀ σ τ, f σ = star (f τ) ↔ g σ = star (g τ)) :
    #(source.firstConjugateImage f) = #(source.firstConjugateImage g) ∧
      ∀ τ, f τ ∈ source.firstConjugateImage f ↔ g τ ∈ source.firstConjugateImage g := by
  classical
  have h_index {b c : B} (h : ∀ σ, f σ = b ↔ g σ = c) :
      (source.sort.map f).idxOf b = (source.sort.map g).idxOf c := by
    simp only [List.idxOf, List.findIdx_map]
    congr 1
    funext σ
    apply Bool.eq_iff_iff.2
    simpa only [Function.comp_apply, beq_iff_eq] using (h σ)
  have h_mem (τ : A) :
      f τ ∈ source.firstConjugateImage f ↔ g τ ∈ source.firstConjugateImage g := by
    simp only [firstConjugateImage, mem_filter, mem_image,
      h_index (fun σ ↦ h_eq σ τ), h_index (fun σ ↦ h_star σ τ), h_eq]
  have h_card (u : A → B) :
      #((source.firstConjugateImage u).image (source.sort.map u).idxOf) =
        #(source.firstConjugateImage u) := by
    apply card_image_of_injOn
    intro a ha b _ h
    obtain ⟨σ, hσ, rfl⟩ := mem_image.1 (firstConjugateImage_subset _ _ ha)
    exact (List.idxOf_inj (List.mem_map.2 ⟨σ, (mem_sort _).2 hσ, rfl⟩)).1 h
  refine ⟨(h_card f).symm.trans ((congrArg Finset.card ?_).trans (h_card g)), h_mem⟩
  ext i
  constructor
  · rintro hi
    obtain ⟨w, hw, rfl⟩ := mem_image.1 hi
    obtain ⟨τ, _, rfl⟩ := mem_image.1 (firstConjugateImage_subset _ _ hw)
    exact mem_image.2 ⟨g τ, (h_mem τ).1 hw, (h_index (fun σ ↦ h_eq σ τ)).symm⟩
  · rintro hi
    obtain ⟨w, hw, rfl⟩ := mem_image.1 hi
    obtain ⟨τ, _, rfl⟩ := mem_image.1 (firstConjugateImage_subset _ _ hw)
    exact mem_image.2 ⟨f τ, (h_mem τ).2 hw, h_index (fun σ ↦ h_eq σ τ)⟩

end Finset
