module

public import NumberTheory.NumberFields.General.Algebra.FittingIdealsAndLengths

/-!
# Kernel lengths for a linear combination modulo a local ideal

For two maps `evγ, evφ` into `(O / I)^m`, consider the kernel of
`a • evγ - evφ` on a submodule `C`. Off the residual roots of a characteristic
polynomial of degree at most `m`, this kernel has length at most the length of the
part of `C ∩ ker evγ` that maps into `evγ C` under `evφ`.

## Relation to the literature

Source: undetermined. General facts on kernel lengths of a linear combination of two maps modulo an
ideal; no reference is recorded here.
-/

open MatrixAlgebra NumberFields

namespace GoodTwists.Selmer
end GoodTwists.Selmer

@[expose] public section




namespace GoodTwists.Selmer
open NumberFields.Selmer

open Module IsLocalRing LinearMap

/-- The residues for which some lift has a longer tilted kernel. -/
def tiltingBadResidues {O m B : Type*} [CommRing O] [IsLocalRing O] [AddCommGroup B]
    [Module O B] {I : Ideal O} (evγ evφ : B →ₗ[O] m → O ⧸ I) (C : Submodule O B) :
    Set (ResidueField O) :=
  {r | ∃ a : O, residue O a = r ∧
    length O ↥(C ⊓ evγ.ker ⊓ (C.map evγ).comap evφ) <
      length O ↥(C ⊓ (a • evγ - evφ).ker)}

/-- Outside the bad residues the tilted kernel has length at most the comparison module. -/
lemma tiltingBadResidues_spec {O m B : Type*} [CommRing O] [IsLocalRing O] [AddCommGroup B]
    [Module O B] {I : Ideal O} (evγ evφ : B →ₗ[O] m → O ⧸ I) (C : Submodule O B) (a : O)
    (ha : residue O a ∉ tiltingBadResidues evγ evφ C) :
    length O ↥(C ⊓ (a • evγ - evφ).ker) ≤ length O ↥(C ⊓ evγ.ker ⊓ (C.map evγ).comap evφ) :=
  le_of_not_gt fun h ↦ ha ⟨a, rfl, h⟩

open Fintype Polynomial Submodule in
/-- Tilting. Let `evγ, evφ` be linear maps to `(O / I) ^ m`, of finite length, and let `C` be a
submodule of their source. For `a` outside at most `card m` residue classes, the kernel of
`a • evγ - evφ` on `C` is no longer than the part of the kernel of `evγ` on `C` that `evφ` maps into
`evγ C`. -/
private lemma exists_tilting_root_list {O m B : Type*} [CommRing O]
  [IsDomain O] [IsDiscreteValuationRing O] [Fintype m] [AddCommGroup B]
    [Module O B] {I : Ideal O} [IsArtinian O (O ⧸ I)] (evγ evφ : B →ₗ[O] m → O ⧸ I)
    (C : Submodule O B) :
    ∃ bad : List (ResidueField O),
      bad.length ≤ card m ∧
      ∀ a : O, residue O a ∉ bad →
        length O ↥(C ⊓ (a • evγ - evφ).ker) ≤ length O ↥(C ⊓ evγ.ker ⊓ (C.map evγ).comap evφ) := by
  -- Let `C'` be the sum of all the kernels in `C`; then `evφ C' ≤ evγ C'`. Write `evγ C'` as the
  -- image of a map `π` on a free module `Λ`, and choose `σ : Λ → C'` with `evγ ∘ σ = π` and an
  -- endomorphism `U` of `Λ` with `π ∘ U = evφ ∘ σ`. When `a` is no eigenvalue of `U` modulo the
  -- maximal ideal, `a • evγ - evφ` has no smaller image on `C'` than `evγ`, hence no longer kernel.
  let C' : Submodule O B := ⨆ a : O, C ⊓ (a • evγ - evφ).ker
  have hC' : C' ≤ C := by simp [C']
  have h_image : C' ≤ (C'.map evγ).comap evφ := by
    refine iSup_le fun a z ⟨hzC, hz_ker⟩ ↦ ?_
    have h_val : evγ (a • z) = evφ z := by simpa [sub_eq_zero] using hz_ker
    exact ⟨a • z, C'.smul_mem a (mem_iSup_of_mem a ⟨hzC, hz_ker⟩), h_val⟩
  -- The preimage `Λ` of `evγ C'` in `O ^ m` is free of rank at most `card m`.
  let Λ : Submodule O (m → O) := (C'.map evγ).comap (I.mkQ.compLeft m)
  let π : Λ →ₗ[O] C'.map evγ := (I.mkQ.compLeft m).submoduleComap (C'.map evγ)
  have hπ : Function.Surjective π :=
    submoduleComap_surjective_of_surjective _ _ I.mkQ_surjective.comp_left
  obtain ⟨σ, hσ⟩ : ∃ σ : Λ →ₗ[O] C', evγ.submoduleMap C' ∘ₗ σ = π :=
    projective_lifting_property _ _ (evγ.submoduleMap_surjective C')
  obtain ⟨U, hU⟩ : ∃ U : Λ →ₗ[O] Λ, π ∘ₗ U = evφ.restrict h_image ∘ₗ σ :=
    projective_lifting_property _ _ hπ
  have hσ_apply (u : Λ) : evγ (σ u) = π u := congrArg Subtype.val (LinearMap.congr_fun hσ u)
  have hU_apply (u : Λ) : π (U u) = evφ (σ u) := congrArg Subtype.val (LinearMap.congr_fun hU u)
  refine ⟨(U.charpoly.aroots (ResidueField O)).toList, ?_, fun a ha ↦ ?_⟩
  · grw [Multiset.length_toList, card_roots_map_le_natDegree, charpoly_natDegree, finrank_le,
      finrank_pi]
  -- Off the residual roots of the characteristic polynomial, `det (a - U)` is a unit.
  have h_bij : Function.Bijective (algebraMap O (Λ →ₗ[O] Λ) a - U) := by
    have h_unit : IsUnit (U.charpoly.eval a) := by
      simpa [map_monic_ne_zero, charpoly_monic] using ha
    rwa [eval_charpoly, ← isUnit_iff_isUnit_det, End.isUnit_iff] at h_unit
  -- The map `(a • evγ - evφ) ∘ σ = π ∘ (a - U)` is onto `evγ C'`.
  have h_map : C'.map evγ ≤ C'.map (a • evγ - evφ) := by
    intro x hx
    obtain ⟨u, hu⟩ := hπ.comp h_bij.surjective ⟨x, hx⟩
    refine ⟨σ u, (σ u).property, ?_⟩
    simpa [hσ_apply, hU_apply] using congrArg Subtype.val hu
  have h_ker : C' ⊓ evγ.ker ≤ C ⊓ evγ.ker ⊓ (C.map evγ).comap evφ :=
    le_inf (inf_le_inf_right _ hC')
      (inf_le_left.trans (h_image.trans (comap_mono (map_mono hC'))))
  -- Every map splits the length of `C'` into the lengths of image and kernel.
  have h_split (Φ : B →ₗ[O] m → O ⧸ I) :
      length O (C'.map Φ) + length O ↥(C' ⊓ Φ.ker) = length O C' := by
    rw [← relLength_ker C' Φ, relLength_add_length_inf]
  have h_le : C ⊓ (a • evγ - evφ).ker ≤ C' ⊓ (a • evγ - evφ).ker :=
    le_inf (le_iSup (fun t : O ↦ C ⊓ (t • evγ - evφ).ker) a) inf_le_right
  -- The image has finite length, so it cancels.
  refine (ENat.add_le_add_iff_left (k := length O (C'.map (a • evγ - evφ))) length_ne_top).1 ?_
  calc length O (C'.map (a • evγ - evφ)) + length O ↥(C ⊓ (a • evγ - evφ).ker)
    _ ≤ length O (C'.map (a • evγ - evφ)) + length O ↥(C' ⊓ (a • evγ - evφ).ker) :=
      add_le_add_right (length_mono h_le) _
    _ = length O (C'.map evγ) + length O ↥(C' ⊓ evγ.ker) := by rw [h_split, h_split]
    _ ≤ length O (C'.map (a • evγ - evφ)) + length O ↥(C ⊓ evγ.ker ⊓ (C.map evγ).comap evφ) :=
      add_le_add (length_mono h_map) (length_mono h_ker)

/-- The bad residues occur among the roots of the characteristic polynomial of a lift. -/
lemma tiltingBadResidues_finite_and_ncard_le {O m B : Type*} [CommRing O]
  [IsDomain O] [IsDiscreteValuationRing O] [Fintype m]
    [AddCommGroup B] [Module O B] {I : Ideal O} [IsArtinian O (O ⧸ I)]
    (evγ evφ : B →ₗ[O] m → O ⧸ I) (C : Submodule O B) :
    (tiltingBadResidues evγ evφ C).Finite ∧
      (tiltingBadResidues evγ evφ C).ncard ≤ Fintype.card m := by
  classical
  obtain ⟨roots, h_card, h_kernel⟩ := exists_tilting_root_list evγ evφ C
  have h_sub : tiltingBadResidues evγ evφ C ⊆ (roots.toFinset : Set (ResidueField O)) := by
    rintro _ ⟨a, rfl, h⟩
    exact List.mem_toFinset.2 (by_contra fun h_not ↦ (not_lt_of_ge (h_kernel a h_not)) h)
  exact ⟨roots.toFinset.finite_toSet.subset h_sub,
    (Set.ncard_le_ncard h_sub roots.toFinset.finite_toSet).trans (by simpa only [Set.ncard_coe_finset] using roots.toFinset_card_le.trans h_card)⟩

end GoodTwists.Selmer
