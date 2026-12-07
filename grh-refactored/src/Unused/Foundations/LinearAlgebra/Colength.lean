module

public import Foundations.LinearAlgebra.Colength
public import Foundations.LinearAlgebra.General.LinearAlgebra.HermiteForm
public import Foundations.LinearAlgebra.General.LinearAlgebra.RelativeLength
public import Foundations.LinearAlgebra.NumberTheory.General.DiscreteValuationRingLength
import GaloisRepresentations.Selmer.General.Algebra.SharpMinors

section Colength

open MatrixAlgebra NumberFields Selmer

@[expose] public section

namespace MatrixAlgebra

open Matrix Submodule Finset Pointwise Module

variable {O U V ι : Type*} [CommRing O] [AddCommGroup U] [Module O U] [AddCommGroup V] [Module O V]
  {M N P : Submodule O V} {M' N' : Submodule O U} {z z' a : O}

/-- Let `M`, `N` be submodules of `V` and let the endomorphism `f` keep `M`. If every finite family
in `M` is carried into `f (M) + a • M` by a square matrix whose determinant divides `z`, and into
`N + a • M` by one whose determinant divides `z'` (these are instances of `ColengthDvd`), then it is
carried into `f (N) + a • M` by one whose determinant divides `z * z'`. -/
lemma ColengthDvd.comp {f : V →ₗ[O] V} (hf_keep : M.map f ≤ M)
    (hf_onto : ColengthDvd M (M.map f ⊔ a • M) z) (hMN : ColengthDvd M (N ⊔ a • M) z') :
    ColengthDvd M (N.map f ⊔ a • M) (z * z') := by
  -- Push `hMN` forward by `f` and chain it after `hf_onto`; `f (a • M) ≤ a • M` because `f` keeps
  -- `M`.
  refine hf_onto.trans (hMN.map f (by order) ?_)
  grw [Submodule.map_sup, map_pointwise_smul, hf_keep]

/-- The bounds on exponents add under products. Here `IsOntoUpToColength z M s y c` says that the
endomorphism `y` keeps the submodule `M` and that, for some natural number `j ≤ c`, every finite
family in `M` is carried into `y (M) + z ^ s • M` by a square matrix whose determinant divides
`z ^ j`. If each `T l`, `l` in the list `L`, satisfies this with bound `t l`, then the product of
the `T l` satisfies it with bound the sum of the `t l`. -/
lemma IsOntoUpToColength.prod {s : ℕ} {T : ι → End O V} {t : ι → ℝ} (L : List ι)
    (hT : ∀ l ∈ L, IsOntoUpToColength z M s (T l) (t l)) :
    IsOntoUpToColength z M s (L.map T).prod (L.map t).sum := by
  induction L with
  | nil =>
    simpa [IsOntoUpToColength, End.one_eq_id] using
      (ColengthDvd.of_le (z := 1) (le_refl M))
  | cons a L ih =>
    -- The product `T a ∘ ∏ L` keeps `M`, and the bounds multiply by `ColengthDvd.comp`.
    obtain ⟨ha_map, i, hi, ha⟩ := hT a List.mem_cons_self
    obtain ⟨hL_map, j, hj, hL⟩ := ih fun l hl ↦ hT l (List.mem_cons_of_mem a hl)
    rw [IsOntoUpToColength, List.map_cons, List.prod_cons, End.mul_eq_comp, map_comp]
    refine ⟨by grw [hL_map, ha_map], i + j, by simpa using add_le_add hi hj, ?_⟩
    simpa [pow_add] using ColengthDvd.comp ha_map ha hL

/-- Over a discrete valuation ring `O`, `ColengthDvd` bounds a length. Let `M`, `N` be submodules of
`V` with `M` finitely generated; `N` need not lie in `M`. If every finite family in `M` is carried
into `N` by a square matrix whose determinant divides `z`, then `relLength M N`, the length of
`M / (M ∩ N)`, is at most the length of `O / z`. -/
lemma ColengthDvd.relLength_le [IsDomain O] [IsDiscreteValuationRing O]
    (hMN : ColengthDvd M N z) (hM : M.FG) :
    relLength M N ≤ length O (O ⧸ Ideal.span {z}) := by
  obtain ⟨n, Φ, rfl⟩ := fg_iff_exists_fin_generating_family.1 hM
  obtain ⟨m, hm_det, hm_mem⟩ := hMN n Φ fun i ↦ subset_span ⟨i, rfl⟩
  -- Each row of the matrix is a relation on the images of the generators in `V ⧸ N`.
  let L := span O (Set.range m.row)
  let f : (Fin n → O) →ₗ[O] V ⧸ N := N.mkQ ∘ₗ Fintype.linearCombination O Φ
  have h_rel : L ≤ f.ker := by
    apply span_le.2
    rintro _ ⟨i, rfl⟩
    simpa only [SetLike.mem_coe, LinearMap.mem_ker, f, LinearMap.comp_apply,
      Fintype.linearCombination_apply, mkQ_apply, Quotient.mk_eq_zero, Matrix.row_apply] using hm_mem i
  let g := L.liftQ f h_rel
  have h_image : g.range = (span O (Set.range Φ)).map N.mkQ := by
    rw [Submodule.range_liftQ, LinearMap.range_comp, Fintype.range_linearCombination]
  calc relLength (span O (Set.range Φ)) N
    _ = length O g.range := by rw [relLength_eq_length_map_mkQ, h_image]
    _ ≤ length O ((Fin n → O) ⧸ L) :=
      length_le_of_surjective g.rangeRestrict (LinearMap.range_eq_top.1 g.range_rangeRestrict)
    _ = IsDiscreteValuationRing.addVal O m.det := Selmer.length_quotient_span_row m
    _ ≤ IsDiscreteValuationRing.addVal O z := IsDiscreteValuationRing.addVal_le_iff_dvd.2 hm_det
    _ = length O (O ⧸ Ideal.span {z}) :=
      (Module.length_quotient_span_singleton_eq_addVal z).symm

end MatrixAlgebra
end

end Colength
