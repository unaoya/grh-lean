module

public import AutomorphicTheory.AutomorphicForm.General.CentralTranslation
import AutomorphicTheory.AutomorphicForm.General.CyclicAverages

/-! # Dimensions of the ramified source forms

## Relation to the literature

Source: undetermined.
-/

open NumberFields UnitaryGroups Weil

public section


namespace LinearMap

open Module

/-- A bound on the fraction of the dimension in the kernel gives the complementary
lower bound on the dimension of the range. -/
private lemma mul_finrank_le_finrank_range_of_finrank_ker_le
    {V W : Type*} [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
    [AddCommGroup W] [Module ℂ W] (T : V →ₗ[ℂ] W) (loss : ℝ)
    (h_ker : (finrank ℂ T.ker : ℝ) ≤ loss * finrank ℂ V) :
    (1 - loss) * finrank ℂ V ≤ finrank ℂ T.range := by
  have h_rank : (finrank ℂ T.range : ℝ) + finrank ℂ T.ker = finrank ℂ V := by
    exact_mod_cast T.finrank_range_add_finrank_ker
  linarith

end LinearMap

namespace AutomorphicForm

open Finset Module NumberField

open Finset Module in
/-- The kernel dimension of the action of a product of factors is at most the
sum of the kernel dimensions of their individual actions. -/
private lemma finrank_ker_algHom_prod_le_sum
    {A J V : Type} [CommRing A] [Algebra ℂ A] [AddCommGroup V] [Module ℂ V]
    [Module.Finite ℂ V] (ρ : A →ₐ[ℂ] End ℂ V) (f : J → A) (s : Finset J) :
    finrank ℂ (ρ (∏ i ∈ s, f i)).ker ≤ ∑ i ∈ s, finrank ℂ (ρ (f i)).ker := by
  induction s using Finset.cons_induction with
  | empty =>
    rw [Finset.prod_empty, map_one, Finset.sum_empty, Module.End.one_eq_id, LinearMap.ker_id, finrank_bot]
  | cons i s hi ih =>
    rw [Finset.prod_cons, map_mul, Finset.sum_cons]
    exact (finrank_ker_mul_le _ _).trans (Nat.add_le_add_left ih _)

open Finset Module in
/-- The kernel dimension lost to a product of complementary operators is at most
the sum of the dimension bounds for the individual kernels. -/
private lemma finrank_ker_algHom_prod_one_sub_le
    {A J V : Type} [CommRing A] [Algebra ℂ A] [AddCommGroup V] [Module ℂ V]
    [Module.Finite ℂ V] (ρ : A →ₐ[ℂ] End ℂ V) (f : J → A) (s : Finset J)
    (loss : J → ℝ)
    (h_loss : ∀ i ∈ s, (finrank ℂ (1 - ρ (f i)).ker : ℝ) ≤ loss i * finrank ℂ V) :
    (finrank ℂ (ρ (∏ i ∈ s, (1 - f i))).ker : ℝ) ≤
      (∑ i ∈ s, loss i) * finrank ℂ V := by
  have h_prod := finrank_ker_algHom_prod_le_sum ρ (fun i ↦ 1 - f i) s
  calc
    _ ≤ ∑ i ∈ s, (finrank ℂ (ρ (1 - f i)).ker : ℝ) := by exact_mod_cast h_prod
    _ ≤ ∑ i ∈ s, loss i * finrank ℂ V := by
      refine sum_le_sum fun i hi ↦ ?_
      rw [map_sub, map_one]
      exact h_loss i hi
    _ = _ := (sum_mul ..).symm

open NumberField Module in
/-- At free levels, the scalar-fixed forms have dimension equal to the original
dimension divided by the index of the enlarged level. -/
private lemma finrank_ker_one_sub_algFormCentralRep_eq_inv_relIndex
    {E n : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n]
    {κ : InfinitePlace E → ℕ → ℕ} {e : InfinitePlace E → ℤ}
    {J : Subgroup (Gf E n)} (z : unitary (𝔸f E))
    [hJ : IsLevel J] [hK : IsLevel (J ⊔ Subgroup.zpowers (scalarFin n z))]
    (h_free : ∀ g : Gf E n, classAut stdRatPoints J g = ⊥)
    (h_larger_free : ∀ g : Gf E n,
      classAut stdRatPoints (J ⊔ Subgroup.zpowers (scalarFin n z)) g = ⊥) :
    (finrank ℂ (1 - algFormCentralRep (κ := κ) (e := e) (J := J) (χ := 1) z).ker : ℝ) =
      (J.relIndex (J ⊔ Subgroup.zpowers (scalarFin n z)) : ℝ)⁻¹ *
        finrank ℂ (levelSpace (algFormRep κ e) J 1) := by
  have h_index := hK.isCompact.relIndex_ne_zero hJ.isOpen
  rw [← div_eq_inv_mul, eq_div_iff (Nat.cast_ne_zero.mpr h_index), mul_comm]
  exact finrank_ker_one_sub_algFormCentralRep_mul_relIndex z h_free h_larger_free

/-- `finrank range ≥ (1 - ∑ i ∈ s, index_i⁻¹) * finrank source` for the product of central
differences on a free level, with `index_i` the relative index of the enlarged level. -/
lemma mul_finrank_levelSpace_le_finrank_range_prod_centralDifferences
    {E n ι : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n]
    {κ : InfinitePlace E → ℕ → ℕ} {e : InfinitePlace E → ℤ}
    {K : Subgroup (Gf E n)} [IsLevel K] [Module.Finite ℂ (levelSpace (algFormRep κ e) K 1)]
    (s : Finset ι) (z : ι → unitary (𝔸f E))
    (h_free : ∀ g : Gf E n, classAut stdRatPoints K g = ⊥)
    (h_levels : ∀ i ∈ s, IsLevel (K ⊔ Subgroup.zpowers (scalarFin n (z i))))
    (h_larger_free : ∀ i ∈ s, ∀ g : Gf E n,
      classAut stdRatPoints (K ⊔ Subgroup.zpowers (scalarFin n (z i))) g = ⊥) :
    let ρ := algFormCentralRep (κ := κ) (e := e) (J := K) (χ := 1)
    (1 - ∑ i ∈ s, (K.relIndex (K ⊔ Subgroup.zpowers (scalarFin n (z i))) : ℝ)⁻¹) *
        finrank ℂ (levelSpace (algFormRep κ e) K 1) ≤
      finrank ℂ (ρ.asAlgebraHom (∏ i ∈ s, (1 - MonoidAlgebra.of ℂ _ (z i)))).range := by
  intro ρ
  apply LinearMap.mul_finrank_le_finrank_range_of_finrank_ker_le
  refine finrank_ker_algHom_prod_one_sub_le ρ.asAlgebraHom
    (fun i ↦ MonoidAlgebra.of ℂ _ (z i)) s _ fun i hi ↦ ?_
  let : IsLevel (K ⊔ Subgroup.zpowers (scalarFin n (z i))) := h_levels i hi
  rw [Representation.asAlgebraHom_of]
  exact (finrank_ker_one_sub_algFormCentralRep_eq_inv_relIndex (z i) h_free (h_larger_free i hi)).le

end AutomorphicForm

end
