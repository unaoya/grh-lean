module

public import KeyTheorems.PoincareMap.AmplitudeBlocks.GoodTypes
public import KeyTheorems.PoincareMap.Series.FittingSpaceGroups

/-! # Good types on the two residue groups -/

open FiniteGL Matrix MatrixAlgebra NumberFields

@[expose] public section

namespace PoincareMap.BesselSeriesData

open Finset Fintype

open scoped Classical in
/-- Under the residue-group reindexing, the tensor product of the two good idempotents
acts as the sum of the idempotents for the corresponding families of good tuples. -/
lemma levelRepresentation_goodIdempotentAbove_eq
    {E : Type} [Field E] [CMType E] {𝔰 : Shape}
    (S : BesselSeriesData E 𝔰) (M : ℕ) {W : Type*} [AddCommGroup W] [Module ℂ W]
    (ρ : Representation ℂ (∀ w : Σ i : Fin 2, S.chosenPlaces i,
      GL 𝔰.BesselIndex (ResField w.2.val)) W) :
    let tuples := (piFinset fun i : Fin 2 ↦ goodTuples
        (k := fun w : S.chosenPlaces i ↦ ResField w.val) M (Fintype.card 𝔰.BesselIndex)).map
      (Equiv.piCurry fun i (w : S.chosenPlaces i) ↦ Polynomial (ResField w.val)).symm.toEmbedding
    (S.levelRepresentation ρ).asAlgebraHom (piTensorElem (S.goodIdempotentAbove M)) =
      ρ.asAlgebraHom (∑ c ∈ tuples, tupleIdem 𝔰.BesselIndex c) := by
  classical
  intro tuples
  let e := S.residueGLMulEquivChosenGL
  let _ := Fintype.ofFinite (∀ w : Σ i : Fin 2, S.chosenPlaces i, GL 𝔰.BesselIndex (ResField w.2.val))
  have h_coeff (s : S.ResidueGL) :
      (piTensorElem (S.goodIdempotentAbove M)).coeff s =
        (∑ c ∈ tuples, tupleIdem 𝔰.BesselIndex c).coeff (e s) := by
    have h_uncurry : e s = Sigma.uncurry s :=
      funext fun w ↦ S.residueGLMulEquivChosenGL_apply s w.1 w.2
    rw [MonoidAlgebra.coeff_sum, h_uncurry]
    simp [-Fin.prod_univ_two, goodIdempotentAbove, tuples, tupleIdem, Finset.prod_univ_sum,
      Finset.sum_apply', piTensorElem, groupAlgElem, Fintype.prod_sigma, Sigma.uncurry]
  simp_rw [asAlgebraHom_eq_sum]
  refine Fintype.sum_equiv e.toEquiv _ _ fun s ↦ ?_
  rw [h_coeff]
  rfl

end PoincareMap.BesselSeriesData
