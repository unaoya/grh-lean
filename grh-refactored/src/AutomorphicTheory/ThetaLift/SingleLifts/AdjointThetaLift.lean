module

public import AutomorphicTheory.ThetaLift.DescentPair.RallisOperator

/-!
# Adjoint and injectivity of theta lifts at principal level

## Relation to the literature

Source: undetermined.
-/

open AutomorphicForm ClassField DiscreteSeries NumberFields SchurModule ThetaLift UnitaryGroups Weil

@[expose] public section


open Exchange

noncomputable section

open Fintype

/-- Appending a block larger than the original index type makes the total rank greater
than twice the original rank. -/
lemma _root_.Fintype.two_mul_card_lt_card_sum_fin {ι : Type*} [Fintype ι] {t : ℕ}
    (h : card ι < t) : 2 * card ι < card (ι ⊕ Fin t) := by
  rw [card_sum, Fintype.card_fin]
  omega

namespace ThetaLift.DescentPair

open Fintype NumberField SiegelWeil

variable {E r n : Type} [Field E] [CMType E]
  [Fintype r] [DecidableEq r] [Fintype n] [DecidableEq n]
  (O : DescentPair E r n) {l : InfinitePlace E → r → ℤ}

/-- The Gram factor is the contribution of the infinite and chosen places times the contribution
of the twisting places. -/
lemma rallisGramFactor_eq_chosen_mul_twist :
    O.rallisGramFactor l = O.rallisGramFactorAtChosenPlaces l * O.twistFactor := by
  simp only [rallisGramFactor, rallisGramFactorAtChosenPlaces, mul_assoc,
    O.stdLevelIndex_mul_blockMass, O.gramFactor_div_card]

variable [WeilData E]

/-- The principal-level theta lift at a stage `j ∈ [1, m]`, extended by zero to other indices. -/
noncomputable def thetaLiftAtPrincipalLevelOnStages [Nonempty r] (m j : ℕ)
    (h_fit : j ∈ Set.Icc 1 m → O.FitsParams l) : O.PrincipalFormW l →ₗ[ℂ] O.FormV :=
  if hj : j ∈ Set.Icc 1 m then O.thetaLiftAtPrincipalLevel (h_fit hj) else 0

/-- At principal level, `O.normalizedDescent Ξ = 0` exactly when `Ξ` lies in the orthogonal
complement of the image of `O.thetaLiftAtPrincipalLevel h_fit`. -/
theorem normalizedDescent_eq_zero_iff_mem_orthogonal_range_thetaLiftAtPrincipalLevel
    [Nonempty r] [Module.Finite ℂ (O.PrincipalFormW l)] [Module.Finite ℂ O.FormV]
    (h_fit : O.FitsParams l) (Ξ : O.FormV) :
    O.normalizedDescent Ξ = 0 ↔ Ξ ∈ (LinearMap.range (O.thetaLiftAtPrincipalLevel h_fit))ᗮ := by
  rw [LinearMap.orthogonal_range, LinearMap.mem_ker,
    ← O.coe_adjoint_thetaLiftAtPrincipalLevel h_fit Ξ]
  exact ⟨fun h ↦ Subtype.ext (Subtype.ext h), fun h ↦ by rw [h]; rfl⟩

/-- In the stable range, the real and chosen-place factor in the Gram formula is nonzero. -/
lemma rallisGramFactorAtChosenPlaces_ne_zero [Nonempty r]
    (h_fit : O.FitsParams l) (h_stable : 2 * card r < card n) :
    O.rallisGramFactorAtChosenPlaces l ≠ 0 := by
  have hC : O.rallisPeterssonFactor l ≠ 0 :=
    (rallis_inner_product_cosetTerm_spec (S := O.W) (T := stdSpace E n) h_fit.isEdge h_stable).1
  exact mul_ne_zero (mul_ne_zero hC NeZero.out) O.chosenFactor_ne_zero

/-- In the stable range a sharp block datum gives an injective lift on principal forms. -/
theorem thetaLiftAtPrincipalLevel_injective_of_isSharp [Nonempty r]
    (h_fit : O.FitsParams l) (h_stable : 2 * card r < card n)
    (h_sharp : IsSharp O.charV (O.levelModulus 1).places.conjClosure O.blockDatum.val
      (UnitaryGroups.levelOf O.chosenPlace ⊥) O.blockMass) :
    Function.Injective (O.thetaLiftAtPrincipalLevel h_fit) := by
  let L : O.FormW l →ₗ[ℂ] (stdSpace E n).Form (typeKernel O.paramV 1) :=
    formLift O.pairThetaKernel (typeKernel l O.signs) (typeKernel O.paramV 1)
      (O.fockDatum (highestVector O.columnCount O.paramV))
  have h_rallis := (rallis_inner_product_cosetTerm_spec (S := O.W) (T := stdSpace E n)
    h_fit.isEdge h_stable).2
  refine (injective_iff_map_eq_zero _).2 fun y hy ↦ ?_
  have h_inj : L y.val = 0 → y.val = 0 :=
    (h_rallis O.charW O.charV h_sharp y.val (Space.mem_levelSpace_formRep_iff.1 y.property)).left
  have h_up : ofAlgForm O.paramV 1 (O.thetaLiftAtPrincipalLevel h_fit y).val = L y.val :=
    O.ofAlgForm_thetaLift h_fit y.val
  have h_zero : L y.val = 0 := Subtype.ext (by rw [← h_up, hy]; exact map_zero _)
  exact Subtype.ext (h_inj h_zero)

/-- The normalized descent of a form vanishes exactly when its pairing with every lift
of a principal-level form vanishes. -/
theorem normalizedDescent_eq_zero_iff_inner_thetaLiftAtPrincipalLevel_eq_zero
    [Nonempty r] [Module.Finite ℂ (O.PrincipalFormW l)] [Module.Finite ℂ O.FormV]
    (h_fit : O.FitsParams l) (Ξ : O.FormV) :
    O.normalizedDescent Ξ = 0 ↔ ∀ y : O.PrincipalFormW l,
      inner ℂ (O.thetaLiftAtPrincipalLevel h_fit y) Ξ = 0 := by
  rw [O.normalizedDescent_eq_zero_iff_mem_orthogonal_range_thetaLiftAtPrincipalLevel h_fit Ξ,
    Submodule.mem_orthogonal]
  constructor
  · intro h y
    exact h _ (LinearMap.mem_range_self _ _)
  · rintro h _ ⟨y, rfl⟩
    exact h y

end ThetaLift.DescentPair

end
