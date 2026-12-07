module

public import MainProof.Data.ThetaLifts
public import MainProof.Data.ChosenPlaces
public import MainProof.Data.Defs
public import MainProof.Data.HermitianSpaces

/-!
# Lower-chain point data for the seesaw identity

The point datum `pointDatumY ϑ j` is fixed by the principal levels on the two
successive row spaces and by Heisenberg translations by the modulus times an
integral vector. At the combined level, `D.piM` belongs to the product of the
chosen prime ideals, and the product of the residue cardinalities at the twist
places is `ϑ.normQ`.
-/

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section

open Selmer

noncomputable section

/-! ## Standard data -/

namespace AdmissibleData

open NumberField TensorProduct Seesaw Space Ideal Matrix Finset TensorChain Grading Modulus Weil stdLattice

variable {P : Parameters} {D : AdmissibleData P} (ϑ : ClassField.TameChar D.E (D.M * D.N))

/-- Elements of the levels at `Y_k` and `Y_{k+1}` fix the datum `pointDatumY ϑ k` of lift `k + 1` of
the lower chain. -/
lemma liftWeilFin_pointDatumY (k : ℕ) {u : Gf D.E (D.Y k)} {u' : Gf D.E (D.Y (k + 1))}
    (hu : u ∈ levelOf (D.levelPlaces ϑ).placeAt ⊥)
    (hu' : u' ∈ levelOf (D.levelPlaces ϑ).placeAt ⊥) :
    liftWeilFin (ThetaLift.chainChar D.chiZero D.chiM D.gap ϑ (k + 1)) (u, u') (pointDatumY ϑ k) = pointDatumY ϑ k := by
  exact ThetaLift.liftWeilFin_inclusionPointDatum_of_mem_principalLevel
    (D.spaceY k) (D.spaceY (k + 1)) (D.levelPlaces ϑ) Function.Embedding.inl
    (ThetaLift.liftChar_hasWeight D.chiZero_hasWeight D.chiM_hasWeight D.gap
      (ϑ.pow (k + 1)) (k + 1))
    (fun w hw ↦ D.liftTamePart_eq_one_of_notMem_levelPlaces (ϑ.pow (k + 1)) (k + 1) hw) hu hu'

/-- The modulus at the combined level is the product of the chosen places and the places of `ϑ.Q`.
The finite datum `pointDatumY ϑ k` on `Hom(Y_k, Y_{k+1})` is the indicator function of the inclusion
matrix modulo it, and the vacuum at the other places. This datum is fixed by the Heisenberg
translation `finHeisenbergOp` by the generator of the modulus times any integral vector `x`. -/
lemma finHeisenbergOp_generator_smul_pointDatumY (k : ℕ) {x : D.Y (k + 1) × D.Y k → 𝔸f D.E}
    (hx : x ∈ stdLattice D.E (D.Y (k + 1) × D.Y k)) :
    finHeisenbergOp ((D.spaceY k).hom (D.spaceY (k + 1))) (((D.levelPlaces ϑ).levelModulus 1 true).generator.val • x)
      (pointDatumY ϑ k).val = (pointDatumY ϑ k).val := by
  exact ThetaLift.finHeisenbergOp_generator_smul_inclusionPointDatum
    (D.spaceY k) (D.spaceY (k + 1)) Function.Embedding.inl ((D.levelPlaces ϑ).levelModulus 1 true) hx

end AdmissibleData

end

@[expose] public section

noncomputable section

namespace AdmissibleData

open NumberField TensorProduct Seesaw Space Ideal Matrix Finset TensorChain Grading Modulus Weil

variable {P : Parameters} (D : AdmissibleData P)

/-- The generator `D.piM` lies in the product of the ideals of the chosen places. -/
lemma piM_mem_prod_chosenPlace_asIdeal :
    D.piM ∈ ∏ i, ((FinPlace.ofAbovePrimeDividing D.piM D.levelPrime) i).asIdeal := by
  rw [← NumberFields.span_singleton_eq_prod_asIdeal
    (FinPlace.ofAbovePrimeDividing D.piM D.levelPrime) D.piM_ne_zero D.range_chosenPlace
    D.isConjApart_chosenPlace.injective D.intValuation_piM]
  exact Ideal.mem_span_singleton_self D.piM

/-- The twist norm is the product of the residue cardinalities at the indexed twist places. -/
lemma prod_twistPlace_q_eq_normQ (ϑ : ClassField.TameChar D.E (D.M * D.N)) :
    (∏ i : (D.levelPlaces ϑ).TwistIndex, ((D.levelPlaces ϑ).twistPlace i).q) = ϑ.normQ :=
  prod_coe_sort _ _

end AdmissibleData

end
