module

public import MainProof.Data.RowChainLift
public import AutomorphicTheory.AutomorphicForm.Adelic.AutomorphicForms.TwistedLevelLattice
public import NumberTheory.ProductFormula.CoordinateMinors
public import NumberTheory.ProductFormula.ProductFormula
public import MainProof.Data.ChosenPlaces
public import MainProof.Data.Sizes.Ranks

/-!
# The terminal residue level of the row chain

At the terminal block parabolic level `K` of the row chain,
`classAut stdRatPoints K g = ⊥` for every finite-adelic representative `g`.

## Main definitions and results

* `AdmissibleData.classAut_lastResidueLevel_eq_bot` gives the trivial stabilisers needed to construct
  the twisted lattice of target forms.

Notions from other files: `blockParabolicLevel` specifies the block parabolic congruence at
the places of a twist.

## Relation to the literature

Source: undetermined.
-/

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section

open Selmer

open ProductFormula

noncomputable section

namespace AdmissibleData

open LevelPlaces.LevelForm

variable {P : Parameters} {D : AdmissibleData P}

/-- `classAut stdRatPoints K g = ⊥` at the terminal block parabolic level `K` for `ϑ`.
Elements of `K` reduce to `1` at the chosen places and to block upper triangular matrices at
the places of `Q`. The stabiliser of `gK` is `Γ ∩ gKg⁻¹` for `Γ = stdRatPoints`. -/
lemma classAut_lastResidueLevel_eq_bot (ϑ : ClassField.TameChar D.E (D.M * D.N))
    (g : Gf D.E (D.Y D.m)) :
    classAut stdRatPoints (blockParabolicLevel (D.levelPlaces ϑ).placeAt
      (blockNumber (R := RowBasisIndex (D.n 0) D.m) (T := Fin D.t) D.m)) g = ⊥ := by
  have h_top : Fintype.card (D.Y D.m) ≤ D.n D.m := by
    simpa only [AdmissibleData.Y, D.n_apply D.m, D.n_apply 0, Nat.zero_mul, Nat.add_zero] using
      (DiscreteSeries.card_rowStageIndex_le (t := D.t) D.k_pos D.two_le_m D.m_even le_rfl)
  have h_card : Fintype.card (D.Y D.m) ≤ 2 * D.n D.m := by omega
  refine D.classAut_eq_bot_of_le_chosenLevel ?_ h_card g
  exact (D.levelPlaces ϑ).levelOf_le_chosen_of_eq_one fun _ hg i ↦
    (AutomorphicForm.mem_blockParabolicResidueLevel.1 hg).1 i

end AdmissibleData

end
