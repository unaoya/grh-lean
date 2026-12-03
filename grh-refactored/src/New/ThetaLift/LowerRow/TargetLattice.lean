module

public import New.ThetaLift.LowerRow.RowChainLift
public import AutomorphicTheory.AutomorphicForm.Adelic.AutomorphicForms.TwistedLevelLattice
public import NumberTheory.ProductFormula.CoordinateMinors
public import NumberTheory.ProductFormula.ProductFormula

/-!
# Target lattice of a theta lift

The target lattice and its relation to the lift on the row chain.
-/

open New Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section

open ProductFormula

noncomputable section

namespace New.Data

open LevelPlaces.LevelForm

variable {P : Parameters} {D : Data P}

/-- Let `ϑ` be a tame character, and `K` the level cut out by `lastResidueLevel ϑ`: the integral
elements that reduce to `1` at the chosen places and to a block upper triangular matrix at the
places of `Q`. Then `K` is sufficiently small: for every `g`, the stabiliser
`classAut Γ K g = Γ ∩ gKg⁻¹` of the coset `gK` in the group `Γ = stdRatPoints` of rational points is
trivial. -/
lemma classAut_lastResidueLevel_eq_bot (ϑ : D.TameChar) (g : Gf D.E (D.Y D.m)) :
    classAut stdRatPoints (levelOf (D.levelPlaces ϑ).placeAt (lastResidueLevel ϑ)) g = ⊥ := by
  have h_card : Fintype.card (D.Y D.m) ≤ 2 * D.n D.m := by linarith [D.card_Y_le le_rfl]
  refine D.classAut_eq_bot_of_le_chosenLevel ?_ h_card g
  exact (D.levelPlaces ϑ).levelOf_le_chosen_of_eq_one fun _ hg i ↦
    (AutomorphicForm.mem_blockParabolicResidueLevel.1 hg).1 i

variable (D) in
/-- The target forms `D.TargetForm` as a twisted lattice. Its twists are the `m`-fold twists `ϑ`:
twists whose tame part `ψ` has `ψ_w^n ≠ 1` for `1 ≤ n ≤ m` and `w` in its modulus, a finite set `Q`
of places. The map at `ϑ` is the chain of lifts `Θ_ϑ` to the forms on `Y_m` with the level and
character of `ϑ` and the weight given by the column counts `D.columnsY` and the last entries
`D.lastEntry D.m`. The lattice at `ι` consists of the forms integral at `ι`, and `ϑ` is allowed at
`p` if the norm `ϑ.normQ` of its modulus is prime to `p`. The coordinates of a form for the
trivial twist are those of its values at representatives of the classes, in the standard basis of
the Weyl module. -/
def targetLattice : TwistedLattice D.TargetForm D.MFoldTwist :=
  AutomorphicForm.LevelPlaces.twistedLatticeOfFreeLevels
    (fun ϑ : D.MFoldTwist ↦ D.levelPlaces ϑ.toTameChar)
    (fun ϑ ↦ lastResidueLevel ϑ.toTameChar) (fun ϑ ↦ lastLevelChar ϑ.toTameChar)
    D.Θ (fun p ϑ ↦ p.Coprime ϑ.normQ)
    (fun ϑ g ↦ classAut_lastResidueLevel_eq_bot ϑ.toTameChar g)

open scoped NNReal in
/-- The largest full-family minor norm of the coordinates of the lifts at a single twist. -/
def targetIndexNorm (ι : PrimePadicIso) (ϑ : D.MFoldTwist)
    {J : Type} [Fintype J] (c : D.targetLattice.Space ϑ →ₗ[ℂ] J → ℂ)
    {n : ℕ} (y : Fin n → D.TargetForm) : ℝ≥0 :=
  coordinateMinorNorm ι (c.comp (D.targetLattice.lift ϑ)) y

/-- Let `y` be a target form, `σ ∈ Aut ℂ`, and `φ = Θ₁ y` the lift of `y` to an algebraic form on
`Y_m` for the trivial twist, of level `K`. The coordinates of `y` in the twisted lattice are those
of the values `φ(g_c)` in the standard basis of the Weyl module, where `g_c` runs over
representatives of the classes `c ∈ Γ\G_f/K`. The left side is the sum over `c` of the squared norms
of the vectors `σ(φ(g_c))` for the Gram matrix of the Weyl module. The right side `‖φ‖²_σ` is the
same sum with the term at `c` divided by `#(Γ ∩ g_c K g_c⁻¹)`. They agree since these stabilisers
are trivial. -/
lemma normSqAt_targetLattice (y : D.TargetForm) (σ : ℂ ≃+* ℂ) :
    D.targetLattice.normSqAt y σ = (D.Θ 1 y).normSqAt σ :=
  (normSqAt_eq_re_valueCoord (classAut_lastResidueLevel_eq_bot _) σ (D.Θ 1 y)).symm

end New.Data

end
