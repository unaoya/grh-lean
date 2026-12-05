module

public import New.AutomorphicForm.FormSpaces.PrincipalLevelTrace
public import New.AutomorphicForm.FormSpaces.PrincipalLevelDimension
public import New.AutomorphicForm.FormSpaces.GoodFormMultiplicities
public import Representations.FiniteGL.BadTypeCoefficients
public import AutomorphicTheory.AutomorphicForm.General.FreeLevelCoordinates
public import Foundations.LinearAlgebra.CommutingProjections

/-!
# Positive dimension of the good level

At the definite space the trace of each complementary projector is computed
from its coefficient at the identity. The sum of the two dimensions discarded
is smaller than the principal-level dimension.
-/

open New Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section

open Exchange

open FiniteGL

noncomputable section

namespace Representation

open Finset LinearMap Module

/-- When nonidentity elements in each factor have trace zero, the coefficients at the
identity bound the dimensions discarded by the two commuting projectors. -/
lemma finrank_range_piTensorElem_pos
    {G : Fin 2 → Type} [∀ i, Group (G i)] [∀ i, Fintype (G i)]
    {W : Type} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (ρ : Representation ℂ (∀ i, G i) W) (good : ∀ i, MonoidAlgebra ℂ (G i))
    (h_idem : ∀ i, IsIdempotentElem (good i))
    (h_trace : ∀ i (g : G i), g ≠ 1 →
      LinearMap.trace ℂ W (ρ.comp (MonoidHom.mulSingle G i) g) = 0)
    (loss : Fin 2 → ℝ) (h_coeff : ∀ i, ((1 - good i).coeff 1).re ≤ loss i)
    (h_total_loss : loss 0 + loss 1 < 1) (h_dim : 0 < finrank ℂ W) :
    0 < finrank ℂ (ρ.asAlgebraHom (piTensorElem good)).range := by
  classical
  let factorRep (i : Fin 2) : Representation ℂ (G i) W := ρ.comp (MonoidHom.mulSingle G i)
  let proj (i : Fin 2) : End ℂ W := (factorRep i).asAlgebraHom (good i)
  have h_trace_bad (i : Fin 2) :
      LinearMap.trace ℂ W (1 - proj i) = (1 - good i).coeff 1 * finrank ℂ W := by
    simp only [proj]
    rw [← map_one (factorRep i).asAlgebraHom, ← map_sub, asAlgebraHom_eq_sum, map_sum,
      Fintype.sum_eq_single (1 : G i)]
    · simp [LinearMap.trace_one]
    · intro g hg
      have h_zero : LinearMap.trace ℂ W (factorRep i g) = 0 := h_trace i g hg
      simp [h_zero]
  have h_loss (i : Fin 2) :
      (LinearMap.trace ℂ W (1 - proj i)).re ≤ (loss i) * finrank ℂ W := by
    rw [h_trace_bad]
    simpa [Complex.mul_re] using mul_le_mul_of_nonneg_right (h_coeff i)
      (Nat.cast_nonneg (α := ℝ) (finrank ℂ W))
  have h_factors (i : Fin 2) :
      ρ.asAlgebraHom (piTensorElem (Pi.mulSingle i (good i))) = proj i :=
    asAlgebraHom_piTensorElem_mulSingle i (good i)
  have h_split : good = Pi.mulSingle 0 (good 0) * Pi.mulSingle 1 (good 1) := by
    ext i : 1
    fin_cases i <;> simp
  have h_good : ρ.asAlgebraHom (piTensorElem good) = proj 0 * proj 1 := by
    rw [h_split, map_mul, map_mul, h_factors, h_factors]
  have h_comm : Commute (proj 0) (proj 1) := by
    let first : ∀ i, MonoidAlgebra ℂ (G i) := Pi.mulSingle 0 (good 0)
    let second : ∀ i, MonoidAlgebra ℂ (G i) := Pi.mulSingle 1 (good 1)
    have h_raw : Commute first second := by
      unfold Commute SemiconjBy
      funext i
      fin_cases i <;> simp [first, second]
    rw [← h_factors 0, ← h_factors 1]
    exact (h_raw.map piTensorElem).map ρ.asAlgebraHom
  have h_proj (i : Fin 2) : IsIdempotentElem (proj i) :=
    (h_idem i).map (factorRep i).asAlgebraHom
  have h_loss_dim (i : Fin 2) :
      (finrank ℂ (1 - proj i).range : ℝ) ≤ (loss i) * finrank ℂ W := by
    simpa only [(h_proj i).one_sub.isProj_range.trace, Complex.natCast_re] using h_loss i
  rw [h_good]
  exact finrank_range_mul_pos_of_commuting_projections proj h_proj h_comm loss h_loss_dim h_total_loss h_dim

end Representation

namespace New.Data

open Finset Fintype LinearMap Module Representation

variable {P : Parameters} (D : Data P)

/-- On the definite space the image of the product of the two good idempotents has positive
dimension. Each complementary idempotent discards at most `b⁻⁸ / 2` of the dimension. -/
private lemma finrank_goodForm_spaceW_pos :
    0 < finrank ℂ (D.GoodForm (D.spaceW D.m)) := by
  classical
  let W := ↥(D.PrincipalForm (D.spaceW D.m))
  let primeGroup (i : Fin 2) := ∀ w : D.ChosenPlace i, GL D.RowIndex (ResField w.val)
  let levelEquiv : D.chosenGL ≃* (∀ i : Fin 2, primeGroup i) :=
    { toEquiv := Equiv.piCurry fun i (w : D.ChosenPlace i) ↦ GL D.RowIndex (ResField w.val)
      map_mul' := fun _ _ ↦ rfl }
  let _ : Fintype D.chosenGL := Fintype.ofFinite _
  let _ : ∀ i : Fin 2, Fintype (primeGroup i) := fun _ ↦ Fintype.ofFinite _
  let ρ₀ : Representation ℂ D.chosenGL W := D.principalRep (D.spaceW D.m)
  let ρ : Representation ℂ (∀ i, primeGroup i) W := ρ₀.comp levelEquiv.symm.toMonoidHom
  let primeRep (i : Fin 2) : Representation ℂ (primeGroup i) W :=
    ρ.comp (MonoidHom.mulSingle primeGroup i)
  let good (i : Fin 2) : MonoidAlgebra ℂ (primeGroup i) :=
    ∑ c ∈ goodTuples (P.q₂ D.towerExp) (card D.RowIndex),
      tupleIdem (k := fun w : D.ChosenPlace i ↦ ResField w.val) D.RowIndex c
  have h_coeff (i : Fin 2) : ((1 - good i).coeff 1).re ≤ (D.b ^ 8)⁻¹ / 2 := by
    have h_small : D.f * ((1 + P.q₂ D.towerExp + 2 * card D.RowIndex) / D.levelPrime i) +
        Real.exp (-(9 * D.logB)) ≤ (D.b ^ 8)⁻¹ / 2 := D.le_of_hasLogBound
    have h_card (w : D.ChosenPlace i) : Nat.card (ResField w.val) = D.levelPrime i := by
      rw [card_ResField, D.q_eq_levelPrime w.property.right]
    have h_len : 1 < card D.RowIndex := D.nat_lt_of_hasLogBound
    have h_len_prime : card D.RowIndex < D.levelPrime i := D.nat_lt_of_hasLogBound
    have h_ratio : (1 + P.q₂ D.towerExp + 2 * card D.RowIndex : ℝ) / D.levelPrime i ≤ 1 :=
      D.le_of_hasLogBound
    have h_size : 2 * card D.RowIndex *
        (2 * (card D.RowIndex * Real.log (D.levelPrime i)) + 1) * (9 * D.logB) ≤ (D.f : ℝ) :=
      D.le_of_hasLogBound
    exact (re_coeff_one_sub_sum_tupleIdem_le _ (9 * D.logB) h_card rfl
      (D.card_chosenPlace i) h_len h_len_prime h_ratio le_rfl h_size).trans h_small
  have h_trace_ne (i : Fin 2) (g : primeGroup i) (hg : g ≠ 1) :
      LinearMap.trace ℂ W (primeRep i g) = 0 := by
    let j : Fin 2 := if i = 0 then 1 else 0
    have hji : j ≠ i := by fin_cases i <;> simp [j]
    have h_ne : levelEquiv.symm (Pi.mulSingle i g) ≠ 1 := by
      intro h
      apply hg
      have h' := congrArg (fun s : D.chosenGL ↦ levelEquiv s i) h
      simpa using h'
    have h_trivial (w : D.ChosenPlace j) : levelEquiv.symm (Pi.mulSingle i g) ⟨j, w⟩ = 1 := by
      change (Pi.mulSingle i g : ∀ k, primeGroup k) j w = 1
      rw [Pi.mulSingle_eq_of_ne hji]
      rfl
    exact AutomorphicForm.trace_levelRep_eq_zero_of_eq_one_at_placeFamily
      (FinPlace.ofAbovePrimeDividing D.piM D.levelPrime) (D.spaceW D.m)
      (Exchange.weightsOfRegularParameter_spec D.hasGap_signsY_paramW)
      (D.classAut_eq_bot_of_le_chosenLevel le_rfl D.nat_le_of_hasLogBound) j
      (D.classAut_eq_bot_of_le_levelOf_chosenPlace j le_rfl D.nat_le_of_hasLogBound)
      _ h_ne h_trivial
  have h_e₀ : ρ.asAlgebraHom (piTensorElem good) = ρ₀.asAlgebraHom D.e₀ := by
    have h_coeff_eq (s : ∀ i, primeGroup i) :
        (piTensorElem good).coeff s = D.e₀.coeff (levelEquiv.symm s) := by
      simp [good, e₀, goodTupleFamilies, tupleIdem, prod_univ_sum, Fintype.prod_sigma, levelEquiv,
        Sigma.uncurry]
      rfl
    simp_rw [asAlgebraHom_eq_sum]
    refine Fintype.sum_equiv levelEquiv.symm.toEquiv _ _ fun s ↦ ?_
    rw [h_coeff_eq]
    rfl
  have h_idem (i : Fin 2) : IsIdempotentElem (good i) :=
    (isCentralProj_sum_tupleIdem : IsCentralProj (good i)).isIdempotentElem
  have h_b : 1000 ≤ D.b := D.le_of_hasLogBound
  have h_bsmall : (D.b ^ 8)⁻¹ < 1 := by grw [← h_b]; norm_num
  have h_total_loss : (D.b ^ 8)⁻¹ / 2 + (D.b ^ 8)⁻¹ / 2 < 1 := by linarith only [h_bsmall]
  have h_dim : 0 < finrank ℂ W := by
    have h_weight := Exchange.weightsOfRegularParameter_spec D.hasGap_signsY_paramW
    have h_free (x : Gf D.E D.RowIndex) :
        classAut (stdSpace D.E D.RowIndex).embFin.range D.chosenLevel x = ⊥ :=
      D.classAut_eq_bot_of_le_chosenLevel le_rfl D.nat_le_of_hasLogBound x
    rw [← (Space.algFormEquiv (D.spaceW D.m) h_weight D.chosenLevel).finrank_eq]
    exact finrank_levelSpace_smoothFormRep_pos
      (e := (stdSpace D.E D.RowIndex).embFin)
      (ρ := (stdSpace D.E D.RowIndex).weightRep
        (Exchange.regularParameterColumns D.paramW) (Exchange.regularParameterDetExp D.paramW))
      (χ := 1) h_free (finrank_pos_iff.2 inferInstance)
  have h_positive : 0 < finrank ℂ (ρ₀.asAlgebraHom D.e₀).range := by
    rw [← h_e₀]
    exact Representation.finrank_range_piTensorElem_pos ρ good h_idem h_trace_ne
      (fun _ ↦ (D.b ^ 8)⁻¹ / 2) h_coeff h_total_loss h_dim
  exact h_positive

/-- The good target forms have nonzero dimension. The definite-space comparison transfers the
positive dimension obtained from the two prime projectors. -/
lemma finrank_targetForm_ne_zero : finrank ℂ D.TargetForm ≠ 0 := by
  let j : D.LiftIndex := ⟨D.m, D.nat_le_of_hasLogBound, le_rfl⟩
  have h_eq := D.targetDim_eq_finrank_goodForm_spaceW j
  exact (h_eq.trans_ne D.finrank_goodForm_spaceW_pos.ne')

/-- The good target forms have positive dimension. -/
lemma targetDim_pos : 0 < D.targetDim := D.finrank_targetForm_ne_zero.pos

end New.Data

end
