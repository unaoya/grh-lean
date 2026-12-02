module

public import New.AutomorphicForm.FormSpaces.PrincipalLevelTrace
public import New.AutomorphicForm.FormSpaces.GoodFormMultiplicities
public import New.YoungDiagram.BadTypeCoefficients

/-!
# Positive dimension of the good level

At the definite space the trace of each complementary projector is computed
from its coefficient at the identity. The sum of the two dimensions discarded
is smaller than the principal-level dimension.
-/

@[expose] public section

noncomputable section

namespace New.Data

open Finset Fintype LinearMap Module Representation

variable {P : Parameters} (D : Data P)

private lemma finrank_principalForm_spaceW_pos :
    0 < finrank ℂ (D.PrincipalForm (D.spaceW D.m)) := by
  have h_weight := Exchange.weightsOfRegularParameter_spec D.hasGap_signsY_paramW
  have h_free (x : Gf D.E D.RowIndex) :
      classAut (stdSpace D.E D.RowIndex).embFin.range D.chosenLevel x = ⊥ :=
    D.classAut_eq_bot_of_le_chosenLevel le_rfl D.nat_le_of_hasLogBound x
  rw [← (Space.algFormEquiv (D.spaceW D.m) h_weight D.chosenLevel).finrank_eq,
    Space.finrank_levelSpace_formTranslation (stdSpace D.E D.RowIndex)
      (Exchange.regularParameterColumns D.paramW, Exchange.regularParameterDetExp D.paramW)
      1 h_free]
  exact Nat.mul_pos Nat.card_pos (finrank_pos_iff.2 inferInstance)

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
  let proj (i : Fin 2) : End ℂ W := (primeRep i).asAlgebraHom (good i)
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
    exact D.trace_principalRep_spaceW_eq_zero_of_eq_one_at_levelPrime j _ h_ne h_trivial
  have h_trace_bad (i : Fin 2) :
      LinearMap.trace ℂ W (1 - proj i) = (1 - good i).coeff 1 * finrank ℂ W := by
    change LinearMap.trace ℂ W (1 - (primeRep i).asAlgebraHom (good i)) = _
    rw [← map_one (primeRep i).asAlgebraHom, ← map_sub, asAlgebraHom_eq_sum, map_sum,
      Fintype.sum_eq_single (1 : primeGroup i)]
    · simp [LinearMap.trace_one]
    · intro g hg
      simp [h_trace_ne i g hg]
  have h_loss (i : Fin 2) :
      (LinearMap.trace ℂ W (1 - proj i)).re ≤ ((D.b ^ 8)⁻¹ / 2) * finrank ℂ W := by
    rw [h_trace_bad]
    simpa [Complex.mul_re] using mul_le_mul_of_nonneg_right (h_coeff i)
      (Nat.cast_nonneg (α := ℝ) (finrank ℂ W))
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
  have h_factors (i : Fin 2) :
      ρ.asAlgebraHom (piTensorElem (Pi.mulSingle i (good i))) = proj i :=
    asAlgebraHom_piTensorElem_mulSingle i (good i)
  have h_split : good = Pi.mulSingle 0 (good 0) * Pi.mulSingle 1 (good 1) := by
    ext i : 1
    fin_cases i <;> simp
  have h_good : ρ₀.asAlgebraHom D.e₀ = proj 0 * proj 1 := by
    rw [← h_e₀, h_split, map_mul, map_mul, h_factors, h_factors]
  have h_comm : Commute (proj 0) (proj 1) := by
    let first : ∀ i, MonoidAlgebra ℂ (primeGroup i) := Pi.mulSingle 0 (good 0)
    let second : ∀ i, MonoidAlgebra ℂ (primeGroup i) := Pi.mulSingle 1 (good 1)
    have h_raw : Commute first second := by
      change first * second = second * first
      funext i
      fin_cases i <;> simp [first, second]
    rw [← h_factors 0, ← h_factors 1]
    exact (h_raw.map piTensorElem).map ρ.asAlgebraHom
  have h_compl_comm : Commute (1 - proj 0) (1 - proj 1) :=
    (Commute.one_right _).sub_right ((Commute.one_left _).sub_left h_comm)
  have h_idem (i : Fin 2) : IsIdempotentElem (proj i) := by
    have h : IsCentralProj (good i) := isCentralProj_sum_tupleIdem
    exact h.isIdempotentElem.map (primeRep i).asAlgebraHom
  have h_compl_trace : 0 ≤ (LinearMap.trace ℂ W ((1 - proj 0) * (1 - proj 1))).re := by
    have h : IsIdempotentElem ((1 - proj 0) * (1 - proj 1)) :=
      IsIdempotentElem.mul_of_commute h_compl_comm (h_idem 0).one_sub (h_idem 1).one_sub
    rw [(LinearMap.IsIdempotentElem.isProj_range _ h).trace]
    simp
  have h_dim_pos : 0 < (finrank ℂ W : ℝ) := Nat.cast_pos.2 D.finrank_principalForm_spaceW_pos
  have h_b : 1000 ≤ D.b := D.le_of_hasLogBound
  have h_bsmall : (D.b ^ 8)⁻¹ < 1 := by grw [← h_b]; norm_num
  have h_expand : proj 0 * proj 1 =
      1 - (1 - proj 0) - (1 - proj 1) + (1 - proj 0) * (1 - proj 1) := by noncomm_ring
  have h_positive : 0 < (LinearMap.trace ℂ W (ρ₀.asAlgebraHom D.e₀)).re := by
    rw [h_good, h_expand]
    simp only [map_add, map_sub, LinearMap.trace_one, Complex.add_re, Complex.sub_re, Complex.natCast_re]
    have h' (i : Fin 2) : (finrank ℂ W : ℝ) - (LinearMap.trace ℂ W (proj i)).re ≤
        ((D.b ^ 8)⁻¹ / 2) * finrank ℂ W := by
      simpa only [map_sub, LinearMap.trace_one, Complex.sub_re, Complex.natCast_re] using h_loss i
    nlinarith only [h' 0, h' 1, h_compl_trace, mul_pos (sub_pos.2 h_bsmall) h_dim_pos]
  have h_projector := LinearMap.IsIdempotentElem.isProj_range _
    (D.isCentralProj_e₀.isIdempotentElem.map ρ₀.asAlgebraHom)
  rw [h_projector.trace] at h_positive
  exact Nat.cast_pos.1 (by simpa only [Complex.natCast_re] using h_positive)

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
