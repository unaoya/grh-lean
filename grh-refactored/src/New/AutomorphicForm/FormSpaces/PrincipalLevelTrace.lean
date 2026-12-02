module

public import New.AutomorphicForm.FormSpaces.PrincipalLevelDimension
public import New.AutomorphicForm.General.FreeLevelTrace
public import New.AutomorphicForm.Levels.SourceForms

/-!
# The class action at a principal level

A nonidentity residue element that is trivial at one of the two level primes
moves every principal-level class. On a definite space this controls the trace
on principal-level forms through evaluation at class representatives.
-/

@[expose] public section

noncomputable section

namespace New.Data

open Module Subgroup

variable {P : Parameters} (D : Data P)

/-- The dimension of the source is positive, by the dimension formula at its free level. -/
theorem finrank_sourceForm_pos : 0 < finrank ℂ D.SourceForm := by
  have h_dim : finrank ℂ D.SourceForm =
      Nat.card (StdClasses (D.levelX 0)) * Nat.card (WeylIndex (D.X 0) D.columnCount) := by
    simp [Space.finrank_levelSpace_formTranslation (stdSpace D.E (D.X 0))
      (D.columnCount, D.lastEntry 0) 1 D.classAut_levelX_zero_eq_bot]
  rw [h_dim]
  exact Nat.mul_pos Nat.card_pos Nat.card_pos

/-- A lift with nonidentity reduction and trivial reduction at the chosen places over one
of the two level primes moves each class of the common principal level. -/
private lemma principalClass_mul_ne_of_trivial_at_levelPrime (i : Fin 2)
    (a : stdLevel D.E D.RowIndex) (ha : stdLevel.reduceFamily D.chosenPlace a ≠ 1)
    (h_trivial : ∀ w : D.ChosenPlace i, stdLevel.reduceFamily D.chosenPlace a ⟨i, w⟩ = 1)
    (x : Gf D.E D.RowIndex) :
    DoubleCoset.mk stdRatPoints D.chosenLevel x ≠
      DoubleCoset.mk stdRatPoints D.chosenLevel (x * a.val) := by
  intro h_fix
  obtain ⟨γ, hγ, k, hk, h_eq⟩ := DoubleCoset.eq.1 h_fix
  obtain ⟨hk_int, hk_red⟩ := mem_levelOf.1 hk
  let kLift : stdLevel D.E D.RowIndex := ⟨k, hk_int⟩
  have hk_one : stdLevel.reduceFamily D.chosenPlace kLift = 1 := mem_bot.1 hk_red
  let K : Subgroup (Gf D.E D.RowIndex) :=
    levelOf (fun w : D.ChosenPlace i ↦ w.val) ⊥
  have h_level : (a * kLift⁻¹).val ∈ K := by
    refine mem_levelOf.2 ⟨(a * kLift⁻¹).property, mem_bot.2 (funext fun w ↦ ?_)⟩
    change stdLevel.reduceFamily D.chosenPlace (a * kLift⁻¹) ⟨i, w⟩ = 1
    rw [map_mul, map_inv, hk_one]
    simpa using h_trivial w
  have h_conj : x⁻¹ * γ * x = (a * kLift⁻¹).val := by
    change x⁻¹ * γ * x = a.val * k⁻¹
    calc
      _ = x⁻¹ * (γ * x * k) * k⁻¹ := by group
      _ = a.val * k⁻¹ := by rw [← h_eq]; group
  have h_aut : γ ∈ classAut stdRatPoints K x := by
    refine ⟨hγ, ?_⟩
    change x⁻¹ * γ * x ∈ K
    rwa [h_conj]
  have h_free : classAut stdRatPoints K x = ⊥ :=
    D.classAut_eq_bot_of_le_levelOf_chosenPlace i le_rfl D.nat_le_of_hasLogBound x
  have hγ_one : γ = 1 := mem_bot.1 (h_free ▸ h_aut)
  have ha_eq : a = kLift := by
    apply Subtype.ext
    change a.val = k
    simpa [hγ_one] using h_eq
  exact ha (ha_eq.symm ▸ hk_one)

/-- A nonidentity element with trivial reduction at one level prime has trace zero on the
principal-level forms of the definite space. Its lift moves every class, so every diagonal
block in the coordinates given by evaluation at class representatives vanishes. -/
theorem trace_principalRep_spaceW_eq_zero_of_eq_one_at_levelPrime
    (i : Fin 2) (s : D.chosenGL) (hs : s ≠ 1)
    (h_trivial : ∀ w : D.ChosenPlace i, s ⟨i, w⟩ = 1) :
    LinearMap.trace ℂ (D.PrincipalForm (D.spaceW D.m))
      (D.principalRep (D.spaceW D.m) s) = 0 := by
  classical
  let V := D.spaceW D.m
  let κ := Exchange.regularParameterColumns D.paramW
  let e := Exchange.regularParameterDetExp D.paramW
  let K : Subgroup (Gf D.E D.RowIndex) := D.chosenLevel
  let a : stdLevel D.E D.RowIndex := liftResidue (w := D.chosenPlace) s
  have ha : stdLevel.reduceFamily D.chosenPlace a = s := reduceFamily_liftResidue s
  have h_move (x : Gf D.E D.RowIndex) :
      DoubleCoset.mk stdRatPoints K x ≠ DoubleCoset.mk stdRatPoints K (x * a.val) :=
    D.principalClass_mul_ne_of_trivial_at_levelPrime i a (ha.symm ▸ hs) (by simpa [ha] using h_trivial) x
  have h_free (x : Gf D.E D.RowIndex) : classAut stdRatPoints K x = ⊥ :=
    D.classAut_eq_bot_of_le_chosenLevel le_rfl D.nat_le_of_hasLogBound x
  have h_weight := Exchange.weightsOfRegularParameter_spec D.hasGap_signsY_paramW
  let analytic := Space.algFormEquiv V h_weight K
  let action := analytic.symm.conj (D.principalRep V s)
  have h_translate (φ : levelSpace (algFormRep κ e) K) (x : Gf D.E D.RowIndex) :
      (analytic.symm ((D.principalRep V s) (analytic φ))).val.val x = φ.val.val (x * a.val) := by
    change (V.toAlgForm h_weight
      (V.formRep _ a.val (analytic φ).val)).val x = _
    rw [Space.toAlgForm_formRep]
    change (analytic.symm (analytic φ)).val.val (x * a.val) = _
    rw [LinearEquiv.symm_apply_apply]
  exact (LinearMap.trace_conj' _ analytic.symm).symm.trans
    (trace_eq_zero_of_rightTranslation_moves_classes
      (e := (stdSpace D.E D.RowIndex).embFin)
      (ρ := (stdSpace D.E D.RowIndex).weightRep κ e) (χ := 1)
      h_free a.val h_move action h_translate)

end New.Data

end
