module

public import AutomorphicTheory.AutomorphicForm.Adelic.AutomorphicForms.AutomorphicAsAlgebraic
public import AutomorphicTheory.AutomorphicForm.General.FreeLevelTrace
public import Representations.UnitaryGroups.Adelic.UnitaryArithmetic.CongruenceLevels

/-!
# The class action at a principal level

A nonidentity residue element that is trivial at the places in one free
principal level moves every principal-level class. This controls the trace on
forms through evaluation at class representatives.
-/

open DiscreteSeries NumberField NumberFields UnitaryGroups

@[expose] public section


noncomputable section

namespace AutomorphicForm

open Module Subgroup

variable {E : Type} [Field E] [CMType E] {n : Type} [Fintype n] [DecidableEq n]
  {I : Type} {J : I → Type} (w : (Σ i, J i) → FinPlace E)

/-- A lift with nonidentity reduction and trivial reduction at one free principal
level moves every class at the principal level of the full family. -/
private lemma principalClass_mul_ne_of_trivial_at_placeFamily (i : I)
    (h_free_at : ∀ g : Gf E n, classAut stdRatPoints (levelOf (fun u : J i ↦ w ⟨i, u⟩) ⊥) g = ⊥)
    (a : stdLevel E n) (ha : stdLevel.reduceFamily w a ≠ 1)
    (h_trivial : ∀ u : J i, stdLevel.reduceFamily w a ⟨i, u⟩ = 1)
    (x : Gf E n) :
    DoubleCoset.mk stdRatPoints (levelOf w ⊥) x ≠
      DoubleCoset.mk stdRatPoints (levelOf w ⊥) (x * a.val) := by
  intro h_fix
  obtain ⟨γ, hγ, k, hk, h_eq⟩ := DoubleCoset.eq.1 h_fix
  obtain ⟨hk_int, hk_red⟩ := mem_levelOf.1 hk
  let kLift : stdLevel E n := ⟨k, hk_int⟩
  have hk_one : stdLevel.reduceFamily w kLift = 1 := mem_bot.1 hk_red
  have h_level : (a * kLift⁻¹).val ∈ levelOf (fun u : J i ↦ w ⟨i, u⟩) ⊥ := by
    refine mem_levelOf.2 ⟨(a * kLift⁻¹).property, mem_bot.2 (funext fun u ↦ ?_)⟩
    have h_reduction : stdLevel.reduceFamily w (a * kLift⁻¹) ⟨i, u⟩ = 1 := by
      rw [map_mul, map_inv, hk_one]
      simpa using h_trivial u
    exact h_reduction
  have h_conj : x⁻¹ * γ * x = (a * kLift⁻¹).val := by
    calc
      _ = x⁻¹ * (γ * x * k) * k⁻¹ := by group
      _ = a.val * k⁻¹ := by rw [← h_eq]; group
      _ = _ := rfl
  have h_mem : x⁻¹ * γ * x ∈ levelOf (fun u : J i ↦ w ⟨i, u⟩) ⊥ := h_conj.symm ▸ h_level
  have h_aut : γ ∈ classAut stdRatPoints (levelOf (fun u : J i ↦ w ⟨i, u⟩) ⊥) x :=
    ⟨hγ, h_mem⟩
  have hγ_one : γ = 1 := mem_bot.1 (h_free_at x ▸ h_aut)
  have h_val : a.val = k := by simpa [hγ_one] using h_eq
  have ha_eq : a = kLift := Subtype.ext h_val
  exact ha (ha_eq.symm ▸ hk_one)

variable [Finite (Σ i, J i)] [IsConjApart w] {signs : n → ℤˣ} (V : Space E n signs) [V.IsStd]
  {l : InfinitePlace E → n → ℤ} {κ : InfinitePlace E → ℕ → ℕ} {e : InfinitePlace E → ℤ}

/-- A nonidentity residue element that is trivial on a free principal sublevel
has trace zero on the forms of the full principal level. -/
theorem trace_levelRep_eq_zero_of_eq_one_at_placeFamily
    (h_weight : IsHCParam (n := n) κ e l)
    (h_free : ∀ g : Gf E n, classAut stdRatPoints (levelOf w ⊥) g = ⊥)
    (i : I)
    (h_free_at : ∀ g : Gf E n, classAut stdRatPoints (levelOf (fun u : J i ↦ w ⟨i, u⟩) ⊥) g = ⊥)
    (s : ∀ u, GL n (ResField (w u))) (hs : s ≠ 1) (h_trivial : ∀ u : J i, s ⟨i, u⟩ = 1) :
    LinearMap.trace ℂ _
      (levelRep (w := w) (H := ⊥) (V.formRep (typeKernel l signs)) 1 (MonoidHom.id _) (by simp) s) = 0 := by
  classical
  let K : Subgroup (Gf E n) := levelOf w ⊥
  let a : stdLevel E n := liftResidue (w := w) s
  let T := levelRep (w := w) (H := ⊥) (V.formRep (typeKernel l signs)) 1 (MonoidHom.id _) (by simp) s
  have ha : stdLevel.reduceFamily w a = s := reduceFamily_liftResidue s
  have h_move (x : Gf E n) :
      DoubleCoset.mk stdRatPoints K x ≠ DoubleCoset.mk stdRatPoints K (x * a.val) :=
    principalClass_mul_ne_of_trivial_at_placeFamily w i h_free_at a (ha.symm ▸ hs)
      (by simpa [ha] using h_trivial) x
  let analytic := Space.algFormEquiv V h_weight K
  let action := analytic.symm.conj T
  have h_translate (φ : levelSpace (algFormRep κ e) K) (x : Gf E n) :
      (action φ).val.val x = φ.val.val (x * a.val) := by
    calc
      _ = (V.toAlgForm h_weight (V.formRep _ a.val (analytic φ).val)).val x := rfl
      _ = (V.toAlgForm h_weight (analytic φ).val).val (x * a.val) := by
        rw [Space.toAlgForm_formRep]
        rfl
      _ = _ := congrArg (fun y : levelSpace (algFormRep κ e) K ↦ y.val.val (x * a.val))
        (analytic.symm_apply_apply φ)
  exact (LinearMap.trace_conj' _ analytic.symm).symm.trans
    (trace_eq_zero_of_rightTranslation_moves_classes
      (e := (stdSpace E n).embFin) (ρ := (stdSpace E n).weightRep κ e) (χ := 1)
      h_free a.val h_move action h_translate)

end AutomorphicForm

end
