module

public import AutomorphicTheory.AutomorphicForm.Adelic.AutomorphicForms.HeckeEigenforms
public import AutomorphicTheory.AutomorphicForm.Adelic.AutomorphicForms.PAdicGauge
public import NumberTheory.ProductFormula.PrimePadicIso

/-!
# Evaluation coordinates at a level

When the double-coset stabilizers are trivial, evaluation on representatives gives
coordinates for automorphic forms and yields the dimension formula. Representatives integral
above a prime also give a coordinate criterion for integrality.
-/

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule ThetaFunction UnitaryGroups Weil

@[expose] public section


open ProductFormula

namespace AutomorphicForm

open DoubleCoset Filter Function Module HasFiniteType

variable {G Γ W : Type*} [Group G] [Group Γ] [TopologicalSpace G] [IsTopologicalGroup G]
  {K : Subgroup G} {e : Γ →* G} [Fact (Injective e)] [HasFiniteType e.range K]
  [AddCommGroup W] [Module ℂ W] {ρ : Representation ℂ Γ W}
  {χ : K →* ℂ} [Fact (χ =ᶠ[nhds 1] 1)]

/-- The class coordinate of a form is its value at the chosen representative. -/
@[simp] theorem freeLevelEquiv_apply (h_free : ∀ x : G, classAut e.range K x = ⊥)
    {r : DoubleCosets e.range K → G}
    (hr : ∀ c : DoubleCosets e.range K, DoubleCoset.mk e.range K (r c) = c)
    (φ : levelSpace (smoothFormRep e ρ) K χ) (c : DoubleCosets e.range K) :
    freeLevelEquiv e ρ χ h_free hr φ c = φ.val.val (r c) :=
  rfl

/-- A free level has a positive-dimensional space of forms if the weight space does. -/
theorem finrank_levelSpace_smoothFormRep_pos [Module.Finite ℂ W]
    (h_free : ∀ x : G, classAut e.range K x = ⊥) (h_weight : 0 < finrank ℂ W) :
    0 < finrank ℂ (levelSpace (smoothFormRep e ρ) K χ) := by
  rw [finrank_levelSpace_smoothFormRep h_free]
  exact Nat.mul_pos Nat.card_pos h_weight

end AutomorphicForm

namespace AutomorphicForm.LevelPlaces

open DoubleCoset NumberField LevelForm

variable {E n : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n]
  {S : LevelPlaces E} {H : Subgroup (∀ i : S.ChosenIndex ⊕ S.TwistIndex, GL n (ResField (S.placeAt i)))}
  {χ : H →* ℂ} {κ : InfinitePlace E → ℕ → ℕ} {e : InfinitePlace E → ℤ}

/-- Evaluate at each selected double-coset representative and take the Weyl coordinates. -/
noncomputable def valueCoordAt (r : StdClasses (levelOf S.placeAt H) → Gf E n) :
    S.LevelForm H χ κ e →ₗ[ℂ] ValueIndex H κ → ℂ :=
  LinearMap.pi fun i ↦ LinearMap.proj i.2 ∘ₗ Rows.evalForm (r i.1)

/-- A form is integral at `ι` exactly when its coordinates at representatives integral above
`ι.prime` have absolute value at most one. -/
lemma mem_integralForm_iff_norm_valueCoordAt_le_one
    (ι : PrimePadicIso) {r : StdClasses (levelOf S.placeAt H) → Gf E n}
    (hr : ∀ x, DoubleCoset.mk stdRatPoints (levelOf S.placeAt H) (r x) = x)
    (hr_int : ∀ x, r x ∈ integralAbove n (ι.prime : ℕ)) (φ : S.LevelForm H χ κ e) :
    φ ∈ IntegralForm ι.place ↔
      ∀ j : ValueIndex H κ, ‖ι.iso (valueCoordAt r φ j)‖ ≤ 1 := by
  let : PadicPlace ι.prime := ι.place
  constructor
  · intro hφ j
    exact (ι.norm_place _).symm.trans_le
      ((weylGauge_le_one_iff (φ (r j.1)) (hr_int j.1)).1 (hφ (r j.1)) j.2)
  · intro h g
    obtain ⟨c, γ, u, rfl⟩ := exists_eq_map_mul_rep_mul stdEmbFin _ hr g
    have hu : (u : Gf E n) ∈ integralAbove n (ι.prime : ℕ) :=
      stdLevel_le_localLevel (levelOf_le_stdLevel u.property)
    let g₁ : Gf E n := stdEmbFin γ * r c
    let g₂ : Gf E n := g₁ * (u : Gf E n)
    let v := (stdSpace E n).weightRep κ e γ (φ (r c))
    let a : ℂ := (χ.comp (levelOf.reduction S.placeAt H)) u
    have hv : φ g₂ = a • v := levelSpace_smoothFormRep_apply φ.property γ (r c) u
    have h_norm : ‖ι.place.ιₚ a‖ = 1 :=
      (ι.place.ιₚ.isOfFinOrder (isOfFinOrder_level_char (χ := χ) u)).norm_eq_one
    have h_gauge : weylGauge κ e (r c) (φ (r c)) ≤ 1 :=
      (weylGauge_le_one_iff _ (hr_int c)).2 fun i ↦ (ι.norm_place _).trans_le (h (c, i))
    calc weylGauge κ e g₂ (φ g₂) = weylGauge κ e g₂ (a • v) :=
          congrArg (weylGauge κ e g₂) hv
      _ = ‖ι.place.ιₚ a‖ * weylGauge κ e g₂ v := weylGauge_smul g₂ a
      _ = weylGauge κ e g₂ v := by rw [h_norm, one_mul]
      _ = weylGauge κ e g₁ v := weylGauge_mul_of_mem_integralAbove g₁ hu
      _ = weylGauge κ e (r c) (φ (r c)) := weylGauge_embFin (r c) γ
      _ ≤ 1 := h_gauge

end AutomorphicForm.LevelPlaces

end
