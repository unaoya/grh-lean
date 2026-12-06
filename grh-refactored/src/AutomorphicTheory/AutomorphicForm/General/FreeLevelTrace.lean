module

public import AutomorphicTheory.AutomorphicForm.General.FreeLevelCoordinates
public import Mathlib.LinearAlgebra.Trace

/-!
# Trace of a translation at a free level

In the coordinates given by evaluation at double-coset representatives, right
translation moving every class has zero diagonal blocks and hence zero trace.
-/

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule ThetaFunction UnitaryGroups Weil

@[expose] public section


namespace AutomorphicForm

open DoubleCoset Filter Function LinearMap Module HasFiniteType

variable {G Γ W : Type*} [Group G] [Group Γ] [TopologicalSpace G] [IsTopologicalGroup G]
  {K : Subgroup G} {e : Γ →* G} [Fact (Injective e)] [HasFiniteType e.range K]
  [AddCommGroup W] [Module ℂ W] {ρ : Representation ℂ Γ W}
  {χ : K →* ℂ} [Fact (χ =ᶠ[nhds 1] 1)]

/-- Right translation by an element moving every double coset has trace zero
on the forms of a free level, when that translation preserves the space of forms. -/
theorem trace_eq_zero_of_rightTranslation_moves_classes [Module.Finite ℂ W]
    (h_free : ∀ x : G, classAut e.range K x = ⊥) (a : G)
    (h_move : ∀ x : G, DoubleCoset.mk e.range K x ≠ DoubleCoset.mk e.range K (x * a))
    (T : End ℂ (levelSpace (smoothFormRep e ρ) K χ))
    (h_translate : ∀ (φ : levelSpace (smoothFormRep e ρ) K χ) (x : G),
      (T φ).val.val x = φ.val.val (x * a)) :
    LinearMap.trace ℂ _ T = 0 := by
  classical
  let C := DoubleCosets e.range K
  let _ : Fintype C := Fintype.ofFinite C
  let coords : levelSpace (smoothFormRep e ρ) K χ ≃ₗ[ℂ] C → W :=
    freeLevelEquiv e ρ χ h_free (r := fun c ↦ c.out) DoubleCoset.out_eq'
  let action := coords.conj T
  have h_diagonal (c : C) :
      LinearMap.proj c ∘ₗ action ∘ₗ LinearMap.single ℂ (fun _ : C ↦ W) c = 0 := by
    refine LinearMap.ext fun w ↦ ?_
    let φ := coords.symm (Pi.single c w)
    have h_value : (T φ).val.val c.out = 0 := by
      rw [h_translate]
      let d : C := DoubleCoset.mk e.range K (c.out * a)
      have h_cd : c ≠ d := by
        simpa only [DoubleCoset.out_eq'] using h_move c.out
      have h_class : DoubleCoset.mk e.range K d.out =
          DoubleCoset.mk e.range K (c.out * a) := DoubleCoset.out_eq' d
      obtain ⟨_, ⟨γ, rfl⟩, k, hk, h_eq⟩ := DoubleCoset.eq.1 h_class
      have h_coord : coords φ d = 0 := by
        simp only [φ, LinearEquiv.apply_symm_apply, Pi.single_eq_of_ne h_cd.symm]
      have h_zero : φ.val.val d.out = 0 := h_coord
      rw [h_eq, levelSpace_smoothFormRep_apply φ.property γ d.out ⟨k, hk⟩, h_zero, map_zero, smul_zero]
    exact h_value
  have h_split : action =
      ∑ c : C, (action ∘ₗ LinearMap.single ℂ (fun _ : C ↦ W) c) ∘ₗ LinearMap.proj c := by
    refine LinearMap.ext fun v ↦ ?_
    simp only [LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply, LinearMap.single_apply]
    rw [← map_sum, LinearMap.sum_single_apply]
  have h_trace : LinearMap.trace ℂ (C → W) action = 0 := by
    rw [h_split, map_sum]
    refine Finset.sum_eq_zero fun c _ ↦ ?_
    rw [LinearMap.trace_comp_comm', h_diagonal c, map_zero]
  exact (LinearMap.trace_conj' T coords).symm.trans h_trace

end AutomorphicForm

end
