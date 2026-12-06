module

public import AutomorphicTheory.AutomorphicForm.Adelic.AutomorphicForms.Basic
public import AutomorphicTheory.ThetaLift.Grid.Paths

/-!
# Maps of automorphic forms along grid paths

The maps on the steps of the grid compose along a monotone path. The spaces at the nodes and
archimedean types of the forms remain explicit in the source and target of each map.
-/

open NumberFields UnitaryGroups

@[expose] public section


open Exchange

namespace ThetaLift

variable {E : Type} [Field E] [CMType E] {ι : ℕ → ℕ → Type}
  [∀ a b, Fintype (ι a b)] [∀ a b, DecidableEq (ι a b)]
  {s : (a b : ℕ) → ι a b → ℤˣ} {a₀ b₀ a b a' b' : ℕ}
  (V : ∀ a b, Space E (ι a b) (s a b)) (κ : ∀ a b, GInf E (s a b) → ℂ)
  (downMap : ∀ a b, (V a (b + 1)).Form (κ a (b + 1)) →ₗ[ℂ] (V a b).Form (κ a b))
  (rightMap : ∀ a b, (V a b).Form (κ a b) →ₗ[ℂ] (V (a + 1) b).Form (κ (a + 1) b))

/-- The map of forms along a path composes the given maps of forms along its steps. -/
noncomputable def gridPathFormMap : ∀ {a b : ℕ}, GridPath a₀ b₀ a b →
    (V a₀ b₀).Form (κ a₀ b₀) →ₗ[ℂ] (V a b).Form (κ a b)
  | _, _, .nil => .id
  | a, b, .down p => downMap a b ∘ₗ gridPathFormMap p
  | _, b, .right (a := a) p => rightMap a b ∘ₗ gridPathFormMap p

/-- Concatenation of paths composes their maps of forms. -/
lemma gridPathFormMap_append (p : GridPath a₀ b₀ a b) (q : GridPath a b a' b') :
    gridPathFormMap V κ downMap rightMap (p.append q) =
      (gridPathFormMap V κ downMap rightMap q).comp (gridPathFormMap V κ downMap rightMap p) := by
  induction q with
  | nil => simp [GridPath.append, gridPathFormMap]
  | down q ih | right q ih => simp [GridPath.append, gridPathFormMap, ih, LinearMap.comp_assoc]

/-- The path map depends only on the maps on the edges traversed. -/
lemma gridPathFormMap_congr {z : Bool}
    {downMap' : ∀ a b, (V a (b + 1)).Form (κ a (b + 1)) →ₗ[ℂ] (V a b).Form (κ a b)}
    {rightMap' : ∀ a b, (V a b).Form (κ a b) →ₗ[ℂ] (V (a + 1) b).Form (κ (a + 1) b)}
    (p : GridPath a₀ b₀ a b)
    (h_down : ∀ i j, ThetaLift.columnEdge z i j ∈ p.edges z → downMap i j = downMap' i j)
    (h_right : ∀ i j, ThetaLift.rowEdge z i j ∈ p.edges z → rightMap i j = rightMap' i j) :
    gridPathFormMap V κ downMap rightMap p = gridPathFormMap V κ downMap' rightMap' p := by
  induction p with
  | nil => rfl
  | @down i j p ih =>
    have h_step := h_down i j (by simp [GridPath.edges])
    have h_previous := ih (fun _ _ h ↦ h_down _ _ (Finset.mem_insert_of_mem h))
      (fun _ _ h ↦ h_right _ _ (Finset.mem_insert_of_mem h))
    rw [gridPathFormMap, gridPathFormMap, h_step, h_previous]
  | @right i j p ih =>
    have h_step := h_right i j (by simp [GridPath.edges])
    have h_previous := ih (fun _ _ h ↦ h_down _ _ (Finset.mem_insert_of_mem h))
      (fun _ _ h ↦ h_right _ _ (Finset.mem_insert_of_mem h))
    rw [gridPathFormMap, gridPathFormMap, h_step, h_previous]

end ThetaLift

end
