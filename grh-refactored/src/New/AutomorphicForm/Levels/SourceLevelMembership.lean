module

public import AutomorphicTheory.AutomorphicForm.LocalGL.HeckeGL
public import New.AutomorphicForm.Levels.SourceLevel

/-!
# Membership in the level of the source spaces

Membership in `levelX` amounts to membership in the chosen level and last-row congruences at the places of `piN`.
-/

open New Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section

noncomputable section

namespace New

open NumberField Matrix Finset Fintype Submodule Space

namespace Data

open Valued Subgroup

/-- Let `D` be admissible data, with CM field `E = D.E` and integer `π = D.piN` of `E` with `π π̄`
prime. The chain of theta lifts passes through hermitian spaces `X_j` of rank `D.n j`, with basis
indexed by `D.X j` and last index `Sum.inr ()`. An element `k` of the finite adelic unitary group
`Gf D.E (D.X j)` of `X_j` lies in the level `D.levelX j` if and only if it lies in `D.chosenLevel`
and, at every prime `w` dividing `π`, the last row of `k_w - 1` vanishes modulo `w`. Here
`k_w = k.atPlace w` is the component of `k` at `w`, and `v` is the valuation of the completion
`E_w`, which gives a uniformizer the value `exp (-1)`. -/
lemma mem_levelX {P : Parameters} (D : Data P) {j : ℕ} {k : Gf D.E (D.X j)} :
    k ∈ D.levelX j ↔
      k ∈ D.chosenLevel ∧
      ∀ w ∈ D.piNPlaces, ∀ b : D.X j,
        v (((k.atPlace w).val - 1) (Sum.inr ()) b) ≤ WithZero.exp (-1) := by
  rw [levelX, mem_lastRowCongruenceLevel]
  refine and_congr_right fun hk ↦ ?_
  have h_int : k ∈ stdLevel D.E (D.X j) := levelOf_le_stdLevel hk
  -- Besides integrality, membership says that each entry of the last row of `k - 1` lies in `(π)`.
  have h_cong : k.val ∈ congruenceGL (Ô D.E ∙ algebraMap (𝓞 D.E) (𝔸f D.E) D.piN) Sum.inr ↔
      ∀ b : D.X j, (k.val.val - 1) (Sum.inr ()) b ∈ Ô D.E ∙ algebraMap (𝓞 D.E) (𝔸f D.E) D.piN :=
    ⟨fun h b ↦ h.2 () b, fun h ↦ ⟨h_int, fun _ ↦ h⟩⟩
  have h_entry (b : D.X j) :
      (k.val.val - 1) (Sum.inr ()) b ∈ Ô D.E ∙ algebraMap (𝓞 D.E) (𝔸f D.E) D.piN ↔
        ∀ w ∈ D.piNPlaces, v (((k.atPlace w).val - 1) (Sum.inr ()) b) ≤ WithZero.exp (-1) := by
    rw [sub_one_mem_span_iff_atPlace h_int]
    simp +contextual only [piNPlaces, mem_placesDividingLevelGenerator, D.intValuation_piN]
  rw [h_cong, forall_congr' h_entry]
  tauto

end Data

end New

end
