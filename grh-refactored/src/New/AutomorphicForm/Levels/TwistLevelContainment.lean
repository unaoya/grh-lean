module

public import New.AutomorphicForm.Levels.TwistLevels

/-!
# The chosen level and trivial components at twisting places

Reduction at the chosen places and trivial components on the support of a tame twist give
trivial reduction at all of its level places.
-/

open New Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section

noncomputable section

namespace New.Data

open Gf stdLevel
open scoped NumberField

variable {P : Parameters} (D : Data P)

/-- Let `ϑ` be a tame character: an automorphic character of `U(1)` of weight `0` whose tame part, a
family of characters of the residue fields, is trivial outside the finite set of places `ϑ.Q`. Let
`g` in the finite adelic unitary group indexed by `n` be integral with reduction `1` at the chosen
places (`D.chosenLevel`) and have component `1` at the places of `ϑ.Q` (`trivialOn`). Then `g` is
integral with reduction `1` at all places of `D.levelPlaces ϑ`, which are the chosen places and
those of `ϑ.Q`: it lies in `levelOf` at these places for the trivial group `⊥` of reductions. -/
lemma chosenLevel_inf_trivialOn_le (ϑ : D.TameChar) {n : Type} [Fintype n] [DecidableEq n] :
    D.chosenLevel (n := n) ⊓ trivialOn n ϑ.Q ≤ levelOf (n := n) (D.levelPlaces ϑ).placeAt ⊥ := by
  rintro g ⟨hg_level, hg_trivial⟩
  obtain ⟨hg_integral, h_red⟩ : ∃ hg_integral : g ∈ stdLevel D.E n,
      reduceFamily D.chosenPlace ⟨g, hg_integral⟩ ∈ (⊥ : Subgroup _) :=
    mem_levelOf.1 hg_level
  rw [Subgroup.mem_bot] at h_red
  refine mem_levelOf.2 ⟨hg_integral, Subgroup.mem_bot.2 ?_⟩
  ext1 (w | w)
  · -- At the chosen places the reduction is `1`, as `g` lies in `D.chosenLevel`.
    exact congrFun h_red w
  · -- At the places of `ϑ.Q` the component itself is `1`.
    exact reduceAt_eq_one_of_atPlace (mem_trivialOn.1 hg_trivial w.val w.property)

end New.Data
