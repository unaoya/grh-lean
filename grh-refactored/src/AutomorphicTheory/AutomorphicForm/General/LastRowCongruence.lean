module

public import Representations.UnitaryGroups.Adelic.UnitaryArithmetic.CongruenceLevels

/-!
# Congruence of the distinguished row in a unitary subgroup

The subgroup of `J` with `g - 1` in `aÔ` on the row indexed by `Sum.inr ()` contains the principal
level of `b` when `a ∣ b` and that principal level is contained in `J`.

## Relation to the literature

Source: undetermined.
-/

open Analysis ClassField Existence MatrixAlgebra NumberFields UnitaryGroups

@[expose] public section


noncomputable section

namespace AutomorphicForm

open NumberField Subgroup

variable {E n : Type*} [Field E] [NumberField E] [IsCMField E] [Fintype n] [DecidableEq n]

/-- The elements of `J` that are integral and have last row congruent to the last row
of the identity modulo `aÔ`. The last row is indexed by `Sum.inr ()`. -/
def lastRowCongruenceLevel (J : Subgroup (Gf E (n ⊕ Unit))) (a : 𝓞 E) :
    Subgroup (Gf E (n ⊕ Unit)) :=
  J ⊓ (congruenceGL (Ô E ∙ algebraMap (𝓞 E) (𝔸f E) a) Sum.inr).subgroupOf (U 1)

/-- Membership in the last-row congruence of `J` is membership in `J` and in the
integral general linear group with the specified row congruence. -/
@[simp] lemma mem_lastRowCongruenceLevel {J : Subgroup (Gf E (n ⊕ Unit))} {a : 𝓞 E}
    {g : Gf E (n ⊕ Unit)} : g ∈ lastRowCongruenceLevel J a ↔
      g ∈ J ∧ g.val ∈ congruenceGL (Ô E ∙ algebraMap (𝓞 E) (𝔸f E) a) Sum.inr :=
  Iff.rfl

/-- If `a ∣ b` and `K(b) ≤ J`, then `K(b)` satisfies the last-row congruence modulo `aÔ` in `J`. -/
lemma principalLevel_le_lastRowCongruenceLevel {J : Subgroup (Gf E (n ⊕ Unit))} {a b : 𝓞 E}
    (hJ : principalLevel (n ⊕ Unit) b ≤ J) (hab : a ∣ b) :
    principalLevel (n ⊕ Unit) b ≤ lastRowCongruenceLevel J a := by
  intro g hg
  have ha : g ∈ principalLevel (n ⊕ Unit) a := principalLevel_le_of_dvd hab hg
  exact mem_lastRowCongruenceLevel.2 ⟨hJ hg, ha.imp_right fun h _ j ↦ by simpa using h (.inr ()) j⟩

/-- Imposing a last-row congruence modulo `a ≠ 0` on a level `J` still gives a level. -/
lemma isLevel_lastRowCongruenceLevel (J : Subgroup (Gf E (n ⊕ Unit))) [IsLevel J]
    {a : 𝓞 E} (ha : a ≠ 0) : IsLevel (lastRowCongruenceLevel J a) := by
  have h_open : (J ⊓ principalLevel (n ⊕ Unit) a).IsOpen :=
    (IsLevel.isOpen (K := J)).inter (isOpen_principalLevel ha)
  refine ⟨inf_le_of_left_le IsLevel.le, isOpen_mono (fun g hg ↦ ?_) h_open⟩
  have h_row := principalLevel_le_lastRowCongruenceLevel (J := ⊤) le_top dvd_rfl hg.2
  exact mem_lastRowCongruenceLevel.2 ⟨hg.1, (mem_lastRowCongruenceLevel.1 h_row).2⟩

end AutomorphicForm
