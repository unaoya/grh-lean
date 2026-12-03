module

public import AutomorphicTheory.AutomorphicForm.Adelic.TraceFormula.LevelAlgebra
public import AutomorphicTheory.AutomorphicForm.Weil.Unramified.SplitHecke
public import AutomorphicTheory.AutomorphicForm.Adelic.AutomorphicForms.LevelForms

/-!
# Spherical Hecke operators at split places away from a chosen set
-/

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields SchurModule ThetaFunction UnitaryGroups Weil

@[expose] public section

noncomputable section

namespace AutomorphicForm

open Gf Matrix MonoidAlgebra Representation Module

variable {E n : Type} [Field E] [NumberField E] [NumberField.IsCMField E]
  [Fintype n] [DecidableEq n] {S : Set (FinPlace E)} {w : FinPlace E}

/-- A split place away from the chosen places and their conjugates. -/
structure IsSplitOffLevel (S : Set (FinPlace E)) (w : FinPlace E) : Prop where
  /-- The place differs from its conjugate. -/
  isSplit : w.IsSplit
  /-- The place and its conjugate lie outside the chosen set. -/
  notMem_conjClosure : w ∉ S.conjClosure

/-- Conjugation preserves the condition of being split and away from the chosen set. -/
protected lemma IsSplitOffLevel.star (hw : IsSplitOffLevel S w) :
    IsSplitOffLevel S (star w) where
  isSplit h_eq := hw.isSplit (star_injective h_eq)
  notMem_conjClosure h_mem := hw.notMem_conjClosure <| by
    simpa only [Set.mem_union, Set.mem_preimage, star_star, or_comm] using h_mem

/-- At a split place away from the chosen set, the local embedding is trivial at the chosen places. -/
lemma IsSplitOffLevel.ofSplitPlace_mem (hw : IsSplitOffLevel S w)
    (g : GL n (LocField w)) : ofSplitPlace hw.isSplit g ∈ trivialOn n S := by
  obtain ⟨hw_off, hw_star_off⟩ : w ∉ S ∧ star w ∉ S := by
    simpa only [Set.mem_union, Set.mem_preimage, not_or] using hw.notMem_conjClosure
  exact mem_trivialOn.2 fun u hu ↦ atPlace_ofSplitPlace_of_ne hw.isSplit g
    (ne_of_mem_of_not_mem hu hw_off) fun h_eq ↦ hw_star_off (by simpa [← h_eq] using hu)

/-- An integral level containing the local maximal compact is preserved by the split Hecke operator. -/
def heckeSplitAtLevel {W : Type} [AddCommGroup W] [Module ℂ W]
    (ρ : Representation ℂ (Gf E n) W) (J : Subgroup (Gf E n))
    (h_std : J ≤ stdLevel E n) (h_sph : maxCompactAt n w ≤ J) (hw : w.IsSplit) (i : ℕ) :
    End ℂ (levelSpace ρ J) :=
  (heckeSplit ρ hw i).restrict fun _ hy ↦
    heckeSplit_mem_levelSpace hw i (levelSpace_anti h_sph hy) h_std hy

variable (n) in
/-- The spherical double coset at a split place, written in the group algebra away from the
chosen places using its left regular representation. -/
def splitHeckeElement (hw : IsSplitOffLevel S w) (i : ℕ) : ℂ[trivialOn n S] :=
  let ι := (ofSplitPlace hw.isSplit).codRestrict (trivialOn n S) hw.ofSplitPlace_mem
  heckeGL ((leftRegular ℂ (trivialOn n S)).comp ι) i 1

/-- The group algebra element of the split double coset gives the Hecke operator in every
representation of the finite adelic group. -/
lemma splitHeckeElement_spec {W : Type} [AddCommGroup W] [Module ℂ W]
    (ρ : Representation ℂ (Gf E n) W) (hw : IsSplitOffLevel S w) (i : ℕ) :
    ρ.asAlgebraHom (mapDomain (trivialOn n S).subtype (splitHeckeElement n hw i)) =
      heckeSplit ρ hw.isSplit i := by
  dsimp only [splitHeckeElement]
  refine LinearMap.ext fun y ↦ ?_
  rw [asAlgebraHom_mapDomain]
  simp [heckeSplit, heckeGL, heckeFun_eq_sum_toFinset, one_def]

end AutomorphicForm

end
