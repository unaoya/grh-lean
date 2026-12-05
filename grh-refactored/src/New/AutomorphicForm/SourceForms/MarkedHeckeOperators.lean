module

public import AutomorphicTheory.AutomorphicForm.General.ChosenPlaceLevel
public import AutomorphicTheory.AutomorphicForm.General.SphericalHeckeAtSplitPlace
public import New.NumberTheory.Marked.MarkedPlaces
public import New.AutomorphicForm.Levels.SourceForms
public import New.Setting.Data.CyclotomicPlaceOrder

/-!
# Scaled Hecke operators at marked places

The scaled split Hecke action preserves a level containing the local maximal compact.
For the chosen-place level with a last-row congruence, coprimality with the norms of the
congruence moduli gives that containment at each marked prime.
-/

open New Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section

noncomputable section

namespace AutomorphicForm

open NumberField

variable {E n : Type} [Field E] [NumberField E] [IsCMField E] [Fintype n] [DecidableEq n]

/-- A split Hecke operator scaled by a power of `p`, acting on vectors of an integral level
that contains the local maximal compact. -/
def scaledSplitHeckeAtLevel {W : Type} [AddCommGroup W] [Module ℂ W]
    {p : ℕ} [Fact p.Prime] [PadicPlace p] {v : FinPlace E}
    (ρ : Representation ℂ (Gf E n) W) (J : Subgroup (Gf E n))
    (h_std : J ≤ stdLevel E n) (h_sph : maxCompactAt n v ≤ J)
    (h_split : v.IsSplit) (i exponent : ℕ) : Module.End embValRing (levelSpace ρ J) :=
  LinearMap.restrictScalars embValRing <|
    (p : ℂ) ^ exponent • heckeSplitAtLevel ρ J h_std h_sph h_split i

/-- On the ambient representation, the restricted operator is the original scaled action. -/
@[simp] lemma coe_scaledSplitHeckeAtLevel_apply {W : Type} [AddCommGroup W] [Module ℂ W]
    {p : ℕ} [Fact p.Prime] [PadicPlace p] {v : FinPlace E}
    (ρ : Representation ℂ (Gf E n) W) (J : Subgroup (Gf E n))
    (h_std : J ≤ stdLevel E n) (h_sph : maxCompactAt n v ≤ J)
    (h_split : v.IsSplit) (i exponent : ℕ) (y : levelSpace ρ J) :
    (scaledSplitHeckeAtLevel (p := p) ρ J h_std h_sph h_split i exponent y).val =
      (p : ℂ) ^ exponent • heckeSplit ρ h_split i y.val :=
  rfl

/-- The ordered product of the scaled Hecke operators given by a list of split places. -/
def scaledSplitHeckeAtLevelProduct {W : Type} [AddCommGroup W] [Module ℂ W]
    {p : ℕ} [Fact p.Prime] [PadicPlace p] {ι : Type*}
    (ρ : Representation ℂ (Gf E n) W) (J : Subgroup (Gf E n)) (h_std : J ≤ stdLevel E n)
    (L : List ι) (v : ι → FinPlace E) (h_sph : ∀ l, maxCompactAt n (v l) ≤ J)
    (h_split : ∀ l, (v l).IsSplit) (i : ℕ) (exponent : ι → ℕ) :
    Module.End embValRing (levelSpace ρ J) :=
  (L.map fun l ↦ scaledSplitHeckeAtLevel ρ J h_std (h_sph l) (h_split l) i (exponent l)).prod

/-- The first place acts after the operators from the tail of the list. -/
lemma scaledSplitHeckeAtLevelProduct_cons {W : Type} [AddCommGroup W] [Module ℂ W]
    {p : ℕ} [Fact p.Prime] [PadicPlace p] {ι : Type*}
    (ρ : Representation ℂ (Gf E n) W) (J : Subgroup (Gf E n)) (h_std : J ≤ stdLevel E n)
    (l : ι) (L : List ι) (v : ι → FinPlace E) (h_sph : ∀ l, maxCompactAt n (v l) ≤ J)
    (h_split : ∀ l, (v l).IsSplit) (i : ℕ) (exponent : ι → ℕ) :
    scaledSplitHeckeAtLevelProduct (p := p) ρ J h_std (l :: L) v h_sph h_split i exponent =
      scaledSplitHeckeAtLevel (p := p) ρ J h_std (h_sph l) (h_split l) i (exponent l) *
        scaledSplitHeckeAtLevelProduct (p := p) ρ J h_std L v h_sph h_split i exponent :=
  rfl

/-- At a place above `p`, coprimality with the two norms gives the local compact containment
in any level containing the level of trivial reduction at the chosen places with a last-row
congruence. -/
lemma maxCompactAt_le_of_prime_not_dvd_congruenceNorms
    {ι : Type*} {u : ι → FinPlace E} {v : FinPlace E} {p M N : ℕ} [Fact p.Prime] {α β : 𝓞 E}
    (hα : α * star α = (M : 𝓞 E)) (hβ : β * star β = (N : 𝓞 E))
    (h_chosen : ∀ j, α ∈ (u j).asIdeal) (h_not : ¬p ∣ M * N)
    (hv : (p : 𝓞 E) ∈ v.asIdeal) {J : Subgroup (Gf E (n ⊕ Unit))}
    (h_level : lastRowCongruenceLevel (levelOf u ⊥) β ≤ J) :
    maxCompactAt (n ⊕ Unit) v ≤ J := by
  have h_notMem (w : FinPlace E) (hw : (p : 𝓞 E) ∈ w.asIdeal) : α * β ∉ w.asIdeal := by
    intro h_mem
    have h_norm : ((M * N : ℕ) : 𝓞 E) ∈ w.asIdeal := by
      rw [Nat.cast_mul, ← hα, ← hβ, mul_mul_mul_comm]
      exact w.asIdeal.mul_mem_right _ h_mem
    exact h_not ((w.natCast_mem_iff_dvd hw).1 h_norm)
  have h_le : maxCompactAt (n ⊕ Unit) v ≤ principalLevel (n ⊕ Unit) (α * β) := by
    refine inf_supportedOn_le_principalLevel fun w hw ↦ ?_
    obtain rfl : w = v := hw
    exact ⟨h_notMem w hv, h_notMem (star w) (by simpa [mem_star_place] using hv)⟩
  exact h_le.trans ((principalLevel_le_lastRowCongruenceLevel
    (principalLevel_le_levelOf_of_dvd h_chosen (dvd_mul_right α β)) (dvd_mul_left ..)).trans h_level)

end AutomorphicForm

end
