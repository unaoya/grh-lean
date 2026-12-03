module

public import AutomorphicTheory.Weil.Construction.FiniteMultiplier
public import NumberTheory.CyclotomicTower.Setting.Parameters.FieldsAndPlaces

/-!
# The integrality subgroup of finite adelic vectors

A vector is in `integralAfter δ S` if each coordinate becomes integral at every place in `S`
after multiplication by `δ`. This subgroup contains the standard lattice `Ôⁿ`.
-/

open Analysis ClassField CyclotomicTower Existence MatrixAlgebra NumberFields UnitaryGroups Weil

@[expose] public section

namespace ThetaFunction
end ThetaFunction
namespace CyclotomicTower.Parameters
open ThetaFunction

open NumberField Valued

variable {P : Parameters} {s : ℕ} {n : Type*}

/-- The additive subgroup of vectors `x` of finite adeles that are integral after multiplication by
`δ`: all coordinates of `δ x` are integral at the places of `E` in `S`. Here `evalAt w` is the
component at the place `w`, and `v` is the valuation of the completion at `w`. -/
def integralAfter (δ : 𝓞 P.K) (S : FinPlace (P.E s) → Prop) : AddSubgroup (n → 𝔸f (P.E s)) where
  carrier := {x : n → 𝔸f (P.E s) | ∀ (i : n) (w : FinPlace (P.E s)), S w →
    v (evalAt w (algebraMap P.K (P.E s) δ * x i)) ≤ 1}
  zero_mem' := by simp
  add_mem' hx hy i w hw := by simpa [mul_add] using v.map_add_le (hx i w hw) (hy i w hw)
  neg_mem' hx i w hw := by simpa using hx i w hw

/-- Membership in `integralAfter δ S` means that every coordinate of `δ x` has
valuation at most one at every place in `S`. -/
lemma mem_integralAfter_iff {δ : 𝓞 P.K} {S : FinPlace (P.E s) → Prop} {x : n → 𝔸f (P.E s)} :
    x ∈ integralAfter δ S ↔
      ∀ (i : n) (w : FinPlace (P.E s)), S w → v (evalAt w (algebraMap P.K (P.E s) δ * x i)) ≤ 1 :=
  Iff.rfl

/-- Integrality after multiplication by `1` means that each coordinate is integral at
the specified places. -/
lemma mem_integralAfter_one_iff {S : FinPlace (P.E s) → Prop} {x : n → 𝔸f (P.E s)} :
    x ∈ integralAfter (1 : 𝓞 P.K) S ↔
      ∀ (i : n) (w : FinPlace (P.E s)), S w → v (evalAt w (x i)) ≤ 1 := by
  simp [mem_integralAfter_iff, RingOfIntegers.coe_eq_algebraMap]

variable {n : Type} {δ : 𝓞 P.K}

/-- The standard lattice `Ôⁿ` is contained in `integralAfter δ S`: its vectors stay integral at the
places of `S` after multiplication by the integer `δ`. -/
lemma integralAfter.stdLattice_le {S : FinPlace (P.E s) → Prop} :
    stdLattice (P.E s) n ≤ integralAfter δ S := by
  intro x hx
  refine mem_integralAfter_iff.2 fun i w _ ↦ ?_
  have ha := coe_mem_Ô (algebraMap (𝓞 P.K) (𝓞 (P.E s)) δ)
  exact mem_Ô.1 (stdLattice.smul_mem_stdLattice ha hx i) w

end CyclotomicTower.Parameters
namespace ThetaFunction
end ThetaFunction
