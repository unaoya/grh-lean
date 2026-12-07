module

public import NumberTheory.NumberFields.Adelic.FiniteAdeles.FiniteAdeleCompletions
public import Foundations.Analysis.General.Measure.HaarModulus

/-! # Maps of ideles and total positivity -/

open Analysis MatrixAlgebra NumberFields

@[expose] public section

noncomputable section

open IsDedekindDomain Set Units FiniteAdeleRing

namespace NumberFields

variable {K : Type*} [Field K] [NumberField K]

/-- The diagonal homomorphism from K^× to the finite ideles of K. -/
abbrev principalIdele : Kˣ →* (𝔸f K)ˣ := map (algebraMap K (𝔸f K)).toMonoidHom

variable (a : (𝔸f K)ˣ) (v : FinPlace K)

/-- The homomorphism sending x ∈ K_v^× to the finite idele with component x at v and 1
elsewhere. -/
def locIdele : (LocField v)ˣ →* (𝔸f K)ˣ := unitsMapNonUnital (singleAdele v)

/-- The homomorphism from the finite ideles of K to the units of `NumberFields.𝔸 K` sending a to (1, a), with
component 1 at every infinite place. -/
abbrev finIdeleIncl : (𝔸f K)ˣ →* (𝔸 K)ˣ :=
  map (MonoidHom.inr (NumberField.InfinitePlace K → ℂ) (𝔸f K))

/-- The homomorphism sending a finite idele to its component in K_v^×. -/
def ideleAt : (𝔸f K)ˣ →* (LocField v)ˣ := map (evalAt v).toMonoidHom

/-- A finite idele `a` is a unit at all but finitely many places. -/
lemma finite_setOf_valued_val_ne_one : {v : FinPlace K | Valued.v (a.val v) ≠ 1}.Finite :=
  unitsEquiv_finite_valued_eq_one a

/-- An element x of K is totally positive if φ(x) > 0 for every ring homomorphism φ : K → ℝ. -/
def IsTotallyPositive (x : K) : Prop := ∀ φ : K →+* ℝ, 0 < φ x

end NumberFields

end
