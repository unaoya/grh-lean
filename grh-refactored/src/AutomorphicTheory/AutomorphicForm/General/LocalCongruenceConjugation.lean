module

public import AutomorphicTheory.AutomorphicForm.LocalGL.HeckeGL

/-!
# Congruence levels under conjugation

At a finite set of places, conjugation by a finite unitary point preserves integrality on all
sufficiently deep local congruence subgroups. Raising an integral point to `q ^ e` gives the
required depth when it reduces to the identity and the places divide `q`.

## Relation to the literature

Source: undetermined.
-/

open Analysis AutomorphicForm ClassField Existence MatrixAlgebra NumberFields UnitaryGroups

@[expose] public section


namespace AutomorphicForm

open Filter Gf IsTopologicalGroup NumberField

variable {E n : Type*} [Field E] [CMType E] [Fintype n] [DecidableEq n]

/-- For sufficiently large `e`, conjugation by `x_w` maps the local congruence subgroup of depth
`e` into the integral general linear group for every `w ∈ S`. -/
lemma eventually_conj_localCongruence_le (S : Finset (FinPlace E)) (x : Gf E n) :
    ∀ᶠ e : ℕ in atTop, ∀ w ∈ S, ∀ g ∈ localCongruence n w e,
      x.atPlace w * g * (x.atPlace w)⁻¹ ∈ localIntGL n w :=
  S.eventually_all.2 fun w _ ↦ eventually_localCongruence_subset
    (((isOpen_localIntGL w).preimage (continuous_conj (x.atPlace w))).mem_nhds (by simp))

/-- The power `(x u x⁻¹) ^ (q ^ e)` is integral when `u` is integral, `x` is integral outside
`S ∪ star S`, and at `S` the element `u` reduces to the identity, `q` lies in the local prime, and
conjugation by `x` preserves integrality at depth `e`. -/
lemma conjPow_mem_stdLevel_of_localCongruence {S : Finset (FinPlace E)} {x u : Gf E n}
    (hx : ∀ w : FinPlace E, ¬(w ∈ S ∨ star w ∈ S) → x.atPlace w ∈ localIntGL n w)
    (hu : u ∈ stdLevel E n) {q e : ℕ}
    (hq : ∀ w ∈ S, (q : 𝓞 E) ∈ w.asIdeal)
    (hu_red : ∀ w ∈ S, u.atPlace w ∈ localCongruence n w 0)
    (h_conj : ∀ w ∈ S, ∀ g ∈ localCongruence n w e,
      x.atPlace w * g * (x.atPlace w)⁻¹ ∈ localIntGL n w) :
    (x * u * x⁻¹) ^ q ^ e ∈ stdLevel E n := by
  classical
  refine mem_stdLevel_iff.2 fun w ↦ ?_
  have hu_int := mem_stdLevel_iff.1 hu
  have h_on (v : FinPlace E) (hv : v ∈ S) :
      ((x * u * x⁻¹) ^ q ^ e).atPlace v ∈ localIntGL n v := by
    simpa using h_conj v hv _ (pow_pow_mem_localCongruence (hq v hv) (hu_red v hv) e)
  by_cases hw : w ∈ S ∨ star w ∈ S
  · exact hw.elim (h_on w) fun hs ↦ atPlace_star_mem_iff.1 (h_on (star w) hs)
  · simp [hx w hw, mul_mem, pow_mem (hu_int w)]

end AutomorphicForm
