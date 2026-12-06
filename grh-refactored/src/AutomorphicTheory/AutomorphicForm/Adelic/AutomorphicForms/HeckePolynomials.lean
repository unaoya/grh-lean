module

public import AutomorphicTheory.AutomorphicForm.Adelic.Hecke.HeckePolynomialCoefficients
public import Representations.UnitaryGroups.Adelic.Unitary.Defs

/-! # Hecke polynomials of spherical functions on the adelic unitary group -/

open Analysis AutomorphicForm MatrixAlgebra NumberFields UnitaryGroups

@[expose] public section


namespace AutomorphicForm

open NumberField Polynomial

variable {E n M : Type} [Field E] [NumberField E] [IsCMField E] [Fintype n] [DecidableEq n]
  (f : Gf E n → M → ℂ)

/-- `f` is spherical at the split place `w` with Hecke polynomial `P`: the maximal compact subgroup
`maxCompactAt n w` at `w` and `star w` fixes `f`, the `j`-th Hecke operator at `w` (`heckeSplit`)
acts on `f` by a scalar `t j`, and `P = heckePoly q (Fintype.card n) t`, that is
`P = Σ_j (−1)^j q^{j(j−1)/2} t_j X^{n−j}`, with `q` the order of the residue field at `w`. -/
def HasHeckePolyAt (w : FinPlace E) (hw : star w ≠ w) (P : ℂ[X]) : Prop :=
  f ∈ levelSpace (rightRegular ℂ (Gf E n) (M → ℂ)) (maxCompactAt n w) ∧
  ∃ t : ℕ → ℂ,
    P = heckePoly w.q (Fintype.card n) t ∧
      ∀ j : ℕ, heckeSplit (rightRegular ℂ (Gf E n) (M → ℂ)) hw j f = t j • f

/-- `f` is spherical off the finite set `S` of places with Hecke polynomials `P`: `f ≠ 0`, `f` is
fixed by the integral points `stdLevel E n` that are trivial at the places of `S`
(`Gf.trivialOn n S`), and `f` has Hecke polynomial `P w` (`AutomorphicForm.HasHeckePolyAt`) at every split
place `w` with `w ∉ S` and `star w ∉ S`. -/
def IsSphericalOff (S : Finset (FinPlace E)) (f : Gf E n → M → ℂ) (P : FinPlace E → ℂ[X]) : Prop :=
  f ≠ 0 ∧
  (∀ k ∈ stdLevel E n ⊓ Gf.trivialOn n S, rightRegular ℂ (Gf E n) (M → ℂ) k f = f) ∧
  ∀ (w : FinPlace E) (hw : star w ≠ w), w ∉ S → star w ∉ S → HasHeckePolyAt f w hw (P w)

end AutomorphicForm
