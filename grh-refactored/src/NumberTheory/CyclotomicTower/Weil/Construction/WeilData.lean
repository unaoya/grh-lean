module

public import Representations.UnitaryGroups.Adelic.Unitary.GramMatrix
public import AutomorphicTheory.Weil.WeilData
public import AutomorphicTheory.Weil.HeisenbergRepresentation.HeisenbergModel

/-!
# Adelic Heisenberg cocycle and vacuum

On a CM field `E` with CM type `Φ` (`New.CMType`; `Φ w` is the embedding τ : E → ℂ chosen at the
infinite place w), the arithmetic data for the Weil representation determine
 the adelic Heisenberg bicharacter and the vacuum function on `𝔸^n`, the
two ingredients of the adelic Weil representation.

## Main definitions and results

* `New.adelicHeisenberg`: the bicharacter β(x, y) = ψ(½ȷ y*Sx), where S is `New.stdForm`, the
  diagonal form with signs `s` at the infinite places and 1 at the finite ones.
* `New.vacuumFn`: the vacuum, a Gaussian at the infinite places times a function of modulus one on
  the lattice αÔ^n of finite vectors (zero off the lattice). It does not depend on `s`.

Notions from other files:
* `New.𝔸`: The ring ℂ^f × 𝔸_f, one copy of ℂ for each infinite place of E times the finite adeles:
  the adele ring of E when E is totally complex.
* `New.ψf`: The standard additive character of the finite adeles: ψ_f(x) = exp(2πi Tr_{E/ℚ}(a)) for
  any a in E with x − a integral.
* `New.Heisenberg`: A continuous function β on W × W, W a topological abelian group, with values of
  modulus one, multiplicative in each variable, and β(x,x) = 1.

## Relation to the literature

Known; see `AutomorphicTheory.Weil.MixedModel.ZeroTerm` and `NumberTheory.CyclotomicTower.ClassField.Global.CMSplittingCharacters` for
sources.
-/

@[expose] public section

noncomputable section

namespace New

/-!
## The adelic vacuum function and the Heisenberg cocycle

The purely imaginary ȷ (written `j`), the finite idele α and c₀ = (1 − ȷ⁻¹)/2 (written `traceOne`)
come from `New.WeilArithmeticData`. ψ is `New.stdAddChar`, the standard additive character of the adeles. An
adele `x` is a pair: `x.1` is the family of its infinite components, `x.2` its finite part.
-/

section AdelicHeisenberg

open Matrix NumberField Real WeilData

variable {E : Type*} [Field E] [CMType E] [WeilArithmeticData E]
  {n : Type*} [Fintype n] [DecidableEq n] (s : n → ℤˣ)

open scoped Classical in
/-- The vacuum on adelic vectors: exp(−π ∑_{i,τ} Im(τȷ)|x_{i,τ}|²) times ψ_f(½c₀ȷ x_f*x_f) if
the finite part x_f lies in αÔ^n, and 0 otherwise. -/
def vacuumFn (x : n → 𝔸 E) : ℂ :=
  Real.exp (-∑ i : n, ∑ w : InfinitePlace E, π * (Φ w j).im * ‖(x i).1 w‖ ^ 2) *
    if ∀ i : n, α⁻¹.1 * (x i).2 ∈ Ô E then
      (ψf E ((traceOne * j / 2 : E) * ∑ i : n, star (x i).2 * (x i).2)).1
    else
      0

variable (E)

/-- The Heisenberg datum on adelic n-space with bicharacter β(x,y)=ψ(½ȷ h(y,x)), h being the
hermitian form with matrix `New.stdForm E s`; `toAdele` is the embedding of E in the adeles
`𝔸 E`. -/
def adelicHeisenberg : Heisenberg (n → 𝔸 E) where
  β x y := stdAddChar E (toAdele (j / 2) * star y ⬝ᵥ stdForm E s *ᵥ x)
  add_left := by simp [mul_add, AddChar.map_add_eq_mul, mulVec_add]
  add_right := by simp [mul_add, AddChar.map_add_eq_mul]
  self_eq_one x := by
    -- by `stdAddChar_inv_two_mul_add_star`, `stdAddChar` sees only `a + star a` of its argument
    -- `a`, and this vanishes here since `star j = -j` and the form is Hermitian
    rw [← stdAddChar_inv_two_mul_add_star]
    simp [neg_div, ← star_dotProduct, star_mulVec_dotProduct]
  norm_eq_one := by simp [Circle.norm_coe]
  cont := Continuous.subtype_val (by fun_prop)

end AdelicHeisenberg

end New

end
