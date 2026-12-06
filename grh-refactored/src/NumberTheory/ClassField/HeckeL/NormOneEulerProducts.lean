module

public import NumberTheory.ClassField.HeckeL.EulerProduct
public import NumberTheory.ClassField.HeckeCharacter.Basic

/-! # Partial Euler products for norm-one characters -/

open ClassField NumberFields

@[expose] public section


noncomputable section

variable {E : Type*} [Field E] [CMType E] (ν : AutChar E)

open ClassField.AutChar in
/-- The Euler product of the character `x ↦ ν (x / x̄)` of `E`, without the factors at `S ∪ S̄`.
It is the partial Hecke `L`-function if `S ∪ S̄` contains the ramified places. -/
def _root_.ClassField.AutChar.L (S : Set (FinPlace E)) : ℝ → ℂ :=
  eulerProd (heckeCoeff ν.baseChange.finPart (Set.conjClosure S))

namespace Exchange

/-- For a set `S` of finite places of `E`, with residue cardinalities `q_w`, and a character `ν` of
`[U(1)]`, the product `L_*(e) = ∏_{w ∈ S} q_w ^ (e ^ 2) ∏_{1 ≤ z ≤ e} |L^S(z, ν)| ^ 2`, where
`L^S(z, ν) = ν.L S z` is the Euler product of the base change of `ν` outside `S ∪ S̄`. -/
def lValueProd (S : Set (FinPlace E)) (ν : AutChar E) (e : ℕ) : ℝ :=
  (∏ᶠ w ∈ S, FinPlace.q w : ℕ) ^ e ^ 2 * ∏ z ∈ Finset.Icc 1 e, ‖ν.L S z‖ ^ 2

end Exchange

end
