module

public import NumberTheory.NumberFields.Adelic.FiniteAdeles.Norm
public import NumberTheory.NumberFields.Adelic.FiniteAdeles.IdeleMaps
public import Foundations.LinearAlgebra.General.Topology

/-! # Prime-degree CM base change with a norm character -/

open Analysis MatrixAlgebra NumberFields

@[expose] public section


namespace CyclotomicTower

open NumberField

variable {E : Type}
  (E' : Type) [Field E] [NumberField E] [IsCMField E] [Field E'] [NumberField E'] [Algebra E E']
  (μ : outParam ((𝔸f E)ˣ →* ℂˣ))

/-- A step `E'/E` with the character `μ` of the finite ideles of `E`: `E` contains a primitive root
of unity of order `5040`, and `E'` is a CM field Galois over `E` of prime degree. Some integer of
`E'` has trace `1`. The character `μ` has open kernel, is trivial on `E^×`, and `μ (z z̄) = 1`
exactly when `z` is a principal idele times a norm from `E'`. -/
class IsStep [IsCMField E'] extends HasPrimitiveRoot5040 E, IsGalois E E',
  Fact (Module.finrank E E').Prime where
  /-- The kernel of `μ` is open in the finite ideles of `E`. -/
  isOpen_ker : μ.ker.IsOpen
  /-- `μ` is trivial on the principal ideles. -/
  apply_principal (x : Eˣ) : μ (principalIdele x) = 1
  /-- `μ (z z̄) = 1` exactly when `z` is a principal idele times the norm of a finite idele of
  `E'`. -/
  apply_norm_eq_one_iff (z : (𝔸f E)ˣ) :
      μ (z * star z) = 1 ↔
        ∃ (x : Eˣ) (y : (𝔸f E')ˣ), z = principalIdele x * Units.map (adeleNorm E E') y
  /-- Some integer of `E'` has trace `1` down to `E`. -/
  exists_trace_eq_one : ∃ c : 𝓞 E', Algebra.trace E E' c = 1

end CyclotomicTower
