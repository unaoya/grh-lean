module

public import AutomorphicTheory.ThetaLift.DescentPair.Gluing.CartanProductGauge

/-!
# Integrality of product forms with cleared denominators

## Relation to the literature

Source: undetermined.
-/

open AutomorphicForm ComplexConjugate MatrixAlgebra NumberFields SchurModule ThetaLift UnitaryGroups

@[expose] public section

open ThetaLift

open Exchange

namespace ThetaLift.DescentPair

open AutomorphicForm.Rows LevelPlaces ThetaLift.Rows

variable {E r n N m a : Type} [Field E] [CMType E] [Fintype r] [DecidableEq r]
  [Fintype n] [DecidableEq n] [Fintype N] [DecidableEq N] [Fintype m] [DecidableEq m] [Fintype a]
  {O : DescentPair E r n} {z : r ↪ m}

/-- When both Cartan factors have gauge at most one at their respective embeddings, the product
form is integral after multiplication by the power of `M` that clears its denominators. -/
lemma smul_productForm_mem_integralForm
    {p M : ℕ} [Fact p.Prime] [NeZero M] (ι : PadicPlace p)
    (V : DividedSplitting N m a O z) (L : DividedLattice O)
    (hM : (M : NumberField.RingOfIntegers E) ∈ (O.levelModulus 1 false).ideal)
    (K : GL N O.chosenModulusSq.ResidueRing)
    (hK : L.ColumnsKilledOutside (V.ε ∘ .inl) (Finset.univ.map V.dividedEmb) K)
    (h : Gf E N) (h' : Gf E m) (y : WeylIndex N O.colsPlus → ℂ)
    (η : WeylIndex m O.colsMinus → ℂ)
    (hy : weylGauge (ι := ι) O.colsPlus 0 h y ≤ 1)
    (hη : weylGauge (ι := ⟨ι.ιₚ.comp conj⟩) O.colsMinus 0 h' (star η) ≤ 1) :
    (M ^ V.denominatorExponent : ℂ) • V.productForm L (h, h') y η ∈ LevelForm.IntegralForm ι := by
  let : PadicPlace p := ι
  intro g
  grw (transparency := default) [weylGauge_smul, weylGauge_deltaForm_le isOfFinOrder_level_char,
    V.weylGauge_cartanProduct_le hM K hK, hy, hη]
  · simp [mul_inv_le_one]
  · simp [weylGauge]

end ThetaLift.DescentPair
