module

public import GaloisRepresentations.PadicHodge.Kisin.CrystallineDuality

/-!
# Dividing lattice coboundaries by a power of p

A linear map between Galois lattices that is equivariant modulo `p ^ m` has a
coboundary divisible by `p ^ m`. Dividing gives a linear map for each group element.
Its evaluation on the tensor product with the target Tate dual is a crystalline cocycle.

## Relation to the literature

Source: undetermined. General facts on dividing coboundaries of lattice maps by a power of p; no
reference is recorded here.
-/

open Analysis AutomorphicForm ClassField Existence FormalSeries MatrixAlgebra NumberFields PadicHodge ThetaFunction UnitaryGroups

namespace GoodTwists.Selmer
end GoodTwists.Selmer

@[expose] public section


open Rows


open Period Lift Module Submodule crysCocycles NeZero LinearMap DistribSMul

open MatrixAlgebra.Selmer NumberFields.Selmer PadicHodge.Selmer in
/-- Equivariance modulo `p ^ m` puts the coboundary in the image of multiplication by `p ^ m`. -/
lemma GoodTwists.Selmer.latticeCoboundary_mem_powRange {p : ℕ} [ThePrime p] {R Γ : Type}
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [PadicIntegerRing R p] [Group Γ] {Y L : GalLattice R Γ} {m : ℕ}
    {q : Y →ₗ[R] L}
    (hq : ∀ (g : Γ) (y : Y), L.ρ g (q y) - q (Y.ρ g y) ∈ Period.pPowMultiples L m)
    (g : Γ) (y : Y) :
    (Y.ρ.linHom L.ρ g q - q) y ∈ LinearMap.range (toLinearMap R L ((p : ℤ_[p]) ^ m)) := by
  simpa using hq g (Y.ρ g⁻¹ y)

open MatrixAlgebra.Selmer NumberFields.Selmer PadicHodge.Selmer in
/-- Divide the linear-map coboundary by multiplication by `p ^ m` on its image. -/
noncomputable def GoodTwists.Selmer.dividedLatticeCoboundary {p : ℕ} [ThePrime p] {R Γ : Type}
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [PadicIntegerRing R p] [Group Γ] {Y L : GalLattice R Γ} {m : ℕ}
    {q : Y →ₗ[R] L}
    (hq : ∀ (g : Γ) (y : Y), L.ρ g (q y) - q (Y.ρ g y) ∈ Period.pPowMultiples L m)
    (g : Γ) : Y →ₗ[R] L :=
  (Y.ρ.linHom L.ρ g q - q).codRestrictOfInjective (toLinearMap R L ((p : ℤ_[p]) ^ m))
    (smul_right_injective L NeZero.out) (latticeCoboundary_mem_powRange hq g)

open MatrixAlgebra.Selmer NumberFields.Selmer PadicHodge.Selmer in
/-- Evaluate the divided map against the second factor of `Y ⊗ L^∨(1)`. -/
noncomputable def GoodTwists.Selmer.crystallineCoboundaryQuotient {p : ℕ} [ThePrime p] {R Γ : Type}
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [PadicIntegerRing R p] [Group Γ] [OverGp Γ p] {Y L : GalLattice R Γ} {m : ℕ}
    {q : Y →ₗ[R] L}
    (hq : ∀ (g : Γ) (y : Y), L.ρ g (q y) - q (Y.ρ g y) ∈ Period.pPowMultiples L m)
    (g : Γ) : (Y.tensor L.tateDual).tateDual :=
  TensorProduct.lift (Dual.eval R L ∘ₗ dividedLatticeCoboundary hq g)

open MatrixAlgebra.Selmer NumberFields.Selmer PadicHodge.Selmer in
/-- Let `Y` and `L` be `R`-lattices with an action of `Γ`, and let the `R`-linear map `q : Y → L` be
equivariant modulo `p ^ m L` (`pPowMultiples L m`). Let `ψ` be the form `y ⊗ φ ↦ φ (q y)` on
`Y ⊗ L^∨(1)`. Then the coboundary `g ↦ g ψ - ψ` is `p ^ m` times a crystalline cocycle of the Tate
dual of `Y ⊗ L^∨(1)`. -/
lemma GoodTwists.Selmer.crystallineCoboundaryQuotient_spec {p : ℕ} [ThePrime p] {R Γ : Type}
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [PadicIntegerRing R p] [Group Γ] [OverGp Γ p] {Y L : GalLattice R Γ} {m : ℕ}
    {q : Y →ₗ[R] L} (hq : ∀ (g : Γ) (y : Y), L.ρ g (q y) - q (Y.ρ g y) ∈ Period.pPowMultiples L m) :
    let ψ : (Y.tensor L.tateDual).tateDual := TensorProduct.lift (Dual.eval R L ∘ₗ q)
    let c := crystallineCoboundaryQuotient hq
    c ∈ crysCocycles (Y.tensor L.tateDual).tateDual.ρ ∧
      ∀ g : Γ, p ^ m • c g = (Y.tensor L.tateDual).tateDual.ρ g ψ - ψ := by
  intro ψ c
  have hδ (g : Γ) (y : Y) :
      toLinearMap R L ((p : ℤ_[p]) ^ m) (dividedLatticeCoboundary hq g y) =
        (Y.ρ.linHom L.ρ g q - q) y :=
    codRestrictOfInjective_comp_apply _ _ (smul_right_injective L NeZero.out)
      (latticeCoboundary_mem_powRange hq g) y
  have c_cob (g : Γ) : (p : ℤ_[p]) ^ m • c g = (Y.tensor L.tateDual).tateDual.ρ g ψ - ψ := by
    ext y φ
    simpa [c, ψ, crystallineCoboundaryQuotient] using congrArg φ (hδ g y)
  refine ⟨crysCocycles.mem_of_smul_mem (a := (p : ℤ_[p]) ^ m) NeZero.out ?_, mod_cast c_cob⟩
  rw [show (p : ℤ_[p]) ^ m • c = _ from funext c_cob]
  exact coboundary_mem ψ
