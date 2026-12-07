module

public import GaloisRepresentations.PadicHodge.Characters
public import GaloisRepresentations.PadicHodge.HeckeAvatars.Characters
public import GaloisRepresentations.PadicHodge.GaloisRep.Main.GoodReductionCriterion
public import NumberTheory.NumberFields.General.NumberTheory.PadicLimitsValuation

section Characters

open Analysis AutomorphicForm ClassField Existence FormalSeries MatrixAlgebra NumberFields PadicHodge ThetaFunction UnitaryGroups

@[expose] public section

namespace PadicHodge.GaloisRep
open ClassField.GaloisRep Existence.GaloisRep NumberFields.GaloisRep

open Polynomial Period IsCrystalline PadicPlaceEmbedding

variable {ℓ : ℕ} {E m : Type} {A : ClosurePlace} [ThePrime ℓ] [Field E] [EmbeddedNumberField E]
  [Fintype m] [DecidableEq m] {r : GalRep ℓ E m}

end PadicHodge.GaloisRep

section LocalTwist

open Matrix Polynomial ClassField.Period NumberFields.Period PadicHodge.Period Multiset

namespace PadicHodge.GaloisRep
open ClassField.GaloisRep Existence.GaloisRep NumberFields.GaloisRep

variable {ℓ : ℕ} [ThePrime ℓ] {E m : Type} [Field E] [Algebra E Ω] [Fintype m] [DecidableEq m]
  {r r' : GalRep ℓ E m} {A : ClosurePlace} {μ : Gal(Ω/E) →* (PadicAlgCl ℓ)ˣ}

variable [PadicIso ℓ]

end PadicHodge.GaloisRep

end LocalTwist

namespace PadicHodge.Period
open ClassField.Period NumberFields.Period

open Polynomial Filter Function Algebra TensorProduct Module Multiplicative Ideal Topology
  IsScalarTower Subgroup LinearMap IsAdicComplete Selmer PadicComplex

variable {p : ℕ} [ThePrime p] {Γ T : Type*} [Group Γ] [CommRing T]
  [Algebra ℤ_[p] T] [𝒥 : OverGp Γ p] {ν : Γ →* (PadicAlgCl p)ˣ}

attribute [local instance] SMulCommClass.symm

variable [Algebra (PadicAlgCl p) T] [IsScalarTower ℤ_[p] (PadicAlgCl p) T]

variable [TopologicalSpace Γ]

/-- Let `𝒥.toGp` be an open embedding and `ν` a continuous character of `Γ`, trivial on inertia near
`1`, and let `ρ` act on a commutative `ℚ̄_p`-algebra `T` by the scalars `ν g`. Then `ρ` is
potentially crystalline, has the jumps of the trivial action, and for every Weil pair `(toGp s, k)`
the polynomial `X - ν s` kills `linearFrob ρ s k`.

A case of the fact that potentially unramified characters are potentially crystalline of weight 0
(Caruso). -/
lemma isPotentiallyCrystalline_of_unramified_char (h_emb : IsOpenEmbedding 𝒥.toGp)
    (hν : Continuous ν) (hν_inertia : ∀ᶠ g : Γ in 𝓝 1, IsWeilPair (toGp g) 0 → ν g = 1)
    {ρ : Γ →* End (PadicAlgCl p) T} (hρ : ∀ (g : Γ) (x : T), ρ g x = (ν g).val • x) :
    -- (a) potentially crystalline
    IsPotentiallyCrystalline ρ ∧
    -- (b) the jumps of the trivial representation
    jump ρ = jump (1 : Γ →* End (PadicAlgCl p) T) ∧
    -- (c) a Weil element `s` acts by the scalar `ν s`
    ∀ (s : Γ) (k : ℕ), IsWeilPair (toGp s) k → IsKilledBy ρ s k (X - C (ν s).val) :=
  ⟨.of_unramified_char h_emb hν hν_inertia hρ,
    jump_eq_jump_one_of_unramified_char h_emb hν hν_inertia hρ,
    fun _ _ hs ↦ isKilledBy_X_sub_C_of_unramified_char h_emb hν hν_inertia hρ hs⟩

end PadicHodge.Period
end

end Characters
