module

public import GaloisRepresentations.Selmer.GaloisRep.Main.SelmerModules
public import KeyTheorems.GoodTwists.Selmer.AuxiliaryPrimes -- shake: keep

/-!
# Tame generators and auxiliary twists

The inertia generators and cyclotomic conditions used for auxiliary primes, and the
smallness condition on anticyclotomic twists at these primes.

## Relation to the literature

Source: new. Tame generators and the smallness condition on auxiliary twists, defined for this
proof.
-/

open Analysis ClassField CyclotomicTower Existence FormalSeries MatrixAlgebra NumberFields Selmer ThetaFunction UnitaryGroups

@[expose] public section


open Rows

open GoodTwists

namespace GoodTwists.Selmer
open CyclotomicTower.Selmer MatrixAlgebra.Selmer NumberFields.Selmer Selmer

open PadicInt

variable {p : ℕ} [ThePrime p] {E J : Type} [Field E] [CMFieldWithRoot5040 E]

/-- The `τ j` are tame generators at the places `w j` of `E`, with auxiliary elements `φ j`: each
`w j` is a finite place not above `p`, `φ j` fixes the `p ^ ν`-th roots of unity, and `τ j` is the
chosen generator of tame inertia at some place of the algebraic closure `Ω` over `w j`. -/
def IsTameGeneratorFamily (ν : ℕ) (w : J → FinPlace E) (τ φ : J → Gal(Ω/E)) : Prop :=
  ∀ j : J,
    w j ∉ placesDividing E p ∧
    cyclotomicCharMod Ω (p ^ ν) (φ j) = 1 ∧
    ∃ A : ValuationSubring Ω, ∃ h : IsPlaceOver A (w j), h.tameGenerator = τ j

/-- The set of places `Q` is auxiliary for `S` (`GoodTwists.IsAuxiliary`: its places have prime norm, they
and their conjugates are off `S`, and their conjugates are off `Q`), no place of `Q` lies above `p`,
and `ψ` is anticyclotomic of modulus `Q` (`CyclotomicTower.IsFromU1`: it comes from the norm-one torus).
Moreover, for some choice of tame generators `σ P` at places over the `P` in `Q`, the sum of the
`p`-adic valuations of `ψ (σ P) - 1` is at most `c`. -/
def IsAuxTwist (S : Finset (FinPlace E)) (Q : Finset (FinPlace E)) (ψ : Gal(Ω/E) →* PadicAlgCl p)
    (c : ENNReal) :
    Prop :=
  IsAuxiliary S Q ∧
  IsFromU1 (placesDividing E p) Q ψ ∧
  ∃ σ : Q → Gal(Ω/E), IsTameGeneratorFamily 0 ((↑) : Q → _) σ 1 ∧ ∑ k : Q, ellVal (ψ (σ k) - 1) ≤ c

end GoodTwists.Selmer
