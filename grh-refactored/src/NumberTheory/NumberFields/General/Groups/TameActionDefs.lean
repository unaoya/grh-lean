module

public import Foundations.LinearAlgebra.Base

/-! # Tame ring actions and profiniteness for Hilbert 90 -/

open MatrixAlgebra

@[expose] public section

namespace NumberFields

section TameAtLevel

universe u_2

variable {R : Type u_2} [CommRing R] (σ : R →+* R) (p : ℕ)

/-- The ring endomorphism `σ` acts tamely at level `m`: (a) `σ m = m`; (b) some `e` has trace
`∑ i < p, (σ ^ i) e` congruent to `1` modulo `m`; (c) `σ ^ p = 1`; (d) `0 < p`; (e) for `0 < i < p`,
every prime ideal `P` modulo which `σ ^ i` is the identity contains `m`, so there is no inertia at
the primes that do not contain `m`. -/
def IsTameAtLevel (m : R) : Prop :=
  σ m = m ∧
  (∃ e : R, m ∣ ∑ i ∈ Finset.range p, (σ ^ i) e - 1) ∧
  σ ^ p = 1 ∧ 0 < p ∧
  ∀ i ∈ Set.Ioo 0 p, ∀ (P : Ideal R) [Ideal.IsPrime P], (∀ x : R, (σ ^ i) x - x ∈ P) → m ∈ P

end TameAtLevel

/-- A form of profiniteness that allows passing to the limit. Every sequence `x` has exactly one `L`
such that, for each natural number `M ≠ 0`, `M` divides `x N - L` for all `N` in a set of the
hyperfilter (a fixed ultrafilter on `ℕ` that contains the cofinite sets). For the topology given by
the ideals `(M)`, existence of `L` is a form of compactness and uniqueness says that only `0` is
divisible by every `M ≠ 0`. -/
def IsProfiniteRing (R : Type*) [CommRing R] : Prop :=
  ∀ x : ℕ → R, ∃! L : R, ∀ M ≠ (0 : ℕ), ∀ᶠ N : ℕ in Filter.hyperfilter ℕ, Nat.cast M ∣ x N - L

end NumberFields
