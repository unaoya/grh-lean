module

public import Lib.Adelic.Unitary.GaloisAction
public import Lib.Adelic.FiniteAdeles.Basic
public import Lib.General.Groups.TwistedNorm
public import Lib.LocalGL.Iwahori.ParahoricStructure

/-!
# Twisted norms, matching pairs and base change maps for unitary groups

This file sets up base change for unitary groups along a ring endomorphism `σ` of finite order.
Finally it defines the Galois action on `New.Gf E' n` and the base change map from the finite adelic
unitary group `New.Gf E n`, the matrices `g` over the finite adeles with `gᴴ g = 1`, for an
extension `E'/E` of CM fields.

## Main definitions and results

* `New.twistedNorm`: the twisted norm `δ · τ δ ⋯ τ^(p-1) δ` in a monoid. `New.twistedNorm_conj`
  shows that twisted conjugation of `δ` conjugates the norm. `New.twistedNorm_mem` and
  `New.map_twistedNorm` show that it respects stable subgroups and equivariant maps.
* `New.IsTameAtLevel`: the conditions on a ring endomorphism `σ` and a level `m` under which descent
  works.
* `New.IsRootQuotient`, `New.IsNormRoot`: a polynomial `z`, depending only on the characteristic
  polynomial of `γ`, that gives a candidate `a = z(γ) / z(γ)ᴴ` for an element of norm `γ`.
* `New.IsMatchingPair`: `φ` is invariant under twisted conjugation by `K`, and `f` and `φ` match
  point by point along `γ ↦ a`.
* `New.CocyclesSplit`: the cocycles in `K` are coboundaries on the support of `u`.
* `New.baseChangeGf`: the map `Gf E n → Gf E' n` induced by the inclusion of finite adeles.

Notions from other files:
* `New.U J`: the unitary group of a matrix `J` over a commutative ring with involution, the `g` in
  `GL_n(R)` with `gᴴ J g = J`. In this file `J = 1`.
* `New.U.map`: for a ring homomorphism `f` commuting with the involutions and carrying `J` to `J'`,
  the homomorphism `U(J) → U(J')` applying `f` to each entry.
* `New.FinPlace E`: the finite places of a number field `E`. For a finite place `u`, `u.comap f` is
  the place below `u` along a ring homomorphism `f`, and `u.below E` is the place of `E` below `u`.
* `New.adeleMap`: for an embedding of number fields, the induced ring homomorphism of finite adeles.

## Relation to the literature

Known; see `Lib.GaloisRep.BaseChange.PrimeDegreeTransfer` for sources.
-/

@[expose] public section

namespace New

/-! ## Twisted norms, tame actions and profinite rings -/

/-- A form of profiniteness that allows passing to the limit. Every sequence `x` has exactly one `L`
such that, for each natural number `M ≠ 0`, `M` divides `x N - L` for all `N` in a set of the
hyperfilter (a fixed ultrafilter on `ℕ` that contains the cofinite sets). For the topology given by
the ideals `(M)`, existence of `L` is a form of compactness and uniqueness says that only `0` is
divisible by every `M ≠ 0`. -/
def IsProfiniteRing (R : Type*) [CommRing R] : Prop :=
  ∀ x : ℕ → R, ∃! L : R, ∀ M ≠ (0 : ℕ), ∀ᶠ N : ℕ in Filter.hyperfilter ℕ, Nat.cast M ∣ x N - L

/-!
## Matching pairs and split cocycles

This section states when test functions on a set `A` (a unitary group over the base, mapped by `j`)
and on the unitary group over `R` match in base change. Here `σ` is a ring endomorphism of `R` that
commutes with `star`. `New.U.mapEnd h` is the action of `σ` on the unitary group, `New.twistedNorm`
is the twisted norm of length `q`, and `u : R` selects the places concerned. "The support of `u`"
means where `u` is `1`, as for an idempotent, though nothing here assumes `u * u = u`. The
conditions multiply by `u` or by `1 - u`.
-/

section MatchingPairDefs

open Matrix U Function

variable {R n A : Type*} [CommRing R] [Fintype n] [DecidableEq n] {σ : R →+* R} [StarRing R]
  (h : ∀ (x : R), σ (star x) = star (σ x)) (q : ℕ) (u : R) (D : Subgroup Rˣ)
  (γ : U (1 : Matrix n n R)) (P z : Polynomial R) (j : A → U (1 : Matrix n n R))
  (K : Subgroup (U (1 : Matrix n n R)))

/-- The relation `a * z(γ)ᴴ = z(γ)` between a matrix `a`, a polynomial `z` and a unitary `γ`, where
`z(γ)` is `z` evaluated at the matrix `γ.val.val` of `γ` and `ᴴ` is the conjugate transpose.
When `z(γ)ᴴ` is invertible it says `a = z(γ) * (z(γ)ᴴ)⁻¹`. -/
abbrev IsRootQuotient (a : Matrix n n R) : Prop := a * (z.aeval γ.val.val)ᴴ = z.aeval ↑γ

variable (n σ) in
/-- `z` is a root for `P` on the support of `u`: `(1 - u) • z = (1 - u) • 1`, and if some unitary
`γ` has characteristic polynomial `P`, then (a) `det z(A)` is the value of a unit in `D` for every
square matrix `A` with `P(A) = 0`, and (b) `(1 + u • (γ - 1)) * (N z)(γ)ᴴ = (N z)(γ)` for every
such `γ`, where `N z` is the product of the `q` conjugates of `z` under `σ`. The matrix in (b) is
`γ` on the support of `u` and `1` off it. -/
def IsNormRoot : Prop :=
  (1 - u) • z = (1 - u) • 1 ∧
  ∀ γ : U (1 : Matrix n n R), γ.val.val.charpoly = P →
    (∀ (m : ℕ) (A : Matrix (Fin m) (Fin m) R), P.aeval A = 0 →
      (z.aeval A).det ∈ D.toSubmonoid.map (Units.coeHom R)) ∧
    IsRootQuotient γ (twistedNorm (Polynomial.map σ) q z) (1 + u • (γ - 1))

/-- `f` and `φ` match, with `Nm = twistedNorm (mapEnd h) q`: `φ` is invariant under
`δ ↦ k⁻¹ * δ * σ(k)` for `k ∈ K`, and each `σ`-fixed characteristic polynomial `P` of some `j g`
with `f g ≠ 0` or some `Nm δ` with `φ δ ≠ 0` has a root `z` (`New.IsNormRoot`) such that every
unitary `a` with `a * (u • z)(γ)ᴴ = (u • z)(γ)`, for `γ` of characteristic polynomial `P`, has
`f g = φ a` when `j g = γ = Nm a`, and `a⁻¹ * δ ∈ K` when `Nm δ = γ` and `φ δ ≠ 0`. -/
def IsMatchingPair (f : A → ℂ) (φ : U (1 : Matrix n n R) → ℂ) : Prop :=
  (∀ k ∈ K, ∀ δ : U 1, φ (k⁻¹ * δ * mapEnd h k) = φ δ) ∧
  ∀ P ∈ (·.val.val.charpoly) '' (j '' support f ∪ twistedNorm (mapEnd h) q '' support φ),
    P.map σ = P → ∃ z : Polynomial R,
    IsNormRoot n σ q u D P z ∧
    ∀ γ a : U (1 : Matrix n n R), γ.val.val.charpoly = P →
      IsRootQuotient γ (u • z) a.val →
      (∀ g : A, j g = γ → twistedNorm (mapEnd h) q a = γ → f g = φ a) ∧
      ∀ δ : U (1 : Matrix n n R), twistedNorm (mapEnd h) q δ = γ → φ δ ≠ 0 → a⁻¹ * δ ∈ K

/-- The cocycles in `K` split on the support of `u`: every `s ∈ K` whose twisted norm of length `q`
under `τ` is `1` has some `t ∈ K` with `(1 - u) • t = (1 - u) • 1` (`t` is `1` off the support of
`u`) and `u • (t⁻¹ * s * τ t) = u • 1` (on the support of `u`, `s = t * (τ t)⁻¹`). Here `.val.val`
is the matrix of an element of the unitary group. -/
def CocyclesSplit (τ : U (1 : Matrix n n R) → U (1 : Matrix n n R)) : Prop :=
  ∀ s ∈ K, twistedNorm τ q s = 1 → ∃ t ∈ K,
    (1 - u) • t.val.val = (1 - u) • 1 ∧ u • (t⁻¹ * s * τ t).val.val = u • 1

end MatchingPairDefs

/-! ## Base change and Galois action on finite adelic points -/

section BaseChangePoints

open Nat Function NumberField

variable {E E' : Type*} [Field E] [NumberField E] [Field E'] [NumberField E']
  [IsCMField E'] [Algebra E E'] {n : Type*} [Fintype n] [DecidableEq n] (σ : Gal(E'/E))

omit [NumberField E] [NumberField E'] [IsCMField E'] in
/-- Moving a finite place `u` of `E'` by `σ ∈ Gal(E'/E)` does not change the place of `E`
below it. -/
@[simp]
lemma below_comap (u : FinPlace E') : (u.comap σ : FinPlace E').below E = u.below E := by
  -- Restricting along `σ` and then to `E` is, by definition, restricting along the composite,
  -- and `σ` fixes `E`.
  show u.comap ((σ : E' →+* E').comp (algebraMap E E')) = u.comap (algebraMap E E')
  exact congrArg u.comap σ.toAlgHom.comp_algebraMap

/-- The homomorphism from the finite adelic unitary group over E to the one over E' induced by
the inclusion of finite adeles. -/
noncomputable def baseChangeGf [IsCMField E] : Gf E n →* Gf E' n :=
  U.map (adeleMap (algebraMap E E')) (adeleMap_star (algebraMap E E'))
    (one_map_ringHom (adeleMap (algebraMap E E')))

end BaseChangePoints

end New
