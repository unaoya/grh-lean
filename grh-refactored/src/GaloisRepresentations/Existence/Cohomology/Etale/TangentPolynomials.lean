module

public import Foundations.PowerSeries.General.Algebra.AbsIntegrallyClosedLocalInstances
public import GaloisRepresentations.Existence.General.Geometry.AlgebraPoints
public import GaloisRepresentations.Existence.General.Algebra.PreValuationTestRings
public import GaloisRepresentations.Existence.General.Algebra.AbelianFunctorOperations
public import GaloisRepresentations.Existence.General.Algebra.RepresentablePointFunctors
public import GaloisRepresentations.Existence.General.Geometry.SchemesOver
public import GaloisRepresentations.Existence.Cohomology.Etale.CohomologyAsExt

/-!
# Tangent polynomials and congruence relations

Describe the induced linear terms on square-zero extensions at coincident points.

## Relation to the literature

Source: undetermined.
-/

open Existence FormalSeries MatrixAlgebra

namespace FormalSeries.Variety.IsComparableRing
end FormalSeries.Variety.IsComparableRing
namespace Existence.Variety.CoeffAction
end Existence.Variety.CoeffAction
namespace Existence.Variety.H
end Existence.Variety.H

@[expose] public section

noncomputable section

/-!
## Tangent polynomials at coincidences and congruence relations

Maps `W ⟶ Z` of schemes over `R` are described through points with values in rings:
`Existence.Variety.PointsIn X A` is `X(A)`. A tangent vector at `y ∈ W(k)` is a point of `W(k[ε])` over
`y`.

* `Existence.Variety.IsTangentPoly`: a polynomial `P` with `P t = P 0 * det (1 - t (dc)⁻¹ du)` at a
  coincidence `c y = u y`.
* `Existence.Variety.IsNullFamily`: the local terms of a fixed point formula for a linear combination of
  maps add up to zero in weight `h`.
* `Existence.Variety.CongruenceRelation`: a congruence relation between maps and Frobenius powers modulo
  `𝔭`.
-/

section LocalTerms

open CategoryTheory AlgebraicGeometry CommAlgCat TrivSqZeroExt Module

namespace Existence.Variety
open FormalSeries.Variety

variable {k M : Type} [CommRing k] [AddCommGroup M] [Module k M] [Module kᵐᵒᵖ M]
  [IsCentralScalar k M] {R : CommRingCat} [Algebra R k]
  {Z W : Over (Spec R)} {A B : CommAlg k} (c : W ⟶ Z)

/-- The first projection `k ⊕ M → k` of the trivial square-zero extension is surjective, and its
kernel ideal squares to zero. -/
lemma fst_surjective_and_kerIdeal_sq_eq_bot :
    (fst (R := k) (M := M)).Surjective ∧ kerIdeal k M ^ 2 = ⊥ :=
  ⟨fst_surjective, by simp⟩

/-- The k-algebra homomorphism k ⊕ M → k from the trivial square-zero extension, sending (a, m)
to a. -/
def SqZeroExt.fst : of k (TrivSqZeroExt k M) ⟶ of k k := ofHom (fstHom k k M)

/-- `P` is a tangent polynomial of the maps `c, u : W ⟶ Z` at the point `y ∈ W(k)`, the algebraic
form of `P t = P 0 * det (1 - t (dc)⁻¹ du)`; here `W` and `Z` are functors of points on
commutative `k`-algebras.
Precisely: there are a finitely generated `k`-module `T`, a point `v ∈ W(k ⊕ T^*)` (square-zero
extension by the dual), which turns each `x ∈ T` into a point `f x ∈ W(k[ε])` by evaluation
`T^* → k` at `x`, and `A ∈ End T`, with (a) `T` of rank `d`;
(b) `v` lifts `y`, so the `f x` are tangent vectors at `y`;
(c) `x ↦ c (f x)` is injective; (d) `u (f x) = c (f (A x))`; (e) `P(t) = P(0) det (1 - t A)`
for all `t ∈ k`. -/
def IsTangentPoly {W Z : CommAlg k ⥤ Type 1} (d : ℕ) (c u : W ⟶ Z) (y : W.obj (of k k))
    (P : Polynomial k) : Prop :=
  ∃ᵉ (T : FGModuleCat k) (v : W.obj (of k (TrivSqZeroExt k (Dual k T)))) (A : Module.End k T),
    -- a vector `x : T` gives a point `f x` of `W` with values in `k ⊕ k`
    let f (x : T) := W.map (ofHom (TrivSqZeroExt.map (Dual.eval k T x))) v
    -- (a) `T` has dimension `d`
    finrank k T = d ∧
    -- (b) `v` lies over `y`
    W.map SqZeroExt.fst v = y ∧
    -- (c) `c` is injective on the points `f x`
    (c (of k (TrivSqZeroExt k k)) ∘ f).Injective ∧
    -- (d) `du = dc ∘ A`
    (∀ φ : T, u (of k (TrivSqZeroExt k k)) (f φ) = c (of k (TrivSqZeroExt k k)) (f (A φ))) ∧
    -- (e) `P(t) = P(0) det (1 - t A)`
    ∀ t : k, Polynomial.eval t P = P.eval 0 * (1 - t • A).det

/-- The formal sum `∑ a_i [u_i]` of maps `u_i : W ⟶ Z` is null in weight `h`, for tangent
polynomials of rank `d`: for every `c : W ⟶ Z`, let `S` be the set of coincidences `(i, y)` with
`a_i ≠ 0`, `y ∈ W(k)` and `c(y) = u_i(y)`. If each `(i, y)` in `S` is given a tangent polynomial
`P (i, y)` of rank `d` of `c, u_i` at `y` (`Existence.Variety.IsTangentPoly`) with `P(1) ≠ 0`, then `S`
is finite and the sum over `S` of `a_i · (coefficient of degree h of P) / P(1)` is zero. -/
def IsNullFamily {k I : Type} [Field k] [Algebra R k] (u : I → (W ⟶ Z)) (a : I →₀ k) (d h : ℕ) :
    Prop :=
  ∀ c : W ⟶ Z,
    -- the pairs of an index `i` with `a i ≠ 0` and a `k`-point where `c` and `u i` agree
    let S : Set (Σ _ : a.support, PointsIn W (CommAlgCat.of k k)) :=
      {y | y.snd.down ≫ c = y.snd.down ≫ u y.fst}
    ∀ P : (Σ _ : a.support, PointsIn W (CommAlgCat.of k k)) → Polynomial k,
      (∀ y ∈ S,
        IsTangentPoly d ((algPoints k R).map c) ((algPoints k R).map (u y.fst)) y.snd (P y) ∧
        (P y).eval 1 ≠ 0) →
      S.Finite ∧ ∑ᶠ y ∈ S, a y.fst * (P y).coeff h / (P y).eval 1 = 0

/-- A congruence relation between the maps `u_i : W ⟶ Z` and powers of Frobenius modulo `𝔭`: for
every field `k` of characteristic `p` and every point `x : Spec k ⟶ W` whose ring map `R → k`
sends every element of `𝔭` to zero, `∑ m_i [u_i(x) ∘ F^{a_i}] = 0` as a formal sum of points of `Z`
(`Existence.Variety.Cancels`), where `F^{a_i}` is the `a_i`-th iterate of the Frobenius `y ↦ y^p` of
`k`. -/
def CongruenceRelation {I : Type*} [Fintype I] (m : I → ℤ) (𝔭 : Set R) (p : ℕ) [Fact (Nat.Prime p)]
    (a : I → ℕ) (u : I → (W ⟶ Z)) : Prop :=
  ∀ (k : Type _) [Field k] [CharP k p] (x : Spec (CommRingCat.of k) ⟶ W.left),
    (∀ r ∈ 𝔭, (Spec.preimage (x ≫ W.hom)).hom r = 0) →
    Cancels m fun i ↦ Spec.map (CommRingCat.ofHom (iterateFrobenius k p (a i))) ≫ x ≫ (u i).left

end Existence.Variety

end LocalTerms

end
