module

public import NumberTheory.NumberFields.General.NumberTheory.ImaginaryQuadraticField
public import Representations.UnitaryGroups.Adelic.UnitaryArithmetic.ClassStabilisers
public import AutomorphicTheory.AutomorphicForm.LocalGL.HeckeGL
public import NumberTheory.NumberFields.Adelic.AdelicMatrixSpaces.MatrixConstructions
public import NumberTheory.NumberFields.Adelic.Hecke.Basic
public import NumberTheory.ClassField.Places.CMExtensions
public import NumberTheory.NumberFields.Adelic.Hecke.SpanProducts
public import AutomorphicTheory.AutomorphicForm.Adelic.TraceFormula.NumberedRoots

/-!
# Hecke elements in group rings, marked triples, local terms and neat levels

Hecke operators for a group `G` with a subgroup `K` are realised inside the group ring `k[G]`, so
they act on every representation of `G` without convolution. With this, the file sets up the data
for counting fixed points of Hecke correspondences for a CM field `E` over K₀ = ℚ(√-d₀). A rigidity
result for frames then shows that the objects counted have no automorphisms at deep level: levels
inside a large place are neat.

## Main definitions and results

* `Existence.Variety.fixedToEigen`: the elements that send `K`-fixed vectors to eigenvectors of a
  subgroup, in every representation.
* `NumberFields.Variety.MarkedTriple`, `Existence.Variety.countTerm`: triples (coset, rational matrix, mark) and
  the term that an orbit of triples contributes; `Existence.Variety.IsRegularHecke`: only separable
  matrices contribute.
* `Existence.Variety.IsSafe`, `Existence.Variety.invHeckeIsogeny`, `Existence.Variety.heckeSum`: the safe split places
  and the Hecke elements that appear in the congruence relation.
* `Existence.Variety.localTerm`: the local term of a fixed point, a polynomial whose coefficients are
  built from the roots of the characteristic polynomial.
* `UnitaryGroups.Variety.IsSignedFrameFor.similitude_and_root_norm`: an automorphism scales the form, and its
  eigenvalues have equal moduli.
* `UnitaryGroups.Variety.IsSignedFrameFor.eq_one_of_congr_large_norm`: if such an automorphism is congruent to
  `1` modulo an ideal of large norm, it is `1`.
* `UnitaryGroups.Variety.eventually_isNeat`: hence levels inside a large place are neat.

Notions from other files:
* `NumberFields.levelSpace`: For a representation π of G, a subgroup K and a character χ of K, the submodule
  of vectors v with π(k)v = χ(k)v for all k in K; for χ = 1, the K-fixed vectors.
* `UnitaryGroups.ofSplitPlace`: For a split place w, the homomorphism sending g in GL_n(E_w) to the unitary
  finite adelic matrix with component g at w and 1 off w, w̄.
* `UnitaryGroups.Variety.GU`: The unitary similitudes: the frames of the scalar forms `c • 1`, `c > 0`
  rational. `UnitaryGroups.Variety.GUPlus`: those whose inverse has integral entries.
* `UnitaryGroups.Gf`: The finite adelic unitary group G_f: matrices g in GL_n(𝔸_f) with gᴴg = 1;
  `UnitaryGroups.stdLevel` is its subgroup of integral points, `UnitaryGroups.stdSpace E n` the definite space with form
  `1`.
* `AutomorphicForm.basicCosetRep U`: for a subspace U of k_wⁿ of dimension r (k_w the residue field at w), a
  chosen g in GL_n(E_w) with g and ϖg⁻¹ integral, det g of valuation r, and U the kernel of the
  reduction of g.
* `UnitaryGroups.levelOf w H`: the elements of `UnitaryGroups.stdLevel` whose reductions modulo the places `w i` lie in
  `H`; `NumberFields.classAut Γ K g`: the stabiliser Γ ∩ gKg⁻¹ of the coset gK.

## Relation to the literature

Known; see `GaloisRepresentations.Existence.Shimura.HeckeTower.Model`, `GaloisRepresentations.Existence.Shimura.IntegralModel.TowerExistence` and
`GaloisRepresentations.Existence.Shimura.Uniformisation.AppellHumbert` for sources.
-/

open Analysis AutomorphicForm ClassField Existence MatrixAlgebra NumberFields UnitaryGroups

namespace NumberFields.Variety.spanOn
end NumberFields.Variety.spanOn
namespace ClassField.GaloisRep.IsSplitPrimeToDisc
end ClassField.GaloisRep.IsSplitPrimeToDisc
namespace Existence.GaloisRep
end Existence.GaloisRep
namespace Existence.Variety
end Existence.Variety

@[expose] public section

namespace Existence.GaloisRep
open ClassField.GaloisRep

/-- Occurrence, as a relation between multiplicities: if m is nonzero, so is n. -/
abbrev OccursIn (m n : ℕ) : Prop := m ≠ 0 → n ≠ 0

end Existence.GaloisRep

noncomputable section

/-!
## The Hecke algebra inside the group ring, acting on fixed vectors

* `Existence.Variety.cosetFn`: the map `k[G] → k[G / K]`, `[g] ↦ [gK]`.
-/

section GroupRingOperators

open MonoidAlgebra Submodule QuotientGroup Representation

namespace Existence.Variety
open AutomorphicForm.Variety ClassField.Variety MatrixAlgebra.Variety NumberFields.Variety UnitaryGroups.Variety

variable {G : Type*} (k : Type*) [Group G] [CommRing k] (K : Subgroup G)

variable {k} {a b : k[G]} {W : Type*} [AddCommGroup W] [Module k W]

lemma asAlgebraHom_eq_sum_support (π : Representation k G W) :
    π.asAlgebraHom a = ∑ g ∈ a.coeff.support, a.coeff g • π g :=
  rfl

/-- The linear map `k[G] → k[G / K]` sending `∑ a_g [g]` to `∑ a_g [gK]`. It is written as the
action of the group ring element on the basis vector of the trivial coset. -/
@[local simp]
def cosetFn (a : k[G]) : G ⧸ K →₀ k :=
  ((ofMulAction k G (G ⧸ K)).asAlgebraHom a (MonoidAlgebra.single ⟦1⟧ 1)).coeff

/-- The submodule of elements `a` of k[G] with the following property: for every representation π of
G, `a` sends the K-fixed vectors to vectors on which the subgroup J of H acts through π∘ι by the
character χ. By default J = ι⁻¹(K) and χ is trivial. -/
def fixedToEigen {H : Type*} [Group H] (ι : H →* G) (J : Subgroup H := K.comap ι)
    (χ : J →* k := 1) :
    Submodule k k[G] where
  carrier :=
    {a : k[G] |
      ∀ ⦃W : Type⦄ [AddCommGroup.{0} W] [Module k W] ⦃π : Representation k G W⦄ ⦃v : W⦄,
        v ∈ levelSpace π K →
        π.asAlgebraHom a v ∈ levelSpace (π.comp ι) J χ}
  add_mem' := by simp_all
  zero_mem' := by simp_all
  smul_mem' := by simp_all [smul_smul, mul_comm]

variable {K} {D D' D'' : Set G}

/-- For ψ from G/K to a k-module W, the linear map sending a = ∑ a_g [g] in k[G] to ∑ a_g ψ(gK). -/
def Model.cosetSum (ψ : G ⧸ K → W) (a : k[G]) : W := (cosetFn K a).linearCombination k ψ

/-- The basis vector of the trivial coset in k[G / K] is fixed by K. -/
lemma single_one_mem_levelSpace :
    MonoidAlgebra.single (QuotientGroup.mk 1 : G ⧸ K) (1 : k) ∈
      levelSpace (ofMulAction k G (G ⧸ K)) K := by
  intro κ
  -- `κ • (1 K) = κ K = 1 K` as `κ ∈ K`
  simp [← mk_mul_of_mem 1 κ.property]

open NumberFields.Variety.spanOn in
/-- If `a` is supported on `D`, its image in `k[G / K]` is supported on the cosets of elements of
`D`. -/
lemma _root_.NumberFields.Variety.spanOn.exists_mem_of_cosetFn_ne_zero (ha : a ∈ spanOn k D) {q : G ⧸ K} :
    cosetFn K a q ≠ 0 → ∃ d ∈ D, (d : G ⧸ K) = q := by
  -- The elements whose function vanishes at `q` form a submodule, which contains `of k G d`
  -- whenever the coset of `d` is not `q`.
  contrapose!
  intro hq
  induction ha using span_induction with
  | mem x hx =>
    obtain ⟨d, hd, rfl⟩ := hx
    simp [hq d hd]
  | zero => simp
  | add x y hx_mem hy_mem hx hy => simp_all
  | smul r x hx_mem hx => simp_all

end Existence.Variety

end GroupRingOperators

/-!
## Marked triples, safe places and Hecke elements in the fixed point count

`Φ v` is the embedding chosen by the CM type at the infinite place `v`, and `v₀` is the one place at
which the hermitian forms may be indefinite. `UnitaryGroups.Variety.IsSignedFrame x J` says that the adelic
matrix `x` is a frame for a rational form β that is positive definite off `v₀`, with β J positive
definite at `v₀`. `NumberFields.Variety.toFinGL` embeds rational matrices in adelic ones.
-/

section HeckeData

open NumberField Cardinal Polynomial Module Matrix.GeneralLinearGroup Prod MulAction

variable (E : Type) [Field.{0} E] [NumberField E] [IsCMField E]
  {n : Type} [Fintype.{0} n] [DecidableEq n] {d d₀ : ℕ} [Fact (d % 4 = 3)]

open Existence.GaloisRep in
/-- Let the place w of ℚ(√−d) satisfy `ClassField.GaloisRep.IsSplitPrimeToDisc`. Then w̄ ≠ w, the order
`w.q` of the residue field of w is prime, and the places of ℚ(√−d) that contain `w.q` are exactly
w and w̄. -/
lemma ClassField.GaloisRep.IsSplitPrimeToDisc.isSplit_and_prime_q {w : FinPlace (QuadField d)}
    (h_split : IsSplitPrimeToDisc w) :
    w.IsSplit ∧
    w.q.Prime ∧
    ∀ u : FinPlace (QuadField d), u = w ∨ u = star w ↔ ↑w.q ∈ u.asIdeal := by
  obtain ⟨b, hx, hx_coprime⟩ := h_split
  -- `w` lies over a prime number `p`
  obtain ⟨p, _, -, hp_mem, hp, -⟩ := w.asIdeal.exists_prime_and_absNorm_eq_pow
  -- The places over `p` are `w` and `J` (possibly equal), and `star w` is one of them. Either
  -- `w = J` with `w.q = p ^ 2`, or `w.q = J.q = p` and `(p) = w J`.
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨h_over, h_cases⟩ := QuadField.cofactorPlace_spec w hp_mem
  -- `w` contains `QuadField.betaK d - b` but not its conjugate, which is coprime to it.
  have h_ne : star w ≠ w := by
    intro h_eq
    have h_mem_star : QuadField.betaK d - (b : 𝓞 (QuadField d)) ∈ (star w).asIdeal := by
      rwa [h_eq]
    have h_star_mem : star (QuadField.betaK d - (b : 𝓞 (QuadField d))) ∈ w.asIdeal :=
      mem_star_place.mp h_mem_star
    exact w.isPrime.notMem_of_isCoprime_of_mem hx_coprime hx h_star_mem
  have hp_star : (p : 𝓞 (QuadField d)) ∈ (star w).asIdeal := by simpa using hp_mem
  have h_star : star w = QuadField.cofactorPlace w hp_mem :=
    ((h_over (star w)).mp hp_star).resolve_left h_ne
  rw [← h_star] at h_over h_cases
  -- The inert case `w = J` is excluded, so `w.q = p`.
  obtain rfl : w.q = p := by
    rcases h_cases with ⟨h_inert, -⟩ | ⟨h_norm, -⟩
    · exact absurd h_inert.symm h_ne
    · exact h_norm
  exact ⟨h_ne, hp, fun u ↦ (h_over u).symm⟩

namespace Existence.Variety
open AutomorphicForm.Variety ClassField.Variety MatrixAlgebra.Variety NumberFields.Variety UnitaryGroups.Variety

/-- The finite places w of E with w̄ ≠ w, that is, those split over the maximal real subfield. -/
abbrev SplitFinPlace : Type := {w : FinPlace E // w.IsSplit}

variable {E : Type} [Field.{0} E] [CMBase E] {n : Type} [Fintype.{0} n] [DecidableEq n]
  [HasQuadSubfield d₀ E] (t : E →+* ℂ) {ν : ℕ} (α : Fin ν → 𝓞 E) (P : E[X]) (μ : ℂ) (k : Type*)
  [CommRing k] (𝔑 : 𝓞 E)

open scoped Classical in
/-- The matrix that describes the signature at `v₀`, written as a polynomial in `Φ v₀ (y)`. The
proposition `ε` chooses the case. In the marked case (`ε` holds) it is `markedReflection y i`. In
the definite case (`ε` fails) it is the identity. -/
def eigenReflection (ε : Prop) (y : GL n E) (i : n) : Matrix n n ℂ :=
  aeval (y.val.map (Φ v₀))
    (if ε then
      Lagrange.interpolate Finset.univ (numberedRoots (Φ v₀) y.val.charpoly)
        fun j : n ↦ if j = i then 1 else -1
    else 1)

/-- The marked case of `eigenReflection`: the matrix `Q(Φ v₀ (y))`, where `Q` is the Lagrange
polynomial with value `1` at the `i`-th listed root of the characteristic polynomial of `y` and
`-1` at the others (`markedReflection_eq_aeval`). If the roots are distinct, it is `1` on the
`i`-th eigenline and `-1` on the other eigenlines. -/
abbrev markedReflection (y : GL n E) (i : n) : Matrix n n ℂ :=
  eigenReflection True y i

lemma markedReflection_eq_aeval (y : GL n E) (i : n) :
    markedReflection y i = aeval (y.val.map (Φ v₀))
      (Lagrange.interpolate Finset.univ (numberedRoots (Φ v₀) y.val.charpoly)
        fun j : n ↦ if j = i then 1 else -1) := by
  simp [markedReflection, eigenReflection]

section

variable {E : Type} [Field.{0} E] [NumberField E] (K : Subgroup (GL n (𝔸f E))) (y : GL n E)

/-- For y in GL_n(E) and x in GL_n of the finite adeles of E, the element x⁻¹y⁻¹x of that adelic
group, with y embedded diagonally. -/
abbrev invAutInFrame (x : GL n (𝔸f E)) : GL n (𝔸f E) := x⁻¹ * toFinGL y⁻¹ * x

end

/-! ### Split places and the Hecke elements of the congruence relation -/

section

variable {E : Type} [Field.{0} E] [NumberField E] [IsCMField E] (v : SplitFinPlace E)

/-- For a split place v, the homomorphism sending g in GL_n(E_v) to the adelic matrix that is
g⁻ᵀ at v, the conjugate of g at v̄, and 1 elsewhere. -/
def conjAtSplit : GL n (LocField (v : FinPlace E)) →* GL n (𝔸f E) :=
  (invTransposeGL (n := n)).toMonoidHom.comp
    (MonoidHom.comp (N := Gf E n) (U 1).subtype (ofSplitPlace v.property))

/-- For a split place v, the homomorphism sending an adelic matrix to the inverse transpose of
its component at v, in GL_n(E_v); a left inverse of `Existence.Variety.conjAtSplit` at v. -/
def dualComponent : GL n (𝔸f E) →* GL n (LocField (v : FinPlace E)) :=
  (invTransposeGL (n := n)).symm.toMonoidHom.comp (Matrix.GeneralLinearGroup.map (evalAt v.val))

end

/-- Cuspidality of χ: for every idempotent matrix ε ≠ 0, 1, χ is non-trivial on the elements of
J lying in the unipotent group 1 + εM_n(1 − ε). -/
def IsCuspidalType {F : Type*} [Field F] (J : Subgroup (GL n F)) (χ : J →* ℂ) : Prop :=
  ∀ ε : Matrix n n F, IsIdempotentElem ε → ε ≠ 0 → ε ≠ 1 →
    ∃ (j : J) (Y : Matrix n n F), 1 + ε * Y * (1 - ε) = ((j : GL n F) : Matrix n n F) ∧ χ j ≠ 1

section

variable {E : Type} [Field.{0} E] [NumberField E] [IsCMField E] [HasQuadSubfield d₀ E]
  (v : SplitFinPlace E)

/-- The norm from E to K₀ of the finite idele that is the chosen uniformiser at v and 1
elsewhere. -/
abbrev uniformizerNorm : (𝔸f (QuadField d₀))ˣ :=
  (locIdele v.val (uniformizer v.val)).map (adeleNorm (QuadField d₀) E)

/-- The homomorphism sending a finite idele x of K₀ to the scalar matrix x̄·1 in GL_n of the
finite adeles of E. -/
abbrev centralScalar : (𝔸f (QuadField d₀))ˣ →* GL n (𝔸f E) :=
  (scalar n).comp
    (Units.map ((starRingEnd (𝔸f E)).comp (finAdeleIncl (QuadField d₀) E)).toMonoidHom)

end

/-- Safe places w of E: the place u of ℚ(√−d₀) below w satisfies `ClassField.GaloisRep.IsSplitPrimeToDisc`,
and 𝔑 lies neither in w nor in any place above ū. -/
def IsSafe (w : FinPlace E) : Prop :=
  GaloisRep.IsSplitPrimeToDisc (w.below (QuadField d₀)) ∧
  𝔑 ∉ w.asIdeal ∧
  ∀ v : FinPlace E, v.below (QuadField d₀) = star (w.below (QuadField d₀)) → 𝔑 ∉ v.asIdeal

/-- The split places of E that are safe for K₀ and the level 𝔑, in the sense of
`Existence.Variety.IsSafe`. -/
abbrev SafePlace {E : Type} [Field.{0} E] [NumberField E] [IsCMField E] [HasQuadSubfield d₀ E]
    (𝔑 : 𝓞 E) : Type := {w : SplitFinPlace E // IsSafe 𝔑 w}

/-- For a subspace U of k_vⁿ (k_v the residue field) of dimension r, the scalar matrix of the
conjugate of the (-r)-th power of `Existence.Variety.uniformizerNorm` at v, times
`Existence.Variety.conjAtSplit` of the transpose of `AutomorphicForm.basicCosetRep` U. -/
def invHeckeIsogeny {E : Type} [Field.{0} E] [NumberField E] [IsCMField E] [HasQuadSubfield d₀ E]
    (v : SplitFinPlace E)
    (U : Submodule (ResField (v : FinPlace E)) (n → ResField (v : FinPlace E))) :
    GL n (𝔸f E) :=
  centralScalar (n := n) (uniformizerNorm v ^ finrank (ResField v.val) ↥U)⁻¹ *
    conjAtSplit v (transposeGL (basicCosetRep U))

variable (n)

section

variable {E : Type} [Field.{0} E] [NumberField E] [IsCMField E] (n : Type) [Fintype.{0} n]
  [DecidableEq n] [HasQuadSubfield d₀ E] (k : Type*) [CommRing k] (v : SplitFinPlace E) (𝔑 : 𝓞 E)

/-- The element τ_{v,j} of the group ring over k: the sum of the elements
`Existence.Variety.invHeckeIsogeny` over all j-dimensional subspaces U of k_vⁿ. -/
def heckeSum (j : ℕ) : MonoidAlgebra k (GL n (𝔸f E)) :=
  ∑ U ∈ {U : Submodule (ResField v.val) (n → ResField v.val) | finrank (ResField v.val) U = j},
    MonoidAlgebra.of k (GL n (𝔸f E)) (invHeckeIsogeny v U)

/-- The Hecke algebra of level K = `UnitaryGroups.Variety.levelGU` for 𝔑. It is the subalgebra of elements
∑ a_g [g] of k[GL_n(𝔸_f)] that are supported on `GUPlus E n` and whose function ∑ a_g 1_{gK} is
left K-invariant. -/
def heckeAlgebra : Subalgebra k (MonoidAlgebra k (GL n (𝔸f E))) :=
  (spanOn k (GUPlus E n) ⊓
    fixedToEigen (levelGU n 𝔑) (MonoidHom.id (GL n (𝔸f E))) (levelGU n 𝔑)).toSubalgebra
    ⟨Submodule.subset_span ⟨1, by simp, rfl⟩, by simp [fixedToEigen]⟩ fun a b ha hb ↦
      -- `GUPlus E n` is closed under products, and `a * b` acts as `b` followed by `a`
      ⟨spanOn.mul ha.1 hb.1 fun _ hg _ ↦ mul_mem hg, by simp_all [fixedToEigen, -mem_levelSpace]⟩

end

variable {n 𝔑}

/-- For an element f = ∑ a_g [g] of the Hecke algebra of level 𝔑, the function ∑ a_g 1_{gK} on
cosets of the principal level subgroup K. -/
abbrev heckeCosetFn {E : Type} [Field.{0} E] [NumberField E] [IsCMField E] {𝔑 : 𝓞 E}
    (f : heckeAlgebra n ℂ 𝔑) : GL n (𝔸f E) ⧸ levelGU n 𝔑 →₀ ℂ := cosetFn (levelGU n 𝔑) f.val

open scoped Classical in
/-- The term of a `GL n E`-orbit of triples, read at a chosen representative `(q, y, μ)` of the
orbit and a chosen representative `x` of the coset `q`. It is `f(x⁻¹ y⁻¹ x K) * ω(charpoly y, μ)`
if `x` is a signed frame for `eigenReflection ε y μ`, and `0` otherwise. So `ε = True` gives
the marked count and `ε = False` the definite count. The value does not depend on the two choices;
see `Existence.Variety.countTerm_mk` in `Lib.Shimura.Transfer.MarkedPairs`. -/
def countTerm (ε : Prop) {𝔑 : 𝓞 E} (f : heckeAlgebra n ℂ 𝔑) (ω : E[X] → n → ℂ)
    (c : orbitRel.Quotient (GL n E) (MarkedTriple (levelGU n 𝔑) n)) : ℂ :=
  let (q, y, μ) := c.out
  if IsSignedFrame q.out (eigenReflection ε y μ) then
    heckeCosetFn f (invAutInFrame y q.out) * ω y.val.charpoly μ
  else 0

/-- Regularity of f: whenever f(x⁻¹y⁻¹x) ≠ 0 with y in GL_n(E) and x adelic, the characteristic
polynomial of y is separable. -/
def IsRegularHecke {E : Type} [Field.{0} E] [NumberField E] [IsCMField E] {𝔑 : 𝓞 E}
    (f : heckeAlgebra n ℂ 𝔑) : Prop :=
  ∀ ⦃y : GL n E⦄ ⦃x : GL n (𝔸f E)⦄,
    heckeCosetFn f (invAutInFrame y x) ≠ 0 → y.val.charpoly.Separable

open scoped Classical in
/-- For μ : ℂ, the eigenline of the root r at the embedding t : E →+* ℂ lies in the Lie algebra: if
t = Φ v₀, then r = μ; if t is the other embedding above v₀, then r ≠ μ̄; if t lies above a place
v ≠ v₀, then t = Φ v. -/
def IsLieRoot (r : ℂ) : Prop :=
  if InfinitePlace.mk t = v₀ then
    if t = Φ v₀ then r = μ else r ≠ star μ
  else
    t = Φ (InfinitePlace.mk t)

/-! ### The local term -/

open scoped Classical in
/-- For an embedding `σ : E →+* ℂ`, the roots `r` of σ(P), as polynomials: `r X` if the eigenline of
`r` lies in the Lie algebra, the constant `r` otherwise. It is `r X` exactly in these cases:
* σ = Φ v₀: only `r = μ`;
* σ the other embedding above `v₀`: all `r` other than the conjugate of `μ`;
* σ above a place `v ≠ v₀`: all `r` if σ = Φ v, none otherwise. -/
def lieRoots (σ : E →+* ℂ) : Multiset ℂ[X] :=
  (P.map σ).roots.map fun r : ℂ ↦ (if IsLieRoot σ μ r then X else 1) * C r

/-- For P : E[X] and α : Fin ν → 𝓞 E, with μ the `j`-th listed root of the image of P under Φ v₀:
the polynomial L(μX), with L the Lagrange basis polynomial that is 1 at μ and 0 at the other listed
roots, times ∏ (1 − σ(α i) η), over all i, all embeddings σ and all η in `Existence.Variety.lieRoots` at
σ. -/
def localTerm (j : n) : ℂ[X] :=
  let r : n ↪ ℂ := numberedRoots (Φ v₀) P
  (Lagrange.basis Finset.univ r j).comp (X * C (r j)) *
    ∏ i : Fin ν, ∏ σ : E →+* ℂ, ((lieRoots P (r j) σ).map fun x : ℂ[X] ↦ 1 - C (σ (α i)) * x).prod

end Existence.Variety

end HeckeData


end

namespace Existence.GaloisRep
open ClassField.GaloisRep

open NumberField Filter Ideal IsCyclotomicExtension.Rat Set Finset

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {d : ℕ} [HasQuadSubfield d E]

open ClassField.GaloisRep.IsSplitPrimeToDisc in
/-- Let E contain a primitive 5040th root of unity and contain K = ℚ(√−d), let u be a split place of
K prime to d (`ClassField.GaloisRep.IsSplitPrimeToDisc`), and let a, b be places of E. Then some place v of
E lies above u such that neither v nor its conjugate equals a or b. -/
lemma _root_.ClassField.GaloisRep.IsSplitPrimeToDisc.exists_place_above_ne [U : HasPrimitiveRoot5040 E]
    {u : FinPlace (QuadField d)} (hu : IsSplitPrimeToDisc u) (a b : FinPlace E) :
    ∃ v : FinPlace E, v.below (QuadField d) = u ∧ v ≠ a ∧ star v ≠ a ∧ v ≠ b ∧ star v ≠ b := by
  classical
  -- Otherwise only `a`, `b` and their conjugates lie over `p = u.q`. If `p ∤ m`, the field of
  -- `m`-th roots of unity then has at most four primes over `p`, unramified of degree the order of
  -- `p` modulo `m`. This is too few for `m = 80` and for `m = 63`, so `p` divides both.
  by_contra h_none
  obtain ⟨ζ, hζ⟩ := U.exists_primitive_root
  obtain ⟨-, hp, h_over⟩ := hu.isSplit_and_prime_q
  have : Fact u.q.Prime := ⟨hp⟩
  have h_four (v : FinPlace E) (hv : ↑u.q ∈ (v.below (QuadField d)).asIdeal) :
      v ∈ ({a, b, star a, star b} : Finset (FinPlace E)) := by
    grind [=_ below_star, star_star, (h_over (v.below _)).mpr hv]
  -- `k` is an exponent of the units modulo `m`, so it bounds the order of `p`.
  have h_dvd (m e : ℕ) (k : ℕ+) [NeZero m] (hm : 5040 = e * m) (hk : 4 * (k : ℕ) < m.totient)
      (h_exp : ∀ x : ZMod m, IsUnit x → x ^ (k : ℕ) = 1) : u.q ∣ m := by
    by_contra h_not
    obtain ⟨K, hK⟩ : ∃ K : IntermediateField ℚ E, IsCyclotomicExtension {m} ℚ K :=
      ⟨_, (hζ.pow (by lia) hm).intermediateField_adjoin_isCyclotomicExtension _⟩
    have h_primes : ((span {(u.q : ℤ)}).primesOver (𝓞 K)).ncard ≤ 4 := by
      have h_sub : (span {(u.q : ℤ)}).primesOver (𝓞 K) ⊆
          ↑(({a, b, star a, star b} : Finset (FinPlace E)).image fun v ↦ (v.below K).asIdeal) := by
        rintro P ⟨hP_prime, ⟨hP_over⟩⟩
        have hP_ne : P ≠ ⊥ := by aesop
        -- `P = v.below K` for some place `v` of `E`
        obtain ⟨v, ⟨⟩⟩ := FinPlace.comap_surjective (algebraMap K E) ⟨P, hP_prime, hP_ne⟩
        exact mem_image_of_mem _ (h_four v (by simpa using hP_over.le))
      grw [ncard_le_ncard h_sub, ncard_coe_finset, card_image_le, card_le_four]
    have h_order : orderOf (u.q : ZMod m) ≤ k :=
      orderOf_le_of_pow_eq_one k.pos (h_exp _ (ZMod.isUnit_prime_of_not_dvd hp h_not))
    -- `φ(m)` is the sum of `e f` over the primes above `p`, with `e = 1` and `f` the order of `p`.
    have h_sum :
        m.totient = ((span {(u.q : ℤ)}).primesOver (𝓞 K)).ncard * orderOf (u.q : ZMod m) := by
      rw [← finrank m K, ← RingOfIntegers.rank,
        ← sum_ramification_inertia_eq_finrank (span {(u.q : ℤ)})]
      simp [ramificationIdx_eq_of_not_dvd _ K _ h_not, inertiaDeg_eq_of_not_dvd _ K _ h_not]
    grw [h_sum, h_order, h_primes] at hk
    exact hk.false
  -- `φ(80) = 32` with exponent `4`, and `φ(63) = 36` with exponent `6`.
  have h80 : u.q ∣ 80 := h_dvd 80 63 4 rfl (by decide +kernel) (by decide +kernel)
  have h63 : u.q ∣ 63 := h_dvd 63 80 6 rfl (by decide +kernel) (by decide +kernel)
  exact hp.not_dvd_one (Nat.dvd_gcd h80 h63)

end Existence.GaloisRep
