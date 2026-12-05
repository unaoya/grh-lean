module

public import New.NumberTheory.Levels.LevelM.ChosenPlaceFamily
public import Representations.FiniteGL.Labels
public import New.YoungDiagram.Indices.RowIndices

/-!
# The good projection for the chosen residue groups

The group is the product of the general linear groups at the chosen places of the
two level primes. The good projector is the sum of the idempotents of the good types.
-/

open New Analysis ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields SchurModule ThetaFunction UnitaryGroups Weil

@[expose] public section

open FiniteGL

noncomputable section

namespace FiniteGL

open Finset

/-- The range of a label idempotent in a representation is contained in the
range of the sum over any finite family containing that label. -/
lemma range_tupleIdem_le_range_sum_tupleIdem
    {I n : Type} [Fintype I] [DecidableEq I] [Fintype n] [DecidableEq n]
    {k : I → Type} [∀ v : I, Field (k v)] [∀ v : I, Finite (k v)]
    {U : Type*} [AddCommGroup U] [Module ℂ U]
    (ρ : MonoidAlgebra ℂ ((v : I) → GL n (k v)) →ₐ[ℂ] Module.End ℂ U)
    {S : Finset ((v : I) → Polynomial (k v))} {c : (v : I) → Polynomial (k v)} (hc : c ∈ S) :
    (ρ (tupleIdem n c)).range ≤ (ρ (∑ d ∈ S, tupleIdem n d)).range := by
  have h_central : IsCentralProj (∑ d ∈ S, tupleIdem n d) := isCentralProj_sum_tupleIdem
  have h_mul : (∑ d ∈ S, tupleIdem n d) * tupleIdem n c = tupleIdem n c := by
    rw [← (h_central.2 : IsClassFunction (∑ d ∈ S, tupleIdem n d).coeff).commute]
    exact tupleIdem_orthogonal.mul_sum_of_mem hc
  rw [← h_mul, map_mul]
  exact LinearMap.range_comp_le_range _ _

/-- The tensor product of the group algebra elements annihilates the sum of
label idempotents when one component is a hyperplane sum and all labels there
exclude the character's name as a root. -/
theorem piTensorElem_mul_sum_tupleIdem_eq_zero_of_hyperplaneSum
    {I n : Type} [Fintype I] [DecidableEq I] [Fintype n] [DecidableEq n]
    {k : I → Type} [∀ v : I, Field (k v)] [∀ v : I, Finite (k v)]
    {x : ∀ v : I, MonoidAlgebra ℂ (GL n (k v))}
    (S : Finset ((v : I) → Polynomial (k v))) (v : I) {M : ℕ}
    {χ : MulChar (k v) ℂ} {l : n → k v} (hχ : χ ^ M = 1) (hl : l ≠ 0)
    (hx : x v = hyperplaneSum χ l)
    (h_allowed : ∀ c ∈ S, IsAllowedPolynomial M (Fintype.card n) (c v)) :
    piTensorElem x * (∑ c ∈ S, tupleIdem n c) = 0 := by
  rw [mul_sum]
  refine sum_eq_zero fun c hc ↦ ?_
  rw [tupleIdem]
  refine piTensorElem_mul_eq_zero v ?_
  rw [hx]
  exact hyperplaneSum_mul_labelIdem ((h_allowed c hc).not_isRoot (charName_pow_eq_one hχ)) hl

end FiniteGL

namespace Fintype

open scoped Classical in
/-- Membership in a dependent product of finite sets can be checked one block
at a time after uncurrying the entries. -/
lemma mem_piFinset_map_piCurry_symm
    {I : Type*} [Fintype I] [DecidableEq I] {J : I → Type*} {A : (i : I) → J i → Type*}
    (sets : ∀ i, Finset (∀ j, A i j)) {c : ∀ x : Sigma J, A x.1 x.2} :
    c ∈ (piFinset sets).map (Equiv.piCurry A).symm.toEmbedding ↔
      ∀ i, (fun j ↦ c ⟨i, j⟩) ∈ sets i := by
  rw [Finset.mem_map_equiv, mem_piFinset]
  rfl

end Fintype

namespace FiniteGL

open Finset

/-- A hyperplane sum at one place annihilates the projector onto good tuple
families, because the good tuple in its block supplies an allowed label there. -/
theorem piTensorElem_mul_sum_goodTupleFamilies_eq_zero_of_hyperplaneSum
    {I n : Type} {C : I → Type} [Fintype I] [DecidableEq I]
    [∀ i, Fintype (C i)] [∀ i, DecidableEq (C i)] [Fintype n] [DecidableEq n]
    {k : Sigma C → Type} [∀ v, Field (k v)] [∀ v, Finite (k v)]
    {x : ∀ v : Sigma C, MonoidAlgebra ℂ (GL n (k v))}
    (v : Sigma C) {M : ℕ} {χ : MulChar (k v) ℂ} {l : n → k v}
    (hχ : χ ^ M = 1) (hl : l ≠ 0) (hx : x v = hyperplaneSum χ l) :
    let S := (Fintype.piFinset fun _ ↦ goodTuples M (Fintype.card n)).map
      (Equiv.piCurry fun i j ↦ Polynomial (k ⟨i, j⟩)).symm.toEmbedding
    piTensorElem x * (∑ c ∈ S, tupleIdem n c) = 0 := by
  intro S
  obtain ⟨i, j⟩ := v
  refine piTensorElem_mul_sum_tupleIdem_eq_zero_of_hyperplaneSum (x := x) S ⟨i, j⟩ hχ hl hx ?_
  intro c hc
  have h_tuple := (Fintype.mem_piFinset_map_piCurry_symm
    (A := fun i j ↦ Polynomial (k ⟨i, j⟩))
    (fun _ ↦ goodTuples M (Fintype.card n)) (c := c)).1 hc i
  exact (mem_goodTuples.1 h_tuple).1 j

end FiniteGL

/-! ## Standard data -/

namespace New.Data

section

open Fintype

variable {P : Parameters} (D : Data P)

/-- The finite group 𝖦 = ∏ GL_r(𝔽_w), over the chosen places w (`New.Data.ChosenPlace`) above the
two level primes p₀ and p₁ (`D.levelPrime`), where 𝔽_w is the residue field at w and the r rows are
indexed by `New.Data.RowIndex`. -/
abbrev chosenGL : Type := ∀ x : (i : Fin 2) × D.ChosenPlace i,
  GL D.RowIndex (ResField ((FinPlace.ofAbovePrimeDividing D.piM D.levelPrime) x))

open scoped Classical in
/-- The finite set of families (c_w) of polynomials over the residue fields at the chosen places w
above p₀, p₁. For each p_i, the tuple of the c_w with w above p_i lies in `FiniteGL.goodTuples` for the
integer `CyclotomicTower.Parameters.q₂` at s and the rank r. -/
def goodTupleFamilies :
    Finset
      ((x : (i : Fin 2) × D.ChosenPlace i) → Polynomial
        (ResField ((FinPlace.ofAbovePrimeDividing D.piM D.levelPrime) ⟨x.fst, x.snd⟩))) :=
  (piFinset fun _ ↦ goodTuples (P.q₂ D.towerExp) (card D.RowIndex)).map
    (Equiv.piCurry fun i w ↦ Polynomial (ResField ((FinPlace.ofAbovePrimeDividing D.piM D.levelPrime) ⟨i, w⟩))).symm.toEmbedding

open scoped Classical in
/-- Let `c = (c_w)` be a family of polynomials over the residue fields at the chosen places `w`, the
finite places of E that divide `D.piM` and one of the two level primes p₀, p₁ of the data `D`. Then
`c` lies in `New.Data.goodTupleFamilies` exactly when, for `i = 0, 1`, the `c_w` with `w` above p_i
form a good tuple (`FiniteGL.goodTuples`): each is a label of degree `r = card D.RowIndex` with no
`q₂`-th root of unity of the residue field as a root, and at least one is primitive. -/
lemma mem_goodTupleFamilies
    {c : (x : (i : Fin 2) × D.ChosenPlace i) → Polynomial (ResField
      ((FinPlace.ofAbovePrimeDividing D.piM D.levelPrime) ⟨x.fst, x.snd⟩))} :
    c ∈ D.goodTupleFamilies ↔
      ∀ i : Fin 2, (fun w : D.ChosenPlace i ↦ c ⟨i, w⟩) ∈
        goodTuples (P.q₂ D.towerExp) (card D.RowIndex) := by
  rw [goodTupleFamilies]
  exact Fintype.mem_piFinset_map_piCurry_symm
    (A := fun i w ↦ Polynomial
      (ResField (FinPlace.ofAbovePrimeDividing D.piM D.levelPrime ⟨i, w⟩)))
    (fun _ ↦ goodTuples (P.q₂ D.towerExp) (card D.RowIndex)) (c := c)

open scoped Classical in
/-- The element e₀ of ℂ[𝖦]: the sum of the idempotents `FiniteGL.tupleIdem` over the families in
`New.Data.goodTupleFamilies`. -/
def e₀ :
    MonoidAlgebra ℂ ((i : (i : Fin 2) × D.ChosenPlace i) →
      GL D.RowIndex (ResField ((FinPlace.ofAbovePrimeDividing D.piM D.levelPrime) ⟨i.fst, i.snd⟩))) :=
  ∑ c ∈ D.goodTupleFamilies, tupleIdem D.RowIndex c

end

open Finset

variable {P : Parameters} (D : Data P)

open scoped Classical in
/-- The element `D.e₀` of the group algebra ℂ[𝖦], the sum of the idempotents `FiniteGL.tupleIdem` over
the families in `D.goodTupleFamilies`, is a central idempotent (self-adjoint by
`MatrixAlgebra.IsCentralProj.self_adjoint`). -/
lemma isCentralProj_e₀ : IsCentralProj D.e₀ := isCentralProj_sum_tupleIdem

open scoped Classical in
/-- The idempotent `e₀` kills a pure tensor that has a hyperplane sum as a factor. Let `x = (x_v)`
be a family of elements of the group algebras ℂ[GL_r(𝔽_v)], where `v` runs over the chosen places
(the finite places of E that divide `D.piM` and one of the two level primes p₀, p₁) and 𝔽_v is the
residue field. Suppose that at one place `v` the member `x_v` is `FiniteGL.hyperplaneSum χ l`, the sum of
`χ(det h)⁻¹ h` over the invertible `h = 1 + u lᵀ`, where `l ≠ 0` and `χ` is a character of 𝔽_v with
`χ ^ q₂ = 1` for `q₂ = (q₀ d) ^ (s + 6)` (`q₀`, `d` the parameters of `P`, `s = D.towerExp`). Then
`(⊗ x_v) * e₀ = 0`. -/
lemma hyperplaneSum_mul_e₀
    {x : ∀ v : Σ i : Fin 2, D.ChosenPlace i,
      MonoidAlgebra ℂ (GL D.RowIndex (ResField ((FinPlace.ofAbovePrimeDividing D.piM D.levelPrime) v)))}
    (v : Σ i : Fin 2, D.ChosenPlace i) {χ : MulChar (ResField ((FinPlace.ofAbovePrimeDividing D.piM D.levelPrime) v)) ℂ}
    {l : D.RowIndex → ResField ((FinPlace.ofAbovePrimeDividing D.piM D.levelPrime) v)} (hχ : χ ^ P.q₂ D.towerExp = 1) (hl : l ≠ 0)
    (hx : x v = hyperplaneSum χ l) : piTensorElem x * D.e₀ = 0 := by
  rw [e₀, goodTupleFamilies]
  exact FiniteGL.piTensorElem_mul_sum_goodTupleFamilies_eq_zero_of_hyperplaneSum
    (n := D.RowIndex) (C := D.ChosenPlace) (x := x)
    (k := fun x ↦ ResField (FinPlace.ofAbovePrimeDividing D.piM D.levelPrime x)) v hχ hl hx

end New.Data

end
