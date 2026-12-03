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

namespace New.Data

section

open Fintype

variable {P : Parameters} (D : Data P)

/-- The finite group 𝖦 = ∏ GL_r(𝔽_w), over the chosen places w (`New.Data.ChosenPlace`) above the
two level primes p₀ and p₁ (`D.levelPrime`), where 𝔽_w is the residue field at w and the r rows are
indexed by `New.Data.RowIndex`. -/
abbrev chosenGL : Type := ∀ x : (i : Fin 2) × D.ChosenPlace i,
  GL D.RowIndex (ResField (D.chosenPlace x))

open scoped Classical in
/-- The finite set of families (c_w) of polynomials over the residue fields at the chosen places w
above p₀, p₁. For each p_i, the tuple of the c_w with w above p_i lies in `FiniteGL.goodTuples` for the
integer `CyclotomicTower.Parameters.q₂` at s and the rank r. -/
def goodTupleFamilies :
    Finset
      ((x : (i : Fin 2) × D.ChosenPlace i) → Polynomial
        (ResField (D.chosenPlace ⟨x.fst, x.snd⟩))) :=
  (piFinset fun _ ↦ goodTuples (P.q₂ D.towerExp) (card D.RowIndex)).map
    (Equiv.piCurry fun i w ↦ Polynomial (ResField (D.chosenPlace ⟨i, w⟩))).symm.toEmbedding

open scoped Classical in
/-- Let `c = (c_w)` be a family of polynomials over the residue fields at the chosen places `w`, the
finite places of E that divide `D.piM` and one of the two level primes p₀, p₁ of the data `D`. Then
`c` lies in `New.Data.goodTupleFamilies` exactly when, for `i = 0, 1`, the `c_w` with `w` above p_i
form a good tuple (`FiniteGL.goodTuples`): each is a label of degree `r = card D.RowIndex` with no
`q₂`-th root of unity of the residue field as a root, and at least one is primitive. -/
lemma mem_goodTupleFamilies
    {c : (x : (i : Fin 2) × D.ChosenPlace i) → Polynomial (ResField
      (D.chosenPlace ⟨x.fst, x.snd⟩))} :
    c ∈ D.goodTupleFamilies ↔
      ∀ i : Fin 2, (fun w : D.ChosenPlace i ↦ c ⟨i, w⟩) ∈
        goodTuples (P.q₂ D.towerExp) (card D.RowIndex) := by
  rw [goodTupleFamilies, Finset.mem_map_equiv, mem_piFinset]
  rfl

open scoped Classical in
/-- The element e₀ of ℂ[𝖦]: the sum of the idempotents `FiniteGL.tupleIdem` over the families in
`New.Data.goodTupleFamilies`. -/
def e₀ :
    MonoidAlgebra ℂ ((i : (i : Fin 2) × D.ChosenPlace i) →
      GL D.RowIndex (ResField (D.chosenPlace ⟨i.fst, i.snd⟩))) :=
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
/-- Let `f` be a representation of the group algebra of `D.chosenGL`, the product of the finite
general linear groups at the chosen places, on a complex inner product space `U`. Let `c` be a good
tuple family: one of the finitely many admissible labellings of the chosen places by polynomials
over their residue fields. Then the range of the idempotent `tupleIdem D.RowIndex c` under `f` lies
in the range of `New.Data.e₀`, the sum of these idempotents over all good tuple families. -/
lemma range_tupleIdem_le {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℂ U]
    {P : Parameters} (D : Data P) {f : MonoidAlgebra ℂ D.chosenGL →ₐ[ℂ] Module.End ℂ U}
    {c : (x : Σ i : Fin 2, D.ChosenPlace i) → Polynomial (ResField (D.chosenPlace x))}
    (hc : c ∈ D.goodTupleFamilies) :
    (f (tupleIdem D.RowIndex c)).range ≤ (f D.e₀).range := by
  -- the idempotent of `c` is its product with the central idempotent `e₀`
  have h_mul : D.e₀ * tupleIdem D.RowIndex c = tupleIdem D.RowIndex c := by
    rw [← (D.isCentralProj_e₀.2 : IsClassFunction D.e₀.coeff).commute]
    exact tupleIdem_orthogonal.mul_sum_of_mem hc
  rw [← h_mul, map_mul]
  exact LinearMap.range_comp_le_range _ _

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
      MonoidAlgebra ℂ (GL D.RowIndex (ResField (D.chosenPlace v)))}
    (v : Σ i : Fin 2, D.ChosenPlace i) {χ : MulChar (ResField (D.chosenPlace v)) ℂ}
    {l : D.RowIndex → ResField (D.chosenPlace v)} (hχ : χ ^ P.q₂ D.towerExp = 1) (hl : l ≠ 0)
    (hx : x v = hyperplaneSum χ l) : piTensorElem x * D.e₀ = 0 := by
  obtain ⟨i, w⟩ := v
  rw [e₀, mul_sum]
  refine sum_eq_zero fun c hc ↦ ?_
  rw [tupleIdem]
  refine piTensorElem_mul_eq_zero ⟨i, w⟩ ?_
  -- A good label has no `q₂`-th root of unity of the residue field as a root, and the unit
  -- `charName χ`, the image of `χ` under the isomorphism of characters with units, is such a root.
  obtain ⟨h_allowed, -⟩ := mem_goodTuples.1 (D.mem_goodTupleFamilies.1 hc i)
  rw [hx]
  exact hyperplaneSum_mul_labelIdem ((h_allowed w).not_isRoot (charName_pow_eq_one hχ)) hl

end New.Data

end
